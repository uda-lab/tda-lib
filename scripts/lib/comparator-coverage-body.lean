/-
Comparator coverage: every headline result is either a target of a Comparator contract that the
same gate runs, or carries an exemption whose reason still holds. This file reads no input file.
`scripts/lib/comparator-coverage.py step` reads the inputs of one package, writes them as the
definitions `ComparatorCoverage.Snapshot.*` and appends this file; the caller appends the result
to a file whose imports already load the environment — `scripts/check-axiom-coverage.sh` to
`scripts/check_axiom_coverage.lean` (root and `--frontier`), `scripts/check-incremental.sh` to its
selective audit file — so it adds no environment load. The parse rules are in the header of
`scripts/lib/comparator-coverage.py`.

Failure lines:
* `COMPARATOR COVERAGE INPUT ERROR: <message>` for each input error of the snapshot; the other
  lines are then not printed.
* `UNKNOWN HEADLINE: <name>`: a listed name is not declared in a module of the package
  (`Snapshot.modulePrefix`).
* `UNCOVERED: <name>`: a listed name is neither a contract target nor exempt.
* `STALE EXEMPTION: <name>`, followed by an indented line with the reasons: the name is not in
  the environment, is not listed, is a contract target, is a theorem exempted as
  `definition-not-theorem`, is not a theorem but exempted for another reason, or its reason
  `private-closure` or `auto-universe` does not hold.
* `NOT A THEOREM: <name>`: a contract target is not a theorem.
* `UNLISTED CONTRACT TARGET: <name>`: a contract target is not listed.
An empty headline list is an input error. Success prints
`COMPARATOR COVERAGE BACKLOG — k not-yet-authored` and then, as the last line,
`COMPARATOR COVERAGE OK — n headline: c covered, e exempt`; the callers require both lines
(`scripts/lib/comparator-coverage.py verify-ok`).

The closure walk of the checked reasons starts from the constants of the exempted theorem's type,
as `Lake.Check.compareAt` (`Lake/Check/Compare.lean` of the pinned toolchain) does for a theorem
target, and expands every constant it reaches by the constants `Lake.Check.runForUsedConsts`
(`Lake/Check/Util.lean`) lists: those of its type, its value (theorem proofs and opaque values
included), and for an inductive type its constructors and the other types of its mutual block,
for a constructor its inductive type, for a recursor the constructors and right-hand sides of its
rules. It expands only constants declared in a module of `TDA…` or of the package.

* `definition-not-theorem` holds when the name is not a theorem; every other reason requires a
  theorem.
* `private-closure` holds when a project constant reached is private. (A private constant of a
  dependency is present in the reference's environment as well, so it does not count.)
* `auto-universe` holds when a project constant reached has a universe parameter named
  `u_<digits>`. Lean gives these names to the universes of `Type*` and `Sort*`, but an explicit
  `universe u_1` has the same name; the check sees the name, not where it came from.
`no-runner` (allowed only in a package without a Comparator run) and `not-yet-authored` (the
backlog) have no further check.

With `Snapshot.partialScope` (set by `scripts/check-incremental.sh`, whose environment loads
only some modules) a name absent from the environment is not a failure: it is printed as
`COMPARATOR COVERAGE UNRESOLVED: <name>`, no OK line follows, and the caller falls back to the
full gate.
-/

open Lean

namespace ComparatorCoverage

/-- A universe parameter name that Lean generates for `Type*`/`Sort*`. -/
def isAutoLevel : Name → Bool
  | .str .anonymous s =>
    s.startsWith "u_" && s.length > 2 && (s.drop 2).toString.all Char.isDigit
  | _ => false

/-- The constants `Lake.Check.runForUsedConsts` lists for `info`. A statement closure omits a
theorem's proof value; the ordinary Comparator-coverage reasons keep the full walk. -/
def usedConsts (info : ConstantInfo) (theoremTypeOnly : Bool := false) : Array Name := Id.run do
  let mut out := info.type.getUsedConstants.push info.name
  if !(theoremTypeOnly && info matches .thmInfo _) then
    if let some v := info.value? (allowOpaque := true) then
      out := out ++ v.getUsedConstants
  match info with
  | .inductInfo i => out := out ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo c => out := out.push c.induct
  | .recInfo r =>
    for rule in r.rules do
      out := (out.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return out

/-- Whether the constants Comparator compares for the target `root` (see the header) include a
private constant, and whether they include a project constant with a universe parameter
`u_<digits>`. -/
def closureFacts (env : Environment) (isProject : Name → Bool) (root : Name) : Bool × Bool :=
  Id.run do
    let some rootInfo := env.find? root | return (false, false)
    let mut seen : NameSet := {}
    let mut todo : Array Name := rootInfo.type.getUsedConstants
    let mut hasPrivate := false
    let mut hasAuto := rootInfo.levelParams.any isAutoLevel
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      unless isProject c do continue
      if isPrivateName c then hasPrivate := true
      let some info := env.find? c | continue
      if info.levelParams.any isAutoLevel then hasAuto := true
      for n in usedConsts info do
        unless seen.contains n do todo := todo.push n
    return (hasPrivate, hasAuto)

/-- Compare expressions structurally, ignoring binder names but preserving binder kinds. -/
partial def sameExprAlpha : Expr → Expr → Bool
  | .bvar left, .bvar right => left == right
  | .fvar left, .fvar right => left == right
  | .mvar left, .mvar right => left == right
  | .sort left, .sort right => left == right
  | .const left leftLevels, .const right rightLevels =>
      left == right && leftLevels == rightLevels
  | .app leftFn leftArg, .app rightFn rightArg =>
      sameExprAlpha leftFn rightFn && sameExprAlpha leftArg rightArg
  | .lam _ leftDomain leftBody leftInfo, .lam _ rightDomain rightBody rightInfo =>
      leftInfo == rightInfo && sameExprAlpha leftDomain rightDomain
        && sameExprAlpha leftBody rightBody
  | .forallE _ leftDomain leftBody leftInfo, .forallE _ rightDomain rightBody rightInfo =>
      leftInfo == rightInfo && sameExprAlpha leftDomain rightDomain
        && sameExprAlpha leftBody rightBody
  | .letE _ leftType leftValue leftBody leftNondep,
      .letE _ rightType rightValue rightBody rightNondep =>
      leftNondep == rightNondep && sameExprAlpha leftType rightType
        && sameExprAlpha leftValue rightValue && sameExprAlpha leftBody rightBody
  | .lit left, .lit right => left == right
  | .mdata _ left, right => sameExprAlpha left right
  | left, .mdata _ right => sameExprAlpha left right
  | .proj leftName leftIndex leftExpr, .proj rightName rightIndex rightExpr =>
      leftName == rightName && leftIndex == rightIndex && sameExprAlpha leftExpr rightExpr
  | _, _ => false

/-- Compare theorem types after assigning a common universe parameter at each position. -/
def sameTypeByUniversePosition (left right : ConstantInfo) : Bool := Id.run do
  if left.levelParams.length != right.levelParams.length then return false
  let levels := (List.range left.levelParams.length).map fun index =>
    mkLevelParam (Name.num `_comparatorStatementLevel index)
  return sameExprAlpha (left.instantiateTypeLevelParams levels)
    (right.instantiateTypeLevelParams levels)

end ComparatorCoverage

open ComparatorCoverage ComparatorCoverage.Snapshot in
#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let pkg := modulePrefix.toName
  let moduleOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!
  let isProject (n : Name) : Bool :=
    match moduleOf n with
    | some m => (`TDA).isPrefixOf m || pkg.isPrefixOf m
    | none => false
  let isTheorem (n : Name) : Bool := env.find? n matches some (.thmInfo _)
  let exemptNames := exemptions.map (·.1)
  let statementNames := statementTargets.map Prod.snd
  let mut lines : Array String := #[]
  let mut unresolved : Array String := #[]
  let mut referenceCovered := 0
  let mut statementCovered := 0
  let mut exempt := 0
  for name in headlines do
    let n := name.toName
    if (env.find? n).isNone && partialScope then
      unresolved := unresolved.push name
    else if !(moduleOf n |>.any pkg.isPrefixOf) then
      lines := lines.push s!"UNKNOWN HEADLINE: {name}"
    if targets.contains name then
      referenceCovered := referenceCovered + 1
    else if statementNames.contains name then
      statementCovered := statementCovered + 1
    else if exemptNames.contains name then
      exempt := exempt + 1
    else
      lines := lines.push s!"UNCOVERED: {name}"
  for (name, reason) in exemptions do
    let n := name.toName
    let mut why : Array String := #[]
    unless headlines.contains name do why := why.push "not a listed headline result"
    if targets.contains name || statementNames.contains name then
      why := why.push "already a Comparator contract target"
    match env.find? n with
    | none =>
      if partialScope then unresolved := unresolved.push name
      else why := why.push "not in the environment"
    | some info =>
      if info matches .thmInfo _ then
        if reason == "definition-not-theorem" then
          why := why.push "reason definition-not-theorem, but it is a theorem"
      else if reason != "definition-not-theorem" then
        why := why.push
          s!"not a theorem, so its reason must be definition-not-theorem, not {reason}"
      if reason == "private-closure" || reason == "auto-universe" then
        let (hasPrivate, hasAuto) := closureFacts env isProject n
        if reason == "private-closure" && !hasPrivate then
          why := why.push
            "reason private-closure, but Comparator would compare no private constant for it"
        if reason == "auto-universe" && !hasAuto then
          why := why.push
            "reason auto-universe, but no project constant it reaches has a universe parameter u_N"
    unless why.isEmpty do
      lines := lines.push s!"STALE EXEMPTION: {name}"
      lines := lines.push s!"  {String.intercalate "; " why.toList}"
  for name in targets do
    if (env.find? name.toName).isSome && !isTheorem name.toName then
      lines := lines.push s!"NOT A THEOREM: {name}"
    unless headlines.contains name do lines := lines.push s!"UNLISTED CONTRACT TARGET: {name}"
  for (statementName, production) in statementTargets do
    let aliasName := statementName.toName
    let productionName := production.toName
    if targets.contains production then
      lines := lines.push s!"STATEMENT TARGET HAS TWO FORMS: {production}"
    unless headlines.contains production do
      lines := lines.push s!"UNLISTED STATEMENT-ONLY TARGET: {statementName}"
    if exemptNames.contains production then
      lines := lines.push s!"EXEMPT STATEMENT-ONLY TARGET: {production}"
    let aliasInfo := env.find? aliasName
    let productionInfo := env.find? productionName
    if aliasInfo.isNone then
      if partialScope then unresolved := unresolved.push statementName
      else lines := lines.push s!"MISSING STATEMENT-ONLY TARGET: {statementName}"
    if productionInfo.isNone then
      if partialScope then unresolved := unresolved.push production
      else lines := lines.push s!"MISSING PRODUCTION TARGET: {production}"
    if let some info := aliasInfo then
      unless isTheorem aliasName do
        lines := lines.push s!"NOT A THEOREM: {statementName}"
      if let some productionInfoValue := productionInfo then
        unless isTheorem productionName do
          lines := lines.push s!"NOT A THEOREM: {production}"
        if !sameTypeByUniversePosition info productionInfoValue then
          lines := lines.push
            s!"STATEMENT TYPE MISMATCH: {statementName} does not have the type of {production}"
  let inputErrors :=
    if headlines.isEmpty && inputErrors.isEmpty then
      inputErrors.push s!"{listDoc}: the headline list is empty"
    else inputErrors
  -- Without complete inputs the comparison lines would only repeat the input error.
  let shown := if inputErrors.isEmpty then lines else #[]
  for e in inputErrors do
    IO.println s!"COMPARATOR COVERAGE INPUT ERROR: {e}"
  for line in shown do
    IO.println line
  if partialScope then
    let names := unresolved.toList.eraseDups
    for name in names do
      IO.println s!"COMPARATOR COVERAGE UNRESOLVED: {name}"
  let failures := inputErrors.size + (shown.filter (!·.startsWith " ")).size
  if failures == 0 then
    if unresolved.isEmpty then
      let backlog := (exemptions.filter (·.2 == "not-yet-authored")).size
      IO.println s!"COMPARATOR COVERAGE BACKLOG — {backlog} not-yet-authored"
      IO.println
        (s!"COMPARATOR COVERAGE OK — {headlines.size} headline: {referenceCovered} reference, "
          ++ s!"{statementCovered} statement-only, {exempt} exempt")
  else
    throwError s!"Comparator coverage ({listDoc}): {failures} failure(s) (see the lines above)"
