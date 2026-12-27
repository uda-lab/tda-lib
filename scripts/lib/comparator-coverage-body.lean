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
Success prints `COMPARATOR COVERAGE OK — n headline: c covered, e exempt`.

The checked reasons follow the constants Comparator compares for a theorem target, as
`Lake.Check.compareAt` and `Lake.Check.Compare.loop` (`Lake/Check/Compare.lean` of the pinned
toolchain) collect them: the constants of the target's type, then, for every constant reached,
all constants that `Lake.Check.runForUsedConsts` (`Lake/Check/Util.lean`) lists — those of its
type, its value (theorem proofs and opaque values included), and for an inductive type its
constructors and the other types of its mutual block, for a constructor its inductive type, for
a recursor the constructors and right-hand sides of its rules. The walk expands only constants
declared in a project module (`TDA…` or the package): a constant of a dependency cannot mention
a project constant, so no project constant is missed.

* `private-closure` holds when a project constant reached is private. (A private constant of a
  dependency is present in the reference's environment as well, so it does not count.)
* `auto-universe` holds when a project constant reached has a universe parameter named
  `u_<digits>`. Lean gives these names to the universes of `Type*` and `Sort*`, but an explicit
  `universe u_1` has the same name; the check sees the name, not where it came from.
The other reasons cannot be checked mechanically and name the Issue that tracks them.

With `Snapshot.partialScope` (set by `scripts/check-incremental.sh`, whose environment loads
only some modules) a name absent from the environment is not a failure: it is printed as
`COMPARATOR COVERAGE UNRESOLVED: <name>` and written to
`.agents/scratch/comparator-coverage-unresolved.txt`, and the caller falls back to the full
gate.
-/

open Lean

namespace ComparatorCoverage

/-- A universe parameter name that Lean generates for `Type*`/`Sort*`. -/
def isAutoLevel : Name → Bool
  | .str .anonymous s =>
    s.startsWith "u_" && s.length > 2 && (s.drop 2).toString.all Char.isDigit
  | _ => false

/-- The constants `Lake.Check.runForUsedConsts` lists for `info`. -/
def usedConsts (info : ConstantInfo) : Array Name := Id.run do
  let mut out := info.type.getUsedConstants.push info.name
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
  let mut lines : Array String := #[]
  let mut unresolved : Array String := #[]
  let mut covered := 0
  let mut exempt := 0
  for name in headlines do
    let n := name.toName
    if (env.find? n).isNone && partialScope then
      unresolved := unresolved.push name
    else if !(moduleOf n |>.any pkg.isPrefixOf) then
      lines := lines.push s!"UNKNOWN HEADLINE: {name}"
    if targets.contains name then
      covered := covered + 1
    else if exemptNames.contains name then
      exempt := exempt + 1
    else
      lines := lines.push s!"UNCOVERED: {name}"
  for (name, reason) in exemptions do
    let n := name.toName
    let mut why : Array String := #[]
    unless headlines.contains name do why := why.push "not a listed headline result"
    if targets.contains name then why := why.push "already a Comparator contract target"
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
    IO.FS.createDirAll ".agents/scratch"
    IO.FS.writeFile ".agents/scratch/comparator-coverage-unresolved.txt"
      (String.join (names.map (· ++ "\n")))
  let failures := inputErrors.size + (shown.filter (!·.startsWith " ")).size
  if failures == 0 then
    if unresolved.isEmpty then
      IO.println
        s!"COMPARATOR COVERAGE OK — {headlines.size} headline: {covered} covered, {exempt} exempt"
  else
    throwError s!"Comparator coverage ({listDoc}): {failures} failure(s) (see the lines above)"
