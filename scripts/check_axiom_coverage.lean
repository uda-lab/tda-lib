/-
Live coverage guard for the axiom-pinning contract in the configured package's
`scripts/print_axioms/*.lean`. Walks the fully elaborated environment produced by
`lake build` and fails unless every public theorem declared in the configured library
has a pin consumed by `scripts/check-axioms.sh`.

The shell wrapper prepends the configured library import and supplies its namespace,
source directory and pin directory. It runs from the package root under the same build
exclusion as the rest of the gate.

No Lean statement in the configured source directory is read or altered here; only
`ConstantInfo` metadata already produced by `lake build` is inspected.

"Public theorem" excludes the following kinds. TDA keeps its existing classifier for
compatibility; Frontier sets `TDA_COVERAGE_STRICT_PUBLIC=true` and does not use lexical
generated-name heuristics, so a hand-written theorem named `proof_foo` still needs a pin:

  * In the default TDA mode, `Lean.isAutoDeclOrPrivate_Internal` retains the existing
    generated-name policy, including Lean's `match_`/`proof_`/`eq_` auxiliary conventions.
    Frontier uses strict mode instead: it filters Lean-reserved declarations, private names
    and projections. It does not classify by name spelling, so a public theorem named
    `proof_foo` or `«_foo»` still needs a pin. This may include more generated theorems in
    Frontier, but cannot hide a user claim by its spelling.
  * `structure`/`class` field projections — a `Prop`-valued field elaborates as a
    `theorem`-kind projection function; these are mechanical accessors, not claimed
    results, and Lean does not classify them as auto-generated — `Environment.isProjectionFn`.

The additional private audit selects non-reserved private theorem roots, excluding field
projections. It conservatively includes non-reserved generated proof helpers, because Lean's
public classifier also uses lexical heuristics that can match hand-written private names. These
roots need no explicit pins: every one of them has its own transitive axioms checked here,
directly, against `propext`, `Classical.choice`, and `Quot.sound` with Lean's own axiom
collector (`#949`: no pinned-dependency-closure walk is computed first to exclude roots a
public pin already reaches transitively — auditing every root directly is a strict superset of
that older check and removes the closure walk's cost). Computational `#eval` results are not
theorem claims and do not become additional audit roots. Generated declarations can still be
traversed as dependencies by the live audit on a public pin that reaches them; they do not need
blanket pins themselves. This checks elaborated theorem trust, not computational test
correctness or every arbitrary definition/axiom outside theorem closures.

That is the whole list for public pinning. `instance` declarations are deliberately NOT excluded: a
hand-proved `instance : SomePropClass … := proof` in a project module is a claimed result
and must be pinned; typeclass resolution at call sites never creates a new named
declaration in this project's own modules, so there is no auto-derived category to skip.
Iterate this list, not the caller, if a false positive or negative shows up.

The scan walks only the constants declared in modules with the configured library prefix,
found via each loaded module's own `ModuleData.constNames`/`.constants` (parallel arrays, already
populated by the library import), not every constant in the environment: that environment also
holds Mathlib's own ~9000 modules, and the old per-constant `env.getModuleIdxFor?` check
to filter them out was itself the scan's dominant cost (measured on #949's follow-up).
Module membership is therefore established once per module, not once per declaration.

A prerequisite the whole walk depends on: the configured library import must load every
source file under the configured source directory, directly or transitively, or that file's
declarations never reach the library's `ModuleData` and every check passes vacuously for
its content. This file discovers every `.lean` file under that directory and fails if any
one is not among `env.header.moduleNames` — the modules the import actually loaded, not a
static read of the root aggregator's import list.

Additive for Issue #951 (the incremental local gate): this file also writes
`.agents/scratch/full-gate-module-audit.json`, a per-module breakdown (`public` and
`declared` theorem-name arrays, plus a `clean` array of every PINNED name belonging to that
module of any declaration kind — a pin is not always a theorem) of exactly the same
classification this file already computes, plus membership in `pinned` it already reads — no
new environment load, no new check, no change to any existing printed line or to the
pass/fail decision. Only `scripts/check-incremental.sh` reads it, and only after this file
and `scripts/check-axioms.sh` have both already exited zero in the same run (i.e. only once
the whole-library guarantee this file and that script already establish is known to hold,
`clean` membership included: `check-axioms.sh` already ran `#print axioms` on every pin), to
refresh per-module incremental-audit records without a second environment load. Plain
`scripts/check.sh` (no flag) and `--stable` never read it.

-/
import Lean.Util.CollectAxioms
import Lean.Data.Json

open Lean System

/-- `n`/`info` is a public theorem this repository must pin in
    `scripts/print_axioms/*.lean`. Callers already restrict to names declared in a library
module — by iterating that module's own `ModuleData` (see the scan below) rather than
every constant in the environment — so no module-membership check is repeated here. -/
private def isPublicProjectTheorem (strictPublic : Bool) (env : Environment) (n : Name)
    (info : ConstantInfo) :
    CoreM Bool := do
  match info with
  | .thmInfo _ =>
    if strictPublic then
      if isReservedName env n || (privateToUserName? n).isSome then return false
    else if (← isAutoDeclOrPrivate_Internal n) then
      return false
    if env.isProjectionFn n then return false
    return true
  | _ => return false

/-- A non-reserved private theorem root, including private Prop instances.
Do not apply `isAutoDeclOrPrivate_Internal` to the unmangled name: its lexical
`proof_`/`match_` heuristics can also match hand-written claims. We conservatively
retain non-reserved generated helpers; they need no pins, but cannot hide forbidden
axioms. Reserved theorem names and field projections are mechanical declarations.
Module membership is the caller's responsibility, as above. -/
private def isPrivateProjectTheorem (env : Environment) (n : Name) (info : ConstantInfo) :
    CoreM Bool := do
  match info with
  | .thmInfo _ =>
    let some _ := privateToUserName? n | return false
    if isReservedName env n then return false
    if env.isProjectionFn n then return false
    return true
  | _ => return false

/-- Keep the existing live audit's exact trust policy. `#eval` computations are not
claims: only theorem declarations selected above are additional audit roots. -/
private def allowedAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

/-- Audit every private claim directly with Lean's own axiom collector (`collectAxioms`,
the same primitive `#print axioms` uses). No pinned-dependency-closure walk precedes this:
a root already reachable from a public pin is checked both here and, transitively, by the
live audit on that pin — redundant but never unsound, and this is what removes the closure
walk's cost (#949). -/
private def auditPrivateTheorems (claims : Array Name) : CoreM Nat := do
  let mut failures := 0
  for n in claims.qsort (fun a b => a.toString < b.toString) do
    let forbidden := (← collectAxioms n).filter (!allowedAxiom ·)
    unless forbidden.isEmpty do
      failures := failures + 1
      IO.println s!"PRIVATE AXIOM FAILURE: {privateToUserName n} ({n}) depends on {forbidden}"
  return failures

/-- Every `.lean` file under `dir`, recursively. -/
private partial def collectLeanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut result := #[]
  for entry in (← dir.readDir) do
    let p := entry.path
    if (← p.isDir) then
      result := result ++ (← collectLeanFiles p)
    else if p.extension == some "lean" then
      result := result.push p
  return result

/-- A source path such as `Library/Foo.lean` maps to the same module string
`Name.toString` produces for the module Lean loads from that file. -/
private def moduleStringOfPath (path : System.FilePath) : String :=
  match path.components.reverse with
  | [] => ""
  | last :: rest => String.intercalate "." (rest.reverse ++ [(last.dropSuffix ".lean").toString])

/-- Every `.lean` file under `sourceDir` whose module is not among `loadedModules`. -/
private def findUnloadedFiles (sourceDir : System.FilePath)
    (loadedModules : Std.HashSet String) :
    IO (Array System.FilePath) := do
  let files ← collectLeanFiles sourceDir
  return files.filter fun f => !loadedModules.contains (moduleStringOfPath f)

/-- The declaration names pinned by `#print axioms <name>` lines, under the exact
same extraction rule `scripts/check-axioms.sh` uses (`awk '/^#print axioms /{print $3}'`):
the line must start with the literal, unindented text `#print axioms ` — not merely contain it
after trimming. A line inside a block comment, or indented, is never a real `#print axioms`
command as far as Lean or that audit are concerned, so this walk must not treat it as pinned
either; doing so would let the coverage guard pass while the live audit never actually checks
the name. -/
private def pinnedNames (contents : String) : List String :=
  let prefix' := "#print axioms "
  (contents.splitOn "\n").filterMap fun line =>
    if line.startsWith prefix' then
      match ((line.drop prefix'.length).toString.replace "\t" " ").splitOn " " |>.filter (· ≠ "") with
      | name :: _ => some name
      | [] => none
    else
      none

/-- Union the pin names in every area file, including future areas. -/
private def readAllPinnedNames (dir : System.FilePath) : IO (Std.HashSet String) := do
  let mut names : Std.HashSet String := {}
  let mut count := 0
  for entry in (← dir.readDir) do
    if entry.path.extension == some "lean" && !(← entry.path.isDir) then
      count := count + 1
      for name in pinnedNames (← IO.FS.readFile entry.path) do
        names := names.insert name
  if count == 0 then
    throw <| IO.userError s!"no Lean pin files in {dir}"
  return names

/-- Characters of a Lean identifier occurring in prose (dots join namespace components). -/
private def isIdentChar (c : Char) : Bool :=
  (c.isAlphanum && c.toNat < 128) || c == '_' || c == '\'' || c == '!' || c == '?' || c == '.'
    || isLetterLike c || isSubScriptAlnum c

/-- The last component of every maximal identifier-like run of `text`, so that
`Alpha.foo.` and `foo` both yield `foo` while `foo.bar` yields only `bar`. -/
private def lastComponentsOf (text : String) : Std.HashSet String := Id.run do
  let addRun (set : Std.HashSet String) (rev : List Char) : Std.HashSet String :=
    let run := (String.ofList rev.reverse).trimAsciiEnd.toString
    let run := (run.dropEndWhile (· == '.')).toString
    match run.splitOn "." |>.getLast? with
    | some last => if last.isEmpty then set else set.insert last
    | none => set
  let mut set : Std.HashSet String := {}
  let mut cur : List Char := []
  for c in text.toList do
    if isIdentChar c then
      cur := c :: cur
    else
      set := addRun set cur
      cur := []
  return addRun set cur

/-- Advisory only (#1154 check 2): new pins whose last name component is absent from
`docs/api.md` or from the "Unreleased" section of `CHANGELOG.md`. Compares sets of
identifiers, interprets no prose, and shows presence of a name, not that its description is
right; the output lists candidates for the working agent to inspect. -/
private def reportPinDocs (newPins : List String) (docsRoot : String) : IO Unit := do
  let label := "PIN DOC ADVISORY"
  let names := newPins.filter fun n => !n.toName.isInternal
  if names.isEmpty then return
  let report (where_ : String) (text : String) : IO Unit := do
    let present := lastComponentsOf text
    let missing := names.filter fun n =>
      match n.toName.components.getLast? with
      | some c => !present.contains c.toString
      | none => false
    unless missing.isEmpty do
      let shown := String.intercalate ", " (missing.take 20)
      let more := if missing.length > 20 then s!" (and {missing.length - 20} more)" else ""
      IO.println s!"{label}: {missing.length} of {names.length} new pin(s) not named in {where_}: {shown}{more}; candidates to inspect, not a failure."
  try
    report "docs/api.md" (← IO.FS.readFile s!"{docsRoot}/docs/api.md")
  catch _ =>
    IO.println s!"{label}: skipped (cannot read docs/api.md)"
  try
    let changelog ← IO.FS.readFile s!"{docsRoot}/CHANGELOG.md"
    match (changelog.splitOn "\n## ").find? (·.startsWith "Unreleased") with
    | some unreleased => report "the CHANGELOG.md \"Unreleased\" section" unreleased
    | none => IO.println s!"{label}: skipped (no \"Unreleased\" section in CHANGELOG.md)"
  catch _ =>
    IO.println s!"{label}: skipped (cannot read CHANGELOG.md)"

/-- Compare the union of the working pins with the integration merge base in the already
loaded environment. Advisory output is plain text so warning-as-error cannot fail the audit. -/
private def reportPrivatePinTypes (env : Environment) (pinned : Std.HashSet String)
    (base : String) (pinGitDir : String) (docsRoot : String) : IO Unit := do
  let label := "PIN TYPE ADVISORY"
  if base.isEmpty then
    IO.println s!"{label}: skipped (integration merge base unavailable)"
    return
  let mut docPins : List String := []
  try
    let dir := s!"{base}:{pinGitDir}"
    let files ← IO.Process.run { cmd := "git", args := #["ls-tree", "-z", "--name-only", dir] }
    let areas := (files.splitOn "\x00").filter (·.endsWith ".lean")
    if areas.isEmpty then
      throw <| IO.userError "no area pin files"
    let mut previous : Std.HashSet String := {}
    for area in areas do
      let contents ← IO.Process.run { cmd := "git", args := #["show", s!"{dir}/{area}"] }
      for name in pinnedNames contents do
        previous := previous.insert name
    let newPins := (pinned.toList.filter (!previous.contains ·)).mergeSort
    docPins := newPins
    for name in newPins do
      let some info := env.find? name.toName | do
        IO.println s!"{label}: incomplete (cannot resolve new pin {name})"
        continue
      unless isPrivateName info.name do
        let refs := (info.type.getUsedConstants.filter isPrivateName).toList.map Name.toString
        unless refs.isEmpty do
          IO.println s!"{label}: {name} mentions private {String.intercalate ", " refs.mergeSort}; try restating it from the area import."
  catch _ =>
    IO.println s!"{label}: skipped (cannot read comparison pin files at {base})"
  reportPinDocs docPins docsRoot

#eval show CoreM Unit from do
  let t0 ← IO.monoMsNow
  let env := (← getEnv).setExporting false
  let libraryName := (← IO.getEnv "TDA_COVERAGE_NAMESPACE").getD "TDA"
  let sourceDir := (← IO.getEnv "TDA_COVERAGE_SOURCE_DIR").getD "TDA"
  let pinDir := (← IO.getEnv "TDA_COVERAGE_PIN_DIR").getD "scripts/print_axioms"
  let pinGitDir := (← IO.getEnv "TDA_COVERAGE_PIN_GIT_DIR").getD "scripts/print_axioms"
  let strictPublic := (← IO.getEnv "TDA_COVERAGE_STRICT_PUBLIC").getD "false" == "true"
  let docsRoot := (← IO.getEnv "TDA_COVERAGE_DOCS_ROOT").getD "."
  let auditOutput := (← IO.getEnv "TDA_COVERAGE_AUDIT_OUTPUT").getD
    ".agents/scratch/full-gate-module-audit.json"
  let loadedModules : Std.HashSet String := Std.HashSet.ofList (env.header.moduleNames.toList.map (·.toString))
  let unloaded ← findUnloadedFiles sourceDir loadedModules
  let pinned ← readAllPinnedNames pinDir
  if let some base ← IO.getEnv "TDA_PIN_ADVISORY_BASE" then
    reportPrivatePinTypes env pinned base pinGitDir docsRoot
  let t1 ← IO.monoMsNow
  let mut total : Nat := 0
  let mut missing : Array String := #[]
  let mut privateClaims : Array Name := #[]
  -- §#951 side-car accumulators: populated inline below using each module's own `modIdx`-
  -- derived name. Never a second `getModuleIdxFor?` lookup per constant — that per-constant
  -- lookup is exactly what the `ModuleData` restructuring below removed (see its comment);
  -- reintroducing it here to resolve a module name would silently undo that fix. `clean`
  -- records every PINNED name (any declaration kind — a pin is not always a theorem: e.g.
  -- TDA.Topology.Refinement is a structure, TDA.Persistence.dgm._proof_1 is an
  -- auto-generated auxiliary) found in this module; it needs no fresh axiom check of its
  -- own here because the live audit (scripts/check-axioms.sh) already ran `#print axioms`
  -- on every pin, unconditionally, earlier in the same full-gate run that writes this
  -- side-car — this is pure bookkeeping of what that audit already verified, grouped by
  -- module for scripts/check-incremental.sh's per-module records.
  let mut perModulePublic : Std.HashMap String (Array String) := {}
  let mut perModuleDeclared : Std.HashMap String (Array String) := {}
  let mut perModuleClean : Std.HashMap String (Array String) := {}
  -- Iterate only the constants declared in the configured library's modules, via each module's own
  -- `ModuleData`, instead of every constant in the environment (Mathlib's ~9000
  -- modules dominate `env.constants`, which made the old per-constant
  -- `env.getModuleIdxFor?` check the scan's real cost). `moduleData[i].constNames`
  -- and `.constants` are parallel arrays already populated by the library import; no
  -- separate environment lookup is needed per declaration.
  for modIdx in [0:env.header.moduleData.size] do
    if libraryName.toName.isPrefixOf env.header.moduleNames[modIdx]! then
      let modStr := env.header.moduleNames[modIdx]!.toString  -- §#951: already known, no lookup
      let data := env.header.moduleData[modIdx]!
      for i in [0:data.constNames.size] do
        let n := data.constNames[i]!
        let info := data.constants[i]!
        let name := n.toString
        if pinned.contains name then
          perModuleClean := perModuleClean.insert modStr
            ((perModuleClean.getD modStr #[]).push name)
        if let .thmInfo _ := info then
          if (← isPrivateProjectTheorem env n info) then
            privateClaims := privateClaims.push n
            perModuleDeclared := perModuleDeclared.insert modStr
              ((perModuleDeclared.getD modStr #[]).push name)
          if (← isPublicProjectTheorem strictPublic env n info) then
            total := total + 1
            unless pinned.contains name do
              missing := missing.push name
            perModuleDeclared := perModuleDeclared.insert modStr
              ((perModuleDeclared.getD modStr #[]).push name)
            perModulePublic := perModulePublic.insert modStr
              ((perModulePublic.getD modStr #[]).push name)
  let t2 ← IO.monoMsNow
  let privateFailures ← auditPrivateTheorems privateClaims
  let t3 ← IO.monoMsNow
  -- §#951 side-car: a per-module breakdown of the same names already classified above.
  -- Written unconditionally (before the pass/fail decision below) so a caller can refresh
  -- incremental-audit records for exactly the modules this run covered, whether or not this
  -- run's own pass/fail decision ultimately succeeds — a caller only ever reads this file
  -- after confirming (from this process's own exit code) that the run passed.
  let moduleNames :=
    (perModuleDeclared.toList.map Prod.fst ++ perModulePublic.toList.map Prod.fst
      ++ perModuleClean.toList.map Prod.fst)
    |>.foldl (fun (s : Std.HashSet String) n => s.insert n) {} |>.toList
  let modulesJson := Json.mkObj (moduleNames.map fun modStr =>
    (modStr, Json.mkObj [
      ("public", Json.arr ((perModulePublic.getD modStr #[]).map Json.str)),
      ("declared", Json.arr ((perModuleDeclared.getD modStr #[]).map Json.str)),
      ("clean", Json.arr ((perModuleClean.getD modStr #[]).map Json.str))
    ]))
  IO.FS.writeFile auditOutput (Json.mkObj [("modules", modulesJson)]).compress
  IO.println s!"COVERAGE TIMING — setup (unloaded files + pins): {t1 - t0} ms, scan constants: {t2 - t1} ms, private audit: {t3 - t2} ms, total: {t3 - t0} ms"
  IO.println s!"PRIVATE AUDIT — {privateClaims.size} private theorem root(s), each audited directly with collectAxioms"
  for f in unloaded do
    IO.println (s!"UNLOADED: {f} (module {moduleStringOfPath f} is not reachable from" ++
      s!" 'import {libraryName}' — its declarations were never checked)")
  for name in missing.qsort (· < ·) do
    IO.println s!"MISSING: {name}"
  if unloaded.isEmpty && missing.isEmpty && privateFailures == 0 then
    IO.println s!"COVERAGE OK — {total} public theorems, all pinned"
  else
    -- `throwError`, not `IO.Process.exit`: the latter terminates the process immediately and
    -- discards the `MISSING:`/`UNLOADED:` lines printed above when stdout is not a terminal.
    -- `throwError` reports through Lean's own elaboration-error channel, which both prints
    -- reliably and gives the wrapper a nonzero exit code.
    throwError (s!"{unloaded.size} {libraryName} file(s) not reachable from " ++
      s!"'import {libraryName}', {missing.size} public theorem(s) not pinned in {pinDir}/, " ++
      s!"{privateFailures} private theorem(s) with forbidden axioms (see lines above)")
