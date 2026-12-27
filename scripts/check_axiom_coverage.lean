/-
Live coverage guard for the axiom-pinning contract in `scripts/print_axioms/*.lean`.
Walks the fully elaborated environment produced by `lake build` and fails unless every
public `theorem` declared inside a `TDA…` module has a `#print axioms` line in
`scripts/print_axioms/*.lean` (the inputs consumed at run time by `scripts/check-axioms.sh`,
the live trust-footprint audit).

Run via `lake env lean scripts/check_axiom_coverage.lean` from the repository root
(`scripts/check-axiom-coverage.sh` wraps this and appends the Comparator coverage step, which
`scripts/lib/comparator-coverage.py` renders; `scripts/check.sh` runs it immediately
after the live axiom audit, under the same `/tmp/lean-build.lock` as the rest of the
gate — this walk costs roughly the same memory as that audit run).

No Lean statement in `TDA/` is read or altered here; only `ConstantInfo`
metadata already produced by `lake build` is inspected.

"Public theorem" excludes exactly the following kinds — each a legitimate, non-claimed
`.thmInfo` declaration that Lean/Mathlib elaboration produces, not a mathematical result
a PR is claiming:

  * anything Lean's own kernel/elaborator considers automatically generated or private —
    `Lean.isAutoDeclOrPrivate_Internal`, the canonical Lean-core provenance check. It
    consults the `Environment`'s reserved-name registry and Lean's internal/auxiliary-name
    conventions, so it covers `.injEq`, `.mk.inj`, `.mk.sizeOf_spec`, `.noConfusion`,
    `recOn`/`casesOn`/`brecOn` auxiliaries, `.congr_simp`, `match_`/`proof_`/`eq_`
    equation-compiler auxiliaries and `private` declarations without ever catching a
    hand-written theorem that happens to be named `.ext` or nested under a namespace
    component called `mk`. Name-suffix heuristics were tried on the source project and
    hid hand-proved `@[ext]` lemmas; do not reintroduce them.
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
that older check and removes the closure walk's cost).

The same direct audit covers every other theorem that neither classifier selects but that has
its own declaration range (`findDeclarationRanges?`). Lean records a range for a declaration
written in the source and none for the equation lemmas, `injEq`/`inj`/`sizeOf_spec` lemmas and
`_proof_N` helpers it generates, yet it accepts a hand-written theorem with such a name: a
`theorem f.eq_2` written before a `def f` with two equations (a reserved name from then on), or
a public `theorem g.proof_1` (skipped by the lexical heuristics above). These need no pins
either; their names cannot hide a forbidden axiom. Computational `#eval` results are not
theorem claims and do not become additional audit roots. Generated declarations can still be
traversed as dependencies by the live audit on a public pin that reaches them; they do not need
blanket pins themselves. This checks elaborated theorem trust, not computational test
correctness or every arbitrary definition/axiom outside theorem closures.

That is the whole list for public pinning. `instance` declarations are deliberately NOT excluded: a
hand-proved `instance : SomePropClass … := proof` in a project module is a claimed result
and must be pinned; typeclass resolution at call sites never creates a new named
declaration in this project's own modules, so there is no auto-derived category to skip.
Iterate this list, not the caller, if a false positive or negative shows up.

The scan walks only the constants declared in `TDA`-prefixed modules, found via each
loaded module's own `ModuleData.constNames`/`.constants` (parallel arrays, already
populated by `import TDA`), not every constant in the environment: that environment also
holds Mathlib's own ~9000 modules, and the old per-constant `env.getModuleIdxFor?` check
to filter them out was itself the scan's dominant cost (measured on #949's follow-up).
Module membership is therefore established once per module, not once per declaration.

A prerequisite the whole walk depends on: `import TDA` must load every
`TDA/**/*.lean` file, directly or transitively, or that file's declarations never
reach a `TDA`-prefixed module's `ModuleData` and every check passes vacuously for its
content. So this file also discovers every `.lean` file on disk under `TDA/` and fails
if any of them is not among `env.header.moduleNames` — the set this run's `import TDA`
actually loaded, not a static read of the root aggregator's import list (so a file
reachable only from a forgotten nested aggregator is caught too).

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

Frontier package (`scripts/check-axiom-coverage.sh --frontier`): the wrapper runs a copy of
this file whose `import TDA` reads `import TDAFrontier`, from `frontier/`, with
`TDA_COVERAGE_LIBRARY=TDAFrontier`. The library name then replaces `TDA` as the module prefix
and source directory, the pins are the package's own `scripts/print_axioms/*.lean`, no
side-car is written, and public theorems are classified strictly: only Lean-reserved names,
private names and projections are excluded, never a name by its spelling, so a hand-written
public theorem named `proof_foo` still needs a pin.

`scripts/rename-project.sh` rewrites every `TDA` occurrence in this file.
-/
import TDA
import Lean.Util.CollectAxioms
import Lean.Data.Json

open Lean System

/-- `n`/`info` is a public theorem this repository must pin in
`scripts/print_axioms/*.lean`. Callers already restrict to names declared in a `TDA`
module — by iterating that module's own `ModuleData` (see the scan below) rather than
every constant in the environment — so no module-membership check is repeated here. -/
private def isPublicProjectTheorem (strict : Bool) (env : Environment) (n : Name)
    (info : ConstantInfo) : CoreM Bool := do
  match info with
  | .thmInfo _ =>
    if strict then
      if isReservedName env n || isPrivateName n then return false
    else if (← isAutoDeclOrPrivate_Internal n) then return false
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

/-- A theorem that neither classifier above selects, although it was written by hand: Lean
records a declaration range for it, which it does not record for the theorems it generates.
See the header for the names this covers. Field projections stay excluded. -/
private def isHandWrittenUnclassifiedTheorem (strict : Bool) (env : Environment) (n : Name)
    (info : ConstantInfo) : CoreM Bool := do
  match info with
  | .thmInfo _ =>
    if env.isProjectionFn n then return false
    if (← isPublicProjectTheorem strict env n info) then return false
    if (← isPrivateProjectTheorem env n info) then return false
    return (← findDeclarationRanges? n).isSome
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
private def auditPrivateTheorems (claims : Array Name) (label := "PRIVATE") : CoreM Nat := do
  let mut failures := 0
  for n in claims.qsort (fun a b => a.toString < b.toString) do
    let forbidden := (← collectAxioms n).filter (!allowedAxiom ·)
    unless forbidden.isEmpty do
      failures := failures + 1
      IO.println s!"{label} AXIOM FAILURE: {privateToUserName n} ({n}) depends on {forbidden}"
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

/-- `TDA/Foo/Bar.lean` -> `"TDA.Foo.Bar"`, the same string
`Name.toString` produces for the module Lean loads from that file. -/
private def moduleStringOfPath (path : System.FilePath) : String :=
  match path.components.reverse with
  | [] => ""
  | last :: rest => String.intercalate "." (rest.reverse ++ [(last.dropSuffix ".lean").toString])

/-- Every `.lean` file under `TDA/` whose module is not among `loadedModules` — i.e. a
file `import TDA` never reached, directly or transitively, so its declarations are
invisible to every check above. -/
private def findUnloadedFiles (lib : String) (loadedModules : Std.HashSet String) :
    IO (Array System.FilePath) := do
  let files ← collectLeanFiles lib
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
private def reportPinDocs (newPins : List String) : IO Unit := do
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
    report "docs/api.md" (← IO.FS.readFile "docs/api.md")
  catch _ =>
    IO.println s!"{label}: skipped (cannot read docs/api.md)"
  try
    let changelog ← IO.FS.readFile "CHANGELOG.md"
    match (changelog.splitOn "\n## ").find? (·.startsWith "Unreleased") with
    | some unreleased => report "the CHANGELOG.md \"Unreleased\" section" unreleased
    | none => IO.println s!"{label}: skipped (no \"Unreleased\" section in CHANGELOG.md)"
  catch _ =>
    IO.println s!"{label}: skipped (cannot read CHANGELOG.md)"

/-- Compare the union of the working pins with the integration merge base in the already
loaded environment. Advisory output is plain text so warning-as-error cannot fail the audit. -/
private def reportPrivatePinTypes (env : Environment) (pinned : Std.HashSet String)
    (base : String) : IO Unit := do
  let label := "PIN TYPE ADVISORY"
  if base.isEmpty then
    IO.println s!"{label}: skipped (integration merge base unavailable)"
    return
  let mut docPins : List String := []
  try
    let dir := s!"{base}:scripts/print_axioms"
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
  reportPinDocs docPins

#eval show CoreM Unit from do
  let t0 ← IO.monoMsNow
  let env := (← getEnv).setExporting false
  let configured ← IO.getEnv "TDA_COVERAGE_LIBRARY"
  let lib := configured.getD "TDA"
  let strict := configured.isSome
  let loadedModules : Std.HashSet String := Std.HashSet.ofList (env.header.moduleNames.toList.map (·.toString))
  let unloaded ← findUnloadedFiles lib loadedModules
  let pinned ← readAllPinnedNames "scripts/print_axioms"
  if let some base ← IO.getEnv "TDA_PIN_ADVISORY_BASE" then
    reportPrivatePinTypes env pinned base
  let t1 ← IO.monoMsNow
  let mut total : Nat := 0
  let mut missing : Array String := #[]
  let mut privateClaims : Array Name := #[]
  let mut handWrittenClaims : Array Name := #[]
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
  -- Iterate only the constants declared in TDA's own modules, via each module's own
  -- `ModuleData`, instead of every constant in the environment (Mathlib's ~9000
  -- modules dominate `env.constants`, which made the old per-constant
  -- `env.getModuleIdxFor?` check the scan's real cost). `moduleData[i].constNames`
  -- and `.constants` are parallel arrays already populated by `import TDA`; no
  -- separate environment lookup is needed per declaration.
  for modIdx in [0:env.header.moduleData.size] do
    if lib.toName.isPrefixOf env.header.moduleNames[modIdx]! then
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
          if (← isPublicProjectTheorem strict env n info) then
            total := total + 1
            unless pinned.contains name do
              missing := missing.push name
            perModuleDeclared := perModuleDeclared.insert modStr
              ((perModuleDeclared.getD modStr #[]).push name)
            perModulePublic := perModulePublic.insert modStr
              ((perModulePublic.getD modStr #[]).push name)
          if (← isHandWrittenUnclassifiedTheorem strict env n info) then
            handWrittenClaims := handWrittenClaims.push n
  let t2 ← IO.monoMsNow
  let privateFailures := (← auditPrivateTheorems privateClaims)
    + (← auditPrivateTheorems handWrittenClaims "HAND-WRITTEN GENERATED-NAME")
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
  unless strict do
    IO.FS.createDirAll ".agents/scratch"
    IO.FS.writeFile ".agents/scratch/full-gate-module-audit.json" (Json.mkObj [("modules", modulesJson)]).compress
  IO.println s!"COVERAGE TIMING — setup (unloaded files + pins): {t1 - t0} ms, scan constants: {t2 - t1} ms, private audit: {t3 - t2} ms, total: {t3 - t0} ms"
  IO.println s!"PRIVATE AUDIT — {privateClaims.size} private theorem root(s), each audited directly with collectAxioms"
  IO.println s!"HAND-WRITTEN GENERATED-NAME AUDIT — {handWrittenClaims.size} theorem(s), each audited directly with collectAxioms"
  for f in unloaded do
    IO.println s!"UNLOADED: {f} (module {moduleStringOfPath f} is not reachable from 'import {lib}' — its declarations were never checked)"
  for name in missing.qsort (· < ·) do
    IO.println s!"MISSING: {name}"
  if unloaded.isEmpty && missing.isEmpty && privateFailures == 0 then
    IO.println s!"COVERAGE OK — {total} public theorems, all pinned"
  else
    -- `throwError`, not `IO.Process.exit`: the latter terminates the process immediately and
    -- discards the `MISSING:`/`UNLOADED:` lines printed above when stdout is not a terminal.
    -- `throwError` reports through Lean's own elaboration-error channel, which both prints
    -- reliably and gives the wrapper a nonzero exit code.
    throwError s!"{unloaded.size} {lib} file(s) not reachable from 'import {lib}' and {missing.size} public theorem(s) not pinned in scripts/print_axioms/, {privateFailures} private or hand-written generated-name theorem(s) with forbidden axioms (see lines above)"
