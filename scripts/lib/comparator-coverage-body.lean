/-
Comparator coverage: every headline result is either a target of a Comparator contract or
carries an exemption whose reason still holds. Appended after the imports of an environment
that is already loaded — `scripts/check-axiom-coverage.sh` appends it to
`scripts/check_axiom_coverage.lean` (root and `--frontier`), and `scripts/check-incremental.sh`
to its selective audit file — so it adds no environment load of its own. Never run it alone.

Inputs, read relative to the working directory (the package root):

* The headline list: the section of `docs/api.md` (with `TDA_COVERAGE_LIBRARY` set, of
  `README.md`) that starts at the line `## Headline results` and ends before the next line
  starting with `# ` or `## `. Every line in it that starts with `- ` is an entry of the form
  ``- `Fully.Qualified.Name` …``. A line that looks like any other list item or a table row
  is malformed. A missing or repeated heading, an empty list, a malformed or repeated entry
  fails.
* The exemptions: `scripts/comparator/exemptions.json`, an array of objects with exactly the
  keys `name`, `reason`, `detail` (non-empty) and `issue` (a positive Issue number), at most
  one per name; `reason` is one of `reasons` below.
* The contract targets: `theorem_names` and `definition_names` of `comparator.json`, when
  that file exists.

Failure lines: `UNKNOWN HEADLINE: <name>` (a listed name is not declared in a module of the
package), `UNCOVERED: <name>` (listed, neither a target nor exempt), `STALE EXEMPTION: <name>`
followed by an indented line with the reasons (the name is not in the environment, not listed,
already a target, or its mechanical reason fails), `UNLISTED CONTRACT TARGET: <name>` and
`COMPARATOR COVERAGE INPUT ERROR: <message>`. Success prints
`COMPARATOR COVERAGE OK — n headline: c covered, e exempt`.

Mechanical reasons are checked on the statement closure of the exempt constant: the constant
itself and, transitively, every constant of a project module (a `TDA` module or one of the
checked package) that occurs in the type of a closure member, in the value of a closure
member that is a definition other than a theorem, or as a constructor of a closure member
that is an inductive type. Proofs are not part of it.

* `private-closure` holds when the closure contains a private constant.
* `auto-universe` holds when a closure member has a universe parameter named `u_<digits>`,
  the names Lean generates for `Type*` and `Sort*`.
* `definition-not-theorem` holds when the constant is not a theorem.

The other reasons cannot be checked mechanically and name the Issue that tracks them.

With `TDA_COMPARATOR_COVERAGE_SCOPE=partial` (set only by `scripts/check-incremental.sh`,
whose environment loads only some modules) a name that is absent from the environment is not a
failure: it is printed as `COMPARATOR COVERAGE UNRESOLVED: <name>` and written to
`.agents/scratch/comparator-coverage-unresolved.txt`, and the caller falls back to the full
gate.
-/

open Lean System

namespace ComparatorCoverage

/-- The closed set of exemption reasons. -/
def reasons : List String :=
  ["private-closure", "auto-universe", "definition-not-theorem", "no-digest",
    "closure-too-large", "no-runner", "not-yet-authored"]

def headlineHeading : String := "## Headline results"

/-- `s` read as a fully qualified declaration name: at least two components and printed back
exactly as written. -/
def parseName? (s : String) : Option Name :=
  let n := s.toName
  if n.isAnonymous || n.toString != s || !s.contains '.' then none else some n

/-- A line that a reader would take for a list item or a table row. -/
def looksLikeListItem (line : String) : Bool :=
  let t := line.trimAsciiStart.toString
  let digits := t.takeWhile Char.isDigit |>.toString
  t.startsWith "- " || t.startsWith "* " || t.startsWith "+ " || t == "-" || t == "*"
    || t.startsWith "|"
    || (!digits.isEmpty && ((t.drop digits.length).toString.startsWith ". "
      || (t.drop digits.length).toString.startsWith ") "))

/-- The names of the headline list of `doc` (see the header). -/
def parseHeadlines (doc text : String) : Except String (Array String) := do
  let mut seenHeading := false
  let mut inSection := false
  let mut names : Array String := #[]
  for raw in text.splitOn "\n" do
    let line := raw.trimAsciiEnd.toString
    if line == headlineHeading then
      if seenHeading then throw s!"{doc}: more than one line '{headlineHeading}'"
      seenHeading := true
      inSection := true
    else if inSection then
      if line.startsWith "# " || line.startsWith "## " then
        inSection := false
      else if line.startsWith "- " then
        let parts := line.splitOn "`"
        let ok := match parts with
          | "- " :: name :: rest :: _ =>
            (parseName? name).isSome && (rest.isEmpty || rest.startsWith " ")
          | _ => false
        unless ok do throw s!"{doc}: malformed headline entry: {line}"
        let name := parts[1]!
        if names.contains name then throw s!"{doc}: headline {name} is listed twice"
        names := names.push name
      else if looksLikeListItem line then
        throw s!"{doc}: malformed headline entry: {line}"
  unless seenHeading do throw s!"{doc}: no line '{headlineHeading}'"
  if names.isEmpty then throw s!"{doc}: the headline list is empty"
  return names

structure Exemption where
  name : String
  reason : String

def parseExemptions (path text : String) : Except String (Array Exemption) := do
  let json ← (Json.parse text).mapError (s!"{path}: {·}")
  let entries ← json.getArr?.mapError fun _ => s!"{path}: not a JSON array"
  let mut out : Array Exemption := #[]
  for entry in entries do
    let some keys := (entry.getObj?.toOption.map fun kvs => kvs.toList.map (·.1))
      | throw s!"{path}: an entry is not a JSON object: {entry.compress}"
    unless keys.mergeSort == ["detail", "issue", "name", "reason"] do
      throw s!"{path}: an entry must have exactly the keys detail, issue, name, reason: \
        {entry.compress}"
    let field (key : String) : Except String String :=
      (entry.getObjValAs? String key).mapError fun _ =>
        s!"{path}: {key} is not a string: {entry.compress}"
    let name ← field "name"
    let reason ← field "reason"
    let detail ← field "detail"
    if (parseName? name).isNone then throw s!"{path}: malformed name {name}"
    unless reasons.contains reason do
      throw s!"{path}: {name}: reason {reason} is not one of {String.intercalate ", " reasons}"
    if detail.trimAscii.isEmpty then throw s!"{path}: {name}: empty detail"
    match entry.getObjValAs? Nat "issue" with
    | .ok issue => if issue == 0 then throw s!"{path}: {name}: issue must be a positive number"
    | .error _ => throw s!"{path}: {name}: issue is not a positive number"
    if out.any (·.name == name) then throw s!"{path}: {name} is exempted twice"
    out := out.push { name, reason }
  return out

/-- `theorem_names` and `definition_names` of a contract file. -/
def parseTargets (path text : String) : Except String (Array String) := do
  let json ← (Json.parse text).mapError (s!"{path}: {·}")
  let mut out : Array String := #[]
  for key in ["theorem_names", "definition_names"] do
    match json.getObjVal? key with
    | .error _ => pure ()
    | .ok value =>
      let some names := (value.getArr?.toOption.bind fun arr => arr.mapM (·.getStr?.toOption))
        | throw s!"{path}: {key} is not an array of strings"
      for name in names do
        if (parseName? name).isNone then throw s!"{path}: malformed name {name}"
        unless out.contains name do out := out.push name
  return out

/-- A universe parameter name that Lean generates for `Type*`/`Sort*`. -/
def isAutoLevel : Name → Bool
  | .str .anonymous s =>
    s.startsWith "u_" && s.length > 2 && (s.drop 2).toString.all Char.isDigit
  | _ => false

/-- Whether the statement closure of `root` (see the header) contains a private constant, and
whether it contains a constant with a universe parameter `u_<digits>`. -/
def closureFacts (env : Environment) (isProject : Name → Bool) (root : Name) : Bool × Bool :=
  Id.run do
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[root]
    let mut hasPrivate := false
    let mut hasAuto := false
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      unless c == root || isProject c do continue
      let some info := env.find? c | continue
      if isPrivateName c then hasPrivate := true
      if info.levelParams.any isAutoLevel then hasAuto := true
      let mut next := info.type.getUsedConstants
      match info with
      | .defnInfo d => next := next ++ d.value.getUsedConstants
      | .inductInfo i => next := next ++ i.ctors.toArray
      | _ => pure ()
      for n in next do
        unless seen.contains n do todo := todo.push n
    return (hasPrivate, hasAuto)

def readInput (path : String) (parse : String → String → Except String α) :
    IO (Except String α) := do
  try
    return parse path (← IO.FS.readFile path)
  catch e =>
    return .error s!"{path}: cannot read: {e}"

end ComparatorCoverage

open ComparatorCoverage in
#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let configured ← IO.getEnv "TDA_COVERAGE_LIBRARY"
  let lib := (configured.getD "TDA").toName
  let partialScope := (← IO.getEnv "TDA_COMPARATOR_COVERAGE_SCOPE") == some "partial"
  let listDoc := if configured.isSome then "README.md" else "docs/api.md"
  let moduleOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!
  let isProject (n : Name) : Bool :=
    match moduleOf n with
    | some m => (`TDA).isPrefixOf m || lib.isPrefixOf m
    | none => false
  let mut inputErrors : Array String := #[]
  let listed ← match ← readInput listDoc parseHeadlines with
    | .ok names => pure names
    | .error e => do inputErrors := inputErrors.push e; pure #[]
  let exemptions ← match ← readInput "scripts/comparator/exemptions.json" parseExemptions with
    | .ok xs => pure xs
    | .error e => do inputErrors := inputErrors.push e; pure #[]
  let targets ← if ← System.FilePath.pathExists "comparator.json" then
      match ← readInput "comparator.json" parseTargets with
      | .ok names => pure names
      | .error e => do inputErrors := inputErrors.push e; pure #[]
    else pure #[]
  let mut lines : Array String := #[]
  let mut unresolved : Array String := #[]
  let mut covered := 0
  let mut exempt := 0
  for name in listed do
    let n := name.toName
    if (env.find? n).isNone && partialScope then
      unresolved := unresolved.push name
    else if !(moduleOf n |>.any lib.isPrefixOf) then
      lines := lines.push s!"UNKNOWN HEADLINE: {name}"
    if targets.contains name then
      covered := covered + 1
    else if exemptions.any (·.name == name) then
      exempt := exempt + 1
    else
      lines := lines.push s!"UNCOVERED: {name}"
  for x in exemptions do
    let n := x.name.toName
    let mut why : Array String := #[]
    unless listed.contains x.name do why := why.push "not a listed headline result"
    if targets.contains x.name then why := why.push "already a Comparator contract target"
    match env.find? n with
    | none =>
      if partialScope then unresolved := unresolved.push x.name
      else why := why.push "not in the environment"
    | some info =>
      let (hasPrivate, hasAuto) := closureFacts env isProject n
      if x.reason == "private-closure" && !hasPrivate then
        why := why.push "reason private-closure, but its statement closure has no private constant"
      if x.reason == "auto-universe" && !hasAuto then
        why := why.push
          "reason auto-universe, but no universe parameter u_N in its statement closure"
      if x.reason == "definition-not-theorem" && info matches .thmInfo _ then
        why := why.push "reason definition-not-theorem, but it is a theorem"
    unless why.isEmpty do
      lines := lines.push s!"STALE EXEMPTION: {x.name}"
      lines := lines.push s!"  {String.intercalate "; " why.toList}"
  for name in targets do
    unless listed.contains name do lines := lines.push s!"UNLISTED CONTRACT TARGET: {name}"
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
        s!"COMPARATOR COVERAGE OK — {listed.size} headline: {covered} covered, {exempt} exempt"
  else
    throwError s!"Comparator coverage: {failures} failure(s) (see the lines above)"
