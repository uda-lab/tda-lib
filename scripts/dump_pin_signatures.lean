/-
Signature dumps of the elaborated environment produced by `lake build`, one declaration a line.

* By default, for `scripts/check-released-signatures.sh` (#1154 check 3): `name<TAB>type
  hash<TAB>pretty-printed type` for every declaration pinned in `scripts/print_axioms/*.lean` of
  the current directory.
* With `TDA_SIGNATURE_SCOPE=source`, for `scripts/check-pin-types.sh` (#1791): `name<TAB>type
  hash<TAB>constants of the type` for every pinned declaration and every declaration written in a
  `TDA` source file, private ones included. The constants are listed because two types that
  differ only in an instance usually print alike. When the file being elaborated is itself a
  `TDA` module (`scripts/test-pin-types.sh` appends this dump to one), only its own declarations
  are listed. The dump goes to the file named by `TDA_SIGNATURE_OUT` when that is set.

The scripts dump two trees and compare the results; no statement is altered here. Run via
`scripts/lean.sh lake env lean <path to this file>` from the root of the tree to dump.
-/
import TDA

open Lean Meta System

/-- Names pinned by unindented `#print axioms <name>` lines, as in `scripts/check-axioms.sh`. -/
private def pinNames (dir : FilePath) : IO (Array String) := do
  let mut names : Array String := #[]
  for entry in (← dir.readDir) do
    if entry.path.extension == some "lean" then
      for line in (← IO.FS.readFile entry.path).splitOn "\n" do
        if line.startsWith "#print axioms " then
          let rest := (line.drop "#print axioms ".length).toString.replace "\t" " "
          if let some n := (rest.splitOn " ").find? (· ≠ "") then names := names.push n
  return names.qsort (· < ·)

/-- Whether `n` was written in a source file: it has a declaration range and no compiler-made
name component, so equation lemmas, matchers, `example`s and auxiliary proofs are left out. -/
private def isSourceDeclaration (n : Name) : CoreM Bool := do
  if (privateToUserName n).isInternalDetail || isAuxRecursor (← getEnv) n then return false
  return (← findDeclarationRanges? n).isSome

/-- The declarations of the module being elaborated if it is a `TDA` module, and otherwise those
of all imported `TDA` modules together with the pinned names. -/
private def sourceDeclarations : CoreM (Array Name) := do
  let env ← getEnv
  let isTDA (m : Name) : Bool := m.getRoot == `TDA
  if isTDA env.mainModule then
    (env.constants.map₂.foldl (init := #[]) fun acc n _ => acc.push n).filterM isSourceDeclaration
  else
    let mut names : Std.HashSet Name := {}
    for n in (← pinNames "scripts/print_axioms") do names := names.insert n.toName
    for (m, data) in env.header.moduleNames.zip env.header.moduleData do
      if isTDA m then
        for n in data.constNames do
          if ← isSourceDeclaration n then names := names.insert n
    return names.toArray

/-- Write the dump to the file `TDA_SIGNATURE_OUT`, or print it when that is unset. An `#eval`
reports what it prints as one message, which takes minutes for the 30 MB of a full dump. -/
private def emit (lines : Array String) : IO Unit := do
  let text := "\n".intercalate lines.toList ++ "\n"
  match (← IO.getEnv "TDA_SIGNATURE_OUT") with
  | some path => IO.FS.writeFile path text
  | none => IO.print text

private def dumpSourceDeclarations : CoreM Unit := do
  let env ← getEnv
  let mut lines : Array String := #[]
  for n in (← sourceDeclarations) do
    lines := lines.push <| match env.find? n with
    | none => s!"{n}\t-\t<unresolved>"
    | some info =>
      let used := (info.type.getUsedConstants.map toString).qsort (· < ·)
      s!"{n}\t{hash info.type}\t{" ".intercalate used.toList}"
  emit (lines.qsort (· < ·))

#eval show MetaM Unit from do
  if (← IO.getEnv "TDA_SIGNATURE_SCOPE") == some "source" then
    dumpSourceDeclarations
    return
  let env ← getEnv
  let mut lines : Array String := #[]
  for n in (← pinNames "scripts/print_axioms") do
    match env.find? n.toName with
    | none => lines := lines.push s!"{n}\t-\t<unresolved>"
    | some info =>
      let pp ← ppExpr info.type
      let flat := String.intercalate " " ((toString pp).splitOn "\n" |>.map (·.trimAscii.toString))
      lines := lines.push s!"{n}\t{hash info.type}\t{flat}"
  emit lines
