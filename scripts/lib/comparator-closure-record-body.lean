/-
Recompute the project-declaration closure of the statement-only Comparator targets. The caller
prepends `import TDA`, `import ComparatorStatements.Challenge`, and
`def comparatorClosureTargets : Array Name := #[...]`.

This uses the Comparator coverage walk: types, values, inductive blocks, constructors, and
recursor rules. The one deliberate difference is that a theorem contributes its type only;
changing a proof does not change a statement closure.
-/

open Lean Meta

namespace ComparatorClosureRecord

def isProjectName (env : Environment) (name : Name) : Bool :=
  match (env.getModuleIdxFor? name).map fun index => env.header.moduleNames[index.toNat]! with
  | some moduleName => (`TDA).isPrefixOf moduleName
  | none =>
    let text := name.toString
    text == "TDA" || text.startsWith "TDA." || text.startsWith "_private.TDA."

def declarationKind (env : Environment) (name : Name) (info : ConstantInfo) : String := Id.run do
  let mut categories : Array String := #[]
  match info with
  | .thmInfo _ => categories := categories.push "theorem"
  | .inductInfo _ => categories := categories.push "structure/inductive"
  | .ctorInfo _ => categories := categories.push "constructor"
  | .recInfo _ => categories := categories.push "recursor"
  | .defnInfo _ => categories := categories.push "definition"
  | .opaqueInfo _ => categories := categories.push "definition"
  | .axiomInfo _ => categories := categories.push "axiom"
  | .quotInfo _ => categories := categories.push "definition"
  if Meta.isInstanceCore env name then categories := categories.push "instance"
  if (privateToUserName name).isInternalDetail then categories := categories.push "generated auxiliary"
  if isPrivateName name then categories := categories.push "private"
  return String.intercalate ", " categories.toList

def universeNames (info : ConstantInfo) : String :=
  if info.levelParams.isEmpty then "-"
  else String.intercalate "," (info.levelParams.map toString)

def walkTarget (env : Environment) (target : Name) : CoreM (Array Name × Array Name) := do
  let some rootInfo := env.find? target
    | return (#[], #[target])
  let mut seen : NameSet := {}
  let mut unresolved : NameSet := {}
  let mut todo := rootInfo.type.getUsedConstants
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    unless isProjectName env name do continue
    match env.find? name with
    | none => unresolved := unresolved.insert name
    | some info =>
      seen := seen.insert name
      for dependency in ComparatorCoverage.usedConsts info true do
        unless seen.contains dependency do todo := todo.push dependency
  return (seen.toList.toArray, unresolved.toList.toArray)

end ComparatorClosureRecord

open ComparatorClosureRecord in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut declarationTargets : Std.HashMap Name (NameSet) := {}
  let mut unresolved : NameSet := {}
  for target in comparatorClosureTargets do
    let (declarations, missing) ← walkTarget env target
    for name in missing do unresolved := unresolved.insert name
    for name in declarations do
      declarationTargets := declarationTargets.insert name
        ((declarationTargets.getD name {}).insert target)
  if !unresolved.isEmpty then
    for name in unresolved.toList do
      IO.println s!"COMPARATOR_CLOSURE_UNRESOLVED\t{name}"
  else
    for (name, _) in declarationTargets.toList do
      let some info := env.find? name | throwError s!"closure declaration disappeared: {name}"
      let kind := declarationKind env name info
      let typeHash := toString (hash info.type)
      let valueHash := match info with
        | .thmInfo _ => "-"
        | _ => match info.value? (allowOpaque := true) with
          | some value => toString (hash value)
          | none => "-"
      let targets := (declarationTargets.getD name {}).toList
      let targetText := String.intercalate "," (targets.map toString)
      IO.println s!"COMPARATOR_CLOSURE_DECL\t{name}\t{kind}\t{universeNames info}\t{typeHash}\t{valueHash}\t{targetText}"
    IO.println s!"COMPARATOR_CLOSURE_SUMMARY\t{comparatorClosureTargets.size}\t{declarationTargets.size}"
