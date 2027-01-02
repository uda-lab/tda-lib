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

abbrev StructuralHashM := ExceptT String (StateM (Std.HashMap ExprStructEq UInt64))

def hash64Seed : UInt64 := 0x6a09e667f3bcc909

def mix64 (left right : UInt64) : UInt64 := Id.run do
  let golden : UInt64 := 0x9e3779b97f4a7c15
  let mut value := UInt64.xor left
    (right + golden + UInt64.shiftLeft left 6 + UInt64.shiftRight left 2)
  value := UInt64.xor value (UInt64.shiftRight value 30) * 0xbf58476d1ce4e5b9
  value := UInt64.xor value (UInt64.shiftRight value 27) * 0x94d049bb133111eb
  return UInt64.xor value (UInt64.shiftRight value 31)

def hashNode (tag : UInt64) (fields : Array UInt64 := #[]) : UInt64 := Id.run do
  let mut result := mix64 hash64Seed tag
  for field in fields do result := mix64 result field
  return mix64 result (UInt64.ofNat fields.size)

partial def hashLevel64 : Level → StructuralHashM UInt64
  | .zero => return hashNode 1
  | .succ level => return hashNode 2 #[← hashLevel64 level]
  | .max left right => return hashNode 3 #[← hashLevel64 left, ← hashLevel64 right]
  | .imax left right => return hashNode 4 #[← hashLevel64 left, ← hashLevel64 right]
  | .param name => return hashNode 5 #[hash name]
  | .mvar _ => throw "unresolved universe metavariable"

partial def hashExpr64 (expr : Expr) : StructuralHashM UInt64 := do
  let key : ExprStructEq := expr
  if let some cached := (← get).get? key then return cached
  let result ← match expr with
    | .bvar index => return hashNode 10 #[Literal.natHash index]
    | .fvar _ => throw "unexpected free variable"
    | .mvar _ => throw "unexpected expression metavariable"
    | .sort level => return hashNode 11 #[← hashLevel64 level]
    | .const name levels =>
      let mut fields := #[hash name]
      for level in levels do fields := fields.push (← hashLevel64 level)
      fields := fields.push (UInt64.ofNat levels.length)
      return hashNode 12 fields
    | .app function argument =>
      return hashNode 13 #[← hashExpr64 function, ← hashExpr64 argument]
    | .lam _ type body binderInfo =>
      return hashNode 14 #[← hashExpr64 type, ← hashExpr64 body, binderInfo.hash]
    | .forallE _ type body binderInfo =>
      return hashNode 15 #[← hashExpr64 type, ← hashExpr64 body, binderInfo.hash]
    | .letE _ type value body nonDep =>
      return hashNode 16 #[← hashExpr64 type, ← hashExpr64 value, ← hashExpr64 body,
        (if nonDep then (1 : UInt64) else 0)]
    | .lit (.natVal value) => return hashNode 17 #[Literal.natHash value]
    | .lit (.strVal value) => return hashNode 18 #[hash value]
    | .mdata _ body => return ← hashExpr64 body
    | .proj structureName index body =>
      return hashNode 19 #[hash structureName, UInt64.ofNat index, ← hashExpr64 body]
  modify fun cache => cache.insert key result
  return result

def structuralHash64 (expr : Expr) : Except String UInt64 := Id.run do
  let (result, _) := ((hashExpr64 expr).run).run {}
  return result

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
      let typeHash ← match structuralHash64 info.type with
        | .ok value => pure (toString value)
        | .error message => throwError s!"cannot hash type of {name}: {message}"
      let valueHash ← match info with
        | .thmInfo _ => pure "-"
        | _ => match info.value? (allowOpaque := true) with
          | some value => match structuralHash64 value with
            | .ok valueHash => pure (toString valueHash)
            | .error message => throwError s!"cannot hash value of {name}: {message}"
          | none => pure "-"
      let targets := (declarationTargets.getD name {}).toList
      let targetText := String.intercalate "," (targets.map toString)
      IO.println s!"COMPARATOR_CLOSURE_DECL\t{name}\t{kind}\t{universeNames info}\t{typeHash}\t{valueHash}\t{targetText}"
    IO.println s!"COMPARATOR_CLOSURE_SUMMARY\t{comparatorClosureTargets.size}\t{declarationTargets.size}"
