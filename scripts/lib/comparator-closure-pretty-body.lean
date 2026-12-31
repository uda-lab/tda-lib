open Lean Meta

namespace ComparatorClosurePretty

def flatten (doc : Format) : String :=
  String.intercalate " " ((toString doc).splitOn "\n" |>.map (·.trimAscii.toString))

def escape (text : String) : String :=
  text.replace "\\" "\\\\" |>.replace "\t" "\\t" |>.replace "\n" "\\n"

def render (name : Name) : MetaM (String × String) := do
  let env ← getEnv
  let some info := env.find? name
    | throwError s!"declaration is not available for closure diff: {name}"
  let typeDoc ← withOptions (fun options => options.setBool `pp.universes true) <| ppExpr info.type
  let valueDoc ← match info with
    | .thmInfo _ => pure "-"
    | _ => match info.value? (allowOpaque := true) with
      | some value => do
        let doc ← withOptions (fun options => options.setBool `pp.universes true) <| ppExpr value
        pure (flatten doc)
      | none => pure "-"
  return (flatten typeDoc, valueDoc)

end ComparatorClosurePretty

open ComparatorClosurePretty in
#eval show MetaM Unit from do
  let some outputPath ← IO.getEnv "TDA_CLOSURE_PRETTY_OUT"
    | throwError "TDA_CLOSURE_PRETTY_OUT is required"
  let mut rows : Array String := #[]
  for name in comparatorClosurePrettyNames do
    let (typeText, valueText) ← render name
    rows := rows.push s!"{name}\t{escape typeText}\t{escape valueText}"
  IO.FS.writeFile outputPath (String.intercalate "\n" rows.toList ++ "\n")
