/-
Direct all-declarations `sorryAx` check shared by the full, Frontier, Comparator and
selective incremental gates. The shell wrappers set the package, marker-map and optional
scope/Comparator-target paths before appending this body to an already imported Lean file.
-/

open Lean System

private def auditReadLines (path : System.FilePath) : IO (Array String) := do
  let contents ← IO.FS.readFile path
  return (contents.splitOn "\n").filter (· ≠ "") |>.toArray

private def auditReadScope (path : System.FilePath) : IO (Std.HashSet String) := do
  return Std.HashSet.ofList (← auditReadLines path).toList

private def auditReadMarkers (path : System.FilePath) : IO (Std.HashMap String (Std.HashSet Nat)) := do
  let mut markers : Std.HashMap String (Std.HashSet Nat) := {}
  for row in (← auditReadLines path) do
    match row.splitOn "\t" with
    | [moduleName, lineText] =>
      let some line := lineText.toNat? | throw <| IO.userError s!"malformed sorry marker line number: {row}"
      if moduleName.isEmpty || line == 0 then
        throw <| IO.userError s!"malformed sorry marker row: {row}"
      let rows := markers.getD moduleName {}
      if rows.contains line then
        throw <| IO.userError s!"duplicate sorry marker row: {row}"
      markers := markers.insert moduleName (rows.insert line)
    | _ => throw <| IO.userError s!"malformed sorry marker row: {row}"
  return markers

private def auditIsProjectModule (library moduleName : String) : Bool :=
  moduleName == library || moduleName.startsWith (library ++ ".")

private def auditIsComparatorLibrary (library : String) : Bool :=
  library == "ComparatorChallenge" || library == "ComparatorStatements.Challenge" ||
    library == "FrontierComparatorStatements.Challenge"

private def auditSorryAxiomName : Name := Name.str Name.anonymous "sorryAx"

private def auditUsesSorryAx (info : ConstantInfo) : Bool :=
  info.type.getUsedConstants.contains auditSorryAxiomName ||
    (info.value? true).any fun value => value.getUsedConstants.contains auditSorryAxiomName

private partial def auditWholeSorryExpression (value : Expr) : Bool :=
  match value.consumeMData with
  | .lam _ _ body _ => auditWholeSorryExpression body
  | body => body.isSorry

private def auditWholeSorryProof (info : ConstantInfo) : Bool :=
  match info with
  | .thmInfo thmInfo => auditWholeSorryExpression thmInfo.value
  | _ => false

private def auditTypeUsesSorryAx (info : ConstantInfo) : Bool :=
  info.type.getUsedConstants.contains auditSorryAxiomName

private def auditComparatorAllowed (targets : Std.HashSet String) (name : String)
    (info : ConstantInfo) : Bool :=
  targets.contains name && !auditTypeUsesSorryAx info && auditWholeSorryProof info

private def auditAppendFailure (failures : Array String) (message : String) : Array String :=
  failures.push message

#eval show CoreM Unit from do
  let t0 ← IO.monoMsNow
  let env := (← getEnv)
  let some library ← IO.getEnv "TDA_SORRY_AUDIT_LIBRARY"
    | throwError "TDA_SORRY_AUDIT_LIBRARY is required"
  let some markersPath ← IO.getEnv "TDA_SORRY_AUDIT_MARKERS_FILE"
    | throwError "TDA_SORRY_AUDIT_MARKERS_FILE is required"
  let markerMap ← try auditReadMarkers markersPath catch _ =>
    throwError "could not read the all-declarations sorry marker map"
  let scope ← match ← IO.getEnv "TDA_SORRY_AUDIT_SCOPE_FILE" with
    | some path => try auditReadScope path catch _ =>
        throwError "could not read the all-declarations audit scope"
    | none => pure ({} : Std.HashSet String)
  let targetNames ← match ← IO.getEnv "TDA_SORRY_AUDIT_COMPARATOR_TARGETS_FILE" with
    | some path => try auditReadScope path catch _ =>
        throwError "could not read the Comparator theorem target list"
    | none => pure ({} : Std.HashSet String)
  let expectedModules ← match ← IO.getEnv "TDA_SORRY_AUDIT_EXPECTED_MODULES_FILE" with
    | some path => try auditReadScope path catch _ =>
        throwError "could not read the expected project module list"
    | none => pure ({} : Std.HashSet String)
  let isScopedRun := !(← IO.getEnv "TDA_SORRY_AUDIT_SCOPE_FILE").isNone
  if isScopedRun && scope.isEmpty then
    throwError "the all-declarations audit scope is empty"
  if auditIsComparatorLibrary library && targetNames.isEmpty then
    throwError "the Comparator theorem target list is empty"
  let loadedModules : Std.HashSet String :=
    Std.HashSet.ofList (env.header.moduleNames.toList.map (·.toString))
  for moduleName in expectedModules.toList do
    unless auditIsProjectModule library moduleName do
      throwError s!"expected module {moduleName} is outside the requested {library} library"
    unless loadedModules.contains moduleName do
      let sourcePath := String.intercalate "/" (moduleName.splitOn ".") ++ ".lean"
      throwError s!"project source {sourcePath} was not loaded by import {library}"
  let selectedModules :=
    if isScopedRun then scope else
      loadedModules.fold (init := ({} : Std.HashSet String)) fun selected moduleName =>
        if auditIsProjectModule library moduleName then selected.insert moduleName else selected
  let mut failures : Array String := #[]
  for moduleName in selectedModules.toList do
    unless auditIsProjectModule library moduleName do
      failures := auditAppendFailure failures
        s!"scope module {moduleName} is outside the requested {library} library"
    unless loadedModules.contains moduleName do
      failures := auditAppendFailure failures
        s!"scope module {moduleName} was not loaded by import {library}"
  for moduleName in markerMap.toList.map Prod.fst do
    unless auditIsProjectModule library moduleName do
      failures := auditAppendFailure failures
        s!"marker module {moduleName} is outside the requested {library} library"
    if !isScopedRun || selectedModules.contains moduleName then
      unless loadedModules.contains moduleName do
        failures := auditAppendFailure failures
          s!"marker module {moduleName} was not loaded by import {library}"

  let mut declarationCount := 0
  let mut directSorryCount := 0
  let mut allowedMarkerCount := 0
  let mut comparatorExceptionCount := 0
  let mut foundTargets : Std.HashSet String := {}
  for moduleIndex in [0:env.header.moduleData.size] do
    let moduleName := env.header.moduleNames[moduleIndex]!.toString
    if selectedModules.contains moduleName then
      let data := env.header.moduleData[moduleIndex]!
      let moduleMarkers := markerMap.getD moduleName {}
      let mut rangeOwners : Std.HashMap Nat (Array String) := {}
      let mut directSorryNames : Std.HashSet String := {}
      let mut comparatorAllowedNames : Std.HashSet String := {}
      for index in [0:data.constNames.size] do
        let name := data.constNames[index]!
        let info := data.constants[index]!
        let nameString := name.toString
        declarationCount := declarationCount + 1
        if !moduleMarkers.isEmpty then
          if let some ranges ← findDeclarationRanges? name then
            let startLine := ranges.range.pos.line
            let endLine := ranges.range.endPos.line
            for line in moduleMarkers.toList do
              if startLine ≤ line && line ≤ endLine then
                rangeOwners := rangeOwners.insert line ((rangeOwners.getD line #[]).push nameString)
        if auditUsesSorryAx info then
          directSorryCount := directSorryCount + 1
          directSorryNames := directSorryNames.insert nameString
          if auditIsComparatorLibrary library && auditComparatorAllowed targetNames nameString info then
            comparatorAllowedNames := comparatorAllowedNames.insert nameString
        if auditIsComparatorLibrary library && targetNames.contains nameString then
          foundTargets := foundTargets.insert nameString
          match info with
          | .thmInfo _ => pure ()
          | _ =>
            failures := auditAppendFailure failures
              s!"Comparator contract target {nameString} is not a theorem declaration"

      let mut authorizedByMarker : Std.HashSet String := {}
      for line in moduleMarkers.toList do
        match (rangeOwners.getD line #[]).toList with
        | [owner] =>
          if directSorryNames.contains owner then
            if auditIsComparatorLibrary library then
              unless comparatorAllowedNames.contains owner do
                failures := auditAppendFailure failures
                  s!"ALLOW_SORRY marker at {moduleName}:{line} cannot authorize a non-target Comparator declaration"
            else
              authorizedByMarker := authorizedByMarker.insert owner
              allowedMarkerCount := allowedMarkerCount + 1
          else
            failures := auditAppendFailure failures
              s!"ALLOW_SORRY marker at {moduleName}:{line} maps to {owner}, which contains no direct sorryAx"
        | [] =>
          failures := auditAppendFailure failures
            s!"ALLOW_SORRY marker at {moduleName}:{line} has no declaration range owner"
        | owners =>
          failures := auditAppendFailure failures
            s!"ALLOW_SORRY marker at {moduleName}:{line} has multiple declaration owners: {owners}"

      for name in directSorryNames.toList do
        let comparatorAllowed := comparatorAllowedNames.contains name
        if comparatorAllowed then
          comparatorExceptionCount := comparatorExceptionCount + 1
        else if auditIsComparatorLibrary library then
          failures := auditAppendFailure failures
            s!"{name} contains direct sorryAx but is not an exact whole-proof Comparator contract target"
        else if !authorizedByMarker.contains name then
          failures := auditAppendFailure failures
            s!"{name} contains direct sorryAx without an exact ALLOW_SORRY marker or Comparator contract exception"

  if auditIsComparatorLibrary library then
    for target in targetNames.toList do
      unless foundTargets.contains target do
        failures := auditAppendFailure failures
          s!"Comparator contract target {target} is not declared in the loaded ComparatorChallenge library"
  else if !targetNames.isEmpty then
    failures := auditAppendFailure failures
      "Comparator theorem targets were supplied to a non-Comparator all-declarations audit"

  let t1 ← IO.monoMsNow
  IO.println s!"ALL-DECLARATION SORRYAX AUDIT TIMING — direct scan and marker ownership: {t1 - t0} ms"
  IO.println s!"ALL-DECLARATION SORRYAX AUDIT — {library}: {declarationCount} declarations, {directSorryCount} direct sorryAx use(s), {allowedMarkerCount} exact ALLOW_SORRY marker(s), {comparatorExceptionCount} Comparator contract exception(s), {failures.size} failure(s)"
  for failure in failures do
    IO.println s!"ALL-DECLARATION SORRYAX FAILURE: {failure}"
  unless failures.isEmpty do
    throwError s!"{failures.size} declaration(s) or marker(s) failed the all-declarations sorryAx audit"
