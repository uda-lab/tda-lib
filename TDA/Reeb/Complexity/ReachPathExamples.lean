import TDA.Reeb.Complexity.Reach

namespace TDA.Reeb.Complexity.Examples

private def threeGrid : Grid 2 where
  q i := (i.val : ℚ)
  increasing := by
    intro i j h
    change (i.val : ℚ) < (j.val : ℚ)
    exact Nat.cast_lt.mpr (Fin.lt_def.mp h)

private abbrev pathLayers : Layers 2 where
  verts _ := 1
  arcs _ := 1
  left _ _ := 0
  right _ _ := 0

private def pathCell : Cell 2 := some ⟨(0, 3), by decide⟩
private def pathVertex (i : Fin 3) : Token pathLayers := .inl ⟨i, 0⟩
private def pathArc (e : Fin 2) : Token pathLayers := .inr ⟨e, 0⟩

example :
    reachEntry (reachTable threeGrid pathLayers pathCell 3) 0 4 = false := by
  decide

example :
    reachEntry (reachTable threeGrid pathLayers pathCell 4) 0 4 = true := by
  decide

example :
    linkedBit threeGrid pathLayers pathCell (pathVertex 0) (pathArc 1) =
      linkedBit threeGrid pathLayers pathCell (pathArc 1) (pathVertex 0) :=
  linkedBit_symm _ _ _ _ _

example (i j : Fin (tokens pathLayers).length) :
    reachEntry (reachTable threeGrid pathLayers pathCell (tokens pathLayers).length)
        i.val j.val =
      reachEntry (reachTable threeGrid pathLayers pathCell (tokens pathLayers).length)
        j.val i.val :=
  reachTable_entry_symm threeGrid pathLayers pathCell (tokens pathLayers).length i j

private def pathStart : Active threeGrid.real pathLayers (view threeGrid.real pathCell) :=
  ⟨pathVertex 0,
    (activeBit_iff threeGrid pathLayers pathCell (pathVertex 0)).1 (by decide)⟩

private def pathFirstArc : Active threeGrid.real pathLayers (view threeGrid.real pathCell) :=
  ⟨pathArc 0, (activeBit_iff threeGrid pathLayers pathCell (pathArc 0)).1 (by decide)⟩

private def pathMiddle : Active threeGrid.real pathLayers (view threeGrid.real pathCell) :=
  ⟨pathVertex 1,
    (activeBit_iff threeGrid pathLayers pathCell (pathVertex 1)).1 (by decide)⟩

private def pathEnd : Active threeGrid.real pathLayers (view threeGrid.real pathCell) :=
  ⟨pathArc 1, (activeBit_iff threeGrid pathLayers pathCell (pathArc 1)).1 (by decide)⟩

private theorem path_connects : Relation.ReflTransGen link pathStart pathEnd := by
  have h₀₁ : link pathStart pathFirstArc := by
    change incident pathLayers (pathVertex 0) (pathArc 0) = true
    simp [incident, pathVertex, pathArc]
  have h₁₂ : link pathFirstArc pathMiddle := by
    change incident pathLayers (pathArc 0) (pathVertex 1) = true
    simp [incident, pathVertex, pathArc]
  have h₂₃ : link pathMiddle pathEnd := by
    change incident pathLayers (pathVertex 1) (pathArc 1) = true
    simp [incident, pathVertex, pathArc]
  exact Relation.ReflTransGen.tail
    (Relation.ReflTransGen.tail (Relation.ReflTransGen.single h₀₁) h₁₂) h₂₃

example : linkedBit threeGrid pathLayers pathCell (pathVertex 0) (pathArc 1) = true :=
  (linkedBit_iff threeGrid pathLayers pathCell pathStart pathEnd).mpr
    ((mk_eq_mk_iff pathStart pathEnd).2 path_connects)

end TDA.Reeb.Complexity.Examples
