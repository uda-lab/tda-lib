import TDA.Reeb.Complexity.Reach

open TDA.Reeb OpenInterval

namespace TDA.Reeb.Complexity.Examples

private def parallelGrid : Grid 1 where
  q i := (i.val : ℚ)
  increasing := by
    intro i j h
    change (i.val : ℚ) < (j.val : ℚ)
    exact Nat.cast_lt.mpr (Fin.lt_def.mp h)

private abbrev parallelLayers : Layers 1 where
  verts _ := 1
  arcs _ := 2
  left _ _ := 0
  right _ _ := 0

private def gapCell : Cell 1 := some ⟨(1, 2), by decide⟩
private def lowerWindow : Cell 1 := some ⟨(0, 2), by decide⟩
private def lowerVertex : Token parallelLayers := .inl ⟨0, 0⟩
private def upperVertex : Token parallelLayers := .inl ⟨1, 0⟩
private def parallelArc (z : Fin 2) : Token parallelLayers := .inr ⟨0, z⟩

example : tokens parallelLayers =
    [lowerVertex, upperVertex, parallelArc 0, parallelArc 1] := by
  decide

example : activeBit parallelGrid parallelLayers gapCell lowerVertex = false ∧
    activeBit parallelGrid parallelLayers gapCell upperVertex = false ∧
    activeBit parallelGrid parallelLayers gapCell (parallelArc 0) = true ∧
    activeBit parallelGrid parallelLayers gapCell (parallelArc 1) = true := by
  decide

example (k : ℕ) (x : Token parallelLayers) :
    reachEntry (reachTable parallelGrid parallelLayers gapCell k)
      ((tokens parallelLayers).idxOf lowerVertex) ((tokens parallelLayers).idxOf x) = false := by
  apply reachTable_inactive_entry
  exact Or.inl (by decide)

example (k : ℕ) (x : Token parallelLayers) :
    reachEntry (reachTable parallelGrid parallelLayers gapCell k)
      ((tokens parallelLayers).idxOf x) ((tokens parallelLayers).idxOf upperVertex) = false := by
  apply reachTable_inactive_entry
  exact Or.inr (by decide)

example (k : ℕ) (x : Token parallelLayers) :
    reachEntry (reachTable parallelGrid parallelLayers lowerWindow k)
      ((tokens parallelLayers).idxOf upperVertex) ((tokens parallelLayers).idxOf x) = false := by
  apply reachTable_inactive_entry
  exact Or.inl (by decide)

example (k : ℕ) (x : Token parallelLayers) :
    reachEntry (reachTable parallelGrid parallelLayers lowerWindow k)
      ((tokens parallelLayers).idxOf x) ((tokens parallelLayers).idxOf upperVertex) = false := by
  apply reachTable_inactive_entry
  exact Or.inr (by decide)

private def gapArc0 : Active parallelGrid.real parallelLayers (view parallelGrid.real gapCell) :=
  ⟨parallelArc 0,
    (activeBit_iff parallelGrid parallelLayers gapCell (parallelArc 0)).1 (by decide)⟩

private def gapArc1 : Active parallelGrid.real parallelLayers (view parallelGrid.real gapCell) :=
  ⟨parallelArc 1,
    (activeBit_iff parallelGrid parallelLayers gapCell (parallelArc 1)).1 (by decide)⟩

private theorem gap_no_link {x y :
    Active parallelGrid.real parallelLayers (view parallelGrid.real gapCell)} :
    ¬ link x y := by
  obtain ⟨a, ha⟩ := x
  obtain ⟨b, hb⟩ := y
  cases a with
  | inl v =>
    have hactive := (activeBit_iff parallelGrid parallelLayers gapCell (.inl v)).2 ha
    rcases v with ⟨i, w⟩
    have hfalse : activeBit parallelGrid parallelLayers gapCell (.inl ⟨i, w⟩) = false := by
      fin_cases i <;> fin_cases w <;> decide
    rw [hfalse] at hactive
    contradiction
  | inr a =>
    cases b with
    | inl v =>
      have hactive := (activeBit_iff parallelGrid parallelLayers gapCell (.inl v)).2 hb
      rcases v with ⟨i, w⟩
      have hfalse : activeBit parallelGrid parallelLayers gapCell (.inl ⟨i, w⟩) = false := by
        fin_cases i <;> fin_cases w <;> decide
      rw [hfalse] at hactive
      contradiction
    | inr b =>
      change incident parallelLayers (.inr a) (.inr b) = true → False
      simp [incident]

private theorem gap_path_eq {x y :
    Active parallelGrid.real parallelLayers (view parallelGrid.real gapCell)}
    (hp : Relation.ReflTransGen link x y) : x = y := by
  induction hp with
  | refl => rfl
  | @tail b d hab hbd ih => exact (gap_no_link hbd).elim

private theorem gapArc_neq : Quot.mk link gapArc0 ≠ Quot.mk link gapArc1 := by
  intro h
  have hp := (mk_eq_mk_iff gapArc0 gapArc1).1 h
  have heq : gapArc0 = gapArc1 := gap_path_eq hp
  have hv : parallelArc 0 = parallelArc 1 := congrArg Subtype.val heq
  exact (by decide : parallelArc 0 ≠ parallelArc 1) hv

example :
    linkedBit parallelGrid parallelLayers gapCell (parallelArc 0) (parallelArc 1) = false := by
  have hnot : linkedBit parallelGrid parallelLayers gapCell (parallelArc 0) (parallelArc 1) ≠
      true :=
    fun h =>
      gapArc_neq ((linkedBit_iff parallelGrid parallelLayers gapCell gapArc0 gapArc1).mp h)
  cases hbit : linkedBit parallelGrid parallelLayers gapCell (parallelArc 0) (parallelArc 1) <;>
    simp_all

private def lowerVertexActive :
    Active parallelGrid.real parallelLayers (view parallelGrid.real lowerWindow) :=
  ⟨lowerVertex,
    (activeBit_iff parallelGrid parallelLayers lowerWindow lowerVertex).1 (by decide)⟩

private def lowerArc0 :
    Active parallelGrid.real parallelLayers (view parallelGrid.real lowerWindow) :=
  ⟨parallelArc 0,
    (activeBit_iff parallelGrid parallelLayers lowerWindow (parallelArc 0)).1 (by decide)⟩

private def lowerArc1 :
    Active parallelGrid.real parallelLayers (view parallelGrid.real lowerWindow) :=
  ⟨parallelArc 1,
    (activeBit_iff parallelGrid parallelLayers lowerWindow (parallelArc 1)).1 (by decide)⟩

private theorem lowerArc_path : Relation.ReflTransGen link lowerArc0 lowerArc1 := by
  have hleft : link lowerArc0 lowerVertexActive := by
    change incident parallelLayers (parallelArc 0) lowerVertex = true
    simp [incident, parallelArc, lowerVertex]
  have hright : link lowerVertexActive lowerArc1 := by
    change incident parallelLayers lowerVertex (parallelArc 1) = true
    simp [incident, parallelArc, lowerVertex]
  exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hleft) hright

example : activeBit parallelGrid parallelLayers lowerWindow lowerVertex = true := by
  decide

example :
    linkedBit parallelGrid parallelLayers lowerWindow (parallelArc 0) (parallelArc 1) = true := by
  apply (linkedBit_iff parallelGrid parallelLayers lowerWindow lowerArc0 lowerArc1).mpr
  exact (mk_eq_mk_iff lowerArc0 lowerArc1).2 lowerArc_path

example : Quot.mk link lowerArc0 = Quot.mk link lowerArc1 :=
  (mk_eq_mk_iff lowerArc0 lowerArc1).2 lowerArc_path

end TDA.Reeb.Complexity.Examples
