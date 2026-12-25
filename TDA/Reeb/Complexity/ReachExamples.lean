import TDA.Reeb.Complexity.Reach

open TDA.Reeb OpenInterval

namespace TDA.Reeb.Complexity.Examples

private def oneGrid : Grid 0 where
  q _ := 0
  increasing := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at h
    omega

private def twoGrid : Grid 1 where
  q i := 2 * (i.val : ℚ)
  increasing := by
    intro i j h
    have hq : (i.val : ℚ) < j.val := by
      exact_mod_cast (show i.val < j.val from h)
    exact mul_lt_mul_of_pos_left hq (by decide)

private def middleGrid : Grid 0 where
  q _ := 1
  increasing := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at h
    omega

private def zeroRadius : Radius := ⟨0, by decide⟩

private def emptyLayers : Layers 0 where
  verts _ := 0
  arcs := Fin.elim0
  left e := Fin.elim0 e
  right e := Fin.elim0 e

private abbrev isolatedLayers : Layers 0 where
  verts _ := 1
  arcs := Fin.elim0
  left e := Fin.elim0 e
  right e := Fin.elim0 e

private abbrev onePerLevel : Layers 1 where
  verts _ := 1
  arcs _ := 0
  left _ z := Fin.elim0 z
  right _ z := Fin.elim0 z

private def wholeCell : Cell 0 := some ⟨(0, 2), by decide⟩
private def belowZero : Cell 0 := some ⟨(0, 1), by decide⟩
private def sourceBelow : Cell 0 := some ⟨(0, 1), by decide⟩

private def isolatedVertex : Token isolatedLayers :=
  .inl ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
private def lowerVertex : Token onePerLevel :=
  .inl ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

example (k : ℕ) : reachTable oneGrid emptyLayers wholeCell k = [] := by
  have hlen : (reachTable oneGrid emptyLayers wholeCell k).length = 0 := by
    have h := (reachTable_shape oneGrid emptyLayers wholeCell k).1
    have ht : (tokens emptyLayers).length = 0 := by
      simp [emptyLayers, tokens]
      rfl
    exact h.trans ht
  cases htable : reachTable oneGrid emptyLayers wholeCell k with
  | nil => rfl
  | cons row rows => simp [htable] at hlen

example (k : ℕ) : (reachTable oneGrid emptyLayers wholeCell k).length = 0 := by
  have h := (reachTable_shape oneGrid emptyLayers wholeCell k).1
  have ht : (tokens emptyLayers).length = 0 := by
    simp [emptyLayers, tokens]
    rfl
  exact h.trans ht

example : reachEntry (reachStep [[true, false], [false, true]] 0) 0 1 = false := by
  decide

example : reachEntry (reachStep [[true, false], [false, true]] 0) 0 0 = true := by
  decide

example : activeBit oneGrid isolatedLayers wholeCell isolatedVertex = true := by
  decide

example : activeBit oneGrid isolatedLayers (none : Cell 0) isolatedVertex = false := by
  decide

private def isolatedActive :
    Active oneGrid.real isolatedLayers (view oneGrid.real wholeCell) :=
  ⟨isolatedVertex,
    (activeBit_iff oneGrid isolatedLayers wholeCell isolatedVertex).1 (by decide)⟩

example : linkedBit oneGrid isolatedLayers wholeCell isolatedVertex isolatedVertex = true :=
  (linkedBit_iff oneGrid isolatedLayers wholeCell isolatedActive isolatedActive).2 rfl

example : activeBit oneGrid isolatedLayers belowZero isolatedVertex = false := by
  decide

example (k : ℕ) :
    reachEntry (reachTable oneGrid isolatedLayers belowZero k)
      ((tokens isolatedLayers).idxOf isolatedVertex)
      ((tokens isolatedLayers).idxOf isolatedVertex) = false := by
  apply reachTable_inactive_entry
  exact Or.inl (by decide)

example (k : ℕ) (x : Token isolatedLayers) :
    reachEntry (reachTable oneGrid isolatedLayers belowZero k)
      ((tokens isolatedLayers).idxOf isolatedVertex) ((tokens isolatedLayers).idxOf x) =
      false := by
  apply reachTable_inactive_entry
  exact Or.inl (by decide)

example (k : ℕ) (x : Token isolatedLayers) :
    reachEntry (reachTable oneGrid isolatedLayers belowZero k)
      ((tokens isolatedLayers).idxOf x) ((tokens isolatedLayers).idxOf isolatedVertex) =
      false := by
  apply reachTable_inactive_entry
  exact Or.inr (by decide)

example :
    activeBit twoGrid onePerLevel
      (roundCell twoGrid middleGrid zeroRadius sourceBelow) lowerVertex = true ↔
    support twoGrid.real onePerLevel lowerVertex ≤
      twoGrid.real.envelope (thicken (eps zeroRadius) (view middleGrid.real sourceBelow)) :=
  activeBit_roundCell_iff twoGrid middleGrid zeroRadius onePerLevel sourceBelow lowerVertex

example :
    activeBit twoGrid onePerLevel
      (roundCell twoGrid middleGrid zeroRadius sourceBelow) lowerVertex = true := by
  rw [activeBit_roundCell_iff]
  simp only [lowerVertex]
  rw [support_inl_le_envelope_iff]
  have hupper : cellEndpoint middleGrid.real (1 : Fin 3) = (1 : ℝ) := by
    rw [show (1 : Fin 3) = (0 : Fin 1).castSucc.succ by decide, cellEndpoint_level]
    norm_num [middleGrid, Grid.real]
  have hzero : (0 : ℝ) ∈ view middleGrid.real sourceBelow := by
    change (0 : ℝ) ∈ ofEReal (cellEndpoint middleGrid.real 0) (cellEndpoint middleGrid.real 1)
    rw [cellEndpoint_zero, hupper]
    simp [mem_ofEReal]
  have hrounded : (0 : ℝ) ∈ thicken (eps zeroRadius) (view middleGrid.real sourceBelow) :=
    le_thicken _ _ hzero
  simpa [twoGrid, Grid.real] using hrounded

end TDA.Reeb.Complexity.Examples
