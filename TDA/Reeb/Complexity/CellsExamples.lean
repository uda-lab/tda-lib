import TDA.Reeb.Complexity.Cells

open TDA.Reeb OpenInterval

namespace TDA.Reeb.Complexity

private def oneLevel : Grid 0 where
  q _ := 0
  increasing := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at h
    omega

private def twoLevels : Grid 1 where
  q i := 2 * (i.val : ℚ)
  increasing := by
    intro i j h
    have hq : (i.val : ℚ) < j.val := by exact_mod_cast (show i.val < j.val from h)
    exact mul_lt_mul_of_pos_left hq (by decide)

private def fiveLevels : Grid 4 where
  q i := (i.val : ℚ) - 1
  increasing := by
    intro i j h
    have hq : (i.val : ℚ) < j.val := by exact_mod_cast (show i.val < j.val from h)
    exact sub_lt_sub_right hq 1

private def gapEnds (a : ℚ) : Grid 1 where
  q i := a + (i.val : ℚ) / 2
  increasing := by
    intro i j h
    have hq : (i.val : ℚ) < j.val := by exact_mod_cast (show i.val < j.val from h)
    exact add_lt_add_right (div_lt_div_of_pos_right hq (by decide : 0 < (2 : ℚ))) a

private def zeroRadius : Radius := ⟨0, by decide⟩
private def unitRadius : Radius := ⟨1, by decide⟩
private def lowerRay : Cell 0 := some ⟨(0, 1), by decide⟩
private def wholeLine : Cell 0 := some ⟨(0, 2), by decide⟩
private def upperRay : Cell 0 := some ⟨(1, 2), by decide⟩

example : cells 0 = [none, lowerRay, wholeLine, upperRay] := by decide

example : (cells 0).Nodup := cells_nodup 0

example : view oneLevel.real lowerRay = iio 0 ∧ view oneLevel.real upperRay = ioi 0 ∧
    view oneLevel.real wholeLine = ⊤ ∧ view oneLevel.real none = ⊥ := by
  change ofEReal (cellEndpoint oneLevel.real 0) (cellEndpoint oneLevel.real 1) = iio 0 ∧
    ofEReal (cellEndpoint oneLevel.real 1) (cellEndpoint oneLevel.real (Fin.last 2)) = ioi 0 ∧
    ofEReal (cellEndpoint oneLevel.real 0) (cellEndpoint oneLevel.real (Fin.last 2)) = ⊤ ∧
    (⊥ : OpenInterval) = ⊥
  have hz : oneLevel.real.value 0 = (0 : ℝ) := Rat.cast_zero
  have hm : cellEndpoint oneLevel.real 1 = (0 : EReal) := by
    rw [← EReal.coe_zero, ← hz]
    exact cellEndpoint_level oneLevel.real 0
  rw [cellEndpoint_zero, cellEndpoint_last, hm]
  refine ⟨?_, ?_, ?_, rfl⟩ <;> ext x
  · change (_ ∧ _) ↔ x < 0
    simp [← EReal.coe_zero]
  · change (_ ∧ _) ↔ 0 < x
    simp [← EReal.coe_zero]
  · change (_ ∧ _) ↔ x ∈ (Set.univ : Set ℝ)
    simp

example : view oneLevel.real (none : Cell 0) ≤ view oneLevel.real lowerRay :=
  (cellLE_spec _ _).1 (by decide)

example : ¬ view oneLevel.real lowerRay ≤ view oneLevel.real (none : Cell 0) :=
  fun h => by
    have := (cellLE_spec _ _).2 h
    contradiction

example : view oneLevel.real upperRay ≤ view oneLevel.real wholeLine :=
  (cellLE_spec _ _).1 (by decide)

example : oneLevel.real.envelope (view oneLevel.real lowerRay) = view oneLevel.real lowerRay :=
  view_normal lowerRay

example : (around oneLevel zeroRadius).1 = 0 := by decide +kernel

example : (around twoLevels unitRadius).1 = 4 := by decide +kernel

example : (around (around twoLevels unitRadius).2 unitRadius).1 = 6 := by decide +kernel

example : let t := (around twoLevels unitRadius).2
    (List.finRange _).map t.q = [-1, 0, 1, 2, 3] := by decide +kernel

example : let u := (around (around twoLevels unitRadius).2 unitRadius).2
    (List.finRange _).map u.q = [-2, -1, 0, 1, 2, 3, 4] := by decide +kernel

example : (cells 1).length = 7 ∧ (cells 4).length = 22 ∧ (cells 6).length = 37 := by decide

private def finiteGap : Cell 1 := some ⟨(1, 2), by decide⟩

example : roundCell fiveLevels (gapEnds (-3 / 4)) zeroRadius finiteGap =
    some ⟨(1, 2), by decide⟩ := by decide +kernel

example : roundCell fiveLevels (gapEnds (5 / 4)) zeroRadius finiteGap =
    some ⟨(3, 4), by decide⟩ := by decide +kernel

example : view fiveLevels.real (some ⟨(1, 2), by decide⟩) ≠
    view fiveLevels.real (some ⟨(3, 4), by decide⟩) :=
  fun h => by
    have := view_injective fiveLevels.real h
    contradiction

example : roundCell oneLevel oneLevel zeroRadius lowerRay = lowerRay ∧
    roundCell oneLevel oneLevel zeroRadius upperRay = upperRay ∧
    roundCell oneLevel oneLevel zeroRadius wholeLine = wholeLine ∧
    roundCell oneLevel oneLevel zeroRadius none = none := by decide +kernel

private theorem adjacent_no_hits (i a b : Fin 5) (hab : b.val = a.val + 1) :
    fiveLevels.real.value i ∉ ofEReal (cellEndpoint fiveLevels.real a.castSucc.succ)
      (cellEndpoint fiveLevels.real b.castSucc.succ) := by
  simp only [mem_ofEReal, cellEndpoint_level, EReal.coe_lt_coe_iff,
    fiveLevels.real.strictMono.lt_iff_lt]
  omega

example (i : Fin 5) :
    fiveLevels.real.value i ∉ view fiveLevels.real (some ⟨(1, 2), by decide⟩) ∧
    fiveLevels.real.value i ∉ view fiveLevels.real (some ⟨(3, 4), by decide⟩) :=
  ⟨adjacent_no_hits i 0 1 rfl, adjacent_no_hits i 2 3 rfl⟩

example : roundCell twoLevels fiveLevels unitRadius (some ⟨(0, 3), by decide⟩) =
    some ⟨(0, 2), by decide⟩ := by decide +kernel

example : roundCell twoLevels fiveLevels unitRadius (some ⟨(3, 6), by decide⟩) =
    some ⟨(1, 3), by decide⟩ := by decide +kernel

private def endpointTie : Cell 4 := some ⟨(1, 3), by decide⟩

private theorem endpointTie_rounds : roundCell twoLevels fiveLevels unitRadius endpointTie =
    some ⟨(0, 2), by decide⟩ := by decide +kernel

example : roundCell twoLevels fiveLevels (doubleRadius unitRadius) endpointTie =
    some ⟨(0, 3), by decide⟩ := by decide +kernel

example : twoLevels.real.envelope (thicken (eps unitRadius) (view fiveLevels.real endpointTie)) =
    view twoLevels.real (some ⟨(0, 2), by decide⟩) :=
  (roundCell_spec twoLevels fiveLevels unitRadius endpointTie).symm.trans
    (congrArg (view twoLevels.real) endpointTie_rounds)

example (I : OpenInterval) :
    twoLevels.real.envelope ((around twoLevels unitRadius).2.real.envelope I) =
      twoLevels.real.envelope I :=
  envelope_refine (by rw [around_range]; exact Set.subset_union_left) I

example (I : OpenInterval) :
    let t := (around twoLevels unitRadius).2
    let u := (around t unitRadius).2
    let e := eps unitRadius
    twoLevels.real.envelope (thicken (e + e) (u.real.envelope I)) =
      twoLevels.real.envelope (thicken (e + e) I) := by
  intro t u e
  apply envelope_shift_twice
  · rw [show Set.range t.real.value = _ from around_range twoLevels unitRadius]
    exact Set.subset_union_right
  · rw [show Set.range u.real.value = _ from around_range t unitRadius]
    exact Set.subset_union_right

end TDA.Reeb.Complexity
