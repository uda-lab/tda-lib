import TDA.Sheaf.RationalPLRestriction

/-! Kernel checks of executable restrictions on three nested clipped nerves. -/

set_option autoImplicit false

namespace TDA.Sheaf.RationalPLNerve.RestrictionExamples

open RationalPLStars
open RationalPointProjection (Pt)
open TDA.Persistence.Reduction.FiniteInput

private def arms : PL 4 :=
  (fun i => if i = 0 then (0, 0) else (1, 0), [{0, 1}, {0, 2}, {0, 3}])

private def axis : Pt := (1, 0)

private def outer : Input := encode arms axis (some (-1), some 2)
private def middle : Input := encode arms axis (some 0, some 2)
private def inner : Input := encode arms axis (some 1, some 2)

private def components : Input := [({0}, 0), ({1}, 0), ({2}, 0)]

private def cycle : Input := components ++ [({0, 1}, 0), ({0, 2}, 0), ({1, 2}, 0)]

private def filled : Input := cycle ++ [({0, 1, 2}, 0)]

private def triangleBoundary {m : ℕ} : Matrix (Fin m) (Fin m) F := Matrix.of fun i j =>
  if (j.val = 3 ∧ (i.val = 0 ∨ i.val = 1)) ∨
     (j.val = 4 ∧ (i.val = 0 ∨ i.val = 2)) ∨
     (j.val = 5 ∧ (i.val = 1 ∨ i.val = 2)) ∨
     (j.val = 6 ∧ 3 ≤ i.val ∧ i.val < 6) then 1 else 0

private theorem cycle_boundary : boundary cycle = triangleBoundary := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [boundary, cycle, components, triangleBoundary, Finset.orderEmbOfFin_apply,
      Finset.sort_insert, Finset.sort_singleton] <;> decide +kernel

private theorem filled_boundary : boundary filled = triangleBoundary := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [boundary, filled, cycle, components, triangleBoundary, Finset.orderEmbOfFin_apply,
      Finset.sort_insert, Finset.sort_singleton] <;> decide +kernel

private theorem outer_eq : outer = filled := by decide +kernel
private theorem middle_eq : middle = components := by decide +kernel
private theorem inner_eq : inner = [] := by decide +kernel

example : outer.length = 7 ∧ middle.length = 3 ∧ inner.length = 0 := by
  rw [outer_eq, middle_eq, inner_eq]
  decide

private theorem active_counts :
    (activeRepresentatives outer 0 0).length = 1 ∧
    (activeRepresentatives middle 0 0).length = 3 ∧
    (activeRepresentatives inner 0 0).length = 0 := by
  rw [outer_eq, middle_eq, inner_eq]
  unfold activeRepresentatives representedOccurrences pairedRepresentative essentialRepresentative
    pairedVector essentialVector change essentialIndices pivotPairs reduced trace
  rw [filled_boundary]
  decide +kernel

private theorem middle_outer_rows :
    runHomologyMap middle outer 0 0 0 id = some [[1, 1, 1]] := by
  rw [middle_eq, outer_eq]
  unfold runHomologyMap
  simp only [homologyMapRows_eq_map]
  unfold normalCoordinateVector
    activeRepresentatives representedOccurrences pairedRepresentative essentialRepresentative
    pairedVector essentialVector change essentialIndices pivotPairs reduced trace
  rw [filled_boundary]
  decide +kernel

private def ones : Matrix (B middle 0) (B outer 0) F := fun _ _ => 1

private theorem middle_outer_res : res middle outer 0 = some ones := by
  rw [res, middle_outer_rows, Option.map_some]
  congr 1
  ext i j
  have hi : i.val < 3 := active_counts.2.1 ▸ i.isLt
  have hj : j.val = 0 := Nat.lt_one_iff.mp (active_counts.1 ▸ j.isLt)
  change ((([[1, 1, 1]] : List (List F))[j.val]?).bind
    (fun row => row[i.val]?)).getD 0 = 1
  rw [hj]
  interval_cases h : i.val <;> rfl

private theorem inner_middle_rows :
    runHomologyMap inner middle 0 0 0 id = some [[], [], []] := by
  rw [inner_eq, middle_eq]
  decide +kernel

private theorem inner_middle_res : res inner middle 0 = some 0 := by
  rw [res, inner_middle_rows, Option.map_some]
  congr 1
  ext i
  exact Fin.elim0 (Fin.cast active_counts.2.2 i)

private theorem inner_outer_rows : runHomologyMap inner outer 0 0 0 id = some [[]] := by
  rw [inner_eq, outer_eq]
  unfold runHomologyMap
  simp only [homologyMapRows_eq_map]
  unfold activeRepresentatives representedOccurrences pairedRepresentative essentialRepresentative
    pairedVector essentialVector change essentialIndices pivotPairs reduced trace
  rw [filled_boundary]
  decide +kernel

example : res inner outer 0 = some 0 := by
  rw [res, inner_outer_rows, Option.map_some]
  congr 1
  ext i
  exact Fin.elim0 (Fin.cast active_counts.2.2 i)

example : res inner outer 0 = some ((0 : Matrix (B inner 0) (B middle 0) F) * ones) :=
  res_comp inner middle outer 0
    ((runHomologyMap_eq_some_iff _ _ _ _ _ _ _).1 inner_middle_rows).1
    ((runHomologyMap_eq_some_iff _ _ _ _ _ _ _).1 middle_outer_rows).1
    inner_middle_res middle_outer_res

example : res middle middle 0 = some 1 := by
  have hr : runHomologyMap middle middle 0 0 0 id = some [[1, 0, 0], [0, 1, 0], [0, 0, 1]] := by
    rw [middle_eq]
    decide +kernel
  rw [res, hr, Option.map_some]
  congr 1
  ext i j
  have hi : i.val < 3 := active_counts.2.1 ▸ i.isLt
  have hj : j.val < 3 := active_counts.2.1 ▸ j.isLt
  rw [Matrix.one_apply]
  change ((([[1, 0, 0], [0, 1, 0], [0, 0, 1]] : List (List F))[j.val]?).bind
    (fun row => row[i.val]?)).getD 0 = _
  simp only [Fin.ext_iff]
  interval_cases hi' : i.val <;> interval_cases hj' : j.val <;> rfl

example : res outer inner 0 = none := by
  have hr : runHomologyMap outer inner 0 0 0 id = none := by
    rw [outer_eq, inner_eq]
    decide +kernel
  simp [res, hr]

example : res [({0, 1}, 0)] [] 0 = none := by
  rfl

private theorem cycle_counts :
    (activeRepresentatives cycle 1 0).length = 1 ∧
    (activeRepresentatives filled 1 0).length = 0 := by
  unfold activeRepresentatives representedOccurrences pairedRepresentative essentialRepresentative
    pairedVector essentialVector change essentialIndices pivotPairs reduced trace
  rw [cycle_boundary, filled_boundary]
  decide +kernel

private theorem cycle_filled_rows : runHomologyMap cycle filled 1 0 0 id = some [] := by
  have hr := (runHomologyMap_eq_some_iff cycle filled 1 0 0 id _).2 ⟨by decide +kernel, rfl⟩
  have hn := runHomologyMap_row_count cycle filled 1 0 0 id _ hr
  rw [cycle_counts.2] at hn
  rw [hr, List.eq_nil_iff_length_eq_zero.mpr hn]

example : res cycle filled 1 = some 0 := by
  rw [res, cycle_filled_rows, Option.map_some]
  congr 1

end TDA.Sheaf.RationalPLNerve.RestrictionExamples
