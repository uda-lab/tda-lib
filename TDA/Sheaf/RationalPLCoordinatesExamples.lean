import TDA.Sheaf.FiniteClosedComparisonExamples
import TDA.Sheaf.RationalPLCoordinates

/-! Derived cohomology restrictions in the computed coordinates of the three arms. -/

set_option autoImplicit false

open CategoryTheory DerivedCategory TopologicalSpace

namespace TDA.Sheaf.RationalPLNerve.CoordinatesExamples

open RationalPLStars
open RationalPointProjection (Pt)
open TDA.Persistence.Reduction.FiniteInput
open FiniteClosedComparisonExamples (armVertices)

private def arms : PL 4 :=
  (fun i => if i = 0 then (0, 0) else (1, 0), List.ofFn armVertices)

private def axis : Pt := (1, 0)

private def outer : Win := (some (-1), some 2)
private def middle : Win := (some 0, some 2)
private def inner : Win := (some 1, some 2)

private abbrev input (W : Win) := encode arms axis W

private def components : Input := [({0}, 0), ({1}, 0), ({2}, 0)]

private def filled : Input :=
  components ++ [({0, 1}, 0), ({0, 2}, 0), ({1, 2}, 0), ({0, 1, 2}, 0)]

private theorem outer_eq : input outer = filled := by decide +kernel
private theorem middle_eq : input middle = components := by decide +kernel
private theorem inner_eq : input inner = [] := by decide +kernel

example : (input outer).length = 7 ∧ (input middle).length = 3 ∧ (input inner).length = 0 := by
  rw [outer_eq, middle_eq, inner_eq]
  decide

private def filledBoundary : Matrix (Fin filled.length) (Fin filled.length) F :=
  Matrix.of fun i j =>
    if (j.val = 3 ∧ (i.val = 0 ∨ i.val = 1)) ∨
       (j.val = 4 ∧ (i.val = 0 ∨ i.val = 2)) ∨
       (j.val = 5 ∧ (i.val = 1 ∨ i.val = 2)) ∨
       (j.val = 6 ∧ 3 ≤ i.val ∧ i.val < 6) then 1 else 0

private theorem filled_boundary : boundary filled = filledBoundary := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [boundary, filled, components, filledBoundary, Finset.orderEmbOfFin_apply,
      Finset.sort_insert, Finset.sort_singleton] <;> decide +kernel

private theorem counts :
    (activeRepresentatives (input outer) 0 0).length = 1 ∧
    (activeRepresentatives (input middle) 0 0).length = 3 ∧
    (activeRepresentatives (input inner) 0 0).length = 0 := by
  rw [outer_eq, middle_eq, inner_eq]
  unfold activeRepresentatives representedOccurrences pairedRepresentative essentialRepresentative
    pairedVector essentialVector change essentialIndices pivotPairs reduced trace
  rw [filled_boundary]
  decide +kernel

private theorem middle_outer_rows :
    runHomologyMap (input middle) (input outer) 0 0 0 id = some [[1, 1, 1]] := by
  rw [middle_eq, outer_eq]
  unfold runHomologyMap
  simp only [homologyMapRows_eq_map]
  unfold normalCoordinateVector
    activeRepresentatives representedOccurrences pairedRepresentative essentialRepresentative
    pairedVector essentialVector change essentialIndices pivotPairs reduced trace
  rw [filled_boundary]
  decide +kernel

private theorem inner_middle_rows :
    runHomologyMap (input inner) (input middle) 0 0 0 id = some [[], [], []] := by
  rw [inner_eq, middle_eq]
  decide +kernel

private def ones : Matrix (B (input middle) 0) (B (input outer) 0) F := fun _ _ => 1

private theorem middle_outer_res : res (input middle) (input outer) 0 = some ones := by
  rw [res, middle_outer_rows, Option.map_some]
  congr 1
  ext i j
  have hi : i.val < 3 := counts.2.1 ▸ i.isLt
  have hj : j.val = 0 := Nat.lt_one_iff.mp (counts.1 ▸ j.isLt)
  change ((([[1, 1, 1]] : List (List F))[j.val]?).bind
    (fun row => row[i.val]?)).getD 0 = 1
  rw [hj]
  interval_cases h : i.val <;> rfl

private theorem inner_middle_res : res (input inner) (input middle) 0 = some 0 := by
  rw [res, inner_middle_rows, Option.map_some]
  congr 1
  ext i
  exact Fin.elim0 (Fin.cast counts.2.2 i)

private theorem middle_outer : Ω 1 middle ≤ Ω 1 outer := by
  intro x hx
  have h : (0 : ℝ) < x ∧ x < 2 := by simpa [middle] using (mem_Ω.mp hx)
  exact mem_Ω.mpr (by simpa [outer] using And.intro (show (-1 : ℝ) < x by linarith) h.2)

private theorem inner_middle : Ω 1 inner ≤ Ω 1 middle := by
  intro x hx
  have h : (1 : ℝ) < x ∧ x < 2 := by simpa [inner] using (mem_Ω.mp hx)
  exact mem_Ω.mpr (by simpa [middle] using And.intro (show (0 : ℝ) < x by linarith) h.2)

private theorem inner_outer_res : res (input inner) (input outer) 0 =
    some ((0 : Matrix (B (input inner) 0) (B (input middle) 0) F) * ones) :=
  res_comp (input inner) (input middle) (input outer) 0
    (nested_vertexMapInput arms axis 1 zero_lt_one inner_middle)
    (nested_vertexMapInput arms axis 1 zero_lt_one middle_outer)
    inner_middle_res middle_outer_res

private theorem ones_mulVec : ones.mulVec 1 = 1 := by
  funext i
  change ∑ j, ones i j * 1 = 1
  rw [Fintype.sum_equiv (finCongr counts.1) (g := fun _ => (1 : F))]
  · simp
  · intro j
    simp [ones]

noncomputable section

attribute [local instance] HasDerivedCategory.standard

private abbrev C (W : Win) := coord arms axis 1 zero_lt_one W 0

private abbrev R {W U : Win} (i : Ω 1 W ≤ Ω 1 U) :=
  (Plus.homologyFunctor (ModuleCat.{0} F) 0).map
    ((derivedSectionsRestr F i).app (imagePlus F arms axis 1))

private def oneClass := (C outer).inv 1

example :
    (C middle).hom (R middle_outer oneClass) = 1 ∧
      (C inner).hom (R inner_middle (R middle_outer oneClass)) = 0 ∧
      (C inner).hom (R (inner_middle.trans middle_outer) oneClass) = 0 := by
  have hOne : (C outer).hom oneClass = 1 := Iso.inv_hom_id_apply (C outer) 1
  have hMid := ConcreteCategory.congr_hom
    (coords_res arms axis 1 zero_lt_one middle_outer 0 middle_outer_res) oneClass
  change (C middle).hom (R middle_outer oneClass) = ones.mulVec ((C outer).hom oneClass) at hMid
  rw [hOne, ones_mulVec] at hMid
  have hInner := ConcreteCategory.congr_hom
    (coords_res arms axis 1 zero_lt_one inner_middle 0 inner_middle_res) (R middle_outer oneClass)
  change (C inner).hom (R inner_middle (R middle_outer oneClass)) =
    (0 : Matrix (B (input inner) 0) (B (input middle) 0) F).mulVec
      ((C middle).hom (R middle_outer oneClass)) at hInner
  rw [hMid, Matrix.zero_mulVec] at hInner
  have hComp := ConcreteCategory.congr_hom
    (coords_res arms axis 1 zero_lt_one (inner_middle.trans middle_outer) 0
      inner_outer_res) oneClass
  change (C inner).hom (R (inner_middle.trans middle_outer) oneClass) =
    ((0 : Matrix (B (input inner) 0) (B (input middle) 0) F) * ones).mulVec
      ((C outer).hom oneClass) at hComp
  have hPasted := ConcreteCategory.congr_hom
    (coords_res_comp arms axis 1 zero_lt_one inner_middle middle_outer 0
      inner_middle_res middle_outer_res) oneClass
  change (C inner).hom (R inner_middle (R middle_outer oneClass)) =
    ((0 : Matrix (B (input inner) 0) (B (input middle) 0) F) * ones).mulVec
      ((C outer).hom oneClass) at hPasted
  exact ⟨hMid, hInner, hComp.trans (hPasted.symm.trans hInner)⟩

end

end TDA.Sheaf.RationalPLNerve.CoordinatesExamples
