import TDA.Persistence.CompactSliceChartF2AxisFiber
import TDA.Persistence.MatrixPresentationEndpointSupport
import TDA.Persistence.MatrixPresentationEssentialCountDiagram
import TDA.Persistence.RankSignedBarcodeOneDimensional
import TDA.Persistence.RealBarcodeRankUniqueness
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace TDA.Persistence

open scoped Classical

private theorem f2SharedRelation_axisBarcode_empty
    (X : MatrixPresentation (ZMod 2) ℝ 1 2)
    (hgen : ∀ j, X.generatorGrade j = 0)
    (hfiber : Module.finrank (ZMod 2) (X.toPresentation.presented.obj 0) = 0)
    (hcoker : Module.finrank (ZMod 2) X.coefficientCokernel = 0) :
    X.ordinaryBarcode = Diagram.empty := by
  let B := X.ordinaryBarcode
  have hcount : B.points.countP
      (fun z => z.1 ≤ 0 ∧ (0 : WithTop ℝ) < z.2) = 0 := by
    calc
      _ = rankOfStructureMap (RealBarcode.realize (k := ZMod 2) B)
          (le_rfl : (0 : ℝ) ≤ 0) := by
        symm
        exact RealBarcode.rank_realize (k := ZMod 2) B 0 0 le_rfl
      _ = rankOfStructureMap X.toPresentation.presented le_rfl :=
        rankOfStructureMap_iso le_rfl X.ordinaryBarcode_realizationIso.symm
      _ = Module.finrank (ZMod 2) (X.toPresentation.presented.obj 0) := by
        unfold rankOfStructureMap
        rw [structureMapLinear_self, LinearMap.range_id, finrank_top]
      _ = 0 := hfiber
  apply Diagram.ext
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨⟨j, hj⟩, hdeath⟩ := X.ordinaryBarcode_endpoint_labels z hz
  have hbirth : z.1 = 0 := by
    fin_cases j
    change z.1 = X.generatorGrade 0 at hj
    rw [hgen 0] at hj
    exact hj
  rcases hdeath with htop | ⟨i, _⟩
  · have hess : (essentialPart B.points).card = 0 := by
      rw [X.ordinaryBarcode_essential_count]
      exact hcoker
    have hmem : z.1 ∈ essentialPart B.points := by
      apply (Multiset.mem_filterMap _ _).mpr
      exact ⟨z, hz, by simp [htop]⟩
    have hempty : essentialPart B.points = 0 := Multiset.card_eq_zero.mp hess
    rw [hempty] at hmem
    simp at hmem
  · have hpositive :=
      finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
        X.toPresentation.presented X.finitelyPresented_fromReal z hz
    have hcover : z.1 ≤ 0 ∧ (0 : WithTop ℝ) < z.2 := by
      constructor
      · rw [hbirth]
      · simpa [hbirth] using hpositive
    have hpos : 0 < B.points.countP
        (fun w : ℝ × WithTop ℝ => w.1 ≤ 0 ∧ (0 : WithTop ℝ) < w.2) :=
      Multiset.countP_pos_of_mem (p := fun w : ℝ × WithTop ℝ =>
        w.1 ≤ 0 ∧ (0 : WithTop ℝ) < w.2) hz hcover
    rw [hcount] at hpos
    norm_num at hpos

/-- The left-axis regrading of the shared-relation fixture has empty barcode. -/
theorem f2SharedRelation_leftAxisBarcode_empty :
    f2SharedRelation_leftAxisPresentation.ordinaryBarcode = Diagram.empty := by
  apply f2SharedRelation_axisBarcode_empty
  · intro j
    fin_cases j
    change compactSliceHeight (f2SharedRelationPresentation.generatorGrade 0) 0 0 = 0
    norm_num [compactSliceHeight, f2SharedRelationPresentation]
  · exact f2SharedRelation_leftAxisFiber_finrank_zero
  · change Module.finrank (ZMod 2)
      f2SharedRelationPresentation.coefficientCokernel = 0
    exact f2SharedRelation_coefficientCokernel_finrank

/-- The right-axis regrading of the shared-relation fixture has empty barcode. -/
theorem f2SharedRelation_rightAxisBarcode_empty :
    f2SharedRelation_rightAxisPresentation.ordinaryBarcode = Diagram.empty := by
  apply f2SharedRelation_axisBarcode_empty
  · intro j
    fin_cases j
    change compactSliceHeight (f2SharedRelationPresentation.generatorGrade 0) 1 0 = 0
    norm_num [compactSliceHeight, f2SharedRelationPresentation]
  · exact f2SharedRelation_rightAxisFiber_finrank_zero
  · change Module.finrank (ZMod 2)
      f2SharedRelationPresentation.coefficientCokernel = 0
    exact f2SharedRelation_coefficientCokernel_finrank

end TDA.Persistence
