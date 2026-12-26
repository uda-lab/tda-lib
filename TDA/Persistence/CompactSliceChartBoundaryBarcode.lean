import TDA.Persistence.CompactSliceChartBoundaryFiber
import TDA.Persistence.MatrixPresentationEndpointSupport
import TDA.Persistence.MatrixPresentationEssentialCountDiagram
import TDA.Persistence.RankSignedBarcodeOneDimensional
import TDA.Persistence.RealBarcodeRankUniqueness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open scoped Classical

private theorem boundaryDeletion_axisBarcode
    (X : MatrixPresentation (ZMod 2) ℝ 1 1)
    (hgen : ∀ j, X.generatorGrade j = 0)
    (hrel : X.relationGrade 0 = 2)
    (hfiber : Module.finrank (ZMod 2) (X.toPresentation.presented.obj 0) = 1)
    (hcoker : Module.finrank (ZMod 2) X.coefficientCokernel = 0) :
    X.ordinaryBarcode = boundaryDeletionIntervalDiagram := by
  let B := X.ordinaryBarcode
  have hcount : B.points.countP
      (fun z => z.1 ≤ 0 ∧ (0 : WithTop ℝ) < z.2) = 1 := by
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
      _ = 1 := hfiber
  have hbirth (z : ℝ × WithTop ℝ) (hz : z ∈ B.points) : z.1 = 0 := by
    obtain ⟨⟨j, hj⟩, _⟩ := X.ordinaryBarcode_endpoint_labels z hz
    fin_cases j
    change z.1 = X.generatorGrade 0 at hj
    rw [hgen 0] at hj
    exact hj
  have hdeath (z : ℝ × WithTop ℝ) (hz : z ∈ B.points) :
      z.2 = ((2 : ℝ) : WithTop ℝ) := by
    obtain ⟨_, hdeath⟩ := X.ordinaryBarcode_endpoint_labels z hz
    rcases hdeath with htop | ⟨i, hi⟩
    · have hess : (essentialPart B.points).card = 0 := by
        rw [X.ordinaryBarcode_essential_count]
        exact hcoker
      have hmem : z.1 ∈ essentialPart B.points := by
        apply (Multiset.mem_filterMap _ _).mpr
        exact ⟨z, hz, by simp [htop]⟩
      have hempty : essentialPart B.points = 0 := Multiset.card_eq_zero.mp hess
      rw [hempty] at hmem
      simp at hmem
    · have hi0 : i = 0 := Fin.eq_zero i
      rw [hi0, hrel] at hi
      exact hi
  have hpoint (z : ℝ × WithTop ℝ) (hz : z ∈ B.points) :
      z = (0, ((2 : ℝ) : WithTop ℝ)) :=
    Prod.ext (hbirth z hz) (hdeath z hz)
  have hcard : B.points.card = 1 := by
    have hall : ∀ z ∈ B.points, z.1 ≤ 0 ∧ (0 : WithTop ℝ) < z.2 := by
      intro z hz
      rw [hpoint z hz]
      norm_num
    rw [Multiset.countP_eq_card.mpr hall] at hcount
    exact hcount
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hcard
  have hwmem : w ∈ B.points := by rw [hw]; simp
  have hwval : w = (0, ((2 : ℝ) : WithTop ℝ)) := hpoint w hwmem
  have hpoints : B.points = {(0, ((2 : ℝ) : WithTop ℝ))} := by
    rw [hw, hwval]
  apply Diagram.ext
  rw [hpoints]
  simp [boundaryDeletionIntervalDiagram, B, orderedQ, Multiset.filter_singleton]

/-- The left-axis regrading of the deletion fixture has interval barcode `[0,2)`. -/
theorem boundaryDeletion_leftAxisBarcode :
    boundaryDeletionLeftPresentation.ordinaryBarcode = boundaryDeletionIntervalDiagram := by
  apply boundaryDeletion_axisBarcode
  · intro j
    fin_cases j
    change compactSliceHeight (boundaryDeletionPresentation.generatorGrade 0) 0 0 = 0
    norm_num [compactSliceHeight, boundaryDeletionPresentation]
  · change compactSliceHeight (boundaryDeletionPresentation.relationGrade 0) 0 0 = 2
    norm_num [compactSliceHeight, boundaryDeletionPresentation]
  · exact boundaryDeletion_leftAxisFiber_finrank_one
  · change Module.finrank (ZMod 2)
      boundaryDeletionPresentation.coefficientCokernel = 0
    exact boundaryDeletion_coefficientCokernel_finrank

/-- The right-axis regrading of the swapped deletion fixture has barcode `[0,2)`. -/
theorem boundaryDeletion_rightAxisBarcode :
    boundaryDeletionRightPresentation.ordinaryBarcode = boundaryDeletionIntervalDiagram := by
  apply boundaryDeletion_axisBarcode
  · intro j
    fin_cases j
    change compactSliceHeight (boundaryDeletionSwappedPresentation.generatorGrade 0) 1 0 = 0
    norm_num [compactSliceHeight, boundaryDeletionSwappedPresentation]
  · change compactSliceHeight (boundaryDeletionSwappedPresentation.relationGrade 0) 1 0 = 2
    norm_num [compactSliceHeight, boundaryDeletionSwappedPresentation]
  · exact boundaryDeletion_rightAxisFiber_finrank_one
  · change Module.finrank (ZMod 2)
      boundaryDeletionSwappedPresentation.coefficientCokernel = 0
    exact boundaryDeletionSwapped_coefficientCokernel_finrank

end TDA.Persistence
