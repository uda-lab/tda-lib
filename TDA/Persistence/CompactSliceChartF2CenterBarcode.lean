import TDA.Persistence.CompactSliceChartF2CenterFiber
import TDA.Persistence.MatrixPresentationIntervalExamples
import TDA.Persistence.MatrixPresentationEndpointSupport
import TDA.Persistence.MatrixPresentationEssentialCountDiagram
import TDA.Persistence.RealBarcodeRankUniqueness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open CategoryTheory
open scoped Classical

/-- The center regrading of the shared-relation presentation has one interval
from zero to one half. -/
theorem f2SharedRelation_centerBarcode :
    f2CenterPresentation.ordinaryBarcode = f2CenterIntervalDiagram := by
  let X := f2CenterPresentation
  let B := X.ordinaryBarcode
  have hbirth (z : ℝ × WithTop ℝ) (hz : z ∈ B.points) : z.1 = 0 := by
    obtain ⟨⟨j, hj⟩, _⟩ := X.ordinaryBarcode_endpoint_labels z hz
    fin_cases j
    have hgen : X.generatorGrade 0 = 0 := by
      change compactSliceHeight (fun _ : Fin 2 => (0 : ℝ)) (1 / 2) 0 = 0
      norm_num [compactSliceHeight]
    change z.1 = X.generatorGrade 0 at hj
    rw [hgen] at hj
    exact hj
  have hrel0 : X.relationGrade 0 = (1 / 2 : ℝ) := by
    change compactSliceHeight (f2SharedRelationPresentation.relationGrade 0)
      (1 / 2) 0 = (1 / 2 : ℝ)
    norm_num [compactSliceHeight, f2SharedRelationPresentation]
  have hrel1 : X.relationGrade 1 = (1 / 2 : ℝ) := by
    change compactSliceHeight (f2SharedRelationPresentation.relationGrade 1)
      (1 / 2) 0 = (1 / 2 : ℝ)
    norm_num [compactSliceHeight, f2SharedRelationPresentation]
  have hdeath (z : ℝ × WithTop ℝ) (hz : z ∈ B.points) :
      z.2 = ((1 / 2 : ℝ) : WithTop ℝ) := by
    obtain ⟨_, hdeath⟩ := X.ordinaryBarcode_endpoint_labels z hz
    rcases hdeath with htop | ⟨i, hi⟩
    · have hess : (essentialPart B.points).card = 0 := by
        rw [X.ordinaryBarcode_essential_count]
        change Module.finrank (ZMod 2)
          f2SharedRelationPresentation.coefficientCokernel = 0
        exact f2SharedRelation_coefficientCokernel_finrank
      have hmem : z.1 ∈ essentialPart B.points := by
        apply (Multiset.mem_filterMap _ _).mpr
        exact ⟨z, hz, by simp [htop]⟩
      have hzero : essentialPart B.points = 0 := Multiset.card_eq_zero.mp hess
      rw [hzero] at hmem
      simp at hmem
    · fin_cases i
      · change z.2 = (X.relationGrade 0 : WithTop ℝ) at hi
        rw [hrel0] at hi
        exact hi
      · change z.2 = (X.relationGrade 1 : WithTop ℝ) at hi
        rw [hrel1] at hi
        exact hi
  have hpoint (z : ℝ × WithTop ℝ) (hz : z ∈ B.points) :
      z = (0, ((1 / 2 : ℝ) : WithTop ℝ)) :=
    Prod.ext (hbirth z hz) (hdeath z hz)
  have hcount : B.points.card = 1 := by
    have hcount' : B.points.countP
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
        _ = 1 := by simpa [X] using f2SharedRelation_centerFiberFinrank
    have hall : ∀ z ∈ B.points, z.1 ≤ 0 ∧ (0 : WithTop ℝ) < z.2 := by
      intro z hz
      rw [hpoint z hz]
      norm_num
    rw [Multiset.countP_eq_card.mpr hall] at hcount'
    exact hcount'
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hcount
  have hwmem : w ∈ B.points := by rw [hw]; simp
  have hwval : w = (0, ((1 / 2 : ℝ) : WithTop ℝ)) := hpoint w hwmem
  have hpoints : B.points = {(0, ((1 / 2 : ℝ) : WithTop ℝ))} := by
    rw [hw, hwval]
  apply Diagram.ext
  simpa [f2CenterIntervalDiagram, B] using hpoints

end TDA.Persistence
