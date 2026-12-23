import TDA.Persistence.MatrixPresentationContinuity
import TDA.Persistence.MatrixPresentationEssentialCountRelationMap
import TDA.Persistence.MatrixPresentationSliceEssentialExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationTieSplitExamples

open scoped NNReal ENNReal

/-- A two-generator matrix with both source grades tied and no relations. -/
abbrev tiedSourceMatrix : MatrixPresentation ℚ ℝ 2 0 where
  generatorGrade _ := 0
  relationGrade i := Fin.elim0 i
  coefficients i _ := Fin.elim0 i
  support := by
    intro i
    exact Fin.elim0 i

/-- The first real height assignment keeps both generators at zero. -/
abbrev zeroGeneratorHeights : Fin 2 → ℝ := fun _ => 0

/-- The second assignment separates the generators that shared a source grade. -/
abbrev splitGeneratorHeights : Fin 2 → ℝ := fun j => (j.val : ℝ)

/-- The two actual one-dimensional matrix regradings with empty relation carriers. -/
abbrev zeroRegradedMatrix : MatrixPresentation ℚ ℝ 2 0 :=
  tiedSourceMatrix.regradeLabels zeroGeneratorHeights Fin.elim0 (by
    intro i
    exact Fin.elim0 i)

abbrev splitRegradedMatrix : MatrixPresentation ℚ ℝ 2 0 :=
  tiedSourceMatrix.regradeLabels splitGeneratorHeights Fin.elim0 (by
    intro i
    exact Fin.elim0 i)

example : tiedSourceMatrix.generatorGrade (0 : Fin 2) =
    tiedSourceMatrix.generatorGrade (1 : Fin 2) := rfl

example : splitGeneratorHeights (0 : Fin 2) = 0 := by
  norm_num [splitGeneratorHeights]

example : splitGeneratorHeights (1 : Fin 2) = 1 := by
  norm_num [splitGeneratorHeights]

/-- Splitting tied source grades by at most one gives actual barcodes at
bottleneck distance at most one. -/
theorem tiedSourceSplit_bottleneck_le_one :
    bottleneck zeroRegradedMatrix.ordinaryBarcode
      splitRegradedMatrix.ordinaryBarcode ≤ (1 : ℝ≥0∞) := by
  have h := tiedSourceMatrix.regrade_continuity
    zeroGeneratorHeights splitGeneratorHeights Fin.elim0 Fin.elim0
    (by intro i; exact Fin.elim0 i)
    (by intro i; exact Fin.elim0 i)
    1
    (by
      intro j
      fin_cases j <;> norm_num [zeroGeneratorHeights, splitGeneratorHeights])
    (by intro i; exact Fin.elim0 i)
  simpa [zeroRegradedMatrix, splitRegradedMatrix,
    MatrixPresentation.regradeLabels] using h.property

private theorem splitRegradedMatrix_fiber_finrank_one :
    Module.finrank ℚ (splitRegradedMatrix.toPresentation.presented.obj 0) = 1 := by
  classical
  let X := splitRegradedMatrix
  let J := {j : X.generators.Carrier // X.generators.grade j ≤ (0 : ℝ)}
  let e : J ≃ Fin 1 := {
    toFun := fun _ => 0
    invFun := fun _ => ⟨(0 : Fin 2), by norm_num [X, splitRegradedMatrix,
      MatrixPresentation.regradeLabels, tiedSourceMatrix, splitGeneratorHeights]⟩
    left_inv := by
      intro j
      have hjreal : (j.1.val : ℝ) ≤ 0 := by
        simpa [X, splitRegradedMatrix, MatrixPresentation.regradeLabels,
          tiedSourceMatrix, splitGeneratorHeights] using j.2
      have hjnat : j.1.val ≤ 0 := by exact_mod_cast hjreal
      have hjval : j.1.val = 0 := Nat.eq_zero_of_le_zero hjnat
      apply Subtype.ext
      apply Fin.ext
      simpa using hjval.symm
    right_inv := by
      intro i
      fin_cases i
      rfl
  }
  letI : Fintype J := Fintype.ofEquiv (Fin 1) e.symm
  have hJ : Fintype.card J = 1 := by
    exact (Fintype.card_congr e).trans (by simp)
  have hgen : Module.finrank ℚ ((GradedFree.module (R := ℚ) X.generators).obj 0) = 1 := by
    change Module.finrank ℚ (GradedFree.fiber (R := ℚ) X.generators 0) = 1
    calc
      _ = Module.finrank ℚ (J →₀ ℚ) :=
        (GradedFree.fiberEquiv (R := ℚ) X.generators 0).finrank_eq
      _ = Module.finrank ℚ (J → ℚ) :=
        (Finsupp.linearEquivFunOnFinite ℚ ℚ J).finrank_eq
      _ = Fintype.card J := by simp
      _ = 1 := hJ
  letI : FiniteDimensional ℚ (J → ℚ) := inferInstance
  letI : FiniteDimensional ℚ (J →₀ ℚ) :=
    (Finsupp.linearEquivFunOnFinite ℚ ℚ J).symm.finiteDimensional
  letI : FiniteDimensional ℚ ((GradedFree.module (R := ℚ) X.generators).obj 0) := by
    change FiniteDimensional ℚ (GradedFree.fiber (R := ℚ) X.generators 0)
    exact (GradedFree.fiberEquiv (R := ℚ) X.generators 0).symm.finiteDimensional
  have hrel : Subsingleton ((GradedFree.module (R := ℚ) X.relations).obj 0) := by
    change Subsingleton (GradedFree.fiber (R := ℚ) X.relations 0)
    unfold GradedFree.fiber
    have hempty : {i : X.relations.Carrier | X.relations.grade i ≤ 0} = ∅ := by
      ext i
      exact Fin.elim0 i
    rw [hempty, Finsupp.supported_empty]
    infer_instance
  let F := MatrixPresentation.Internal.relationMapAt X 0
  have hF : F = 0 := by
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx]
    simp [F]
  have hquot : Module.finrank ℚ
      (((GradedFree.module (R := ℚ) X.generators).obj 0) ⧸ LinearMap.range F) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range F)
    have hbot : Module.finrank ℚ (LinearMap.range F) = 0 := by
      rw [hF, LinearMap.range_zero]
      simp
    rw [hbot] at hq
    omega
  calc
    Module.finrank ℚ (X.toPresentation.presented.obj 0) =
        Module.finrank ℚ
          (((GradedFree.module (R := ℚ) X.generators).obj 0) ⧸ LinearMap.range F) :=
      (X.toPresentation.fiberIsoRangeQuotient 0).toLinearEquiv.finrank_eq
    _ = 1 := hquot

private theorem essentialPart_card_eq_of_all_top
    (s : Multiset (ℝ × WithTop ℝ)) (h : ∀ z ∈ s, z.2 = ⊤) :
    (essentialPart s).card = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [essentialPart]
  | @cons z s ih =>
      have hz := h z (by simp)
      have hs : ∀ y ∈ s, y.2 = ⊤ := fun y hy => h y (by simp [hy])
      have hpart : essentialPart (z ::ₘ s) = z.1 ::ₘ essentialPart s := by
        simp [essentialPart, hz]
      rw [hpart, Multiset.card_cons, ih hs, Multiset.card_cons]

/-- The two-point split attains the continuity bound: its actual bottleneck is exactly one. -/
private theorem tiedSourceSplit_bottleneck_eq_one :
    bottleneck zeroRegradedMatrix.ordinaryBarcode
      splitRegradedMatrix.ordinaryBarcode = 1 := by
  apply le_antisymm
  · exact tiedSourceSplit_bottleneck_le_one
  · let X := zeroRegradedMatrix
    let Y := splitRegradedMatrix
    let D := Y.ordinaryBarcode
    have htop (z : ℝ × WithTop ℝ) (hz : z ∈ D.points) : z.2 = ⊤ := by
      obtain ⟨_, hd⟩ := Y.ordinaryBarcode_endpoint_labels z hz
      rcases hd with h | ⟨i, _⟩
      · exact h
      · exact Fin.elim0 i
    have hessCard : (essentialPart D.points).card = 2 := by
      rw [Y.ordinaryBarcode_essential_count]
      change Module.finrank ℚ
        MatrixPresentationSliceEssentialExamples.repeatedGeneratorPresentation.coefficientCokernel
          = 2
      exact MatrixPresentationSliceEssentialExamples.repeatedGenerator_coefficientCokernel_finrank
    have hcount : D.points.countP
        (fun z => z.1 ≤ 0 ∧ (0 : WithTop ℝ) < z.2) = 1 := by
      calc
        _ = rankOfStructureMap (RealBarcode.realize (k := ℚ) D)
            (le_rfl : (0 : ℝ) ≤ 0) := by
          symm
          exact RealBarcode.rank_realize (k := ℚ) D 0 0 le_rfl
        _ = rankOfStructureMap Y.toPresentation.presented le_rfl :=
          rankOfStructureMap_iso le_rfl Y.ordinaryBarcode_realizationIso.symm
        _ = Module.finrank ℚ (Y.toPresentation.presented.obj 0) := by
          unfold rankOfStructureMap
          rw [structureMapLinear_self, LinearMap.range_id, finrank_top]
        _ = 1 := by simpa [Y] using splitRegradedMatrix_fiber_finrank_one
    have htarget : ∃ b ∈ essentialPart D.points, b = 1 := by
      by_contra hnone
      have hb0 (z : ℝ × WithTop ℝ) (hz : z ∈ D.points) : z.1 = 0 := by
        obtain ⟨j, hj⟩ := (Y.ordinaryBarcode_endpoint_labels z hz).1
        fin_cases j
        · change z.1 = Y.generatorGrade 0 at hj
          simpa [Y, zeroRegradedMatrix, MatrixPresentation.regradeLabels,
            tiedSourceMatrix, splitGeneratorHeights] using hj
        · have hmem : z.1 ∈ essentialPart D.points := by
            apply (Multiset.mem_filterMap _ _).mpr
            exact ⟨z, hz, by simp [htop z hz]⟩
          have hne : z.1 ≠ 1 := by
            intro hEq
            apply hnone
            exact ⟨z.1, hmem, hEq⟩
          have hbirth : z.1 = 1 := by
            change z.1 = Y.generatorGrade 1 at hj
            simpa [Y, zeroRegradedMatrix, MatrixPresentation.regradeLabels,
              tiedSourceMatrix, splitGeneratorHeights] using hj
          exact (hne hbirth).elim
      have hall : ∀ z ∈ D.points, z.1 ≤ 0 ∧ (0 : WithTop ℝ) < z.2 := by
        intro z hz
        rw [hb0 z hz]
        exact ⟨by norm_num, by simp [htop z hz]⟩
      rw [Multiset.countP_eq_card.mpr hall] at hcount
      have hcard : (essentialPart D.points).card = D.points.card :=
        essentialPart_card_eq_of_all_top D.points htop
      rw [← hcard] at hcount
      omega
    obtain ⟨_, hb, rfl⟩ := htarget
    have hwcount : 0 < (essentialPart D.points).count 1 :=
      Multiset.count_pos.mpr hb
    let w : D.essentialOccurrences := ⟨1, ⟨0, hwcount⟩⟩
    have hsourceBirth (e : X.ordinaryBarcode.essentialOccurrences) : e.1 = 0 := by
      have hemem : e.1 ∈ essentialPart X.ordinaryBarcode.points :=
        Multiset.count_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) e.2.isLt)
      rcases (Multiset.mem_filterMap _ _).mp hemem with ⟨z, hz, hfilter⟩
      have hval : z.1 = e.1 := by
        cases hdeath : z.2 with
        | top => simpa [essentialPart, hdeath] using hfilter
        | coe d => simp [essentialPart, hdeath] at hfilter
      obtain ⟨j, hj⟩ := (X.ordinaryBarcode_endpoint_labels z hz).1
      fin_cases j
      · rw [← hval, hj]
        norm_num [X, zeroRegradedMatrix, MatrixPresentation.regradeLabels,
          tiedSourceMatrix, zeroGeneratorHeights]
      · rw [← hval, hj]
        norm_num [X, zeroRegradedMatrix, MatrixPresentation.regradeLabels,
          tiedSourceMatrix, zeroGeneratorHeights]
    unfold bottleneck presentationBottleneck
    apply le_iInf
    intro M
    obtain ⟨e, he⟩ := M.essential.surjective w
    have hcost := OccurrenceMatching.essential_le_cost M
      (fun i : X.ordinaryBarcode.finiteOccurrences => i.1)
      (fun i : D.finiteOccurrences => i.1)
      (fun i : X.ordinaryBarcode.essentialOccurrences => i.1)
      (fun i : D.essentialOccurrences => i.1) e
    calc
      (1 : ℝ≥0∞) = essentialPairCost e.1 (M.essential e).1 := by
        rw [hsourceBirth e, he]
        norm_num [w, essentialPairCost]
      _ ≤ M.cost (fun i => i.1) (fun i => i.1) (fun i => i.1) (fun i => i.1) := hcost

end TDA.Persistence.MatrixPresentationTieSplitExamples
