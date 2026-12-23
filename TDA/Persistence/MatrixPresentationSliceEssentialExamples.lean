import TDA.Persistence.MatrixPresentationEssentialCountSlice
import TDA.Persistence.MatrixPresentationEndpointSupport
import TDA.Persistence.DiagramLaws

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationSliceEssentialExamples

open TDA.Persistence
open scoped ENNReal

private theorem multiset_eq_replicate_of_forall_eq {α : Type*}
    (s : Multiset α) (a : α) (h : ∀ x ∈ s, x = a) :
    s = Multiset.replicate s.card a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
      have hx : x = a := h x (by simp)
      have hs : ∀ y ∈ s, y = a := fun y hy => h y (by simp [hy])
      subst x
      calc
        a ::ₘ s = a ::ₘ Multiset.replicate s.card a :=
          congrArg (Multiset.cons a) (ih hs)
        _ = Multiset.replicate (s.card + 1) a := by
          rw [Multiset.replicate_succ]
        _ = Multiset.replicate (a ::ₘ s).card a := by simp

private theorem essentialPart_card_eq_of_all_top
    (s : Multiset (ℝ × WithTop ℝ))
    (h : ∀ z ∈ s, z.2 = ⊤) :
    (essentialPart s).card = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [essentialPart]
  | @cons z s ih =>
      have hz := h z (by simp)
      have hs : ∀ y ∈ s, y.2 = ⊤ := fun y hy => h y (by simp [hy])
      have hpart : essentialPart (z ::ₘ s) = z.1 ::ₘ essentialPart s := by
        simp [essentialPart, hz]
      rw [hpart, Multiset.card_cons, ih hs, Multiset.card_cons]

private theorem slice_points_eq_replicate
    {g r : ℕ} (X : MatrixPresentation ℚ (Fin 2 → ℝ) g r)
    (L : PositiveAffineLine 2) (b : ℝ) (n : ℕ)
    (hpoint : ∀ z ∈
      (X.regrade L.entranceOrderHom L.entranceOrderHom.monotone).ordinaryBarcode.points,
      z = (b, ⊤))
    (hcoker : Module.finrank ℚ X.coefficientCokernel = n) :
    (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented).points =
      Multiset.replicate n (b, ⊤) := by
  let Y := X.regrade L.entranceOrderHom L.entranceOrderHom.monotone
  have htop : ∀ z ∈ Y.ordinaryBarcode.points, z.2 = ⊤ := by
    intro z hz
    rw [hpoint z hz]
  have hcard : Y.ordinaryBarcode.points.card = n := by
    calc
      Y.ordinaryBarcode.points.card =
          (essentialPart Y.ordinaryBarcode.points).card :=
        (essentialPart_card_eq_of_all_top _ htop).symm
      _ = Module.finrank ℚ Y.coefficientCokernel :=
        Y.ordinaryBarcode_essential_count
      _ = n := by
        change Module.finrank ℚ X.coefficientCokernel = n
        exact hcoker
  have hrep := multiset_eq_replicate_of_forall_eq
    Y.ordinaryBarcode.points (b, ⊤) hpoint
  rw [L.ordinarySliceBarcode_eq_matrixRegradeBarcode X]
  change Y.ordinaryBarcode.points = Multiset.replicate n (b, ⊤)
  rw [hrep]
  exact congrArg (fun m : ℕ => Multiset.replicate m (b, ⊤)) hcard

private def zeroGrade : Fin 2 → ℝ := fun _ => 0

/-- One generator and one zero relation, both born at the same grade. -/
abbrev zeroMatrixPresentation : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1 where
  generatorGrade _ := zeroGrade
  relationGrade _ := zeroGrade
  coefficients _ _ := 0
  support := by
    intro i j h
    exact (h rfl).elim

/-- The empty presentation. -/
abbrev emptyMatrixPresentation : MatrixPresentation ℚ (Fin 2 → ℝ) 0 0 where
  generatorGrade := Fin.elim0
  relationGrade := Fin.elim0
  coefficients := Fin.elim0
  support := by
    intro i
    exact Fin.elim0 i

/-- Two coincident generators and no relations. -/
abbrev repeatedGeneratorPresentation : MatrixPresentation ℚ (Fin 2 → ℝ) 2 0 where
  generatorGrade _ := zeroGrade
  relationGrade := Fin.elim0
  coefficients := Fin.elim0
  support := by
    intro i
    exact Fin.elim0 i

/-- One generator and no relations, with the same coefficient-cokernel dimension
as the one-generator zero-relation presentation. -/
abbrev singleGeneratorPresentation : MatrixPresentation ℚ (Fin 2 → ℝ) 1 0 where
  generatorGrade _ := zeroGrade
  relationGrade := Fin.elim0
  coefficients := Fin.elim0
  support := by
    intro i
    exact Fin.elim0 i

private theorem zeroMatrix_coefficientMap_eq_zero :
    zeroMatrixPresentation.coefficientMap = 0 := by
  change Matrix.toLin' zeroMatrixPresentation.coefficients.transpose = 0
  have htranspose : zeroMatrixPresentation.coefficients.transpose = 0 := by
    ext i j
    rfl
  rw [htranspose]
  simp

private theorem emptyMatrix_coefficientMap_eq_zero :
    emptyMatrixPresentation.coefficientMap = 0 := by
  apply LinearMap.ext
  intro x
  funext j
  change (Matrix.toLin' emptyMatrixPresentation.coefficients.transpose x) j = 0
  rw [Matrix.mulVecLin_apply]
  simp [Matrix.mulVec]

private theorem repeatedGenerator_coefficientMap_eq_zero :
    repeatedGeneratorPresentation.coefficientMap = 0 := by
  apply LinearMap.ext
  intro x
  funext j
  change (Matrix.toLin' repeatedGeneratorPresentation.coefficients.transpose x) j = 0
  rw [Matrix.mulVecLin_apply]
  simp [Matrix.mulVec]

private theorem singleGenerator_coefficientMap_eq_zero :
    singleGeneratorPresentation.coefficientMap = 0 := by
  ext x j
  simp [MatrixPresentation.coefficientMap, Matrix.mulVecLin_apply, Matrix.mulVec]

theorem zeroMatrix_coefficientCokernel_finrank :
    Module.finrank ℚ zeroMatrixPresentation.coefficientCokernel = 1 := by
  change Module.finrank ℚ
    ((Fin 1 → ℚ) ⧸ LinearMap.range zeroMatrixPresentation.coefficientMap) = 1
  rw [zeroMatrix_coefficientMap_eq_zero, LinearMap.range_zero]
  have h := Submodule.finrank_quotient_add_finrank
    (⊥ : Submodule ℚ (Fin 1 → ℚ))
  simpa [Module.finrank_pi_fintype] using h

theorem emptyMatrix_coefficientCokernel_finrank :
    Module.finrank ℚ emptyMatrixPresentation.coefficientCokernel = 0 := by
  change Module.finrank ℚ
    ((Fin 0 → ℚ) ⧸ LinearMap.range emptyMatrixPresentation.coefficientMap) = 0
  rw [emptyMatrix_coefficientMap_eq_zero, LinearMap.range_zero]
  have h := Submodule.finrank_quotient_add_finrank
    (⊥ : Submodule ℚ (Fin 0 → ℚ))
  simpa [Module.finrank_pi_fintype] using h

theorem repeatedGenerator_coefficientCokernel_finrank :
    Module.finrank ℚ repeatedGeneratorPresentation.coefficientCokernel = 2 := by
  change Module.finrank ℚ
    ((Fin 2 → ℚ) ⧸ LinearMap.range repeatedGeneratorPresentation.coefficientMap) = 2
  rw [repeatedGenerator_coefficientMap_eq_zero, LinearMap.range_zero]
  have h := Submodule.finrank_quotient_add_finrank
    (⊥ : Submodule ℚ (Fin 2 → ℚ))
  simpa [Module.finrank_pi_fintype] using h

theorem singleGenerator_coefficientCokernel_finrank :
    Module.finrank ℚ singleGeneratorPresentation.coefficientCokernel = 1 := by
  change Module.finrank ℚ
    ((Fin 1 → ℚ) ⧸ LinearMap.range singleGeneratorPresentation.coefficientMap) = 1
  rw [singleGenerator_coefficientMap_eq_zero, LinearMap.range_zero]
  have h := Submodule.finrank_quotient_add_finrank
    (⊥ : Submodule ℚ (Fin 1 → ℚ))
  simpa [Module.finrank_pi_fintype] using h

private theorem zeroMatrix_lineBarcode_point
    (L : PositiveAffineLine 2) (z : ℝ × WithTop ℝ)
    (hz : z ∈ (zeroMatrixPresentation.regrade L.entranceOrderHom
      L.entranceOrderHom.monotone).ordinaryBarcode.points) :
    z = (L.entrance zeroGrade, ⊤) := by
  let Y := zeroMatrixPresentation.regrade L.entranceOrderHom
    L.entranceOrderHom.monotone
  obtain ⟨⟨j, hj⟩, hdeath⟩ := Y.ordinaryBarcode_endpoint_labels z hz
  have hgen : Y.generatorGrade j = L.entrance zeroGrade := by
    simp [Y, MatrixPresentation.regrade, PositiveAffineLine.entranceOrderHom]
  have hrel (i : Fin 1) : Y.relationGrade i = L.entrance zeroGrade := by
    simp [Y, MatrixPresentation.regrade, PositiveAffineLine.entranceOrderHom]
  have hpositive :=
    finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
      Y.toPresentation.presented Y.finitelyPresented_fromReal
  have hstrict : z.1 < z.2 := hpositive z hz
  rcases hdeath with htop | ⟨i, hi⟩
  · apply Prod.ext
    · rw [hj, hgen]
    · exact htop
  · have hb : z.1 = L.entrance zeroGrade := by rw [hj, hgen]
    have hd : z.2 = (L.entrance zeroGrade : WithTop ℝ) := by
      rw [hi, hrel]
    have heq : z.1 = z.2 := by rw [hb, hd]
    exact False.elim ((ne_of_lt hstrict) heq)

private theorem repeatedGenerator_lineBarcode_point
    (L : PositiveAffineLine 2) (z : ℝ × WithTop ℝ)
    (hz : z ∈ (repeatedGeneratorPresentation.regrade L.entranceOrderHom
      L.entranceOrderHom.monotone).ordinaryBarcode.points) :
    z = (L.entrance zeroGrade, ⊤) := by
  let Y := repeatedGeneratorPresentation.regrade L.entranceOrderHom
    L.entranceOrderHom.monotone
  obtain ⟨⟨j, hj⟩, hdeath⟩ := Y.ordinaryBarcode_endpoint_labels z hz
  have hgen : Y.generatorGrade j = L.entrance zeroGrade := by
    simp [Y, MatrixPresentation.regrade, PositiveAffineLine.entranceOrderHom]
  rcases hdeath with htop | ⟨i, hi⟩
  · apply Prod.ext
    · rw [hj, hgen]
    · exact htop
  · exact (Fin.elim0 i)

/-- On every positive line the zero-matrix fixture has exactly one essential point, born at
the entrance of the origin (a multiset of multiplicity one). -/
theorem zeroMatrix_sliceBarcode_repeatedEssentialPoint
    (L : PositiveAffineLine 2) :
    (L.ordinarySliceBarcode zeroMatrixPresentation.toPresentation.presented
      zeroMatrixPresentation.finitelyPresented).points =
      Multiset.replicate 1 (L.entrance (fun _ => (0 : ℝ)), ⊤) := by
  refine slice_points_eq_replicate zeroMatrixPresentation L _ 1 ?_
    zeroMatrix_coefficientCokernel_finrank
  exact zeroMatrix_lineBarcode_point L

theorem emptyMatrix_sliceBarcode_points_empty (L : PositiveAffineLine 2) :
    (L.ordinarySliceBarcode emptyMatrixPresentation.toPresentation.presented
      emptyMatrixPresentation.finitelyPresented).points = 0 := by
  let Y := emptyMatrixPresentation.regrade L.entranceOrderHom
    L.entranceOrderHom.monotone
  rw [L.ordinarySliceBarcode_eq_matrixRegradeBarcode emptyMatrixPresentation]
  change Y.ordinaryBarcode.points = 0
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨j, _⟩ := (Y.ordinaryBarcode_endpoint_labels z hz).1
  exact Fin.elim0 j

theorem repeatedGenerator_sliceBarcode_repeatedEssentialPoints
    (L : PositiveAffineLine 2) :
    (L.ordinarySliceBarcode repeatedGeneratorPresentation.toPresentation.presented
      repeatedGeneratorPresentation.finitelyPresented).points =
      Multiset.replicate 2 (L.entrance (fun _ => (0 : ℝ)), ⊤) := by
  refine slice_points_eq_replicate repeatedGeneratorPresentation L _ 2 ?_
    repeatedGenerator_coefficientCokernel_finrank
  exact repeatedGenerator_lineBarcode_point L

theorem equalEssentialCounts_are_one (L : PositiveAffineLine 2) :
    (essentialPart (L.ordinarySliceBarcode zeroMatrixPresentation.toPresentation.presented
      zeroMatrixPresentation.finitelyPresented).points).card = 1 ∧
    (essentialPart (L.ordinarySliceBarcode singleGeneratorPresentation.toPresentation.presented
      singleGeneratorPresentation.finitelyPresented).points).card = 1 := by
  constructor
  · rw [L.ordinarySliceBarcode_essential_count,
      zeroMatrix_coefficientCokernel_finrank]
  · rw [L.ordinarySliceBarcode_essential_count,
      singleGenerator_coefficientCokernel_finrank]

theorem unequalEssentialCounts_force_top (L : PositiveAffineLine 2) :
    L.weightedSliceBottleneck
      emptyMatrixPresentation.toPresentation.presented
      zeroMatrixPresentation.toPresentation.presented
      emptyMatrixPresentation.finitelyPresented
      zeroMatrixPresentation.finitelyPresented = ⊤ := by
  apply PositiveAffineLine.weightedSliceBottleneck_eq_top_of_coefficientCokernel_finrank_ne
  rw [emptyMatrix_coefficientCokernel_finrank, zeroMatrix_coefficientCokernel_finrank]
  decide

end TDA.Persistence.MatrixPresentationSliceEssentialExamples
