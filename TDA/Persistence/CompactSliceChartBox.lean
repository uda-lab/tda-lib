import TDA.Persistence.CompactSliceChartContinuity
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Constructions

set_option autoImplicit false

universe u

namespace TDA.Persistence

open scoped ENNReal

variable {k : Type u} [Field k] {g r g' r' : ℕ}

private def compactSliceInterior : Set CompactSliceParameter :=
  {p | 0 < p.1 ∧ p.1 < 1}

private def compactSliceInteriorEquiv :
    Set.Ioo (0 : ℝ) 1 ≃ compactSliceInterior :=
  { toFun := fun p =>
      ⟨compactSliceParameterOfOpen p, by
        change 0 < (compactSliceParameterOfOpen p).1 ∧
          (compactSliceParameterOfOpen p).1 < 1
        exact p.2⟩
    invFun := fun p => ⟨p.1.1, p.2⟩
    left_inv := by intro p; rfl
    right_inv := by intro p; apply Subtype.ext; rfl }

private theorem compactSliceInterior_dense : Dense compactSliceInterior := by
  let ι : CompactSliceParameter → ℝ := Subtype.val
  have hι :=
    (isClosed_Icc : IsClosed (Set.Icc (0 : ℝ) 1)).isClosedEmbedding_subtypeVal
  have himage : ι '' compactSliceInterior = Set.Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hx
      exact ⟨compactSliceParameterOfOpen ⟨x, hx⟩, hx, rfl⟩
  have hclosure : Set.Icc (0 : ℝ) 1 = ι '' closure compactSliceInterior := by
    calc
      Set.Icc (0 : ℝ) 1 = closure (Set.Ioo (0 : ℝ) 1) :=
        (closure_Ioo (by norm_num)).symm
      _ = closure (ι '' compactSliceInterior) := by rw [himage]
      _ = ι '' closure compactSliceInterior :=
        hι.isClosedMap.closure_image_eq_of_continuous hι.continuous _
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_iff_forall.mpr
  intro p
  have hp : (p : ℝ) ∈ ι '' closure compactSliceInterior := by
    rw [← hclosure]
    exact p.2
  rcases hp with ⟨p', hp', hval⟩
  have hpp : p' = p := Subtype.ext hval
  simpa [hpp] using hp'

private theorem compactSliceShearBound_nonneg
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    0 ≤ compactSliceShearBound X Y := by
  have hX : 0 ≤ compactSlicePresentationGradeRadius X := by
    unfold compactSlicePresentationGradeRadius
    have hg : 0 ≤ Finset.univ.fold max 0 (fun j : Fin g =>
        max |X.generatorGrade j 0| |X.generatorGrade j 1|) :=
      (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
    exact le_trans hg (le_max_left _ _)
  have hY : 0 ≤ compactSlicePresentationGradeRadius Y := by
    unfold compactSlicePresentationGradeRadius
    have hg : 0 ≤ Finset.univ.fold max 0 (fun j : Fin g' =>
        max |Y.generatorGrade j 0| |Y.generatorGrade j 1|) :=
      (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
    exact le_trans hg (le_max_left _ _)
  have hR : 0 ≤ compactSliceGradeRadius X Y := by
    unfold compactSliceGradeRadius
    exact le_trans hX (le_max_left _ _)
  unfold compactSliceShearBound
  linarith

private theorem compactSliceChartValue_sup_shear
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (p : CompactSliceParameter) :
    (⨆ q : ℝ, compactSliceChartValue X Y p q) =
      ⨆ q : Set.Icc (-compactSliceShearBound X Y)
          (compactSliceShearBound X Y), compactSliceChartValue X Y p q.1 := by
  have hB := compactSliceShearBound_nonneg X Y
  have hmem (q : ℝ) : compactSliceClamp X Y q ∈
      Set.Icc (-compactSliceShearBound X Y) (compactSliceShearBound X Y) := by
    unfold compactSliceClamp
    constructor
    · exact le_max_left _ _
    · apply max_le
      · linarith [hB]
      · exact min_le_left _ _
  apply le_antisymm
  · apply iSup_le
    intro q
    rw [compactSliceChartValue_shear_clamp X Y p q]
    exact le_iSup (fun q : Set.Icc (-compactSliceShearBound X Y)
      (compactSliceShearBound X Y) => compactSliceChartValue X Y p q.1)
      ⟨compactSliceClamp X Y q, hmem q⟩
  · apply iSup_le
    intro q
    exact le_iSup (fun q : ℝ => compactSliceChartValue X Y p q) q.1

private def compactSliceBoxInteriorEquiv
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    (Set.Ioo (0 : ℝ) 1 ×
      Set.Icc (-compactSliceShearBound X Y) (compactSliceShearBound X Y)) ≃
      {x : CompactSliceParameter ×
        Set.Icc (-compactSliceShearBound X Y) (compactSliceShearBound X Y) |
        x ∈ compactSliceInterior ×ˢ Set.univ} := by
  let Q := Set.Icc (-compactSliceShearBound X Y) (compactSliceShearBound X Y)
  let S := compactSliceInterior
  exact
    { toFun := fun x =>
        ⟨(compactSliceParameterOfOpen x.1, x.2), by
          change (0 < (compactSliceParameterOfOpen x.1).1 ∧
            (compactSliceParameterOfOpen x.1).1 < 1) ∧ x.2 ∈ Set.univ
          constructor
          · constructor
            · exact x.1.2.1
            · exact x.1.2.2
          · exact Set.mem_univ _⟩
      invFun := fun x =>
        (⟨x.1.1.1, by
          have hx : x.1.1 ∈ S := x.2.1
          simpa [S, compactSliceInterior] using hx⟩, x.1.2)
      left_inv := by intro x; cases x; rfl
      right_inv := by
        intro x
        apply Subtype.ext
        rcases x with ⟨⟨p, q⟩, hx⟩
        rfl }

private theorem compactSliceChartValue_continuous_prod
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (h : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel)
    {Q : Type*} [TopologicalSpace Q] (q : Q → ℝ) (hq : Continuous q) :
    Continuous (fun x : CompactSliceParameter × Q =>
      compactSliceChartValue X Y x.1 (q x.2)) := by
  have hc := compactSliceChartValue_continuous_of_cokernel_finrank_eq X Y h
  have hmap : Continuous (fun x : CompactSliceParameter × Q =>
      (x.1, q x.2)) := by fun_prop
  change Continuous ((fun x : CompactSliceParameter × ℝ =>
    compactSliceChartValue X Y x.1 x.2) ∘
      (fun x : CompactSliceParameter × Q => (x.1, q x.2)))
  exact hc.comp hmap

/-- In the equal-essential-count case, the supremum over the closed compact
chart box equals sliceMatchingDistance for the presented modules. -/
theorem sliceMatchingDistance_eq_compactBox_sup
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (h : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) :
    sliceMatchingDistance X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented =
      ⨆ p : CompactSliceParameter, ⨆ q : Set.Icc
          (-compactSliceShearBound X Y) (compactSliceShearBound X Y),
        compactSliceChartValue X Y p q.1 := by
  rw [sliceMatchingDistance_eq_compactChart_open_sup X Y]
  let Q := Set.Icc (-compactSliceShearBound X Y)
    (compactSliceShearBound X Y)
  let S := compactSliceInterior
  let T : Set (CompactSliceParameter × Q) := S ×ˢ Set.univ
  let f : CompactSliceParameter × Q → ℝ≥0∞ :=
    fun x => compactSliceChartValue X Y x.1 x.2.1
  have hT : Dense T := compactSliceInterior_dense.prod dense_univ
  have hf : Continuous f := by
    exact compactSliceChartValue_continuous_prod X Y h Subtype.val
      continuous_subtype_val
  calc
    (⨆ p : Set.Ioo (0 : ℝ) 1, ⨆ q : ℝ,
        compactSliceChartValue X Y (compactSliceParameterOfOpen p) q) =
        ⨆ p : Set.Ioo (0 : ℝ) 1, ⨆ q : Q,
          compactSliceChartValue X Y (compactSliceParameterOfOpen p) q.1 := by
      apply iSup_congr
      intro p
      exact compactSliceChartValue_sup_shear X Y (compactSliceParameterOfOpen p)
    _ = ⨆ x : T, f x.1 := by
      rw [iSup_prod']
      exact Equiv.iSup_comp
        (g := fun x : T => f x.1) (compactSliceBoxInteriorEquiv X Y)
    _ = ⨆ x : CompactSliceParameter × Q, f x := Dense.ciSup' hT hf
    _ = ⨆ p : CompactSliceParameter, ⨆ q : Q,
        compactSliceChartValue X Y p q.1 := by
      rw [iSup_prod']

end TDA.Persistence
