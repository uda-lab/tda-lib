import TDA.Sheaf.ClosedBoxConvolution
import TDA.Sheaf.CorrespondenceCompositionTransport

/-! # Lower-corner evaluation for the finite-dimensional closed-box correspondence -/

noncomputable section

open CategoryTheory TopCat
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxConvolution

open NormedBand

variable (n : ℕ)
local notation "V" => (Fin n → ℝ)

/-- The lower corner of the box over an output point. -/
def lower (r : ℝ≥0) : space V ⟶ space V :=
  TopCat.ofHom ⟨fun y i => y i - r,
    continuous_pi fun i => (continuous_apply i).sub continuous_const⟩

private theorem lower_dist (r : ℝ≥0) (y : V) : dist (lower n r y) y ≤ r := by
  rw [dist_pi_le_iff r.coe_nonneg]
  intro i
  change |(y i - r) - y i| ≤ r
  simp [abs_of_nonneg r.coe_nonneg]

/-- The section selecting the lower corner of every box. -/
def corner (r : ℝ≥0) : space V ⟶ D V r :=
  TopCat.ofHom ⟨fun y => ⟨(lower n r y, y), lower_dist n r y⟩,
    ((lower n r).hom.continuous.prodMk continuous_id).subtype_mk _⟩

/-- The input at the corner is the negative diagonal translate. -/
theorem corner_p (r : ℝ≥0) : corner n r ≫ p V r = lower n r := rfl

/-- The lower corner is a section of the output projection. -/
theorem corner_q (r : ℝ≥0) : corner n r ≫ q V r = 𝟙 _ := rfl

/-- The intermediate point of a two-band chain over the extreme source is unique. -/
theorem middle_eq_lower (r s : ℝ≥0) {x y : V}
    (hr : dist (lower n (r + s) y) x ≤ r) (hs : dist x y ≤ s) : x = lower n s y := by
  funext i
  have h₁ := (dist_pi_le_iff r.coe_nonneg).mp hr i
  have h₂ := (dist_pi_le_iff s.coe_nonneg).mp hs i
  change |(y i - ((r : ℝ) + s)) - x i| ≤ r at h₁
  change |x i - y i| ≤ s at h₂
  change x i = y i - s
  obtain ⟨h, _⟩ := abs_le.mp h₁
  obtain ⟨j, _⟩ := abs_le.mp h₂
  linarith

/-- The chain obtained by taking two successive lower corners. -/
def cornerChain (r s : ℝ≥0) : space V ⟶ Z V r s :=
  TopCat.ofHom ⟨fun y => ⟨(lower n r (lower n s y), lower n s y, y),
    lower_dist n r _, lower_dist n s _⟩,
    (((lower n r).hom.continuous.comp (lower n s).hom.continuous).prodMk
      ((lower n s).hom.continuous.prodMk continuous_id)).subtype_mk _⟩

/-- The endpoint of the corner chain is the corner at the sum of its radii. -/
theorem cornerChain_forgetMiddle (r s : ℝ≥0) :
    cornerChain n r s ≫ pr₁₃ V r s = corner n (r + s) := by
  apply TopCat.ext
  intro y
  refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
  change (y i - s) - r = y i - ((r : ℝ) + s)
  abel

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

/-- Restriction from the closed band to the graph of its lower corner. -/
def cornerEvaluation (r : ℝ≥0) :
    T k V r ⟶ pullbackPlus k (lower n r) ⋙ pushforwardPlus k (𝟙 (space V)) :=
  corrRestr k (corner n r) (p V r) (q V r)

/-- The zero-radius corner is an inverse of the band projection. -/
theorem isIso_corner_zero : IsIso (corner n 0) := by
  have : IsIso (q V ((0 : ℝ≥0) : ℝ)) := isIso_q_zero V
  have h := corner_q n 0
  exact IsIso.of_isIso_fac_right h

/-- At radius zero evaluation is invertible on every bounded-below input. -/
theorem isIso_cornerEvaluation_zero : IsIso (cornerEvaluation n k 0) := by
  have := isIso_corner_zero n
  exact isIso_corrRestr_of_isIso_derivedUnit k (corner n 0) (p V 0) (q V 0)

/-- Evaluate twice and identify the two graph correspondences with their chain. -/
def iteratedCornerEvaluation (r s : ℝ≥0) :
    T k V r ⋙ T k V s ⟶
      pullbackPlus k (cornerChain n r s ≫ pr₁₂ V r s ≫ p V r) ⋙
        pushforwardPlus k (cornerChain n r s ≫ pr₂₃ V r s ≫ q V s) :=
  (cornerEvaluation n k r ◫ cornerEvaluation n k s) ≫
    corrCompToChain k (lower n r) (𝟙 _) (lower n s) (𝟙 _) (lower n s) (𝟙 _) rfl

private theorem pasteEvaluation {C : Type*} [Category* C] {A B C₁ D : C}
    {f : A ⟶ B} {g : B ⟶ C₁} {h : C₁ ⟶ D} {u : A ⟶ D} {v : A ⟶ C₁} {w : B ⟶ D}
    (hu : u = v ≫ h) (hv : f ≫ g = v) (hw : g ≫ h = w) : u = f ≫ w := by
  rw [hu, ← hv, Category.assoc, hw]

/-- Two lower-corner evaluations factor through band composition at the sum radius. -/
theorem iteratedCornerEvaluation_eq (r s : ℝ≥0)
    (F : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space V))) :
    (iteratedCornerEvaluation n k r s).app F =
      (TComp k V r.coe_nonneg s.coe_nonneg).hom.app F ≫
        (corrRestr k (cornerChain n r s ≫ pr₁₃ V r s) (p V ((r : ℝ) + s))
          (q V ((r : ℝ) + s))).app F := by
  let t := corrCompToChain k (p V r) (q V r) (p V s) (q V s)
    (pr₁₂ V r s) (pr₂₃ V r s) (pr₁₂_q V r s)
  let e := corrRestr k (cornerChain n r s) (pr₁₂ V r s ≫ p V r) (pr₂₃ V r s ≫ q V s)
  apply pasteEvaluation (v := t.app F) (g := (TCompRestr k V r s).app F) (h := e.app F)
  · have h := NatTrans.congr_app (corrCompToChain_corrRestr k
      (p V r) (q V r) (p V s) (q V s) (pr₁₂ V r s) (pr₂₃ V r s)
      (lower n s) (𝟙 _) (corner n r) (corner n s) (cornerChain n r s) rfl rfl
      (pr₁₂_q V r s) rfl) F
    let c := cornerEvaluation n k r ◫ cornerEvaluation n k s
    let m := corrCompToChain k (lower n r) (𝟙 _) (lower n s) (𝟙 _) (lower n s) (𝟙 _) rfl
    change c.app F ≫ m.app F ≫ 𝟙 _ = _ at h
    exact ((congrArg (c.app F ≫ ·) (Category.comp_id (m.app F))).symm).trans h
  · exact (TComp_hom_app_TCompRestr k V r.coe_nonneg s.coe_nonneg F).trans
      (corrCompToChain_app_whisker k (p V r) (q V r) (p V s) (q V s)
        (pr₁₂ V r s) (pr₂₃ V r s) (pr₁₂_q V r s) F).symm
  · exact NatTrans.congr_app (corrRestr_comp k (cornerChain n r s) (pr₁₃ V r s)
      (p V ((r : ℝ) + s)) (q V ((r : ℝ) + s))) F

end TDA.Sheaf.ClosedBoxConvolution
