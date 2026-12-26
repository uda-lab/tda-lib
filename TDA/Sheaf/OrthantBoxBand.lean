import TDA.Sheaf.OrthantBirthFixture
import TDA.Sheaf.NormedBandComposition
import TDA.Sheaf.CorrespondenceCompositionTransport

/-! # Lower-corner restriction for the open-orthant fixture in the plane -/

noncomputable section

open CategoryTheory Limits Set TopCat TopologicalSpace Metric
open scoped NNReal
open TDA.Sheaf.NormedBand

namespace TDA.Sheaf.OrthantBirthFixture

/-- The point at the lower corner of the closed sup-norm band over `y`. -/
def lower (r : ℝ≥0) (y : Plane) : Plane := fun i => y i - r

private theorem lower_dist (r : ℝ≥0) (y : Plane) : dist (lower r y) y ≤ r := by
  rw [dist_pi_le_iff r.coe_nonneg]
  intro i
  simp [lower, abs_of_nonneg r.coe_nonneg]

/-- The lower corner is a continuous section of the band projection. -/
def corner (r : ℝ≥0) : space Plane ⟶ D Plane r :=
  TopCat.ofHom ⟨fun y => ⟨(lower r y, y), lower_dist r y⟩,
    (continuous_pi (fun i => (continuous_apply i).sub continuous_const) |>.prodMk
      continuous_id).subtype_mk _⟩

/-- Evaluation uses a section of the output projection. -/
theorem corner_q (r : ℝ≥0) : corner r ≫ q Plane r = 𝟙 _ := rfl

/-- The lower corner lies in the strict birth orthant exactly above the shifted birth. -/
theorem lower_mem_strictOpen (r : ℝ≥0) (a y : Plane) :
    lower r y ∈ strictOpen a ↔ y ∈ strictOpen (fun i => a i + r) :=
  forall_congr' fun _ => lt_sub_iff_add_lt

/-- The intermediate point of a chain over the extreme source is forced in both coordinates. -/
theorem middle_eq_lower (r s : ℝ≥0) {x y : Plane}
    (hr : dist (lower (r + s) y) x ≤ r) (hs : dist x y ≤ s) : x = lower s y := by
  funext i
  have h₁ := (dist_pi_le_iff r.coe_nonneg).mp hr i
  have h₂ := (dist_pi_le_iff s.coe_nonneg).mp hs i
  simp only [Real.dist_eq, abs_le, lower, NNReal.coe_add] at h₁ h₂ ⊢
  linarith

/-- Successive lower corners define a section into the two-band chain. -/
def cornerChain (r s : ℝ≥0) : space Plane ⟶ Z Plane r s :=
  TopCat.ofHom ⟨fun y => ⟨(lower r (lower s y), lower s y, y),
    lower_dist r _, lower_dist s _⟩, by
      apply Continuous.subtype_mk
      exact (continuous_pi fun i => ((continuous_apply i).sub continuous_const).sub
        continuous_const).prodMk ((continuous_pi fun i => (continuous_apply i).sub
          continuous_const).prodMk continuous_id)⟩

/-- Forgetting the intermediate point gives the corner section at the sum of the radii. -/
theorem cornerChain_forgetMiddle (r s : ℝ≥0) :
    cornerChain r s ≫ pr₁₃ Plane r s = corner (r + s) := by
  apply TopCat.ext
  intro y
  apply Subtype.ext
  change (lower r (lower s y), y) = (lower (r + s) y, y)
  refine Prod.ext ?_ rfl
  exact funext fun i => by simp [lower, sub_sub, add_comm]

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

/-- The lower corner at radius zero lies on the diagonal. -/
theorem corner_zero (y : Plane) : (corner 0 y).val = (y, y) :=
  Prod.ext (funext fun i => sub_zero (y i)) rfl

private instance : IsIso (corner 0) := by
  refine ⟨q Plane 0, ?_, ?_⟩
  · exact corner_q 0
  · apply TopCat.ext
    intro z
    apply Subtype.ext
    refine (corner_zero z.val.2).trans (Prod.ext ?_ rfl)
    exact (dist_le_zero.mp (show dist z.val.1 z.val.2 ≤ 0 from z.property)).symm

/-- The derived sheaf of the open birth, concentrated in degree zero. -/
abbrev derivedOpenBirth (a : Plane) :=
  (DerivedCategory.Plus.singleFunctor (TopologicalSheaf (ModuleCat.{0} k) (space Plane)) 0).obj
    (openBirth k a)

/-- Restrict the actual box correspondence to its lower-corner section on the open birth. -/
def cornerEvaluation (r : ℝ≥0) (a : Plane) :
    (T k Plane r).obj (derivedOpenBirth k a) ⟶
      (pullbackPlus k (corner r ≫ p Plane r) ⋙ pushforwardPlus k (corner r ≫ q Plane r)).obj
        (derivedOpenBirth k a) :=
  (corrRestr k (corner r) (p Plane r) (q Plane r)).app (derivedOpenBirth k a)

/-- Restriction at the lower corner is invertible at radius zero. -/
theorem isIso_cornerEvaluation_zero (a : Plane) : IsIso (cornerEvaluation k 0 a) := by
  have := isIso_derivedUnit k (corner 0)
  exact (NatTrans.isIso_iff_isIso_app (corrRestr k (corner 0) (p Plane 0) (q Plane 0))).mp
    (isIso_corrRestr_of_isIso_derivedUnit k (corner 0) (p Plane 0) (q Plane 0))
    (derivedOpenBirth k a)

/-- Evaluate the two consecutive boxes at their lower corners and compose the graph
correspondences of the two translations. -/
def iteratedCornerEvaluation (r s : ℝ≥0) (a : Plane) :
    ((T k Plane r ⋙ T k Plane s).obj (derivedOpenBirth k a)) ⟶
      (pullbackPlus k (cornerChain r s ≫ pr₁₂ Plane r s ≫ p Plane r) ⋙
        pushforwardPlus k (cornerChain r s ≫ pr₂₃ Plane r s ≫ q Plane s)).obj
          (derivedOpenBirth k a) :=
  ((corrRestr k (corner r) (p Plane r) (q Plane r) ◫
    corrRestr k (corner s) (p Plane s) (q Plane s)) ≫
    corrCompToChain k (corner r ≫ p Plane r) (corner r ≫ q Plane r)
      (corner s ≫ p Plane s) (corner s ≫ q Plane s) (corner s ≫ p Plane s) (𝟙 _) rfl).app
    (derivedOpenBirth k a)

private abbrev chainMap (r s : ℝ≥0) :=
  corrCompToChain k (p Plane r) (q Plane r) (p Plane s) (q Plane s)
    (pr₁₂ Plane r s) (pr₂₃ Plane r s) (pr₁₂_q Plane r s)

private abbrev chainEval (r s : ℝ≥0) :=
  corrRestr k (cornerChain r s) (pr₁₂ Plane r s ≫ p Plane r)
    (pr₂₃ Plane r s ≫ q Plane s)

private theorem twoCorners (r s : ℝ≥0) (a : Plane) :
    iteratedCornerEvaluation k r s a = (chainMap k r s).app (derivedOpenBirth k a) ≫
      (chainEval k r s).app (derivedOpenBirth k a) := by
  let M := derivedOpenBirth k a
  let c := corrRestr k (corner r) (p Plane r) (q Plane r) ◫
    corrRestr k (corner s) (p Plane s) (q Plane s)
  let t := corrCompToChain k (corner r ≫ p Plane r) (corner r ≫ q Plane r)
    (corner s ≫ p Plane s) (corner s ≫ q Plane s) (corner s ≫ p Plane s) (𝟙 _) rfl
  have h := NatTrans.congr_app (corrCompToChain_corrRestr k
    (p Plane r) (q Plane r) (p Plane s) (q Plane s) (pr₁₂ Plane r s) (pr₂₃ Plane r s)
    (corner s ≫ p Plane s) (𝟙 _) (corner r) (corner s) (cornerChain r s) rfl rfl
    (pr₁₂_q Plane r s) rfl) M
  change c.app M ≫ t.app M ≫ 𝟙 _ = _ at h
  exact ((congrArg (c.app M ≫ ·) (Category.comp_id (t.app M))).symm).trans h

private theorem sumToChain (r s : ℝ≥0) (a : Plane) :
    (TComp k Plane r.coe_nonneg s.coe_nonneg).hom.app (derivedOpenBirth k a) ≫
      (TCompRestr k Plane r s).app (derivedOpenBirth k a) =
      (chainMap k r s).app (derivedOpenBirth k a) :=
  (TComp_hom_app_TCompRestr k Plane r.coe_nonneg s.coe_nonneg (derivedOpenBirth k a)).trans
    (corrCompToChain_app_whisker k (p Plane r) (q Plane r) (p Plane s) (q Plane s)
      (pr₁₂ Plane r s) (pr₂₃ Plane r s) (pr₁₂_q Plane r s) (derivedOpenBirth k a)).symm

private theorem restrictEndpoint (r s : ℝ≥0) (a : Plane) :
    (TCompRestr k Plane r s).app (derivedOpenBirth k a) ≫
      (chainEval k r s).app (derivedOpenBirth k a) =
      (corrRestr k (cornerChain r s ≫ pr₁₃ Plane r s)
        (p Plane ((r : ℝ) + s)) (q Plane ((r : ℝ) + s))).app (derivedOpenBirth k a) :=
  NatTrans.congr_app (corrRestr_comp k (cornerChain r s) (pr₁₃ Plane r s)
    (p Plane ((r : ℝ) + s)) (q Plane ((r : ℝ) + s))) (derivedOpenBirth k a)

private theorem pasteEvaluation {C : Type*} [Category* C] {A B C₁ D : C}
    {f : A ⟶ B} {g : B ⟶ C₁} {h : C₁ ⟶ D} {u : A ⟶ D} {v : A ⟶ C₁} {w : B ⟶ D}
    (hu : u = v ≫ h) (hv : f ≫ g = v) (hw : g ≫ h = w) : u = f ≫ w := by
  rw [hu, ← hv, Category.assoc, hw]

/-- On the open extension, composing the two corner evaluations equals evaluation at the
endpoint of the corner chain after the canonical band composition comparison. -/
theorem iteratedCornerEvaluation_eq (r s : ℝ≥0) (a : Plane) :
    iteratedCornerEvaluation k r s a =
      (TComp k Plane r.coe_nonneg s.coe_nonneg).hom.app (derivedOpenBirth k a) ≫
        (corrRestr k (cornerChain r s ≫ pr₁₃ Plane r s)
          (p Plane ((r : ℝ) + s)) (q Plane ((r : ℝ) + s))).app (derivedOpenBirth k a) :=
  pasteEvaluation (twoCorners k r s a) (sumToChain k r s a) (restrictEndpoint k r s a)

end TDA.Sheaf.OrthantBirthFixture
