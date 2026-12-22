import TDA.Persistence.CenteredImageSmoothing
import TDA.Persistence.RealInterleavingDistance

set_option autoImplicit false

universe u w

namespace TDA.Persistence.CenteredImageSmoothing

open CategoryTheory
open CategoryTheory.Limits
open scoped NNReal ENNReal

variable {k : Type u} [Field k]

private def forwardComponent (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    M.obj t →ₗ[k] (module η M).obj (t + (η : ℝ)) := by
  let hmid : t ≤ (t + (η : ℝ)) - (η : ℝ) := by linarith
  let hspan : (t + (η : ℝ)) - (η : ℝ) ≤ (t + (η : ℝ)) + (η : ℝ) := by
    linarith [η.coe_nonneg]
  let htarget : t ≤ (t + (η : ℝ)) + (η : ℝ) := by linarith [η.coe_nonneg]
  have hfactor :
      structureMapLinear M htarget =
        (structureMapLinear M hspan).comp (structureMapLinear M hmid) := by
    calc
      structureMapLinear M htarget = structureMapLinear M (hmid.trans hspan) := by
        congr 1
      _ = (structureMapLinear M hspan).comp (structureMapLinear M hmid) :=
        structureMapLinear_comp M hmid hspan
  refine (structureMapLinear M htarget).codRestrict
    (fiber η M (t + (η : ℝ))) ?_
  intro x
  change structureMapLinear M htarget x ∈ LinearMap.range (structureMapLinear M hspan)
  refine ⟨structureMapLinear M hmid x, ?_⟩
  exact (congrArg (fun f => f x) hfactor).symm

private theorem forwardComponent_comp_inclusion (η : ℝ≥0)
    (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    (inclusion η M (t + (η : ℝ))).comp (forwardComponent η M t) =
      structureMapLinear M
        (show t ≤ (t + (η : ℝ)) + (η : ℝ) by linarith [η.coe_nonneg]) := by
  ext x
  rfl

private theorem forwardComponent_after_inclusion (η : ℝ≥0)
    (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    (forwardComponent η M (t + (η : ℝ))).comp (inclusion η M t) =
      structureMapLinear (module η M)
        (show t ≤ (t + (η : ℝ)) + (η : ℝ) by linarith [η.coe_nonneg]) := by
  ext x
  apply Subtype.ext
  rfl

private theorem structureMapLinear_comp_eqToHom (M : PModule.{u,0,w} k ℝ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b = c) (hac : a ≤ c) :
    (M.map (eqToHom hbc)).hom.comp (structureMapLinear M hab) =
      structureMapLinear M hac := by
  change (M.map (eqToHom hbc)).hom.comp (M.map (homOfLE hab)).hom =
    (M.map (homOfLE hac)).hom
  rw [← ModuleCat.hom_comp, ← M.map_comp]
  congr 1

/-- The natural map from `M` into the shift of its centered image. -/
noncomputable def forward (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) :
    M ⟶ (RealShift.shift η).obj (module η M) where
  app t := ModuleCat.ofHom (forwardComponent η M t)
  naturality {s t} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    dsimp [forwardComponent]
    let hst : s ≤ t := leOfHom f
    let hs : s ≤ (s + (η : ℝ)) + (η : ℝ) := by linarith [η.coe_nonneg]
    let hshift : (s + (η : ℝ)) + (η : ℝ) ≤ (t + (η : ℝ)) + (η : ℝ) :=
      add_le_add_left (add_le_add_left hst (η : ℝ)) (η : ℝ)
    let ht : t ≤ (t + (η : ℝ)) + (η : ℝ) := by linarith [η.coe_nonneg]
    change structureMapLinear M ht (structureMapLinear M hst x) =
      structureMapLinear M hshift (structureMapLinear M hs x)
    calc
      structureMapLinear M ht (structureMapLinear M hst x) =
          structureMapLinear M (hst.trans ht) x :=
        (congrArg (fun f => f x) (structureMapLinear_comp M hst ht)).symm
      _ = structureMapLinear M (hs.trans hshift) x := by
        congr 1
      _ = structureMapLinear M hshift (structureMapLinear M hs x) := by
        exact congrArg (fun f => f x) (structureMapLinear_comp M hs hshift)

/-- The natural map from the centered image into the shift of `M`. -/
noncomputable def backward (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) :
    module η M ⟶ (RealShift.shift η).obj M where
  app t := ModuleCat.ofHom (inclusion η M t)
  naturality {s t} f := by
    apply ModuleCat.hom_ext
    change (inclusion η M t).comp
        (structureMapLinear (module η M) (leOfHom f)) =
      (structureMapLinear M (add_le_add_left (leOfHom f) (η : ℝ))).comp
        (inclusion η M s)
    exact inclusion_comp_structureMap η M (leOfHom f)

/-- Centered image smoothing is interleaved with the input at its smoothing radius. -/
noncomputable def interleaving (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) :
    RealInterleaving η M (module η M) := by
  refine RealInterleaving.ofApp (forward η M) (backward η M) ?_ ?_
  · intro t
    simp only [RealShift.shift_obj]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [RealShift.compIso_hom_app, RealShift.transition_app]
    dsimp [forward, backward]
    let hassoc : ((t + (η : ℝ)) + (η : ℝ)) =
      t + ((η + η : ℝ≥0) : ℝ) := by simp [NNReal.coe_add, add_assoc]
    let hleft : t ≤ (t + (η : ℝ)) + (η : ℝ) := by linarith [η.coe_nonneg]
    let hright : t ≤ t + ((η + η : ℝ≥0) : ℝ) :=
      le_add_of_nonneg_right (η + η).coe_nonneg
    change ((M.map (eqToHom hassoc)).hom.comp
      ((inclusion η M (t + (η : ℝ))).comp (forwardComponent η M t))) x =
        structureMapLinear M hright x
    rw [forwardComponent_comp_inclusion]
    exact congrArg (fun f => f x)
      (structureMapLinear_comp_eqToHom M hleft hassoc hright)
  · intro t
    simp only [RealShift.shift_obj]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [RealShift.compIso_hom_app, RealShift.transition_app]
    dsimp [forward, backward]
    let hassoc : ((t + (η : ℝ)) + (η : ℝ)) =
      t + ((η + η : ℝ≥0) : ℝ) := by simp [NNReal.coe_add, add_assoc]
    let hleft : t ≤ (t + (η : ℝ)) + (η : ℝ) := by linarith [η.coe_nonneg]
    let hright : t ≤ t + ((η + η : ℝ≥0) : ℝ) :=
      le_add_of_nonneg_right (η + η).coe_nonneg
    change ((module η M).map (eqToHom hassoc)).hom.comp
      ((forwardComponent η M (t + (η : ℝ))).comp (inclusion η M t)) x =
        structureMapLinear (module η M) hright x
    rw [forwardComponent_after_inclusion]
    exact congrArg (fun f => f x)
      (structureMapLinear_comp_eqToHom (module η M) hleft hassoc hright)

/-- The real interleaving distance is at most the smoothing radius. -/
theorem distance_le (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) :
    realInterleavingDistance M (module η M) ≤ (η : ℝ≥0∞) :=
  (interleaving η M).distance_le

end TDA.Persistence.CenteredImageSmoothing
