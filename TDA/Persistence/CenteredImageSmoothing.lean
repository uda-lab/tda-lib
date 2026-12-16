import TDA.Persistence.PersistenceMeasure
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

set_option autoImplicit false

universe u w

namespace TDA.Persistence.CenteredImageSmoothing

open CategoryTheory
open CategoryTheory.Limits

open scoped NNReal

variable {k : Type u} [Field k]

/-- The image fiber centered at `t`, placed in the module fiber at `t + η`. -/
def fiber (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    Submodule k (M.obj (t + (η : ℝ))) :=
  persistenceImage M (show t - (η : ℝ) ≤ t + (η : ℝ) by linarith [η.coe_nonneg])

def structureMap (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    (fiber η M s) →ₗ[k] (fiber η M t) := by
  let hstart : s - (η : ℝ) ≤ s + (η : ℝ) := by linarith [η.coe_nonneg]
  let hshift : s + (η : ℝ) ≤ t + (η : ℝ) := add_le_add_left hst _
  let hleft : s - (η : ℝ) ≤ t - (η : ℝ) := sub_le_sub_right hst _
  let hbottom : t - (η : ℝ) ≤ t + (η : ℝ) := by linarith [η.coe_nonneg]
  have hfactor :
      (structureMapLinear M hshift).comp (structureMapLinear M hstart) =
        (structureMapLinear M hbottom).comp (structureMapLinear M hleft) := by
    calc
      (structureMapLinear M hshift).comp (structureMapLinear M hstart) =
          structureMapLinear M (hstart.trans hshift) :=
        (structureMapLinear_comp M hstart hshift).symm
      _ = structureMapLinear M (hleft.trans hbottom) := by
        congr 1
      _ = (structureMapLinear M hbottom).comp (structureMapLinear M hleft) :=
        structureMapLinear_comp M hleft hbottom
  refine ((structureMapLinear M hshift).comp (fiber η M s).subtype).codRestrict
    (fiber η M t) ?_
  intro x
  change structureMapLinear M hshift x.val ∈
    LinearMap.range (structureMapLinear M hbottom)
  rcases x.property with ⟨y, hy⟩
  refine ⟨structureMapLinear M hleft y, ?_⟩
  rw [← hy]
  exact (congrArg (fun f => f y) hfactor).symm

/-- The module formed by the images of the centered structure maps. -/
noncomputable def module (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) :
    PModule.{u,0,w} k ℝ where
  obj t := ModuleCat.of k (fiber η M t)
  map {s t} f := ModuleCat.ofHom (structureMap η M (leOfHom f))
  map_id t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    dsimp [structureMap]
    simp only [structureMapLinear_self, LinearMap.id_apply]
  map_comp {s t r} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    dsimp [structureMap]
    let hst : s + (η : ℝ) ≤ t + (η : ℝ) :=
      add_le_add_left (leOfHom f) (η : ℝ)
    let htr : t + (η : ℝ) ≤ r + (η : ℝ) :=
      add_le_add_left (leOfHom g) (η : ℝ)
    calc
      structureMapLinear M
          (add_le_add_left (leOfHom (f ≫ g)) (η : ℝ)) x.val =
          structureMapLinear M (hst.trans htr) x.val := by
        congr 1
      _ = structureMapLinear M htr (structureMapLinear M hst x.val) := by
        simpa only [LinearMap.comp_apply] using
          congrArg (fun f => f x.val) (structureMapLinear_comp M hst htr)

/-- The structure maps of the image module are the induced corestrictions. -/
@[simp] theorem structureMapLinear_module (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    structureMapLinear (module η M) hst = structureMap η M hst := rfl

/-- The canonical surjection from the source fiber onto its centered image. -/
def projection (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    M.obj (t - (η : ℝ)) →ₗ[k] (module η M).obj t :=
  (structureMapLinear M
    (show t - (η : ℝ) ≤ t + (η : ℝ) by linarith [η.coe_nonneg])).rangeRestrict

/-- The inclusion of a centered image into its target fiber. -/
def inclusion (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    (module η M).obj t →ₗ[k] M.obj (t + (η : ℝ)) :=
  (fiber η M t).subtype

/-- The source map onto the centered image is surjective. -/
theorem projection_surjective (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    Function.Surjective (projection η M t) :=
  LinearMap.surjective_rangeRestrict _

/-- The target inclusion of the centered image is injective. -/
theorem inclusion_injective (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    Function.Injective (inclusion η M t) :=
  Submodule.subtype_injective _

/-- The canonical projection and inclusion factor the centered structure map. -/
theorem inclusion_comp_projection (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    (inclusion η M t).comp (projection η M t) =
      structureMapLinear M
        (show t - (η : ℝ) ≤ t + (η : ℝ) by linarith [η.coe_nonneg]) := by
  ext x
  rfl

/-- The inclusion square commutes with the translated structure maps. -/
theorem inclusion_comp_structureMap (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    (inclusion η M t).comp (structureMapLinear (module η M) hst) =
      (structureMapLinear M (add_le_add_left hst (η : ℝ))).comp
        (inclusion η M s) := by
  rw [structureMapLinear_module]
  ext x
  rfl

/-- The projection square commutes with the translated source structure maps. -/
theorem structureMap_comp_projection (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    (structureMapLinear (module η M) hst).comp (projection η M s) =
      (projection η M t).comp
        (structureMapLinear M (sub_le_sub_right hst (η : ℝ))) := by
  let hstart : s - (η : ℝ) ≤ s + (η : ℝ) := by linarith [η.coe_nonneg]
  let hshift : s + (η : ℝ) ≤ t + (η : ℝ) := add_le_add_left hst _
  let hleft : s - (η : ℝ) ≤ t - (η : ℝ) := sub_le_sub_right hst _
  let hbottom : t - (η : ℝ) ≤ t + (η : ℝ) := by linarith [η.coe_nonneg]
  have hfactor :
      (structureMapLinear M hshift).comp (structureMapLinear M hstart) =
        (structureMapLinear M hbottom).comp (structureMapLinear M hleft) := by
    calc
      (structureMapLinear M hshift).comp (structureMapLinear M hstart) =
          structureMapLinear M (hstart.trans hshift) :=
        (structureMapLinear_comp M hstart hshift).symm
      _ = structureMapLinear M (hleft.trans hbottom) := by
        congr 1
      _ = (structureMapLinear M hbottom).comp (structureMapLinear M hleft) :=
        structureMapLinear_comp M hleft hbottom
  rw [structureMapLinear_module]
  ext x
  apply Subtype.ext
  dsimp [projection, structureMap]
  change structureMapLinear M hshift (structureMapLinear M hstart x) =
    structureMapLinear M hbottom (structureMapLinear M hleft x)
  exact congrArg (fun f => f x) hfactor

/-- A centered image fiber is zero exactly when its defining structure map is zero. -/
theorem isZero_obj_iff_structureMap_eq_zero (η : ℝ≥0)
    (M : PModule.{u,0,w} k ℝ) (t : ℝ) :
    IsZero ((module η M).obj t) ↔
      structureMapLinear M
        (show t - (η : ℝ) ≤ t + (η : ℝ) by linarith [η.coe_nonneg]) = 0 := by
  change IsZero (ModuleCat.of k (LinearMap.range
    (structureMapLinear M
      (show t - (η : ℝ) ≤ t + (η : ℝ) by linarith [η.coe_nonneg])))) ↔ _
  rw [ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have hx :
        (⟨structureMapLinear M
          (show t - (η : ℝ) ≤ t + (η : ℝ) by linarith [η.coe_nonneg]) x,
          LinearMap.mem_range_self _ x⟩ :
          LinearMap.range (structureMapLinear M
            (show t - (η : ℝ) ≤ t + (η : ℝ) by linarith [η.coe_nonneg]))) = 0 :=
      h.elim _ _
    exact congrArg Subtype.val hx
  · intro h
    rw [LinearMap.range_eq_bot.mpr h]
    infer_instance

end TDA.Persistence.CenteredImageSmoothing
