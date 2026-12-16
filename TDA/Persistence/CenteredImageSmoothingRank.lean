import TDA.Persistence.CenteredImageSmoothingDimensions
import TDA.Persistence.StructureMapERank
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

universe u w

namespace TDA.Persistence.CenteredImageSmoothing

open CategoryTheory
open scoped NNReal

variable {k : Type u} [Field k]
variable {M : PModule.{u,0,w} k ℝ}

private theorem structureMap_factorization (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    structureMapLinear M
        (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg]) =
      (inclusion η M t).comp
        ((structureMapLinear (module η M) hst).comp (projection η M s)) := by
  let hleft : s - (η : ℝ) ≤ s + (η : ℝ) := by linarith [η.coe_nonneg]
  let hshift : s + (η : ℝ) ≤ t + (η : ℝ) := add_le_add_left hst _
  calc
    structureMapLinear M
        (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg]) =
        structureMapLinear M (hleft.trans hshift) := by congr 1
    _ = (structureMapLinear M hshift).comp (structureMapLinear M hleft) :=
      structureMapLinear_comp M hleft hshift
    _ = (structureMapLinear M hshift).comp
          ((inclusion η M s).comp (projection η M s)) := by
      rw [← inclusion_comp_projection]
    _ = ((structureMapLinear M hshift).comp (inclusion η M s)).comp
          (projection η M s) := by
      rfl
    _ = ((inclusion η M t).comp (structureMapLinear (module η M) hst)).comp
          (projection η M s) := by
      rw [← inclusion_comp_structureMap η M hst]
    _ = (inclusion η M t).comp
          ((structureMapLinear (module η M) hst).comp (projection η M s)) := by
      ext x
      rfl

private noncomputable def structureMapRangeEquiv (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    persistenceImage (module η M) hst ≃ₗ[k]
      persistenceImage M (show s - (η : ℝ) ≤ t + (η : ℝ) by
        linarith [hst, η.coe_nonneg]) := by
  let p := projection η M s
  let g := structureMapLinear (module η M) hst
  let i := inclusion η M t
  let f := structureMapLinear M
    (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg])
  have hfactor : f = i.comp (g.comp p) := structureMap_factorization η M hst
  let e : persistenceImage (module η M) hst →ₗ[k]
      persistenceImage M (show s - (η : ℝ) ≤ t + (η : ℝ) by
        linarith [hst, η.coe_nonneg]) :=
    (i.comp (persistenceImage (module η M) hst).subtype).codRestrict
      (persistenceImage M
        (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg])) (by
        intro y
        rcases y.property with ⟨z, hz⟩
        rcases (projection_surjective η M s) z with ⟨x, hx⟩
        change i y.val ∈ LinearMap.range f
        refine ⟨x, ?_⟩
        rw [hfactor]
        change i (g (p x)) = i y.val
        rw [hx, hz])
  have hinj : Function.Injective e := by
    intro x y hxy
    have hval : i x.val = i y.val :=
      congrArg (fun q : persistenceImage M
        (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg]) =>
          (q : M.obj (t + (η : ℝ)))) hxy
    exact Subtype.ext (inclusion_injective η M t hval)
  have hsurj : Function.Surjective e := by
    intro y
    rcases y.property with ⟨x, hx⟩
    refine ⟨⟨g (p x), ⟨p x, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change i (g (p x)) = y.val
    have hf := congrArg (fun q => q x) hfactor
    exact hf.symm.trans hx
  exact LinearEquiv.ofBijective e ⟨hinj, hsurj⟩

/-- The centered image and original structure maps have equal extended rank in `ℕ∞`. -/
theorem eRank_eq (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    eRankOfStructureMap (module η M) hst =
      eRankOfStructureMap M
        (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg]) := by
  change (Module.rank k (persistenceImage (module η M) hst)).toENat =
    (Module.rank k (persistenceImage M
      (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg]))).toENat
  exact congrArg Cardinal.toENat (structureMapRangeEquiv η M hst).rank_eq

/-- Under q-tameness, centered image smoothing preserves the finite rank of every
structure-map image, including the diagonal. -/
theorem finrank_eq_of_qTame (η : ℝ≥0) (hη : 0 < η)
    (M : PModule.{u,0,w} k ℝ) (_hM : M.QTame)
    {s t : ℝ} (hst : s ≤ t) :
    Module.finrank k (persistenceImage (module η M) hst) =
      Module.finrank k
        (persistenceImage M
          (show s - (η : ℝ) ≤ t + (η : ℝ) by
            linarith [hst, η.coe_nonneg])) := by
  let : FiniteDimensional k ((module η M).obj s) :=
    finiteDimensional_of_qTame η hη _hM s
  let : FiniteDimensional k ((module η M).obj t) :=
    finiteDimensional_of_qTame η hη _hM t
  let : FiniteDimensional k (persistenceImage (module η M) hst) :=
    LinearMap.finiteDimensional_range _
  have hstrict : s - (η : ℝ) < t + (η : ℝ) := by linarith [hst, hη]
  let : FiniteDimensional k (persistenceImage M
      (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg])) :=
    _hM (s - (η : ℝ)) (t + (η : ℝ)) hstrict
  exact (structureMapRangeEquiv η M hst).finrank_eq

end TDA.Persistence.CenteredImageSmoothing
