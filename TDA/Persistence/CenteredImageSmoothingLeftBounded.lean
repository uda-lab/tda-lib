import TDA.Persistence.CenteredImageSmoothing
import TDA.Persistence.LeftBoundedMultiplicity

set_option autoImplicit false

universe u w

namespace TDA.Persistence.CenteredImageSmoothing

open CategoryTheory.Limits

open scoped NNReal

variable {k : Type u} [Field k]
variable {M : PModule.{u,0,w} k ℝ}

/-- A zero left tail for `M` shifts by `η` under centered image smoothing. -/
theorem isZero_obj_of_zero_left (η : ℝ≥0) (M : PModule.{u,0,w} k ℝ)
    {a t : ℝ} (hzero : ∀ x < a, IsZero (M.obj x))
    (ht : t < a + (η : ℝ)) :
    IsZero ((module η M).obj t) := by
  rw [isZero_obj_iff_structureMap_eq_zero]
  apply LinearMap.ext
  intro x
  have hsource : t - (η : ℝ) < a := by linarith
  have hsub : Subsingleton (M.obj (t - (η : ℝ))) :=
    ModuleCat.isZero_iff_subsingleton.mp (hzero _ hsource)
  have hx : x = 0 := hsub.elim _ _
  rw [hx]
  simp

/-- Left boundedness is preserved, with the lower bound shifted from `a` to `a + η`. -/
theorem isLeftBounded_of_isLeftBounded (η : ℝ≥0)
    (M : PModule.{u,0,w} k ℝ) (hM : M.IsLeftBounded) :
    (module η M).IsLeftBounded := by
  rcases hM with ⟨a, ha⟩
  exact ⟨a + (η : ℝ), fun t ht => isZero_obj_of_zero_left η M ha ht⟩

end TDA.Persistence.CenteredImageSmoothing
