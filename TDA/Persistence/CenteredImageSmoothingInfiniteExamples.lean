import TDA.Persistence.CenteredImageSmoothingInterleaving
import TDA.Persistence.AlgebraicFamily
import TDA.Persistence.SupportInterval

set_option autoImplicit false

universe u

namespace TDA.Persistence.CenteredImageSmoothing.Examples

open CategoryTheory
open CategoryTheory.Limits
open scoped NNReal

variable {k : Type u} [Field k]

private noncomputable abbrev singletonSummands (_n : ℕ) : PModule.{u,0,u} k ℝ :=
  SupportInterval.module ({(0 : ℝ)} : Set ℝ) inferInstance

/-- The algebraic sum of countably many singleton-supported modules at grade zero. -/
noncomputable abbrev E : PModule.{u,0,u} k ℝ :=
  AlgebraicFamily.familyModule (singletonSummands (k := k))

private theorem singleton_strict_structureMap_zero {s t : ℝ} (hst : s < t) (n : ℕ) :
    structureMapLinear (singletonSummands (k := k) n) (le_of_lt hst) = 0 := by
  apply (SupportInterval.structureMap_eq_zero_iff (k := k)
    ({(0 : ℝ)} : Set ℝ) inferInstance (le_of_lt hst)).2
  rintro ⟨hs, ht⟩
  simp only [Set.mem_singleton_iff] at hs ht
  rw [hs, ht] at hst
  exact (lt_irrefl (0 : ℝ)) hst

/-- Every strict structure map of the infinite singleton sum vanishes. -/
theorem E_strict_structureMap_zero {s t : ℝ} (hst : s < t) :
    structureMapLinear (E (k := k)) (le_of_lt hst) = 0 := by
  classical
  change structureMapLinear
    (AlgebraicFamily.familyModule (singletonSummands (k := k))) (le_of_lt hst) = 0
  apply LinearMap.ext
  intro x
  apply DirectSum.ext_component k
  intro n
  rw [AlgebraicFamily.structureMap_apply]
  rw [singleton_strict_structureMap_zero (k := k) hst n]
  exact (map_zero _).symm

/-- The infinite sum of singleton-at-zero modules is q-tame. -/
theorem E_qTame : (E (k := k)).QTame := by
  intro s t hst
  rw [E_strict_structureMap_zero (k := k) hst, LinearMap.range_zero]
  infer_instance

/-- The fiber of the infinite singleton sum at zero is not finite-dimensional. -/
theorem E_not_finiteDimensional_at_zero :
    ¬ FiniteDimensional k ((E (k := k)).obj 0) := by
  classical
  intro hfd
  let : FiniteDimensional k ((E (k := k)).obj 0) := hfd
  have hfinite := AlgebraicFamily.finite_nontrivial_of_finiteDimensional
    (singletonSummands (k := k)) 0
  have hall : {n : ℕ | Nontrivial ((singletonSummands (k := k) n).obj 0)} = Set.univ := by
    ext n
    constructor
    · intro _
      simp
    · intro _
      change Nontrivial (SupportInterval.fiber (k := k) ({(0 : ℝ)} : Set ℝ) 0)
      let x := SupportInterval.one (k := k) ({(0 : ℝ)} : Set ℝ) (p := 0) (by simp)
      refine ⟨0, x, ?_⟩
      intro h
      have hv := congrArg (fun z : SupportInterval.fiber
        (k := k) ({(0 : ℝ)} : Set ℝ) 0 => (z : k)) h
      have h01 : (0 : k) = 1 := by simp [x, SupportInterval.one] at hv
      exact zero_ne_one h01
  have hfiniteUniv : Set.Finite (Set.univ : Set ℕ) := hall ▸ hfinite
  exact Set.infinite_univ hfiniteUniv

/-- Every fiber of the positive-radius smoothing of the infinite singleton sum is zero. -/
theorem E_smoothed_fiber_isZero (η : ℝ≥0) (hη : 0 < η) (t : ℝ) :
    IsZero ((module η (E (k := k))).obj t) := by
  rw [isZero_obj_iff_structureMap_eq_zero]
  apply E_strict_structureMap_zero (k := k)
  linarith

/-- The infinite singleton sum is interleaved with its smoothing without a pfd instance. -/
noncomputable def E_interleaving (η : ℝ≥0) :
    RealInterleaving η (E (k := k)) (module η (E (k := k))) :=
  interleaving η (E (k := k))

end TDA.Persistence.CenteredImageSmoothing.Examples

