import TDA.Persistence.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false

namespace TDA.Persistence.CutSubspacesExamples

open TDA.Persistence
open CategoryTheory

/-- The persistence module with a rational line in every fiber and zero maps across
strict inequalities. Its singleton fibers model the ephemeral summands that an interval
decomposition must retain. -/
noncomputable def ephemeralModule : PModule.{0,0,0} ℚ ℝ where
  obj _ := ModuleCat.of ℚ ℚ
  map {s t} _ := if s = t then 𝟙 (ModuleCat.of ℚ ℚ) else 0
  map_id t := by simp
  map_comp {s t r} f g := by
    have hstOrd : s ≤ t := leOfHom f
    have htrOrd : t ≤ r := leOfHom g
    by_cases hst : s = t
    · subst t
      by_cases htr : s = r
      · subst r
        simp
      · simp [htr]
    · by_cases htr : t = r
      · subst r
        simp [hst]
      · have hsr : s ≠ r := by
          intro hsr
          have hrs : r ≤ s := hsr ▸ le_rfl
          have hts : t ≤ s := htrOrd.trans hrs
          exact hst (le_antisymm hstOrd hts)
        simp [hst, htr, hsr]

theorem ephemeralModule_pfd (t : ℝ) :
    FiniteDimensional ℚ (ephemeralModule.obj t) := by
  change FiniteDimensional ℚ ℚ
  infer_instance

theorem ephemeralModule_strict_map_zero {s t : ℝ} (h : s < t) :
    structureMapLinear ephemeralModule h.le = 0 := by
  simp [structureMapLinear, structureMap, ephemeralModule, ne_of_lt h]
  rfl

theorem ephemeralModule_self_map (t : ℝ) :
    structureMapLinear ephemeralModule (le_rfl : t ≤ t) = LinearMap.id := by
  simp [structureMapLinear, structureMap, ephemeralModule]
  rfl

end TDA.Persistence.CutSubspacesExamples
