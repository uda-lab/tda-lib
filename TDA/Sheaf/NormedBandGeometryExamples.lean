import TDA.Sheaf.NormedBandGeometry

/-! Lenses on the real line and in the plane with the supremum norm. -/

set_option autoImplicit false

open Metric Set
open TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandGeometryExamples

/-- A finite-dimensional real normed space is proper: lenses in `Fin 3 → ℝ` are compact. -/
example (x z : Fin 3 → ℝ) : IsCompact (lens x z 1 2) := isCompact_lens x z 1 2

/-- The projection forgetting the middle point is proper on `Fin 3 → ℝ`. -/
example : IsProperMap (forgetMiddle (E := Fin 3 → ℝ) 1 2) := isProperMap_forgetMiddle 1 2

/-- On the real line the lens at the boundary distance `dist 0 3 = 1 + 2` is the point `1`. -/
example : lens (0 : ℝ) 3 1 2 = {1} := by
  ext y
  rw [mem_lens, Real.dist_eq, Real.dist_eq, abs_le, abs_le, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h₁, -⟩, h₂, -⟩
    linarith
  · rintro rfl
    norm_num

/-- With both radii zero the lens of `x` and `x` is `{x}`. -/
example (x : ℝ) : lens x x 0 0 = {x} := by
  ext y
  rw [mem_lens, dist_le_zero, dist_le_zero, mem_singleton_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

/-- Beyond the sum of the radii the lens is empty. -/
example : ¬ (lens (0 : ℝ) 4 1 2).Nonempty := by
  rw [lens_nonempty_iff zero_le_one zero_le_two, Real.dist_eq]
  norm_num

/-- The explicit point at the boundary distance: `lensPoint 0 3 1 2 = 1`. -/
example : lensPoint (0 : ℝ) 3 1 2 = 1 := by
  simp [lensPoint]
  norm_num

/-- For the supremum norm on the plane, a lens at the boundary distance `dist 0 (2, 0) = 1 + 1`
contains the two distinct points `(1, 0)` and `(1, 1)`. -/
example :
    (![1, 0] : Fin 2 → ℝ) ∈ lens (0 : Fin 2 → ℝ) ![2, 0] 1 1 ∧
      (![1, 1] : Fin 2 → ℝ) ∈ lens (0 : Fin 2 → ℝ) ![2, 0] 1 1 ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_lens, dist_pi_le_iff zero_le_one, dist_pi_le_iff zero_le_one]
    constructor <;> intro i <;> fin_cases i <;> norm_num [Real.dist_eq, abs_le]
  · rw [mem_lens, dist_pi_le_iff zero_le_one, dist_pi_le_iff zero_le_one]
    constructor <;> intro i <;> fin_cases i <;> norm_num [Real.dist_eq, abs_le]
  · intro h
    have := congrFun h 1
    simp at this

end TDA.Sheaf.NormedBandGeometryExamples
