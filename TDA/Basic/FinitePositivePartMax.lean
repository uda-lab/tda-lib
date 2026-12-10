import Mathlib.Basic.NNReal.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false

open scoped NNReal

namespace TDA

variable {ι : Type*} [Fintype ι]

/-- The maximum of the positive parts of the differences `b i - a i`, or zero if `ι` is empty. -/
def finitePositivePartMax (a b : ι → ℝ) : ℝ≥0 :=
  Finset.univ.sup (fun i => Real.toNNReal (b i - a i))

/-- A nonnegative bound on the maximum bounds every coordinate difference. -/
theorem finitePositivePartMax_le_iff (a b : ι → ℝ) (r : ℝ≥0) :
    finitePositivePartMax a b ≤ r ↔ ∀ i, b i - a i ≤ (r : ℝ) := by
  simp only [finitePositivePartMax, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    Real.toNNReal_le_iff_le_coe]

/-- The maximum over an empty coordinate family is zero. -/
theorem finitePositivePartMax_eq_zero_of_isEmpty [IsEmpty ι] (a b : ι → ℝ) :
    finitePositivePartMax a b = 0 := by
  simp [finitePositivePartMax]

end TDA
