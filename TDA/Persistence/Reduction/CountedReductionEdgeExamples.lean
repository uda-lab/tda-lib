import TDA.Persistence.Reduction.CountedReduction
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace TDA.Persistence.Reduction.Counted.Examples

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

open TDA.Persistence.Reduction.Counted

private abbrev F2 := ZMod 2

/-- One zero column and one nonzero column exercise the no-pivot and fresh-pivot exits. -/
def zeroColumnMatrix : Columns 2 F2 :=
  Vector.ofFn fun j => Vector.ofFn fun i =>
    if j.val = 1 ∧ i.val = 0 then 1 else 0

/-- A zero-dimensional input has no columns to reduce. -/
def zeroDimensionalMatrix : Columns 0 F2 := Vector.replicate 0 (Vector.replicate 0 0)

/-- Kernel evaluation checks the zero-column and zero-dimensional results and counters. -/
theorem edgeFixtures_evaluate :
    ((countedReduceColumns zeroColumnMatrix).1 = zeroColumnMatrix ∧
      (countedReduceColumns zeroColumnMatrix).2 = 27) ∧
    ((countedReduceColumns zeroDimensionalMatrix).1 = zeroDimensionalMatrix ∧
      (countedReduceColumns zeroDimensionalMatrix).2 = 0) := by
  decide +kernel

end TDA.Persistence.Reduction.Counted.Examples
