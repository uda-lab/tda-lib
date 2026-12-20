import TDA.Persistence.Reduction.CountedReduction
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace TDA.Persistence.Reduction.Counted.Examples

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

open TDA.Persistence.Reduction.Counted

private abbrev F2 := ZMod 2

/-- The last column has pivot rows 2 and then 1, so reduction performs two cancellations. -/
def twoCancellationMatrix : Columns 3 F2 :=
  Vector.ofFn fun j => Vector.ofFn fun i =>
    if j.val = 0 then (if i.val = 2 then 1 else 0)
    else if j.val = 1 then (if i.val = 1 then 1 else 0)
    else if i.val = 1 ∨ i.val = 2 then 1 else 0

/-- The expected stored columns after the two-cancellation fixture reduction. -/
def expectedTwoCancellation : Columns 3 F2 :=
  Vector.ofFn fun j => Vector.ofFn fun i =>
    if j.val = 0 then (if i.val = 2 then 1 else 0)
    else if j.val = 1 then (if i.val = 1 then 1 else 0) else 0

/-- Kernel evaluation checks the two-cancellation fixture's result and counter. -/
theorem twoCancellationFixture_evaluates :
    (countedReduceColumns twoCancellationMatrix).1 = expectedTwoCancellation ∧
      (countedReduceColumns twoCancellationMatrix).2 = 132 := by
  decide +kernel

end TDA.Persistence.Reduction.Counted.Examples
