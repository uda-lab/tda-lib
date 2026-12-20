import TDA.Persistence.RationalHeight
import TDA.Persistence.RationalSliceStoredKernel

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

/-- Every coordinate of every generator and relation grade in the two input presentations
has rational height at most `H`. -/
def storedGradeHeightBound (I : Stored.Input) (H : ℕ) : Prop :=
  ∀ a ∈ Stored.grades I.1 ++ Stored.grades I.2,
    rationalHeight a.1 ≤ H ∧ rationalHeight a.2 ≤ H

/-- Both coordinates of a rational chart point have height at most `H ^ c`. -/
def rationalPointHeightBound (z : Stored.Point) (H c : ℕ) : Prop :=
  rationalHeight z.1 ≤ H ^ c ∧ rationalHeight z.2 ≤ H ^ c

/-- All three coefficients of a rational affine cut have height at most `H ^ c`. -/
def rationalCutHeightBound (f : Stored.Cut) (H c : ℕ) : Prop :=
  rationalHeight f.pCoeff ≤ H ^ c ∧
    rationalHeight f.qCoeff ≤ H ^ c ∧ rationalHeight f.const ≤ H ^ c

/-- Every endpoint of a finite bar and every essential birth in stored barcode data has
height at most `H ^ c`. -/
def storedBarsHeightBound (D : Stored.Bars) (H c : ℕ) : Prop :=
  (∀ p ∈ D.1, rationalHeight p.1 ≤ H ^ c ∧ rationalHeight p.2 ≤ H ^ c) ∧
    ∀ x ∈ D.2, rationalHeight x ≤ H ^ c

end TDA.Persistence.RationalSliceMatching
