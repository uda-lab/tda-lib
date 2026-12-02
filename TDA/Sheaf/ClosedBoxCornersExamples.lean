import TDA.Sheaf.ClosedBoxCorners
import TDA.Sheaf.OrthantBoxBand

/-! # Lower-corner evaluation on principal plane births -/

noncomputable section

open CategoryTheory TopCat
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxConvolution

open NormedBand

variable (k : Type) [Field k]

/-- In dimension two, restricting to the lower corner gives the plane corner section. -/
example (r : ℝ≥0) : corner 2 r = OrthantBirthFixture.corner r := rfl

/-- On a principal plane birth, the general evaluation is the plane fixture's evaluation. -/
example (r : ℝ≥0) (a : Fin 2 → ℝ) :
    (cornerEvaluation 2 k r).app (OrthantBirthFixture.derivedOpenBirth k a) =
      OrthantBirthFixture.cornerEvaluation k r a := rfl

/-- The two-step evaluation specializes to the iterated evaluation of a plane birth. -/
example (r s : ℝ≥0) (a : Fin 2 → ℝ) :
    (iteratedCornerEvaluation 2 k r s).app (OrthantBirthFixture.derivedOpenBirth k a) =
      OrthantBirthFixture.iteratedCornerEvaluation k r s a := rfl

end TDA.Sheaf.ClosedBoxConvolution
