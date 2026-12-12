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

attribute [local instance] HasDerivedCategory.standard in
example :
    let r : ℝ≥0 := 1
    let s : ℝ≥0 := 2
    let F := OrthantBirthFixture.derivedOpenBirth k 0
    (iteratedCornerEvaluation 2 k r s).app F =
      (TComp k (Fin 2 → ℝ) r.coe_nonneg s.coe_nonneg).hom.app F ≫
        (corrRestr k (cornerChain 2 r s ≫ pr₁₃ (Fin 2 → ℝ) r s)
          (p (Fin 2 → ℝ) ((r : ℝ) + s)) (q (Fin 2 → ℝ) ((r : ℝ) + s))).app F :=
  iteratedCornerEvaluation_eq 2 k 1 2 (OrthantBirthFixture.derivedOpenBirth k 0)

end TDA.Sheaf.ClosedBoxConvolution
