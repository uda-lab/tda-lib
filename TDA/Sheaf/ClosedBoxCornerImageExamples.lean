import TDA.Sheaf.ClosedBoxCornerImage

/-! # Evaluation of Euclidean inverse images in dimension zero and dimension three -/

noncomputable section

open CategoryTheory TopCat
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxConvolution

open OrthantSheaf EuclideanOrthantImage

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

/-- In dimension zero, the lower corner fixes the unique point for every radius. -/
example (r : ℝ≥0) (y : Fin 0 → ℝ) : lower 0 r y = y := Subsingleton.elim _ _

/-- Evaluation at positive radius in dimension three is invertible on any inverse image. -/
example (F : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace 3)) :
    IsIso ((cornerEvaluation 3 k 2).app ((inverseImage 3 k).obj F)) :=
  isIso_cornerEvaluation_inverseImage 3 k 2 F

end TDA.Sheaf.ClosedBoxConvolution
