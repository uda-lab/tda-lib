import TDAFrontier.Simplicial.Localization.ExactHardnessExamples
import TDA.Simplicial.Localization.Wire
import CslibFrontier.Computability.Complexity.Reduction

namespace TDA.Simplicial.Localization

/-- The polynomial-time reduction on the equation-wire problem is reflexive. -/
theorem equationYes_polyTimeReducible_refl (enc : EquationWire ↪ List Bool) :
    Cslib.Complexity.PolyTimeReducible enc enc equationYes equationYes :=
  Cslib.Complexity.PolyTimeReducible.refl enc equationYes

end TDA.Simplicial.Localization
