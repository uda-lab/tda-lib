import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialBoundaryFixture

private def empty : Stored.Presentation := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

def input : Stored.Input :=
  (⟨1, 1, fun _ _ => 0, fun _ c => if c = 0 then 0 else 2,
    fun _ _ => 1⟩, empty)

theorem boundary_stages :
    (polynomialFormsCounted input).2 = 14879 ∧
      polynomialCandidateScoreCounted input (0, 0) = (↑(1 : ℚ), 538) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialBoundaryFixture
