import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialEssentialMismatchFixture

private def empty : Stored.Presentation := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

def input : Stored.Input :=
  (empty, ⟨1, 0, fun _ _ => 0, Fin.elim0, Fin.elim0⟩)

theorem essential_mismatch_stages :
    (polynomialFormsCounted input).2 = 1101 ∧
      polynomialCandidateScoreCounted input (1 / 2, 0) = (⊤, 127) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialEssentialMismatchFixture
