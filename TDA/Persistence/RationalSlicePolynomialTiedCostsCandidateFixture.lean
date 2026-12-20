import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialTiedCostsFixture

private def repeatedEssentials : Stored.Presentation :=
  ⟨2, 0, fun _ _ => 0, Fin.elim0, Fin.elim0⟩

def candidateInput : Stored.Input := (repeatedEssentials, repeatedEssentials)

theorem tied_costs_candidate_score :
    polynomialCandidateScoreCounted candidateInput (1 / 2, 0) = (↑(0 : ℚ), 530) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialTiedCostsFixture
