import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialTwoGeneratorFixture

def candidateInput : Stored.Input :=
  (⟨2, 1, fun _ _ => 0, fun _ _ => 1, fun _ j => if j = 0 then 1 else 0⟩,
    ⟨1, 0, fun _ _ => 0, Fin.elim0, Fin.elim0⟩)

theorem two_generator_candidate_score :
    polynomialCandidateScoreCounted candidateInput (0, 0) = (↑(1 / 2 : ℚ), 600) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialTwoGeneratorFixture
