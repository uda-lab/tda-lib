import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialSharedFixture

private def empty : Stored.Presentation := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

def candidateInput : Stored.Input :=
  (⟨1, 2, fun _ _ => 0, fun i c =>
    if i = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 1),
    fun _ _ => 1⟩, empty)

theorem shared_candidate_score :
    polynomialCandidateScoreCounted candidateInput (1 / 2, 0) = (↑(1 / 2 : ℚ), 530) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialSharedFixture
