import TDA.Persistence.RationalPresentationInput
import TDA.Persistence.RationalSlicePolynomialBounds
import TDA.Persistence.RationalSlicePolynomialCorrectness
import TDA.Persistence.RationalSlicePolynomialStream

set_option autoImplicit false

namespace TDA.Persistence.CountedResourceClientExamples

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalSliceMatching

private def clientLeftRaw : RawPresentation where
  generatorCount := 2
  relationCount := 1
  generatorGrade := fun j _ => if j.val = 0 then 0 else 1
  relationGrade := fun _ _ => 2
  coefficients := fun _ j => if j.val = 0 then 1 else 0

private def clientRightRaw : RawPresentation where
  generatorCount := 2
  relationCount := 1
  generatorGrade := fun j _ => if j.val = 1 then 0 else 1
  relationGrade := fun _ _ => 2
  coefficients := fun _ j => if j.val = 1 then 1 else 0

private def clientRaw : RawInput := ⟨clientLeftRaw, clientRightRaw⟩

private theorem clientLeft_support :
    ∀ i j, clientLeftRaw.coefficients i j ≠ 0 →
      ∀ c, clientLeftRaw.generatorGrade j c ≤ clientLeftRaw.relationGrade i c := by
  intro i j hne c
  by_cases hj : j.val = 0
  · have hj' : j = ⟨0, by decide⟩ := by
      apply Fin.ext
      simpa using hj
    subst j
    dsimp [clientLeftRaw]
    norm_num [clientLeftRaw]
  · have hz : clientLeftRaw.coefficients i j = 0 := by
      simp [clientLeftRaw, hj]
    exact (hne hz).elim

private theorem clientRight_support :
    ∀ i j, clientRightRaw.coefficients i j ≠ 0 →
      ∀ c, clientRightRaw.generatorGrade j c ≤ clientRightRaw.relationGrade i c := by
  intro i j hne c
  by_cases hj : j.val = 1
  · have hj' : j = ⟨1, by decide⟩ := by
      apply Fin.ext
      simpa using hj
    subst j
    dsimp [clientRightRaw]
    norm_num [clientRightRaw]
  · have hz : clientRightRaw.coefficients i j = 0 := by
      simp [clientRightRaw, hj]
    exact (hne hz).elim

private def clientValidated : ValidatedInput :=
  ⟨⟨clientLeftRaw, clientLeft_support⟩, ⟨clientRightRaw, clientRight_support⟩⟩

private theorem clientPolynomialRun_correct :
    RationalBottleneck.embedValue
        (polynomialRun (encode clientRaw)).value =
      sliceMatchingDistance clientValidated.left.presentedModule
        clientValidated.right.presentedModule
        clientValidated.left.presentedModule_finitelyPresented
        clientValidated.right.presentedModule_finitelyPresented := by
  simpa [clientRaw, clientValidated] using polynomialRun_correct clientValidated

private theorem clientPolynomialRun_count_le :
    (polynomialRunCounted (encode clientRaw)).2 ≤
      562949953421312 *
        (clientRaw.left.generatorCount + clientRaw.left.relationCount +
          clientRaw.right.generatorCount + clientRaw.right.relationCount + 1) ^ 11 := by
  calc
    (polynomialRunCounted (encode clientRaw)).2 ≤
        562949953421312 * (polynomialInputSize (encode clientRaw) + 1) ^ 11 :=
      polynomialRun_count_le (encode clientRaw)
    _ = 562949953421312 *
        (clientRaw.left.generatorCount + clientRaw.left.relationCount +
          clientRaw.right.generatorCount + clientRaw.right.relationCount + 1) ^ 11 := by
      rw [polynomialInputSize_encode]

private def clientThreshold_witness
    (hfinite : (polynomialRun (encode clientRaw)).value ≠ ⊤) :=
  polynomialRun_threshold_witness clientValidated (by
    simpa [clientRaw, clientValidated] using hfinite)

#eval match validateInput clientRaw with
  | .ok _ => true
  | .error _ => false

#eval match validateInput
    ⟨{ clientLeftRaw with relationGrade := fun _ _ => -1 }, clientRightRaw⟩ with
  | .ok _ => false
  | .error _ => true

end TDA.Persistence.CountedResourceClientExamples
