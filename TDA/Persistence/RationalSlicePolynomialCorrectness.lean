import TDA.Persistence.RationalSlicePolynomialStream
import TDA.Persistence.RationalSliceMatchingDistanceCorrectness
import TDA.Persistence.Reduction.CountedPresentationBarcodeCorrectness
import TDA.Persistence.ThresholdBottleneck

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput RationalBottleneck
open TDA.Persistence.Reduction.Counted.PresentationBarcode
open TDA.Persistence.ThresholdMatching

theorem polynomialCandidateScore_value_eq_candidateValue (I : RawInput)
    (z : ℚ × ℚ) :
    (polynomialCandidateScoreCounted (encode I) z).1 = candidateValue I z := by
  let leftStored : RationalDiagram :=
    ⟨(countedBarcodeOutput (storeRectColumns I.left.coefficients)
        (generatorHeights I.left z) (relationHeights I.left z)).1.1,
      (countedBarcodeOutput (storeRectColumns I.left.coefficients)
        (generatorHeights I.left z) (relationHeights I.left z)).1.2⟩
  let rightStored : RationalDiagram :=
    ⟨(countedBarcodeOutput (storeRectColumns I.right.coefficients)
        (generatorHeights I.right z) (relationHeights I.right z)).1.1,
      (countedBarcodeOutput (storeRectColumns I.right.coefficients)
        (generatorHeights I.right z) (relationHeights I.right z)).1.2⟩
  have hleft :
      leftStored = chartDiagram I.left z := by
    dsimp [leftStored]
    rw [countedBarcodeOutput_eq]
    rfl
  have hright :
      rightStored = chartDiagram I.right z := by
    dsimp [rightStored]
    rw [countedBarcodeOutput_eq]
    rfl
  change
    (thresholdBottleneckCounted leftStored rightStored).1.value.map
        (fun q => q / max z.1 (1 - z.1)) = candidateValue I z
  rw [hleft, hright]
  change (thresholdBottleneck (chartDiagram I.left z) (chartDiagram I.right z)).value.map
      (fun q => q / max z.1 (1 - z.1)) = candidateValue I z
  rw [thresholdBottleneck_value_eq_exactBottleneck]
  rfl

theorem polynomialRun_value_eq_run (X : ValidatedInput) :
    (polynomialRun (encode ⟨X.left.raw, X.right.raw⟩)).value = (run X).value := by
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  let stored := encode I
  let formsStage := polynomialFormsCounted stored
  let bound := formsStage.1.1
  let forms := formsStage.1.2
  let pairs := polynomialPairsCounted stored bound forms
  have hrun : polynomialRun stored = pairs.1 := by
    change polynomialRun (encode I) =
      (polynomialPairsCounted (encode I) (polynomialFormsCounted (encode I)).1.1
        (polynomialFormsCounted (encode I)).1.2).1
    rfl
  have hforms : ∀ f, f ∈ forms ↔ f ∈ (polynomialFormsCounted (encode I)).1.2 := by
    intro f
    rfl
  have hpair : ∃ f ∈ forms, ∃ g ∈ forms, ∃ z, Stored.meet bound f g = some z := by
    have hne := RationalSliceMatching.candidatePoints_nonempty I
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (candidatePoints I) hne
    have hstream := (polynomialStream_member_iff_candidatePoints I z).mpr hz
    rcases hstream with ⟨f, hf, g, hg, hmeet⟩
    change Stored.meet bound f g = some z at hmeet
    exact ⟨f, (hforms f).mpr hf, g, (hforms g).mpr hg, z, hmeet⟩
  have hscore : ∀ f ∈ forms, ∀ g ∈ forms, ∀ z,
      Stored.meet bound f g = some z →
        (polynomialCandidateScoreCounted stored z).1 ≤ (run X).value := by
    intro f hf g hg z hmeet
    have hstream : polynomialStreamMember I z := by
      refine ⟨f, (hforms f).mp hf, g, (hforms g).mp hg, ?_⟩
      change Stored.meet bound f g = some z
      exact hmeet
    have hz : z ∈ candidatePoints I :=
      (polynomialStream_member_iff_candidatePoints I z).mp hstream
    have hscoreValue : (polynomialCandidateScoreCounted stored z).1 = candidateValue I z := by
      change (polynomialCandidateScoreCounted (encode I) z).1 = candidateValue I z
      exact polynomialCandidateScore_value_eq_candidateValue I z
    exact (le_of_eq hscoreValue).trans (run_maximal X z (by simpa [I] using hz))
  have hupper : pairs.1.value ≤ (run X).value := by
    exact polynomialPairsCounted_le_of_candidate_scores stored bound forms (run X).value
      (polynomialStoredMeet_swap bound) hpair hscore
  have hwinner := run_winner_mem X
  have hwinnerValue := run_winner_value X
  have hstream : polynomialStreamMember I (run X).chartPoint :=
    (polynomialStream_member_iff_candidatePoints I _).mpr (by simpa [I] using hwinner)
  rcases hstream with ⟨f, hf, g, hg, hmeet⟩
  change Stored.meet bound f g = some (run X).chartPoint at hmeet
  have hlower : (run X).value ≤ pairs.1.value := by
    have hscoreValue : (polynomialCandidateScoreCounted stored (run X).chartPoint).1 =
        candidateValue I (run X).chartPoint := by
      change (polynomialCandidateScoreCounted (encode I) (run X).chartPoint).1 = _
      exact polynomialCandidateScore_value_eq_candidateValue I (run X).chartPoint
    calc
      (run X).value = candidateValue I (run X).chartPoint := hwinnerValue
      _ = (polynomialCandidateScoreCounted stored (run X).chartPoint).1 := hscoreValue.symm
      _ ≤ pairs.1.value := polynomialPairsCounted_candidate_le stored bound forms f g
        (run X).chartPoint (polynomialStoredMeet_swap bound)
        ((hforms f).mpr hf) ((hforms g).mpr hg)
        hmeet
  rw [hrun]
  exact le_antisymm hupper hlower

theorem polynomialRun_winner_spec (X : ValidatedInput) :
    let I : RawInput := ⟨X.left.raw, X.right.raw⟩
    (polynomialRun (encode I)).chartPoint ∈ candidatePoints I ∧
      (polynomialRun (encode I)).value =
        candidateValue I (polynomialRun (encode I)).chartPoint := by
  dsimp only
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  let stored := encode I
  let formsStage := polynomialFormsCounted stored
  let bound := formsStage.1.1
  let forms := formsStage.1.2
  let pairs := polynomialPairsCounted stored bound forms
  have hpair : ∃ f ∈ forms, ∃ g ∈ forms, ∃ z, Stored.meet bound f g = some z := by
    have hne := RationalSliceMatching.candidatePoints_nonempty I
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (candidatePoints I) hne
    have hstream := (polynomialStream_member_iff_candidatePoints I z).mpr hz
    rcases hstream with ⟨f, hf, g, hg, hmeet⟩
    change Stored.meet bound f g = some z at hmeet
    exact ⟨f, hf, g, hg, z, hmeet⟩
  obtain ⟨f, hf, g, hg, z, hmeet, hpoint, hscore⟩ :=
    polynomialPairsCounted_winner_spec stored bound forms
      (polynomialStoredMeet_swap bound) hpair
  have hstream : polynomialStreamMember I z := by
    refine ⟨f, hf, g, hg, ?_⟩
    change Stored.meet bound f g = some z
    exact hmeet
  have hz : z ∈ candidatePoints I :=
    (polynomialStream_member_iff_candidatePoints I z).mp hstream
  have hrun : polynomialRun stored = pairs.1 := by
    change polynomialRun (encode I) =
      (polynomialPairsCounted (encode I) (polynomialFormsCounted (encode I)).1.1
        (polynomialFormsCounted (encode I)).1.2).1
    rfl
  have hpointRun : (polynomialRun stored).chartPoint = z := by
    rw [hrun]
    exact hpoint
  have hvalueRun : (polynomialRun stored).value = candidateValue I z := by
    rw [hrun, hscore]
    exact polynomialCandidateScore_value_eq_candidateValue I z
  constructor
  · rw [hpointRun]
    exact hz
  · rw [hpointRun]
    exact hvalueRun

theorem polynomialRun_correct (X : ValidatedInput) :
    RationalBottleneck.embedValue
        (polynomialRun (encode ⟨X.left.raw, X.right.raw⟩)).value =
      sliceMatchingDistance X.left.presentedModule X.right.presentedModule
        X.left.presentedModule_finitelyPresented X.right.presentedModule_finitelyPresented := by
  rw [polynomialRun_value_eq_run]
  exact run_correct X

end TDA.Persistence.RationalSliceMatching
