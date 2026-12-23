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
    (polynomialThresholdBottleneckCounted leftStored rightStored).1.value.map
        (fun q => q / max z.1 (1 - z.1)) = candidateValue I z
  rw [hleft, hright]
  rw [polynomialThresholdBottleneck_value_eq]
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

/-- The exact diagram pair at the chart point returned by the polynomial evaluator. -/
def polynomialRunDiagrams (X : ValidatedInput) :
    RationalBottleneck.RationalDiagram × RationalBottleneck.RationalDiagram :=
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  let z := (polynomialRun (encode I)).chartPoint
  (chartDiagram I.left z, chartDiagram I.right z)

/-- The positive normalization factor at the polynomial evaluator's returned chart point. -/
def polynomialRunNormalization (X : ValidatedInput) : ℚ :=
  let z := (polynomialRun (encode ⟨X.left.raw, X.right.raw⟩)).chartPoint
  max z.1 (1 - z.1)

/-- The exact oracle supplies an occurrence matching at the polynomial winner's chart point,
and its normalized cost is the polynomial evaluator's reported value. -/
theorem polynomialRun_witness_cost (X : ValidatedInput)
    (hfinite : (polynomialRun
      (encode ⟨X.left.raw, X.right.raw⟩)).value ≠ ⊤) :
    ∃ a : RationalBottleneck.Candidate (polynomialRunDiagrams X).1
        (polynomialRunDiagrams X).2,
      (RationalBottleneck.run (polynomialRunDiagrams X).1
        (polynomialRunDiagrams X).2).matching = some a ∧
      (ENNReal.ofReal (polynomialRunNormalization X : ℝ))⁻¹ *
        a.toMatching.cost
          (fun i => RationalBottleneck.rationalFiniteAt
            (RationalBottleneck.commonDenominator (polynomialRunDiagrams X).1
              (polynomialRunDiagrams X).2) (polynomialRunDiagrams X).1 i)
          (fun j => RationalBottleneck.rationalFiniteAt
            (RationalBottleneck.commonDenominator (polynomialRunDiagrams X).1
              (polynomialRunDiagrams X).2) (polynomialRunDiagrams X).2 j)
          (RationalBottleneck.rationalEssentialAt
            (RationalBottleneck.commonDenominator (polynomialRunDiagrams X).1
              (polynomialRunDiagrams X).2) (polynomialRunDiagrams X).1)
          (RationalBottleneck.rationalEssentialAt
            (RationalBottleneck.commonDenominator (polynomialRunDiagrams X).1
              (polynomialRunDiagrams X).2) (polynomialRunDiagrams X).2) =
        RationalBottleneck.embedValue
          (polynomialRun (encode ⟨X.left.raw, X.right.raw⟩)).value := by
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  let z := (polynomialRun (encode I)).chartPoint
  let D := chartDiagram I.left z
  let E := chartDiagram I.right z
  let d : ℚ := max z.1 (1 - z.1)
  have hwinner := polynomialRun_winner_spec X
  change z ∈ candidatePoints I ∧
    (polynomialRun (encode I)).value = candidateValue I z at hwinner
  have hvalue : candidateValue I z ≠ ⊤ := by
    rw [← hwinner.2]
    exact hfinite
  have hexact : RationalBottleneck.exactBottleneck D E ≠ ⊤ := by
    intro htop
    apply hvalue
    simp [candidateValue, D, E, htop]
  have hessential : D.essentialBirths.length = E.essentialBirths.length := by
    by_contra hne
    exact hexact ((RationalBottleneck.exactBottleneck_top_iff D E).2 hne)
  let N := RationalBottleneck.commonDenominator D E
  let P := RationalBottleneck.integerPresentation N D
  let Q := RationalBottleneck.integerPresentation N E
  have hsolve : ∃ a : IntegerBottleneck.Candidate P Q,
      IntegerBottleneck.solve P Q = some a := by
    apply (IntegerBottleneck.solve_exists_iff P Q).2
    simp [P, Q, N, RationalBottleneck.integerPresentation_essential_length,
      hessential]
  rcases hsolve with ⟨a, hsolve⟩
  have hmatch : (RationalBottleneck.run D E).matching = some a := by
    change (IntegerBottleneck.run P Q).matching = some a
    rw [IntegerBottleneck.run_matching]
    exact hsolve
  have hnorm : 0 < d := by
    have hhalf : (1 / 2 : ℚ) ≤ max z.1 (1 - z.1) := by
      rcases le_total z.1 (1 - z.1) with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h]
        linarith
    exact lt_of_lt_of_le (by norm_num) hhalf
  have hcost := RationalBottleneck.run_witness_cost D E a hmatch
  have hnormal :
      RationalBottleneck.embedValue
        ((RationalBottleneck.exactBottleneck D E).map fun q => q / d) =
        (ENNReal.ofReal (d : ℝ))⁻¹ * RationalBottleneck.embedValue
          (RationalBottleneck.exactBottleneck D E) :=
    embedValue_div hnorm
  refine ⟨a, ?_, ?_⟩
  · simpa [polynomialRunDiagrams, I, z, D, E] using hmatch
  · change (ENNReal.ofReal (d : ℝ))⁻¹ *
      a.toMatching.cost
        (fun i => RationalBottleneck.rationalFiniteAt N D i)
        (fun j => RationalBottleneck.rationalFiniteAt N E j)
        (RationalBottleneck.rationalEssentialAt N D)
        (RationalBottleneck.rationalEssentialAt N E) =
      RationalBottleneck.embedValue (polynomialRun (encode I)).value
    calc
      _ = (ENNReal.ofReal (d : ℝ))⁻¹ *
          RationalBottleneck.embedValue (RationalBottleneck.exactBottleneck D E) := by
            rw [hcost]
      _ = RationalBottleneck.embedValue
          ((RationalBottleneck.exactBottleneck D E).map fun q => q / d) :=
            hnormal.symm
      _ = RationalBottleneck.embedValue (polynomialRun (encode I)).value := by
            rw [hwinner.2]
            rfl

theorem polynomialRun_correct (X : ValidatedInput) :
    RationalBottleneck.embedValue
        (polynomialRun (encode ⟨X.left.raw, X.right.raw⟩)).value =
      sliceMatchingDistance X.left.presentedModule X.right.presentedModule
        X.left.presentedModule_finitelyPresented X.right.presentedModule_finitelyPresented := by
  rw [polynomialRun_value_eq_run]
  exact run_correct X

/-- At the polynomial evaluator's returned chart point, a finite returned value carries the
threshold backend's own witness: its value divided by `polynomialRunNormalization X` is the
returned value, and it supplies a checked perfect matching of the rational finite cost table
whose partners are the returned candidate, together with an essential bijection, at that
threshold value. -/
theorem polynomialRun_threshold_witness (X : ValidatedInput)
    (hfinite : (polynomialRun (encode ⟨X.left.raw, X.right.raw⟩)).value ≠ ⊤) :
    (thresholdBottleneck (polynomialRunDiagrams X).1 (polynomialRunDiagrams X).2).value.map
        (fun q => q / polynomialRunNormalization X) =
      (polynomialRun (encode ⟨X.left.raw, X.right.raw⟩)).value ∧
    treeGrowthMatchingCheck
      (rationalFiniteCostTable (polynomialRunDiagrams X).1 (polynomialRunDiagrams X).2)
      (max (thresholdBottleneck (polynomialRunDiagrams X).1
          (polynomialRunDiagrams X).2).finite.value
        (thresholdBottleneck (polynomialRunDiagrams X).1
          (polynomialRunDiagrams X).2).essentialValue)
      (thresholdBottleneck (polynomialRunDiagrams X).1
        (polynomialRunDiagrams X).2).finite = true ∧
    ∃ P : PerfectMatching
        (rationalFiniteCostTable (polynomialRunDiagrams X).1 (polynomialRunDiagrams X).2)
        (max (thresholdBottleneck (polynomialRunDiagrams X).1
            (polynomialRunDiagrams X).2).finite.value
          (thresholdBottleneck (polynomialRunDiagrams X).1
            (polynomialRunDiagrams X).2).essentialValue),
      (∀ x, (thresholdBottleneck (polynomialRunDiagrams X).1
          (polynomialRunDiagrams X).2).finite.candidate x = some (P.partner x)) ∧
      ∃ e : Fin (polynomialRunDiagrams X).1.essentialBirths.length ≃
          Fin (polynomialRunDiagrams X).2.essentialBirths.length,
        ∀ i, rationalEssentialCost (polynomialRunDiagrams X).1 (polynomialRunDiagrams X).2
            i (e i) ≤
          max (thresholdBottleneck (polynomialRunDiagrams X).1
              (polynomialRunDiagrams X).2).finite.value
            (thresholdBottleneck (polynomialRunDiagrams X).1
              (polynomialRunDiagrams X).2).essentialValue := by
  have hwinner := polynomialRun_winner_spec X
  have hvalue : (thresholdBottleneck (polynomialRunDiagrams X).1
      (polynomialRunDiagrams X).2).value.map (fun q => q / polynomialRunNormalization X) =
        (polynomialRun (encode ⟨X.left.raw, X.right.raw⟩)).value := by
    rw [thresholdBottleneck_value_eq_exactBottleneck, hwinner.2]
    rfl
  have hlen : (polynomialRunDiagrams X).1.essentialBirths.length =
      (polynomialRunDiagrams X).2.essentialBirths.length := by
    by_contra hne
    apply hfinite
    rw [← hvalue, (thresholdBottleneck_top_iff _ _).2 hne]
    rfl
  exact ⟨hvalue, thresholdBottleneck_witness_cost _ _ hlen⟩

end TDA.Persistence.RationalSliceMatching
