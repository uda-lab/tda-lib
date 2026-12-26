import TDA.Persistence.RationalSliceStoredCorrectness

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.ClientExamples

private def clientLeft : RationalPresentationInput.RawPresentation :=
  { generatorCount := 2
    relationCount := 1
    generatorGrade := fun j c =>
      if j.val = 0 then if c.val = 0 then (-3 : ℚ) else -2
      else if c.val = 0 then 1 else 4
    relationGrade := fun _ c => if c.val = 0 then 8 else 9
    coefficients := fun _ j => if j.val = 0 then 1 else 0 }

private def clientRight : RationalPresentationInput.RawPresentation :=
  { generatorCount := 2
    relationCount := 1
    generatorGrade := fun j c =>
      if j.val = 0 then if c.val = 0 then 0 else 1
      else if c.val = 0 then 2 else 3
    relationGrade := fun _ c => if c.val = 0 then 5 else 6
    coefficients := fun _ j => if j.val = 0 then 1 else 0 }

private theorem clientLeft_support :
    ∀ i j, clientLeft.coefficients i j ≠ 0 →
      ∀ c, clientLeft.generatorGrade j c ≤ clientLeft.relationGrade i c := by
  intro i j _ c
  change (if j.val = 0 then if c.val = 0 then (-3 : ℚ) else -2
    else if c.val = 0 then 1 else 4) ≤ (if c.val = 0 then 8 else 9)
  fin_cases j <;> fin_cases c <;> norm_num

private theorem clientRight_support :
    ∀ i j, clientRight.coefficients i j ≠ 0 →
      ∀ c, clientRight.generatorGrade j c ≤ clientRight.relationGrade i c := by
  intro i j _ c
  change (if j.val = 0 then if c.val = 0 then (0 : ℚ) else 1
    else if c.val = 0 then 2 else 3) ≤ (if c.val = 0 then 5 else 6)
  fin_cases j <;> fin_cases c <;> norm_num

private def clientInput : RationalPresentationInput.RawInput :=
  ⟨clientLeft, clientRight⟩

private def clientValidated : RationalPresentationInput.ValidatedInput :=
  ⟨⟨clientLeft, clientLeft_support⟩, ⟨clientRight, clientRight_support⟩⟩

private theorem clientValidates :
    RationalPresentationInput.validateInput clientInput = .ok clientValidated := by
  exact RationalPresentationInput.validateInput_eq_ok_of_support
    clientInput clientLeft_support clientRight_support

private def clientGeneratorSwap : Equiv.Perm (Fin 2) :=
  Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩

private def clientPermutedLeft : RationalPresentationInput.ValidatedPresentation :=
  clientValidated.left.permuteRowsColumns (Equiv.refl _) clientGeneratorSwap

private def clientPermutedRight : RationalPresentationInput.ValidatedPresentation :=
  clientValidated.right.permuteRowsColumns (Equiv.refl _) (Equiv.refl _)

private def clientPermutedValidated : RationalPresentationInput.ValidatedInput :=
  ⟨clientPermutedLeft, clientPermutedRight⟩

private def clientPermutedInput : RationalPresentationInput.RawInput :=
  ⟨clientPermutedLeft.raw, clientPermutedRight.raw⟩

private theorem clientPermutedValidates :
    RationalPresentationInput.validateInput clientPermutedInput =
      .ok clientPermutedValidated := by
  exact RationalPresentationInput.validateInput_eq_ok_of_support
    clientPermutedInput clientPermutedLeft.support clientPermutedRight.support

example : computeStored clientInput = .ok (runStored clientValidated) := by
  exact computeStored_of_validateInput_eq_ok clientValidates

example :
    (computeStored clientInput).map Result.value =
      (RationalSliceMatching.compute clientInput).map Result.value := by
  exact computeStored_value_eq clientInput

example :
    RationalBottleneck.embedValue (runStored clientValidated).value =
      sliceMatchingDistance
        clientValidated.left.presentedModule clientValidated.right.presentedModule
        clientValidated.left.presentedModule_finitelyPresented
        clientValidated.right.presentedModule_finitelyPresented :=
  runStored_correct clientValidated

example :
    (computeStored clientInput).map (fun r => RationalBottleneck.embedValue r.value) =
      (computeStored clientPermutedInput).map
        (fun r => RationalBottleneck.embedValue r.value) := by
  rw [computeStored_of_validateInput_eq_ok clientValidates,
    computeStored_of_validateInput_eq_ok clientPermutedValidates]
  change Except.ok (RationalBottleneck.embedValue (runStored clientValidated).value) =
    Except.ok (RationalBottleneck.embedValue (runStored clientPermutedValidated).value)
  exact congrArg Except.ok
    (runStored_embedded_permuteRowsColumns
      clientValidated.left clientValidated.right
      (Equiv.refl _) clientGeneratorSwap (Equiv.refl _) (Equiv.refl _))

private def clientInvalidLeft : RationalPresentationInput.RawPresentation :=
  { clientLeft with
    relationGrade := fun _ c => if c.val = 0 then (-4 : ℚ) else 9 }

private def clientInvalidInput : RationalPresentationInput.RawInput :=
  ⟨clientInvalidLeft, clientRight⟩

private abbrev clientWinner : Result := runStored clientValidated

#eval (computeStored clientInput).map fun r =>
  (r.value, r.chartPoint, r.chartKind,
    r.matching.map fun a => IntegerBottleneck.Candidate.finitePairs a)
#eval (computeStored clientInvalidInput).map Result.value

example :
    (runStored clientValidated).chartPoint ∈
      candidatePoints ⟨clientValidated.left.raw, clientValidated.right.raw⟩ :=
  runStored_winner_mem clientValidated

example :
    ∃ z ∈ candidatePoints ⟨clientValidated.left.raw, clientValidated.right.raw⟩,
      (runStored clientValidated).winner =
        evaluateCandidate ⟨clientValidated.left.raw, clientValidated.right.raw⟩ z :=
  runStored_winner_spec clientValidated

example :
    (runStored clientValidated).value =
      candidateValue ⟨clientValidated.left.raw, clientValidated.right.raw⟩
        (runStored clientValidated).chartPoint :=
  runStored_winner_value clientValidated

example :
    ((runStored clientValidated).chartKind = .positiveLine ∧
      0 < (runStored clientValidated).chartPoint.1 ∧
      (runStored clientValidated).chartPoint.1 < 1) ∨
    ((runStored clientValidated).chartKind = .lowerSlopeLimit ∧
      (runStored clientValidated).chartPoint.1 = 0) ∨
    ((runStored clientValidated).chartKind = .upperSlopeLimit ∧
      (runStored clientValidated).chartPoint.1 = 1) :=
  runStored_chartPoint_classification clientValidated

example :
    clientWinner.value < ⊤ →
      ∃ a : RationalBottleneck.Candidate
        clientWinner.winner.leftDiagram clientWinner.winner.rightDiagram,
        clientWinner.matching = some a := by
  intro hfinite
  have hnotnone : clientWinner.matching ≠ none := by
    intro hnone
    have hnone' : (runStored clientValidated).matching = none := hnone
    have htop :=
      (runStored_matching_eq_none_iff_value_top clientValidated).mp hnone'
    change (runStored clientValidated).value < ⊤ at hfinite
    rw [htop] at hfinite
    exact False.elim (lt_irrefl _ hfinite)
  exact Option.ne_none_iff_exists'.mp hnotnone

example (X : RationalPresentationInput.ValidatedInput)
    (a : RationalBottleneck.Candidate
      (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
    (h : (runStored X).matching = some a) :
    (ENNReal.ofReal
      (compactSliceNormalization ((runStored X).chartPoint.1 : ℝ)))⁻¹ *
        a.toMatching.cost
          (fun i => RationalBottleneck.rationalFiniteAt
            (RationalBottleneck.commonDenominator
              (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
            (runStored X).winner.leftDiagram i)
          (fun j => RationalBottleneck.rationalFiniteAt
            (RationalBottleneck.commonDenominator
              (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
            (runStored X).winner.rightDiagram j)
          (RationalBottleneck.rationalEssentialAt
            (RationalBottleneck.commonDenominator
              (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
            (runStored X).winner.leftDiagram)
          (RationalBottleneck.rationalEssentialAt
            (RationalBottleneck.commonDenominator
              (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
            (runStored X).winner.rightDiagram) =
      RationalBottleneck.embedValue (runStored X).value :=
  runStored_witness_cost X a h

private theorem clientFiniteChartEndpoints
    (X : RationalPresentationInput.RawPresentation) (z : ℚ × ℚ)
    (i : Fin (chartDiagram X z).offDiagonalBars.length) :
    ∃ j : Fin X.generatorCount,
      ∃ k : Fin X.relationCount,
        (chartDiagram X z).offDiagonalBars.get i =
          (generatorHeights X z j, relationHeights X z k) := by
  let D := chartDiagram X z
  have hfinite : D.offDiagonalBars.get i ∈
      TDA.Persistence.Reduction.PresentationBarcode.finiteBars
        X.coefficients (generatorHeights X z) (relationHeights X z) := by
    rw [← RationalBottleneck.RationalDiagram.offDiagonalBarPosition_get D i]
    have hbar : D.finiteBars.get (D.offDiagonalBarPosition i) ∈ D.finiteBars :=
      List.get_mem D.finiteBars _
    simpa only [D, chartDiagram_finiteBars_eq] using hbar
  rw [TDA.Persistence.Reduction.PresentationBarcode.finiteBars_eq_pivotPairs] at hfinite
  rcases List.mem_filterMap.mp hfinite with ⟨p, hp, hpair⟩
  let E := TDA.Persistence.Reduction.PresentationBarcode.eventPositionEquiv
    (generatorHeights X z) (relationHeights X z)
  cases hleft : E.symm p.1 with
  | inl j =>
      cases hright : E.symm p.2 with
      | inl _ => simp [E, hleft, hright] at hpair
      | inr k =>
          simp only [E, hleft, hright] at hpair
          split_ifs at hpair with hlt
          · exact ⟨j, k, (Option.some.inj hpair).symm⟩
  | inr _ => simp [E, hleft] at hpair

private theorem clientEssentialChartEndpoints
    (X : RationalPresentationInput.RawPresentation) (z : ℚ × ℚ)
    (i : Fin (chartDiagram X z).essentialBirths.length) :
    ∃ j : Fin X.generatorCount,
      (chartDiagram X z).essentialBirths.get i = generatorHeights X z j := by
  let D := chartDiagram X z
  have hb := List.get_mem D.essentialBirths i
  have hbirth : D.essentialBirths.get i ∈
      TDA.Persistence.Reduction.PresentationBarcode.essentialBirths
        X.coefficients (generatorHeights X z) (relationHeights X z) := by
    simpa only [D, chartDiagram_essentialBirths_eq] using hb
  rw [TDA.Persistence.Reduction.PresentationBarcode.essentialBirths_eq_essentialIndices]
    at hbirth
  rcases List.mem_filterMap.mp hbirth with ⟨p, hp, hvalue⟩
  let E := TDA.Persistence.Reduction.PresentationBarcode.eventPositionEquiv
    (generatorHeights X z) (relationHeights X z)
  cases hindex : E.symm p with
  | inl j =>
      simp only [E, hindex] at hvalue
      exact ⟨j, (Option.some.inj hvalue).symm⟩
  | inr _ => simp [E, hindex] at hvalue

example (D E : RationalBottleneck.RationalDiagram) (d : ℕ)
    (hd : d ∈ D.denominators) :
    d ∣ RationalBottleneck.commonDenominator D E :=
  RationalBottleneck.denominator_mem_common_dvd D E d hd

private theorem clientLeftFiniteIndexEndpoints
    (D E : RationalBottleneck.RationalDiagram)
    (i : IntegerBottleneck.FiniteIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator D E) D)) :
    RationalBottleneck.rationalFiniteAt (RationalBottleneck.commonDenominator D E) D i =
      (((D.offDiagonalBars.get
        (Fin.cast
          (RationalBottleneck.integerPresentation_finite_length
            (RationalBottleneck.commonDenominator D E) D) i.1)).1 : ℝ),
        ((D.offDiagonalBars.get
          (Fin.cast
            (RationalBottleneck.integerPresentation_finite_length
              (RationalBottleneck.commonDenominator D E) D) i.1)).2 : ℝ)) :=
  RationalBottleneck.rationalFiniteAt_eq_offDiagonalBars_get
    (RationalBottleneck.commonDenominator D E) D
    (RationalBottleneck.commonDenominator_pos D E)
    (fun d hd => RationalBottleneck.denominator_mem_common_dvd D E d hd) i

private theorem clientRightFiniteIndexEndpoints
    (D E : RationalBottleneck.RationalDiagram)
    (i : IntegerBottleneck.FiniteIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator D E) E)) :
    RationalBottleneck.rationalFiniteAt (RationalBottleneck.commonDenominator D E) E i =
      (((E.offDiagonalBars.get
        (Fin.cast
          (RationalBottleneck.integerPresentation_finite_length
            (RationalBottleneck.commonDenominator D E) E) i.1)).1 : ℝ),
        ((E.offDiagonalBars.get
          (Fin.cast
            (RationalBottleneck.integerPresentation_finite_length
              (RationalBottleneck.commonDenominator D E) E) i.1)).2 : ℝ)) :=
  RationalBottleneck.rationalFiniteAt_eq_offDiagonalBars_get
    (RationalBottleneck.commonDenominator D E) E
    (RationalBottleneck.commonDenominator_pos D E)
    (fun d hd => RationalBottleneck.denominator_mem_common_dvd_right D E d hd) i

private theorem clientLeftEssentialIndexEndpoints
    (D E : RationalBottleneck.RationalDiagram)
    (i : IntegerBottleneck.EssentialIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator D E) D)) :
    RationalBottleneck.rationalEssentialAt
      (RationalBottleneck.commonDenominator D E) D i =
        (D.essentialBirths.get
          (Fin.cast
            (RationalBottleneck.integerPresentation_essential_length
              (RationalBottleneck.commonDenominator D E) D) i) : ℝ) :=
  RationalBottleneck.rationalEssentialAt_eq_essentialBirths_get
    (RationalBottleneck.commonDenominator D E) D
    (RationalBottleneck.commonDenominator_pos D E)
    (fun d hd => RationalBottleneck.denominator_mem_common_dvd D E d hd) i

private theorem clientRightEssentialIndexEndpoints
    (D E : RationalBottleneck.RationalDiagram)
    (i : IntegerBottleneck.EssentialIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator D E) E)) :
    RationalBottleneck.rationalEssentialAt
      (RationalBottleneck.commonDenominator D E) E i =
        (E.essentialBirths.get
          (Fin.cast
            (RationalBottleneck.integerPresentation_essential_length
              (RationalBottleneck.commonDenominator D E) E) i) : ℝ) :=
  RationalBottleneck.rationalEssentialAt_eq_essentialBirths_get
    (RationalBottleneck.commonDenominator D E) E
    (RationalBottleneck.commonDenominator_pos D E)
    (fun d hd => RationalBottleneck.denominator_mem_common_dvd_right D E d hd) i

private theorem clientLeftFiniteIndexGradeEndpoints
    (X : RationalPresentationInput.RawPresentation) (z : ℚ × ℚ)
    (D E : RationalBottleneck.RationalDiagram) (hD : D = chartDiagram X z)
    (i : IntegerBottleneck.FiniteIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator D E) D)) :
    ∃ j : Fin X.generatorCount, ∃ k : Fin X.relationCount,
      RationalBottleneck.rationalFiniteAt
        (RationalBottleneck.commonDenominator D E) D i =
          ((generatorHeights X z j : ℝ), (relationHeights X z k : ℝ)) := by
  cases hD
  let iChart : Fin (chartDiagram X z).offDiagonalBars.length :=
    Fin.cast
      (RationalBottleneck.integerPresentation_finite_length
        (RationalBottleneck.commonDenominator (chartDiagram X z) E) (chartDiagram X z)) i.1
  obtain ⟨j, k, hbar⟩ := clientFiniteChartEndpoints X z iChart
  have hrat := clientLeftFiniteIndexEndpoints (chartDiagram X z) E i
  refine ⟨j, k, ?_⟩
  calc
    RationalBottleneck.rationalFiniteAt
        (RationalBottleneck.commonDenominator (chartDiagram X z) E)
        (chartDiagram X z) i = _ := hrat
    _ = ((generatorHeights X z j : ℝ), (relationHeights X z k : ℝ)) := by
      simpa [iChart] using
        congrArg (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) hbar

private theorem clientRightFiniteIndexGradeEndpoints
    (X : RationalPresentationInput.RawPresentation) (z : ℚ × ℚ)
    (D E : RationalBottleneck.RationalDiagram) (hE : E = chartDiagram X z)
    (i : IntegerBottleneck.FiniteIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator D E) E)) :
    ∃ j : Fin X.generatorCount, ∃ k : Fin X.relationCount,
      RationalBottleneck.rationalFiniteAt
        (RationalBottleneck.commonDenominator D E) E i =
          ((generatorHeights X z j : ℝ), (relationHeights X z k : ℝ)) := by
  cases hE
  let iChart : Fin (chartDiagram X z).offDiagonalBars.length :=
    Fin.cast
      (RationalBottleneck.integerPresentation_finite_length
        (RationalBottleneck.commonDenominator D (chartDiagram X z)) (chartDiagram X z)) i.1
  obtain ⟨j, k, hbar⟩ := clientFiniteChartEndpoints X z iChart
  have hrat := clientRightFiniteIndexEndpoints D (chartDiagram X z) i
  refine ⟨j, k, ?_⟩
  calc
    RationalBottleneck.rationalFiniteAt
        (RationalBottleneck.commonDenominator D (chartDiagram X z))
        (chartDiagram X z) i = _ := hrat
    _ = ((generatorHeights X z j : ℝ), (relationHeights X z k : ℝ)) := by
      simpa [iChart] using
        congrArg (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) hbar

private theorem clientMatchingFinitePairGradeEndpoints
    (X : RationalPresentationInput.ValidatedInput)
    (a : RationalBottleneck.Candidate
      (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
    (hmatching : (runStored X).matching = some a)
    (i : IntegerBottleneck.FiniteIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator
          (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
        (runStored X).winner.leftDiagram))
    (j : IntegerBottleneck.FiniteIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator
          (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
        (runStored X).winner.rightDiagram))
    (hpair : a.finiteMap i = some j) :
    (runStored X).matching = some a ∧ a.finiteMap i = some j ∧
      ∃ leftGenerator leftRelation rightGenerator rightRelation,
        RationalBottleneck.rationalFiniteAt
            (RationalBottleneck.commonDenominator
              (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
            (runStored X).winner.leftDiagram i =
          ((generatorHeights X.left.raw (runStored X).chartPoint leftGenerator : ℝ),
            (relationHeights X.left.raw (runStored X).chartPoint leftRelation : ℝ)) ∧
        RationalBottleneck.rationalFiniteAt
            (RationalBottleneck.commonDenominator
              (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
            (runStored X).winner.rightDiagram j =
          ((generatorHeights X.right.raw (runStored X).chartPoint rightGenerator : ℝ),
            (relationHeights X.right.raw (runStored X).chartPoint rightRelation : ℝ)) := by
  obtain ⟨z, _, hwinner⟩ := runStored_winner_spec X
  have hpoint : (runStored X).chartPoint = z := by
    change (runStored X).winner.chartPoint = z
    rw [hwinner]
    rfl
  have hleft : (runStored X).winner.leftDiagram =
      chartDiagram X.left.raw (runStored X).chartPoint := by
    rw [hpoint, hwinner]
    rfl
  have hright : (runStored X).winner.rightDiagram =
      chartDiagram X.right.raw (runStored X).chartPoint := by
    rw [hpoint, hwinner]
    rfl
  obtain ⟨leftGenerator, leftRelation, hleft⟩ :=
    clientLeftFiniteIndexGradeEndpoints X.left.raw
      (runStored X).chartPoint
      (runStored X).winner.leftDiagram
      (runStored X).winner.rightDiagram hleft i
  obtain ⟨rightGenerator, rightRelation, hright⟩ :=
    clientRightFiniteIndexGradeEndpoints X.right.raw
      (runStored X).chartPoint
      (runStored X).winner.leftDiagram
      (runStored X).winner.rightDiagram hright j
  exact ⟨hmatching, hpair, leftGenerator, leftRelation, rightGenerator, rightRelation,
    hleft, hright⟩

example
    (a : RationalBottleneck.Candidate
      clientWinner.winner.leftDiagram clientWinner.winner.rightDiagram)
    (hmatching : clientWinner.matching = some a)
    (i : IntegerBottleneck.FiniteIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator
          clientWinner.winner.leftDiagram clientWinner.winner.rightDiagram)
        clientWinner.winner.leftDiagram))
    (j : IntegerBottleneck.FiniteIndex
      (RationalBottleneck.integerPresentation
        (RationalBottleneck.commonDenominator
          clientWinner.winner.leftDiagram clientWinner.winner.rightDiagram)
        clientWinner.winner.rightDiagram))
    (hpair : a.finiteMap i = some j) :
    clientWinner.matching = some a ∧ a.finiteMap i = some j ∧
      ∃ leftGenerator leftRelation rightGenerator rightRelation,
        RationalBottleneck.rationalFiniteAt
            (RationalBottleneck.commonDenominator
              clientWinner.winner.leftDiagram clientWinner.winner.rightDiagram)
            clientWinner.winner.leftDiagram i =
          ((generatorHeights clientValidated.left.raw clientWinner.chartPoint
              leftGenerator : ℝ),
            (relationHeights clientValidated.left.raw clientWinner.chartPoint
              leftRelation : ℝ)) ∧
        RationalBottleneck.rationalFiniteAt
            (RationalBottleneck.commonDenominator
              clientWinner.winner.leftDiagram clientWinner.winner.rightDiagram)
            clientWinner.winner.rightDiagram j =
          ((generatorHeights clientValidated.right.raw clientWinner.chartPoint
              rightGenerator : ℝ),
            (relationHeights clientValidated.right.raw clientWinner.chartPoint
              rightRelation : ℝ)) := by
  exact clientMatchingFinitePairGradeEndpoints clientValidated a hmatching i j hpair

end TDA.Persistence.RationalSliceMatching.ClientExamples
