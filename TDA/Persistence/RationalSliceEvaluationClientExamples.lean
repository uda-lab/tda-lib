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
  { generatorCount := 1
    relationCount := 0
    generatorGrade := fun _ c => if c.val = 0 then 0 else 3
    relationGrade := fun i _ => Fin.elim0 i
    coefficients := fun i _ => Fin.elim0 i }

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
  exact Fin.elim0 i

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

private def clientWinner : Result := runStored clientValidated

#eval (computeStored clientInput).map Result.value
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

example (z : ℚ × ℚ)
    (i : Fin (chartDiagram clientValidated.left.raw z).offDiagonalBars.length) :
    ∃ j : Fin clientValidated.left.raw.generatorCount,
      ∃ k : Fin clientValidated.left.raw.relationCount,
        (chartDiagram clientValidated.left.raw z).offDiagonalBars.get i =
          (generatorHeights clientValidated.left.raw z j,
            relationHeights clientValidated.left.raw z k) := by
  let D := chartDiagram clientValidated.left.raw z
  have hi := List.get_mem D.offDiagonalBars i
  have hi' : D.offDiagonalBars.get i ∈ D.finiteBars :=
    (RationalBottleneck.RationalDiagram.mem_offDiagonalBars D _).mp hi |>.1
  have hfinite : D.offDiagonalBars.get i ∈
      TDA.Persistence.Reduction.PresentationBarcode.finiteBars
        clientValidated.left.raw.coefficients
        (generatorHeights clientValidated.left.raw z)
        (relationHeights clientValidated.left.raw z) := by
    simpa only [D, chartDiagram_finiteBars_eq] using hi'
  rw [TDA.Persistence.Reduction.PresentationBarcode.finiteBars_eq_pivotPairs] at hfinite
  rcases List.mem_filterMap.mp hfinite with ⟨p, hp, hpair⟩
  let E := TDA.Persistence.Reduction.PresentationBarcode.eventPositionEquiv
    (generatorHeights clientValidated.left.raw z)
    (relationHeights clientValidated.left.raw z)
  cases hleft : E.symm p.1 with
  | inl j =>
      cases hright : E.symm p.2 with
      | inl _ => simp [E, hleft, hright] at hpair
      | inr k =>
          simp only [E, hleft, hright] at hpair
          split_ifs at hpair with hlt
          · exact ⟨j, k, (Option.some.inj hpair).symm⟩
  | inr _ => simp [E, hleft] at hpair

example (z : ℚ × ℚ)
    (i : Fin (chartDiagram clientValidated.left.raw z).essentialBirths.length) :
    ∃ j : Fin clientValidated.left.raw.generatorCount,
      (chartDiagram clientValidated.left.raw z).essentialBirths.get i =
        generatorHeights clientValidated.left.raw z j := by
  let D := chartDiagram clientValidated.left.raw z
  have hb := List.get_mem D.essentialBirths i
  have hbirth : D.essentialBirths.get i ∈
      TDA.Persistence.Reduction.PresentationBarcode.essentialBirths
        clientValidated.left.raw.coefficients
        (generatorHeights clientValidated.left.raw z)
        (relationHeights clientValidated.left.raw z) := by
    simpa only [D, chartDiagram_essentialBirths_eq] using hb
  rw [TDA.Persistence.Reduction.PresentationBarcode.essentialBirths_eq_essentialIndices]
    at hbirth
  rcases List.mem_filterMap.mp hbirth with ⟨p, hp, hvalue⟩
  let E := TDA.Persistence.Reduction.PresentationBarcode.eventPositionEquiv
    (generatorHeights clientValidated.left.raw z)
    (relationHeights clientValidated.left.raw z)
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

end TDA.Persistence.RationalSliceMatching.ClientExamples
