import TDAFrontier.Persistence.InterleavingComplexity.Hardness
import TDAFrontier.Persistence.InterleavingComplexity.Certificate
import TDAFrontier.Persistence.InterleavingComplexity.Encoding
import TDAFrontier.Persistence.InterleavingComplexity.Membership
import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures
import TDA.Persistence.InterleavingComplexity.CheckEncoding
import TDAFrontier.Persistence.InterleavingComplexity.MaskEmitterExamples

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open Cslib.Logic.PL
open Cslib.Complexity
open TDA.Persistence
open TDA.Persistence.RationalPresentationInput
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped ENNReal

private def invalidRepeatedVariableFormula : CNF ℕ :=
  [[(0, true), (0, false), (1, true)]]

private def allEightSignVectors : CNF ℕ :=
  [[(0, false), (1, false), (2, false)],
   [(0, false), (1, false), (2, true)],
   [(0, false), (1, true), (2, false)],
   [(0, false), (1, true), (2, true)],
   [(0, true), (1, false), (2, false)],
   [(0, true), (1, false), (2, true)],
   [(0, true), (1, true), (2, false)],
   [(0, true), (1, true), (2, true)]]

private def sparseLargeLabelFormula : CNF ℕ :=
  [[(2 ^ 100, true), (2 ^ 100 + 1, true), (2 ^ 100 + 2, true)]]

private theorem repeatedVariableFormula_notSyntax :
    ¬ SyntaxOK invalidRepeatedVariableFormula := by
  decide

private theorem repeatedVariableFormula_notEUThreeSAT :
    invalidRepeatedVariableFormula ∉ EUThreeSAT := by
  intro h
  have hsyntax : SyntaxOK invalidRepeatedVariableFormula := h.1
  exact repeatedVariableFormula_notSyntax hsyntax

private theorem allEightSignVectors_valid : SyntaxOK allEightSignVectors := by
  decide

private theorem allEightSignVectors_unsat :
    ¬ allEightSignVectors.Satisfiable := by
  rintro ⟨σ, hσ⟩
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
    simp [allEightSignVectors, Cslib.Logic.PL.CNF.eval,
      Cslib.Logic.PL.Clause.eval, Cslib.Logic.PL.Literal.eval, h0, h1, h2] at hσ

private theorem allEightSignVectors_notEUThreeSAT :
    allEightSignVectors ∉ EUThreeSAT := by
  rintro ⟨_, hsat⟩
  exact allEightSignVectors_unsat hsat

private theorem emptyCNF_memEUThreeSAT : ([] : CNF ℕ) ∈ EUThreeSAT := by
  change Cslib.Logic.PL.CNF.IsExactThreeDistinct ([] : CNF ℕ) ∧
    Cslib.Logic.PL.CNF.Satisfiable ([] : CNF ℕ)
  constructor
  · intro c hc
    cases hc
  · exact ⟨fun _ => false, by simp [Cslib.Logic.PL.CNF.eval]⟩

private theorem sparseLabels_memEUThreeSAT : sparseLargeLabelFormula ∈ EUThreeSAT := by
  change sparseLargeLabelFormula.IsExactThreeDistinct ∧ sparseLargeLabelFormula.Satisfiable
  constructor
  · decide
  · exact ⟨fun _ => true,
      by simp [sparseLargeLabelFormula, Cslib.Logic.PL.CNF.eval,
        Cslib.Logic.PL.Clause.eval, Cslib.Logic.PL.Literal.eval]⟩

private def allEightMask :=
  corner (tests (denseFormula allEightSignVectors allEightSignVectors_valid))

private def allEightMaskInput : MaskInput := ⟨_, allEightMask⟩

private def sparseLabelsMask :=
  corner (tests (denseFormula sparseLargeLabelFormula (by decide)))

private def sparseLabelsMaskInput : MaskInput := ⟨_, sparseLabelsMask⟩

/-! ### Reduction fixtures -/

/-- Ordinary emission rejects the repeated-variable source clause. -/
theorem invalidOrdinaryReductionFixture :
    parse (reduceSAT invalidRepeatedVariableFormula) = none := by
  have hnone := (maskOf_none_iff invalidRepeatedVariableFormula).2
    repeatedVariableFormula_notSyntax
  rw [reduceSAT, emit, hnone]
  rfl

/-- The repeated-variable promise output parses, validates and has exact distance `3`. -/
theorem invalidPromiseReductionFixture :
    pairHasDistance (reduceSATPromise invalidRepeatedVariableFormula) 3 :=
  reduceSATPromise_no_distance invalidRepeatedVariableFormula
    repeatedVariableFormula_notEUThreeSAT

/-- The eight-clause formula is outside exact-three SAT, and its ordinary wire is rejected. -/
theorem allEightSignsOrdinaryReductionFixture :
    allEightSignVectors ∉ EUThreeSAT ∧ reduceSAT allEightSignVectors ∉ problem := by
  refine ⟨allEightSignVectors_notEUThreeSAT, ?_⟩
  intro hwire
  exact allEightSignVectors_notEUThreeSAT ((reduceSAT_iff allEightSignVectors).mpr hwire)

/-- Each clause in the eight-sign formula has three distinct variables. -/
theorem allEightSignsSyntaxFixture : SyntaxOK allEightSignVectors :=
  allEightSignVectors_valid

/-- The eight-sign formula's promise output has exact distance `3`. -/
theorem allEightSignsPromiseReductionFixture :
    pairHasDistance (reduceSATPromise allEightSignVectors) 3 :=
  reduceSATPromise_no_distance allEightSignVectors allEightSignVectors_notEUThreeSAT

/-- The all-eight-sign CNF is emitted through the certified mask, grade and row producers. -/
theorem allEightSignsProducerFixture :
    reduceSAT allEightSignVectors = emitMaskLists
      (maskToBirthLists allEightMaskInput, relationRows allEightMaskInput) := by
  calc
    reduceSAT allEightSignVectors = emitMask allEightMask := by
      simpa [reduceSAT, allEightMask] using
        emit_eq_emitMask_of_syntax allEightSignVectors allEightSignVectors_valid
    _ = emitMaskLists
        (maskToBirthLists allEightMaskInput, relationRows allEightMaskInput) := by
      simpa [allEightMaskInput] using emitMask_eq_emitMaskLists allEightMask

/-- The empty CNF is a YES instance for both reductions, with exact promised distance `1`. -/
theorem emptyCNFReductionFixture :
    ([] : CNF ℕ) ∈ EUThreeSAT ∧ reduceSAT ([] : CNF ℕ) ∈ problem ∧
      pairHasDistance (reduceSATPromise ([] : CNF ℕ)) 1 := by
  refine ⟨emptyCNF_memEUThreeSAT, ?_, ?_⟩
  · exact (reduceSAT_iff ([] : CNF ℕ)).mp emptyCNF_memEUThreeSAT
  · exact reduceSATPromise_yes_distance ([] : CNF ℕ) emptyCNF_memEUThreeSAT

/-- Sparse labels at `2^100` and above are densely relabeled, and both reductions preserve the YES
answer. -/
theorem sparseLargeLabelReductionFixture :
    sparseLargeLabelFormula ∈ EUThreeSAT ∧
      reduceSAT sparseLargeLabelFormula ∈ problem ∧
      pairHasDistance (reduceSATPromise sparseLargeLabelFormula) 1 := by
  refine ⟨sparseLabels_memEUThreeSAT, ?_, ?_⟩
  · exact (reduceSAT_iff sparseLargeLabelFormula).mp sparseLabels_memEUThreeSAT
  · exact reduceSATPromise_yes_distance sparseLargeLabelFormula sparseLabels_memEUThreeSAT

/-- The sparse-label CNF is emitted through the certified mask, grade and row producers without
constructing its matrices. -/
theorem sparseLargeLabelProducerFixture :
    reduceSAT sparseLargeLabelFormula = emitMaskLists
      (maskToBirthLists sparseLabelsMaskInput, relationRows sparseLabelsMaskInput) := by
  calc
    reduceSAT sparseLargeLabelFormula = emitMask sparseLabelsMask := by
      simpa [reduceSAT, sparseLabelsMask] using
        emit_eq_emitMask_of_syntax sparseLargeLabelFormula (by decide)
    _ = emitMaskLists
        (maskToBirthLists sparseLabelsMaskInput, relationRows sparseLabelsMaskInput) := by
      simpa [sparseLabelsMaskInput] using emitMask_eq_emitMaskLists sparseLabelsMask

/-- The strict estimator cutoff rejects equality at the gap threshold. -/
theorem strictCutoffAtThree : decide ((3 : ℚ) < 3) = false := by
  decide

/-- An estimate of `3` obeys the stated one-sided bounds at both promised distances. -/
theorem estimateThreeAllowedAtBothPromiseValues :
    1 ≤ ENNReal.ofReal (3 : ℝ) ∧ ENNReal.ofReal (3 : ℝ) ≤ (3 : ENNReal) * 1 ∧
      3 ≤ ENNReal.ofReal (3 : ℝ) ∧ ENNReal.ofReal (3 : ℝ) ≤ (3 : ENNReal) * 3 := by
  norm_num

/-- The fixed NO wire has sixteen ordered relation rows, in addition to the checked births,
coefficient lengths, diagonal rows, directed costs and `ridx 0 0 2` row. -/
theorem fixedPromiseWireShapeFixture :
    (relationRows (⟨1, fixedPromiseMask⟩ : MaskInput)).1.length = 16 ∧
      (relationRows (⟨1, fixedPromiseMask⟩ : MaskInput)).2.length = 16 := by
  decide +kernel

private def asymmetricLeftCode : PresCode :=
  ([defaultPointCode],
    ([defaultPointCode, defaultPointCode, defaultPointCode], [[false], [false], [false]]))

private def asymmetricRightCode : PresCode :=
  ([defaultPointCode, defaultPointCode],
    ([defaultPointCode, defaultPointCode, defaultPointCode, defaultPointCode],
      [[false, true], [false, false], [false, false], [false, false]]))

private def asymmetricPairCode : PairCode := (asymmetricLeftCode, asymmetricRightCode)

private def asymmetricInput : RawInput :=
  ⟨rawFromCode asymmetricLeftCode, rawFromCode asymmetricRightCode⟩

private def asymmetricValidated : ValidatedInput :=
  ⟨⟨asymmetricInput.left, by
      intro i j _ c
      fin_cases i <;> fin_cases j <;> fin_cases c <;>
        simp [asymmetricInput, rawFromCode, asymmetricLeftCode, defaultPointCode, pointCodeValue]⟩,
    ⟨asymmetricInput.right, by
      intro i j _ c
      fin_cases i <;> fin_cases j <;> fin_cases c <;>
        simp [asymmetricInput, rawFromCode, asymmetricRightCode, defaultPointCode, pointCodeValue]⟩⟩

private def asymmetricWitness : List Bool :=
  List.ofFn fun i : Fin 39 => decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 32)

example : (asymmetricPairCode.1.1.length, asymmetricPairCode.2.1.length,
    asymmetricPairCode.1.2.1.length, asymmetricPairCode.2.2.1.length) = (1, 2, 3, 4) := by
  decide

example : wireBits asymmetricPairCode = 39 := by decide

example : wireCertificateCheck (asymmetricPairCode, asymmetricWitness) = true ↔
    ValidAt 1 asymmetricValidated.left asymmetricValidated.right
      (decode asymmetricValidated.left asymmetricValidated.right asymmetricWitness (by
        rw [← wireBits_eq_bits asymmetricPairCode asymmetricInput asymmetricValidated
          (by rfl)
          (validateInput_eq_ok_of_support asymmetricInput asymmetricValidated.left.support
            asymmetricValidated.right.support)]
        decide)) := by
  exact wireCertificateCheck_iff asymmetricPairCode asymmetricInput asymmetricValidated
    asymmetricWitness (by rfl)
    (validateInput_eq_ok_of_support asymmetricInput asymmetricValidated.left.support
      asymmetricValidated.right.support) (by decide)

example : wireBits asymmetricPairCode ≤ (encPair asymmetricPairCode).length ^ 2 := by
  exact wireBits_le_encodedInput_sq asymmetricPairCode asymmetricInput asymmetricValidated
    (by rfl)
    (validateInput_eq_ok_of_support asymmetricInput asymmetricValidated.left.support
      asymmetricValidated.right.support)

example (e : PairCode → ℚ)
    (he : ComputableInPolyTime e encPair encRat)
    (hyes : ∀ z ∈ distancePromise.yes,
      1 ≤ ENNReal.ofReal (e z : ℝ) ∧ ENNReal.ofReal (e z : ℝ) ≤ (2 : ENNReal) * 1)
    (hno : ∀ z ∈ distancePromise.no,
      3 ≤ ENNReal.ofReal (e z : ℝ) ∧ ENNReal.ofReal (e z : ℝ) ≤ (2 : ENNReal) * 3)
    {α : Type*} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc :=
  estimator_implies_P_eq_NP 2 e (by norm_num) (by norm_num) he hyes hno enc

example : Cslib.Complexity.NPComplete encPair problem := one_npComplete

example : PromiseProblem.NPHard encPair distancePromise := distancePromise_npHard

end TDA.Persistence.InterleavingComplexity

