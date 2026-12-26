import TDA.Persistence.InterleavingComplexity.Equivalence
import TDA.Persistence.InterleavingComplexity.Check
import TDA.Persistence.Morse.Optimal.Checker
import TDA.Persistence.Morse.Optimal.Threshold
import TDA.Persistence.Reduction.FiniteInput

set_option autoImplicit false

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.InterleavingComplexity
open TDA.Persistence.CoordinateShift
open scoped NNReal Matrix

namespace TDA.Persistence.AlgebraicCertificatesClientExamples

/-- Two generators related by one nonzero row, with grades that permit the relation. -/
def twoGeneratorRaw : RawPresentation where
  generatorCount := 2
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 1
  coefficients := fun _ _ => 1

def clientPresentation : ValidatedPresentation where
  raw := twoGeneratorRaw
  support := by
    intro i j hne c
    change (0 : ℚ) ≤ 1
    norm_num

def selfCertificate : Cert clientPresentation clientPresentation where
  A := 1
  B := 1
  U := 1
  V := 1
  H := 0
  K := 0

private theorem shift_one_mono (a : Grade) : a ≤ translation 1 a := by
  intro c
  rw [CoordinateShift.translation_apply]
  exact le_add_of_nonneg_right (by norm_num)

theorem selfCertificate_valid :
    ValidAt 1 clientPresentation clientPresentation selfCertificate := by
  apply ValidAt.intro
  · intro i j hij
    have hEq : i = j := by
      by_contra hne
      simp [selfCertificate, hne] at hij
    subst j
    exact shift_one_mono (gen clientPresentation i)
  · intro i j hij
    have hEq : i = j := by
      by_contra hne
      simp [selfCertificate, hne] at hij
    subst j
    exact shift_one_mono (gen clientPresentation i)
  · intro i j hij
    have hEq : i = j := by
      by_contra hne
      simp [selfCertificate, hne] at hij
    subst j
    exact shift_one_mono (rel clientPresentation i)
  · intro i j hij
    have hEq : i = j := by
      by_contra hne
      simp [selfCertificate, hne] at hij
    subst j
    exact shift_one_mono (rel clientPresentation i)
  · intro i j hij
    simp [selfCertificate] at hij
  · intro i j hij
    simp [selfCertificate] at hij
  · simp [selfCertificate]
  · simp [selfCertificate]
  · ext i j
    simp [selfCertificate, CharTwo.add_self_eq_zero]
  · ext i j
    simp [selfCertificate, CharTwo.add_self_eq_zero]

theorem certificate_gives_interleaving :
    Nonempty (CoordinateInterleaving 1 clientPresentation.presentedModule
      clientPresentation.presentedModule) :=
  (cert_iff 1 clientPresentation clientPresentation).mp
    ⟨selfCertificate, selfCertificate_valid⟩

theorem supplied_interleaving_gives_certificate :
    ∃ w : Cert clientPresentation clientPresentation,
      ValidAt 1 clientPresentation clientPresentation w :=
  (cert_iff 1 clientPresentation clientPresentation).mpr
    ⟨CoordinateInterleaving.refl 1 clientPresentation.presentedModule⟩

def rawPair : RawInput := ⟨clientPresentation.raw, clientPresentation.raw⟩

def validatedPair : ValidatedInput := ⟨clientPresentation, clientPresentation⟩

theorem rawPair_validated : validateInput rawPair = .ok validatedPair := by
  simpa only [rawPair, validatedPair] using
    (validateInput_eq_ok_of_support rawPair clientPresentation.support
      clientPresentation.support)

theorem encoded_certificate_accepted :
    checkOne rawPair (encode clientPresentation clientPresentation selfCertificate) = true := by
  apply (checkOne_witness_iff rawPair _).mpr
  refine ⟨validatedPair, rawPair_validated, encode_length clientPresentation
    clientPresentation selfCertificate, ?_⟩
  simpa only [validatedPair, decode_encode] using selfCertificate_valid

theorem accepted_bits_recover_interleaving (w : List Bool)
    (hAccepted : checkOne rawPair w = true) :
    ∃ J : ValidatedInput, validateInput rawPair = .ok J ∧
      Nonempty (CoordinateInterleaving 1 J.left.presentedModule J.right.presentedModule) := by
  rcases (checkOne_witness_iff rawPair w).mp hAccepted with
    ⟨J, hValidated, hLength, hCertificate⟩
  exact ⟨J, hValidated,
    (cert_iff 1 J.left J.right).mp
      ⟨decode J.left J.right w hLength, hCertificate⟩⟩

example :
    ∃ J : ValidatedInput, validateInput rawPair = .ok J ∧
      Nonempty (CoordinateInterleaving 1 J.left.presentedModule J.right.presentedModule) :=
  accepted_bits_recover_interleaving
    (encode clientPresentation clientPresentation selfCertificate)
    encoded_certificate_accepted

theorem encoder_recovers_acceptance_from_interleaving :
    ∃ w, checkOne rawPair w = true := by
  apply (checkOne_iff rawPair).mpr
  exact ⟨validatedPair, rawPair_validated,
    ⟨CoordinateInterleaving.refl 1 clientPresentation.presentedModule⟩⟩

#eval checkOne rawPair (encode clientPresentation clientPresentation selfCertificate)
#eval checkOne rawPair []

open TDA.Persistence.Morse.Optimal

def pathGraph : Graph where
  n := 3
  edges := [((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))]
  lt := by decide
  unique := by decide

def pathCover : Finset (Fin 3) := {(1 : Fin 3)}

private theorem middle_mem_pathCover : (1 : Fin 3) ∈ pathCover := by
  apply Finset.mem_singleton.mpr
  apply Fin.ext
  rfl

theorem pathGraph_cover :
    covers pathGraph pathCover ∧ pathCover.card ≤ 1 := by
  constructor
  · intro e he
    change e ∈ [((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))] at he
    rcases List.mem_cons.mp he with hedge | he
    · subst e
      exact Or.inr middle_mem_pathCover
    · have hedge : e = ((1 : Fin 3), (2 : Fin 3)) := List.mem_singleton.mp he
      subst e
      exact Or.inl middle_mem_pathCover
  · simp [pathCover]

theorem pathGraph_reaches_threshold :
    reaches (target pathGraph) (capacity pathGraph - 1) :=
  (cover_iff_reaches pathGraph 1).mp ⟨pathCover, pathGraph_cover.1, pathGraph_cover.2⟩

theorem pathGraph_has_checked_pairs :
    ∃ ps : TDA.Persistence.Morse.MatchingInput.Pairs (input pathGraph),
      capacity pathGraph - 1 ≤ ps.length ∧
        ∃ rank : Fin (input pathGraph).length → ℕ,
          TDA.Persistence.Morse.MatchingInput.check (input pathGraph) ps rank = true :=
  (reaches_iff_checked pathGraph (capacity pathGraph - 1)).mp pathGraph_reaches_threshold

private def matchingCheckInput : TDA.Persistence.Reduction.FiniteInput.Input :=
  [(({0} : Finset ℕ), (0 : ℤ)), (({1} : Finset ℕ), 0), (({0, 1} : Finset ℕ), 0)]

private def matchingCheckPairs : TDA.Persistence.Morse.MatchingInput.Pairs matchingCheckInput :=
  [((⟨0, by decide⟩ : Fin matchingCheckInput.length),
    (⟨2, by decide⟩ : Fin matchingCheckInput.length))]

private def matchingCheckInvalidPairs :
    TDA.Persistence.Morse.MatchingInput.Pairs matchingCheckInput :=
  [((⟨2, by decide⟩ : Fin matchingCheckInput.length),
    (⟨0, by decide⟩ : Fin matchingCheckInput.length))]

private def matchingCheckRank (i : Fin matchingCheckInput.length) : ℕ :=
  if i.val = 0 then 0 else if i.val = 2 then 1 else 2

#eval TDA.Persistence.Reduction.FiniteInput.validBool matchingCheckInput
#eval TDA.Persistence.Morse.MatchingInput.check
  matchingCheckInput matchingCheckPairs matchingCheckRank
#eval TDA.Persistence.Morse.MatchingInput.check
  matchingCheckInput matchingCheckInvalidPairs matchingCheckRank

end TDA.Persistence.AlgebraicCertificatesClientExamples
