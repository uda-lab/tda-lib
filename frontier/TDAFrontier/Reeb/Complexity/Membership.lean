import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import TDA.Reeb.Complexity.MergeBridge
import TDA.Reeb.Complexity.Wire
import TDAFrontier.Reeb.Complexity.CheckCost
import TDAFrontier.Reeb.Complexity.Encoding

/-! # Membership of the interleaving languages in NP

A certificate for a decision code `x` is a witness of `verifyExact` of length `payload x`, padded
by false bits to the length `membershipBound.eval (encDecision x).length`. `verifyR` splits a
certificate at `payload x` and checks both parts. `verifyM` also requires the syntax of merge
trees, for which a strict-cut merge interleaving exists exactly when a Reeb interleaving does. -/

set_option autoImplicit false

open Cslib.Complexity Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

/-- The certificate length as a polynomial in the length of the encoded input. -/
noncomputable def membershipBound : Polynomial ℕ := 20 * (Polynomial.X + 1) ^ 4

/-- The Reeb verifier on a padded certificate: the first `payload x` bits are a witness, and all
later bits are false. -/
def verifyR : DecisionCode × List Bool → Bool
  | (x, w) => verifyExact (x, w.take (payload x)) && (w.drop (payload x)).all (fun b => !b)

/-- The merge verifier on a padded certificate: the code has merge syntax and passes `verifyR`. -/
def verifyM : DecisionCode × List Bool → Bool
  | (x, w) => validMerge x && verifyR (x, w)

/-- The padded Reeb verifier runs in polynomial time. -/
theorem verifyR_poly :
    ComputableInPolyTime verifyR (encProd encDecision encBits) encBool := by
  have hx := ComputableInPolyTime.fst encDecision encBits
  have hw := ComputableInPolyTime.snd encDecision encBits
  have hk := payload_poly.comp hx
  exact ComputableInPolyTime.bool_and'
    (verifyExact_poly.comp (hx.prod (ComputableInPolyTime.bitsTakeWithInput hw hk)))
    (ComputableInPolyTime.bitsAllWithInput
      (test := fun (_ : DecisionCode × List Bool) b => !b)
      (ComputableInPolyTime.bitsDropWithInput hw hk)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd _ encBool)))

/-- The padded merge verifier runs in polynomial time. -/
theorem verifyM_poly :
    ComputableInPolyTime verifyM (encProd encDecision encBits) encBool :=
  ComputableInPolyTime.bool_and'
    (validMerge_poly.comp (ComputableInPolyTime.fst encDecision encBits)) verifyR_poly

private theorem merge_guard_iff (x : DecisionCode) :
    x ∈ mergeProblem ↔ validMerge x = true ∧ x ∈ reebProblem := by
  rw [mem_mergeProblem_iff, mem_reebProblem_iff, validMerge_eq_isSome]
  cases h : readM x with
  | none => simp
  | some s =>
    obtain ⟨n, g, X, Y, r⟩ := s
    simpa [readR_of_readM h] using treeAt_iff g X Y .strict (eps r)

private theorem membershipBound_eval (l : ℕ) : membershipBound.eval l = 20 * (l + 1) ^ 4 := by
  simp [membershipBound]

private theorem verifyR_exact_iff (x : DecisionCode) :
    x ∈ reebProblem ↔ ∃ w : List Bool,
      w.length = membershipBound.eval ((encDecision x).length) ∧ verifyR (x, w) = true := by
  refine mem_iff_exists_certificate_of_padding (fun a w _ h => ?_) (fun a ha => ?_) x
  · rw [verifyR, Bool.and_eq_true] at h
    exact (verifyExact_iff a).1 ⟨_, h.1⟩
  · obtain ⟨z, hz⟩ := (verifyExact_iff a).2 ha
    have hlen := verifyExact_length a z hz
    refine ⟨z, ?_, fun k => ?_⟩
    · rw [hlen, membershipBound_eval]
      exact payload_le a
    · simp [verifyR, ← hlen, hz]

private theorem verifyM_exact_iff (x : DecisionCode) :
    x ∈ mergeProblem ↔ ∃ w : List Bool,
      w.length = membershipBound.eval ((encDecision x).length) ∧ verifyM (x, w) = true :=
  (merge_guard_iff x).trans (mem_iff_exists_certificate_guard validMerge verifyR_exact_iff x)

/-- Reeb interleaving on valid finite common-grid codes under `encDecision`, with the
nonnegative rational radius supplied in the input, is in NP. -/
theorem reeb_mem_NP : reebProblem ∈ NP encDecision :=
  mem_NP.2 ⟨membershipBound, verifyR, verifyR_poly, verifyR_exact_iff⟩

/-- Strict-cut merge interleaving on valid finite common-grid codes under `encDecision`, with the
nonnegative rational radius supplied in the input and valid merge syntax, is in NP. -/
theorem merge_mem_NP : mergeProblem ∈ NP encDecision :=
  mem_NP.2 ⟨membershipBound, verifyM, verifyM_poly, verifyM_exact_iff⟩

end TDA.Reeb.Complexity
