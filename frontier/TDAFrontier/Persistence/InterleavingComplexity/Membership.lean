import TDAFrontier.Persistence.InterleavingComplexity.Certificate
import TDA.Persistence.InterleavingComplexity.Wire.Emitter
import TDA.Persistence.InterleavingComplexity.Check
import TDA.Persistence.InterleavingComplexity.CheckEncoding
import CslibFrontier.Computability.Complexity.Classes.NP

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity

/-- Check an exact certificate prefix and require every following bit to be false. -/
def verify (x : PairCode × List Bool) : Bool :=
  wireCertificateCheck (x.1, x.2.take (wireBits x.1)) &&
    (x.2.drop (wireBits x.1)).all fun b => !b

/-- The wire verifier accepts exactly parsed, supported inputs with a valid prefix and false tail.
-/
theorem verify_iff (z : PairCode) (w : List Bool) :
    verify (z, w) = true ↔
      ∃ I, parse z = some I ∧ wireBits z ≤ w.length ∧
        checkOne I (w.take (wireBits z)) = true ∧
        (w.drop (wireBits z)).all (fun b => !b) = true := by
  change (wireCertificateCheck (z, w.take (wireBits z)) &&
    (w.drop (wireBits z)).all (fun b => !b)) = true ↔ _
  rw [Bool.and_eq_true_iff]
  constructor
  · rintro ⟨hcheck, htail⟩
    have hguard :
        (gradedSupportOK z && decide ((w.take (wireBits z)).length = wireBits z)) = true := by
      cases hs : gradedSupportOK z <;>
        cases hl : decide ((w.take (wireBits z)).length = wireBits z) <;>
        simp_all [wireCertificateCheck]
    have hguardParts := Bool.and_eq_true_iff.mp hguard
    obtain ⟨I, hp, hsleft, hsright⟩ :=
      (gradedSupportOK_eq_true_iff z).mp hguardParts.1
    have hval : validateInput I = .ok
        ⟨⟨I.left, (supportCheck_eq_true_iff I.left).mp hsleft⟩,
          ⟨I.right, (supportCheck_eq_true_iff I.right).mp hsright⟩⟩ :=
      validateInput_eq_ok_of_support I
        ((supportCheck_eq_true_iff I.left).mp hsleft)
        ((supportCheck_eq_true_iff I.right).mp hsright)
    let J : ValidatedInput :=
      ⟨⟨I.left, (supportCheck_eq_true_iff I.left).mp hsleft⟩,
        ⟨I.right, (supportCheck_eq_true_iff I.right).mp hsright⟩⟩
    have hprefix : (w.take (wireBits z)).length = wireBits z :=
      of_decide_eq_true hguardParts.2
    have hscan : wireCertificateCheck (z, w.take (wireBits z)) = true := hcheck
    have hvalid := (wireCertificateCheck_iff z I J (w.take (wireBits z)) hp hval
      hprefix).mp hscan
    have hbits : (w.take (wireBits z)).length = bits J.left J.right := by
      rw [← wireBits_eq_bits z I J hp hval]
      exact hprefix
    have hcheckOne : checkOne I (w.take (wireBits z)) = true :=
      (checkOne_witness_iff I (w.take (wireBits z))).2 ⟨J, hval, hbits, hvalid⟩
    have htakeLe : (w.take (wireBits z)).length ≤ w.length := by
      simp only [List.length_take]
      exact Nat.min_le_right _ _
    exact ⟨I, hp, by omega, hcheckOne, htail⟩
  · rintro ⟨I, hp, hlen, hcheckOne, htail⟩
    obtain ⟨J, hval, hbits, hvalid⟩ :=
      (checkOne_witness_iff I (w.take (wireBits z))).mp hcheckOne
    have hprefix : (w.take (wireBits z)).length = wireBits z := by
      simp [List.length_take, Nat.min_eq_left hlen]
    have hscan : wireCertificateCheck (z, w.take (wireBits z)) = true :=
      (wireCertificateCheck_iff z I J (w.take (wireBits z)) hp hval hprefix).mpr hvalid
    exact ⟨hscan, htail⟩

/-- The fixed exact certificate length, quadratic in the encoded input size. -/
noncomputable def membershipPolynomial : Polynomial ℕ :=
  Polynomial.C 2 * (Polynomial.X + 1)^2

private theorem encodedInput_sq_le_membershipPolynomial (z : PairCode) :
    (encPair z).length ^ 2 ≤ membershipPolynomial.eval (encPair z).length := by
  simp [membershipPolynomial]
  have hpow : (encPair z).length ^ 2 ≤ ((encPair z).length + 1)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-- Membership is witnessed by a certificate of exactly the prescribed polynomial length. -/
theorem verify_exactLength_iff (z : PairCode) :
    z ∈ problem ↔ ∃ w : List Bool,
      w.length = membershipPolynomial.eval (encPair z).length ∧ verify (z, w) = true := by
  have hpad : ∀ z, z ∈ problem ↔
      ∃ w : List Bool, w.length = membershipPolynomial.eval (encPair z).length ∧
        verify (z, w) = true :=
    mem_iff_exists_certificate_of_padding
      (enc := encPair) (p := membershipPolynomial) (V := verify) (A := problem)
      (by
        intro z w hw hverify
        obtain ⟨I, hp, -, hcheck, -⟩ := (verify_iff z w).mp hverify
        exact ⟨I, hp, (checkOne_iff I).mp ⟨w.take (wireBits z), hcheck⟩⟩)
      (by
        intro z hz
        rcases hz with ⟨I, hp, hyes⟩
        rcases hyes with ⟨J, hval, hinter⟩
        obtain ⟨u, hu⟩ := (checkOne_iff I).mpr ⟨J, hval, hinter⟩
        have hbits := checkOne_length hval hu
        have hwire : wireBits z = bits J.left J.right := wireBits_eq_bits z I J hp hval
        have hulen : u.length = wireBits z := hbits.trans hwire.symm
        have hbound := wireBits_le_encodedInput_sq z I J hp hval
        have hbudget : u.length ≤ membershipPolynomial.eval (encPair z).length := by
          rw [hulen]
          exact hbound.trans (encodedInput_sq_le_membershipPolynomial z)
        refine ⟨u, hbudget, ?_⟩
        intro k
        apply (verify_iff z (u ++ List.replicate k false)).2
        refine ⟨I, hp, ?_, ?_, ?_⟩
        · rw [List.length_append, List.length_replicate, hulen]
          omega
        · simpa [hulen] using hu
        · simp [hulen])
  exact hpad z

/-- The total verifier runs in polynomial time on the full encoded input and witness. -/
private theorem certificateChecks_poly :
    ComputableInPolyTime verify (encProd encPair encBits) encBool := by
  have hsplit : ComputableInPolyTime wireLayout (encProd encPair encBits)
      (encProd encUnary (encProd encBits encBits)) := wireLayout_poly
  have hpairs := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).comp hsplit
  have hprefix := (ComputableInPolyTime.fst encBits encBits).comp hpairs
  have hsuffix := (ComputableInPolyTime.snd encBits encBits).comp hpairs
  have hscanInput := (ComputableInPolyTime.fst encPair encBits).prod hprefix
  have hcheck := wireCertificateCheck_poly.comp hscanInput
  have hfalse : ComputableInPolyTime
      (fun x : (PairCode × List Bool) × Bool => !x.2)
      (encProd (encProd encPair encBits) encBool) encBool := by
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.snd (encProd encPair encBits) encBool)
  have htail := ComputableInPolyTime.bitsAllWithInput
    (test := fun _ b => !b) hsuffix hfalse
  have h := ComputableInPolyTime.bool_and.comp (hcheck.prod htail)
  unfold verify
  simpa [Function.comp_def, wireLayout] using h

/-- The full verifier runs in polynomial time under the encoded instance-witness pair. -/
theorem verify_poly :
    ComputableInPolyTime verify (encProd encPair encBits) encBool := certificateChecks_poly

/-- The full validated rational input problem belongs to NP under `encPair`. -/
theorem one_mem_NP : problem ∈ NP encPair := by
  exact mem_NP.2 ⟨membershipPolynomial, verify, verify_poly,
    verify_exactLength_iff⟩

end TDA.Persistence.InterleavingComplexity
