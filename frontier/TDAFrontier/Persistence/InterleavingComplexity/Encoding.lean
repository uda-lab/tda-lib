import TDA.Persistence.InterleavingComplexity.CheckEncoding
import TDA.Persistence.InterleavingComplexity.Wire.Emitter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Tactic.PolyTime

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput
open Turing.MultiTapeTM

/-- Encode one rational code using its sign, magnitude and denominator fields. -/
def encRatCode : RatCode ↪ List Bool := encProd encBool (encProd encNat encNat)

/-- Encode both rational coordinates of a point code. -/
def encPointCode : PointCode ↪ List Bool := encProd encRatCode encRatCode

/-- Encode generator grades, relation grades and framed Boolean coefficient rows. -/
def encPresCode : PresCode ↪ List Bool :=
  encProd (encList encPointCode)
    (encProd (encList encPointCode) (encList (encList encBool)))

/-- Encode a pair of rationally graded presentations with the parser's exact nesting. -/
def encPair : PairCode ↪ List Bool := encProd encPresCode encPresCode

/-- The six certificate blocks' total number of bits from the four list counts. -/
def wireBits (z : PairCode) : ℕ :=
  let m := z.1.1.length
  let n := z.2.1.length
  let p := z.1.2.1.length
  let q := z.2.2.1.length
  2 * m * n + 2 * p * q + p * m + q * n

/-- Accept precisely the pair codes that the TDA parser accepts. -/
def wireShapeOK (z : PairCode) : Bool := (parse z).isSome

/-- Split the raw certificate bits at the input-dependent six-block length. -/
def wireLayout (p : PairCode × List Bool) : ℕ × (List Bool × List Bool) :=
  (wireBits p.1, (p.2.take (wireBits p.1), p.2.drop (wireBits p.1)))

private theorem validateInput_raw_eq (I : RawInput) (J : ValidatedInput)
    (h : validateInput I = .ok J) : J.left.raw = I.left ∧ J.right.raw = I.right := by
  unfold validateInput at h
  cases hleft : validate I.left with
  | error e =>
    rw [hleft] at h
    change Except.error e = Except.ok J at h
    cases h
  | ok left =>
    cases hright : validate I.right with
    | error e =>
      rw [hleft, hright] at h
      change Except.error e = Except.ok J at h
      cases h
    | ok right =>
      rw [hleft, hright] at h
      have hpair : ValidatedInput.mk left right = J := by
        change Except.ok (ValidatedInput.mk left right) = Except.ok J at h
        injection h with hpair
      have hleftRaw : left.raw = I.left := by
        unfold validate at hleft
        split at hleft
        · injection hleft with hX
          cases hX
          rfl
        · contradiction
      have hrightRaw : right.raw = I.right := by
        unfold validate at hright
        split at hright
        · injection hright with hX
          cases hX
          rfl
        · contradiction
      cases hpair
      exact ⟨hleftRaw, hrightRaw⟩

private def pointWireShapeOK (point : PointCode) : Bool :=
  decide (0 < point.1.2.2) && decide (0 < point.2.2.2)

private def presentationWireShapeOK (p : PresCode) : Bool :=
  (decide (p.2.2.length = p.2.1.length) &&
    p.2.2.all (fun row => decide (row.length = p.1.length))) &&
    (p.1.all pointWireShapeOK && p.2.1.all pointWireShapeOK)

private def wireShapeScan (z : PairCode) : Bool :=
  presentationWireShapeOK z.1 && presentationWireShapeOK z.2

private theorem parsePresentation_isSome_eq_wireShape (p : PresCode) :
    (parsePresentation p).isSome = presentationWireShapeOK p := by
  have hparser := parsePresentation_isSome_iff p
  have hscan : presentationWireShapeOK p = true ↔
      p.2.2.length = p.2.1.length ∧
        (∀ row ∈ p.2.2, row.length = p.1.length) ∧
        (∀ point ∈ p.1, 0 < point.1.2.2 ∧ 0 < point.2.2.2) ∧
        (∀ point ∈ p.2.1, 0 < point.1.2.2 ∧ 0 < point.2.2.2) := by
    unfold presentationWireShapeOK pointWireShapeOK
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hcount, hrows⟩, hpoints, hrelations⟩
      exact ⟨hcount, hrows, hpoints, hrelations⟩
    · rintro ⟨hcount, hrows, hpoints, hrelations⟩
      exact ⟨⟨hcount, hrows⟩, hpoints, hrelations⟩
  cases hp : (parsePresentation p).isSome with
  | false =>
    cases hs : presentationWireShapeOK p with
    | false => rfl
    | true =>
      have hcond := hscan.mp hs
      have htrue := hparser.mpr hcond
      simp [hp] at htrue
  | true =>
    cases hs : presentationWireShapeOK p with
    | false =>
      have hcond := hparser.mp hp
      have htrue := hscan.mpr hcond
      simp [hs] at htrue
    | true => rfl

private theorem wireShapeOK_eq_scan (z : PairCode) :
    wireShapeOK z = wireShapeScan z := by
  have hleft := parsePresentation_isSome_eq_wireShape z.1
  have hright := parsePresentation_isSome_eq_wireShape z.2
  unfold wireShapeOK wireShapeScan
  rw [← hleft, ← hright]
  cases hl : parsePresentation z.1 <;> cases hr : parsePresentation z.2 <;>
    simp [parse, hl, hr]

/-- Wire length agrees with the existing checker length on every validated parsed pair. -/
theorem wireBits_eq_bits (z : PairCode) (I : RawInput) (J : ValidatedInput)
    (hp : parse z = some I) (hv : validateInput I = .ok J) :
    wireBits z = bits J.left J.right := by
  have hcounts := parse_counts hp
  have hraw := validateInput_raw_eq I J hv
  rw [bits_eq]
  simp only [wireBits, hraw.1, hraw.2, hcounts.1, hcounts.2.1,
    hcounts.2.2.1, hcounts.2.2.2]

/-- Every parsed occurrence contributes a delimiter bit to the nested pair encoding. -/
theorem parsedOccurrences_le_encodedInput (z : PairCode) (I : RawInput)
    (hp : parse z = some I) :
    I.left.generatorCount + I.right.generatorCount + I.left.relationCount +
      I.right.relationCount ≤ (encPair z).length := by
  have hcounts := parse_counts hp
  have hleft : z.1.1.length + z.1.2.1.length ≤ (encPresCode z.1).length := by
    rw [encPresCode, length_encProd, length_encProd]
    have hg := length_le_length_encList encPointCode z.1.1
    have hr := length_le_length_encList encPointCode z.1.2.1
    omega
  have hright : z.2.1.length + z.2.2.1.length ≤ (encPresCode z.2).length := by
    rw [encPresCode, length_encProd, length_encProd]
    have hg := length_le_length_encList encPointCode z.2.1
    have hr := length_le_length_encList encPointCode z.2.2.1
    omega
  have hpair : (encPresCode z.1).length + (encPresCode z.2).length ≤
      (encPair z).length := by
    rw [encPair, length_encProd]
    omega
  rw [hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2]
  omega

/-- For an input `z` that parses and validates, the certificate length `wireBits z` is at most
`(encPair z).length ^ 2`, the square of the encoded input length. -/
theorem wireBits_le_encodedInput_sq (z : PairCode) (I : RawInput) (J : ValidatedInput)
    (hp : parse z = some I) (hv : validateInput I = .ok J) :
    wireBits z ≤ (encPair z).length ^ 2 := by
  rw [wireBits_eq_bits z I J hp hv, bits_eq]
  have hraw := validateInput_raw_eq I J hv
  have hcounts := parse_counts hp
  rw [hraw.1, hraw.2, hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2]
  let m := z.1.1.length
  let n := z.2.1.length
  let p := z.1.2.1.length
  let q := z.2.2.1.length
  have hocc := parsedOccurrences_le_encodedInput z I hp
  rw [hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2] at hocc
  have hform : 2 * m * n + 2 * p * q + p * m + q * n ≤
      (m + n + p + q) ^ 2 := by
    calc
      _ ≤ 2 * m * n + 2 * p * q + p * m + q * n +
          (m * m + n * n + p * p + q * q + m * p + 2 * m * q + 2 * n * p + n * q) :=
        Nat.le_add_right _ _
      _ = (m + n + p + q) ^ 2 := by ring
  calc
    _ = 2 * m * n + 2 * p * q + p * m + q * n := by rfl
    _ ≤ (m + n + p + q) ^ 2 := hform
    _ ≤ (encPair z).length ^ 2 := by
      apply Nat.pow_le_pow_left
      exact hocc

/-- The parser's shape and denominator scan runs in polynomial time. -/
theorem wireShapeOK_poly : ComputableInPolyTime wireShapeOK encPair encBool := by
  have hscan : ComputableInPolyTime wireShapeScan encPair encBool := by
    polytime [wireShapeScan, presentationWireShapeOK, pointWireShapeOK]
  have heq : wireShapeOK = wireShapeScan := funext wireShapeOK_eq_scan
  rw [heq]
  exact hscan

/-- Computing the four counts and splitting certificate bits runs in polynomial time. -/
theorem wireLayout_poly :
    ComputableInPolyTime wireLayout (encProd encPair encBits)
      (encProd encUnary (encProd encBits encBits)) := by
  polytime [wireLayout, wireBits]

end TDA.Persistence.InterleavingComplexity
