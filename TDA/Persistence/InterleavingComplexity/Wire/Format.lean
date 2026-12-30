import TDA.Persistence.RationalPresentationInput
import TDA.Persistence.InterleavingComplexity.Gap
import TDA.Persistence.InterleavingComplexity.Staircase.Presentation
import Mathlib.Data.Nat.Size

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput

/-- A rational code stores a negative flag, a numerator magnitude and a denominator. -/
abbrev RatCode := Bool × ℕ × ℕ

/-- The two coordinate codes of one rational grade. -/
abbrev PointCode := RatCode × RatCode

/-- Generator grades, relation grades and relation-by-generator coefficient rows. -/
abbrev PresCode := List PointCode × List PointCode × List (List Bool)

/-- A pair of coded rationally graded presentations. -/
abbrev PairCode := PresCode × PresCode

/-- A raw list of clauses of signed natural variable names. `SyntaxOK` requires exactly three
literals with distinct variable names in each clause. -/
abbrev CNFCode := List (List (ℕ × Bool))

/-- Decode the sign, numerator magnitude and denominator of one rational code. -/
def ratCodeValue (r : RatCode) : ℚ :=
  if r.1 then -((r.2.1 : ℚ) / r.2.2) else (r.2.1 : ℚ) / r.2.2

/-- Decode the two rational coordinates of a point code. -/
def pointCodeValue (p : PointCode) : Fin 2 → ℚ := fun c =>
  if c.val = 0 then ratCodeValue p.1 else ratCodeValue p.2

private def pointShape (p : PointCode) : Bool :=
  decide (0 < p.1.2.2) && decide (0 < p.2.2.2)

private def presentationShape (p : PresCode) : Bool :=
  decide (p.2.2.length = p.2.1.length) &&
    p.2.2.all (fun row => decide (row.length = p.1.length))

private def presentationDenominators (p : PresCode) : Bool :=
  p.1.all pointShape && p.2.1.all pointShape

def parsePresentation (p : PresCode) : Option RawPresentation :=
  if presentationShape p && presentationDenominators p then
    some
      { generatorCount := p.1.length
        relationCount := p.2.1.length
        generatorGrade := fun j c =>
          pointCodeValue (p.1.getD j.val ((false, 0, 1), (false, 0, 1))) c
        relationGrade := fun i c =>
          pointCodeValue (p.2.1.getD i.val ((false, 0, 1), (false, 0, 1))) c
        coefficients := fun i j =>
          if (p.2.2.getD i.val []).getD j.val false then (1 : ZMod 2) else 0 }
  else
    none

/-- Parsing succeeds exactly for rectangular coefficient rows and positive denominators. -/
theorem parsePresentation_isSome_iff (p : PresCode) :
    (parsePresentation p).isSome = true ↔
      p.2.2.length = p.2.1.length ∧
        (∀ row ∈ p.2.2, row.length = p.1.length) ∧
        (∀ point ∈ p.1, 0 < point.1.2.2 ∧ 0 < point.2.2.2) ∧
        (∀ point ∈ p.2.1, 0 < point.1.2.2 ∧ 0 < point.2.2.2) := by
  have hsome : (parsePresentation p).isSome = true ↔
      (presentationShape p && presentationDenominators p) = true := by
    simp [parsePresentation]
  rw [hsome]
  unfold presentationShape presentationDenominators pointShape
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hrows, hwidths⟩, hgenerators, hrelations⟩
    exact ⟨hrows, hwidths, hgenerators, hrelations⟩
  · rintro ⟨hrows, hwidths, hgenerators, hrelations⟩
    exact ⟨⟨hrows, hwidths⟩, hgenerators, hrelations⟩

/-- A successful parser preserves the generator and relation list counts. -/
theorem parsePresentation_counts {p : PresCode} {X : RawPresentation}
    (h : parsePresentation p = some X) :
    X.generatorCount = p.1.length ∧ X.relationCount = p.2.1.length := by
  unfold parsePresentation at h
  split at h
  · injection h with hX
    cases hX
    exact ⟨rfl, rfl⟩
  · contradiction

/-- A successful parser reads each generator grade from its corresponding point code. -/
theorem parsePresentation_generatorGrade_eq {p : PresCode} {X : RawPresentation}
    (h : parsePresentation p = some X) (j : Fin X.generatorCount) (c : Fin 2) :
    X.generatorGrade j c =
      pointCodeValue (p.1.getD j.val ((false, 0, 1), (false, 0, 1))) c := by
  unfold parsePresentation at h
  split at h
  · injection h with hX
    cases hX
    rfl
  · contradiction

/-- A successful parser reads each relation grade from its corresponding point code. -/
theorem parsePresentation_relationGrade_eq {p : PresCode} {X : RawPresentation}
    (h : parsePresentation p = some X) (i : Fin X.relationCount) (c : Fin 2) :
    X.relationGrade i c =
      pointCodeValue (p.2.1.getD i.val ((false, 0, 1), (false, 0, 1))) c := by
  unfold parsePresentation at h
  split at h
  · injection h with hX
    cases hX
    rfl
  · contradiction

/-- A successful parser reads each coefficient from its relation-by-generator Boolean row. -/
theorem parsePresentation_coefficient_eq {p : PresCode} {X : RawPresentation}
    (h : parsePresentation p = some X) (i : Fin X.relationCount)
    (j : Fin X.generatorCount) :
    X.coefficients i j =
      (if (p.2.2.getD i.val []).getD j.val false then (1 : ZMod 2) else 0) := by
  unfold parsePresentation at h
  split at h
  · injection h with hX
    cases hX
    rfl
  · contradiction

/-- Decode both coded presentations after their list shapes and denominators pass. -/
def parse (z : PairCode) : Option RawInput := do
  let left ← parsePresentation z.1
  let right ← parsePresentation z.2
  pure ⟨left, right⟩

/-- A successful pair parse preserves all four occurrence counts. -/
theorem parse_counts {z : PairCode} {I : RawInput} (h : parse z = some I) :
    I.left.generatorCount = z.1.1.length ∧
      I.left.relationCount = z.1.2.1.length ∧
      I.right.generatorCount = z.2.1.length ∧
      I.right.relationCount = z.2.2.1.length := by
  cases hp : parsePresentation z.1 with
  | none => simp [parse, hp] at h
  | some left =>
    cases hq : parsePresentation z.2 with
    | none => simp [parse, hp, hq] at h
    | some right =>
      have hpair : RawInput.mk left right = I := by
        simpa [parse, hp, hq] using h
      cases hpair
      exact ⟨(parsePresentation_counts hp).1, (parsePresentation_counts hp).2,
        (parsePresentation_counts hq).1, (parsePresentation_counts hq).2⟩

private def natWireSize (k : ℕ) : ℕ := 2 * Nat.size k + 1

private def ratWireSize (r : RatCode) : ℕ :=
  1 + natWireSize r.2.1 + natWireSize r.2.2

private def pointWireSize (p : PointCode) : ℕ :=
  ratWireSize p.1 + ratWireSize p.2

private def framedSize {α : Type} (size : α → ℕ) (xs : List α) : ℕ :=
  (xs.map size).sum + xs.length + 1

private def presentationWireSize (p : PresCode) : ℕ :=
  framedSize pointWireSize p.1 + framedSize pointWireSize p.2.1 +
    framedSize (framedSize (fun _ : Bool => 1)) p.2.2

/-- Count the concrete bit and framing sizes of every field in a pair code. -/
def wireSize (z : PairCode) : ℕ :=
  presentationWireSize z.1 + presentationWireSize z.2

/-- Count literal occurrences, including repeated variable names. -/
def literalCount (φ : CNFCode) : ℕ :=
  (φ.map List.length).sum

private def encodeRat (q : ℚ) : RatCode :=
  (decide (q.num < 0), q.num.natAbs, q.den)

private theorem ratCodeValue_encodeRat (q : ℚ) : ratCodeValue (encodeRat q) = q := by
  by_cases h : q.num < 0
  · have hq : (q.num : ℚ) < 0 := by exact_mod_cast h
    have hnum : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg hq]
    simp only [ratCodeValue, encodeRat, h, decide_true, ite_true]
    calc
      -((q.num.natAbs : ℚ) / q.den) = (q.num : ℚ) / q.den := by rw [hnum]; ring
      _ = q := Rat.num_div_den q
  · have hq : 0 ≤ (q.num : ℚ) := by exact_mod_cast (le_of_not_gt h)
    have hnum : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hq]
    simp only [ratCodeValue, encodeRat, h, decide_false]
    calc
      (q.num.natAbs : ℚ) / q.den = (q.num : ℚ) / q.den := by rw [hnum]
      _ = q := Rat.num_div_den q

private def encodePoint (p : Fin 2 → ℚ) : PointCode :=
  (encodeRat (p 0), encodeRat (p 1))

private theorem pointCodeValue_encodePoint (p : Fin 2 → ℚ) (c : Fin 2) :
    pointCodeValue (encodePoint p) c = p c := by
  fin_cases c <;> simp [pointCodeValue, encodePoint, ratCodeValue_encodeRat]

/-- Encode one raw rationally graded presentation with positive rational denominators. -/
def encodePresentation (X : RawPresentation) : PresCode :=
  (List.ofFn (fun j : Fin X.generatorCount => encodePoint (X.generatorGrade j)),
    List.ofFn (fun i : Fin X.relationCount => encodePoint (X.relationGrade i)),
    List.ofFn (fun i : Fin X.relationCount =>
      List.ofFn (fun j : Fin X.generatorCount => decide (X.coefficients i j = 1))))

private theorem decodeBit_encodeBit (x : ZMod 2) :
    (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by
  by_cases h : x = 1
  · simp [h]
  · have hz : x = 0 := by
      have hx : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      exact (hx x).resolve_right h
    simp [hz]

private theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  simp

private theorem getD_ofFn_cast {α : Type} {m n : ℕ} (h : m = n)
    (f : Fin n → α) (i : Fin m) (d : α) :
    (List.ofFn f).getD i.val d = f (Fin.cast h i) := by
  cases h
  simp

private theorem rawPresentation_ext_cast {X Y : RawPresentation}
    (hgen : X.generatorCount = Y.generatorCount)
    (hrel : X.relationCount = Y.relationCount)
    (hgg : ∀ j c, X.generatorGrade j c = Y.generatorGrade (Fin.cast hgen j) c)
    (hrg : ∀ i c, X.relationGrade i c = Y.relationGrade (Fin.cast hrel i) c)
    (hcoeff : ∀ i j, X.coefficients i j =
      Y.coefficients (Fin.cast hrel i) (Fin.cast hgen j)) : X = Y := by
  cases X with
  | mk xgen xrel xgg xrg xcoeff =>
    cases Y with
    | mk ygen yrel ygg yrg ycoeff =>
      cases hgen
      cases hrel
      have hgg' : xgg = ygg := by
        funext j c
        exact hgg j c
      have hrg' : xrg = yrg := by
        funext i c
        exact hrg i c
      have hcoeff' : xcoeff = ycoeff := by
        ext i j
        exact hcoeff i j
      cases hgg'
      cases hrg'
      cases hcoeff'
      rfl

private theorem parsePresentation_encodePresentation (X : RawPresentation) :
    parsePresentation (encodePresentation X) = some X := by
  have hshape : presentationShape (encodePresentation X) = true := by
    simp [presentationShape, encodePresentation, List.all_eq_true]
  have hden : presentationDenominators (encodePresentation X) = true := by
    simp [presentationDenominators, encodePresentation, pointShape, encodePoint,
      encodeRat, List.all_eq_true, Rat.den_pos]
  have hboth : (presentationShape (encodePresentation X) &&
      presentationDenominators (encodePresentation X)) = true := by
    simp [hshape, hden]
  unfold parsePresentation
  simp only [hboth, ite_true, Option.some.injEq]
  have hgen : (encodePresentation X).1.length = X.generatorCount := by
    simp [encodePresentation]
  have hrel : (encodePresentation X).2.1.length = X.relationCount := by
    simp [encodePresentation]
  refine rawPresentation_ext_cast hgen hrel ?_ ?_ ?_
  · intro j c
    change pointCodeValue
      ((List.ofFn (fun k : Fin X.generatorCount => encodePoint (X.generatorGrade k))).getD
        j.val ((false, 0, 1), (false, 0, 1))) c =
      X.generatorGrade (Fin.cast hgen j) c
    rw [getD_ofFn_cast hgen]
    exact pointCodeValue_encodePoint _ _
  · intro i c
    change pointCodeValue
      ((List.ofFn (fun k : Fin X.relationCount => encodePoint (X.relationGrade k))).getD
        i.val ((false, 0, 1), (false, 0, 1))) c =
      X.relationGrade (Fin.cast hrel i) c
    rw [getD_ofFn_cast hrel]
    exact pointCodeValue_encodePoint _ _
  · intro i j
    change (if List.getD
      (List.getD (List.ofFn (fun r : Fin X.relationCount =>
        List.ofFn (fun g : Fin X.generatorCount => decide (X.coefficients r g = 1))))
        i.val []) j.val false then (1 : ZMod 2) else 0) =
      X.coefficients (Fin.cast hrel i) (Fin.cast hgen j)
    rw [getD_ofFn_cast hrel, getD_ofFn_cast hgen]
    exact decodeBit_encodeBit _

/-- Parsing two encoded copies recovers the raw presentation pair exactly. -/
theorem parse_encodePresentation (X : RawPresentation) :
    parse (encodePresentation X, encodePresentation X) = some ⟨X, X⟩ := by
  simp [parse, parsePresentation_encodePresentation]

/-- Emit the two staircase presentations attached to a concrete inverse mask. -/
def emitMask {n : ℕ} (M : Mask n) : PairCode :=
  (encodePresentation (presentation (left M)).raw,
    encodePresentation (presentation (right M)).raw)

/-- Parsing an emitted mask recovers both concrete raw presentations exactly. -/
theorem parse_emitMask {n : ℕ} (M : Mask n) :
    parse (emitMask M) = some ⟨(presentation (left M)).raw, (presentation (right M)).raw⟩ := by
  simp [emitMask, parse, parsePresentation_encodePresentation]

private theorem validate_validated (X : ValidatedPresentation) :
    validate X.raw = .ok X := by
  have hcheck : supportCheck X.raw = true := (supportCheck_eq_true_iff X.raw).2 X.support
  simp [validate, hcheck]

/-- Every mask emission passes the existing graded-support validator exactly. -/
theorem validate_emitMask {n : ℕ} (M : Mask n) :
    validateInput ⟨(presentation (left M)).raw, (presentation (right M)).raw⟩ =
      .ok ⟨presentation (left M), presentation (right M)⟩ := by
  unfold validateInput
  rw [validate_validated, validate_validated]
  rfl

private def maskBanGNat {n : ℕ} (M : Mask n) (p q : ℕ) : Bool :=
  if hp : p < n then
    if hq : q < n then M.banG ⟨p, hp⟩ ⟨q, hq⟩ else false
  else false

private def maskBanFNat {n : ℕ} (M : Mask n) (p q : ℕ) : Bool :=
  if hp : p < n then
    if hq : q < n then M.banF ⟨p, hp⟩ ⟨q, hq⟩ else false
  else false

private theorem maskBanGNat_eq {n : ℕ} (M : Mask n) (p q : Fin n) :
    M.banG p q = maskBanGNat M p.val q.val := by
  simp [maskBanGNat, p.isLt, q.isLt]

private theorem maskBanFNat_eq {n : ℕ} (M : Mask n) (p q : Fin n) :
    M.banF p q = maskBanFNat M p.val q.val := by
  simp [maskBanFNat, p.isLt, q.isLt]

private theorem leftOffsetNat_le_three (n : ℕ) (banG : ℕ → ℕ → Bool) (i t : ℕ) :
    leftOffsetNat n banG i t ≤ 3 := by
  unfold leftOffsetNat
  split_ifs <;> omega

private theorem rightOffsetNat_le_three (n : ℕ) (banF : ℕ → ℕ → Bool) (j t : ℕ) :
    rightOffsetNat n banF j t ≤ 3 := by
  unfold rightOffsetNat
  split_ifs <;> omega

private theorem left_value_bound {n : ℕ} (M : Mask n) (i : Fin n)
    (t : Fin (width n)) (c : Fin 2) :
    ∃ k ≤ 8 * width n + 3,
      left M i t c = (k : ℚ) ∨ left M i t c = -(k : ℚ) := by
  let banG := maskBanGNat M
  have hG : ∀ p q : Fin n, M.banG p q = banG p.val q.val := by
    intro p q
    exact maskBanGNat_eq M p q
  have hform := left_apply_nat M banG hG i t
  fin_cases c
  · let k := 8 * t.val + leftOffsetNat n banG i.val t.val
    refine ⟨k, ?_, Or.inl ?_⟩
    · dsimp [k]
      have ht := t.isLt
      have ho := leftOffsetNat_le_three n banG i.val t.val
      omega
    · simpa [k, Nat.cast_add, Nat.cast_mul] using congrFun hform 0
  · let k := 8 * t.val
    refine ⟨k, ?_, Or.inr ?_⟩
    · dsimp [k]
      omega
    · simpa [k, Nat.cast_mul] using congrFun hform 1

private theorem right_value_bound {n : ℕ} (M : Mask n) (j : Fin n)
    (t : Fin (width n)) (c : Fin 2) :
    ∃ k ≤ 8 * width n + 3,
      right M j t c = (k : ℚ) ∨ right M j t c = -(k : ℚ) := by
  let banF := maskBanFNat M
  have hF : ∀ p q : Fin n, M.banF p q = banF p.val q.val := by
    intro p q
    exact maskBanFNat_eq M p q
  have hform := right_apply_nat M banF hF j t
  fin_cases c
  · let k := 8 * t.val + rightOffsetNat n banF j.val t.val
    refine ⟨k, ?_, Or.inl ?_⟩
    · dsimp [k]
      have ht := t.isLt
      have ho := rightOffsetNat_le_three n banF j.val t.val
      omega
    · simpa [k, Nat.cast_add, Nat.cast_mul] using congrFun hform 0
  · let k := 8 * t.val
    refine ⟨k, ?_, Or.inr ?_⟩
    · dsimp [k]
      omega
    · simpa [k, Nat.cast_mul] using congrFun hform 1

private theorem size_max_nat_cast (B a b : ℕ) (ha : a ≤ B) (hb : b ≤ B) :
    ∃ k ≤ B, max (a : ℚ) (b : ℚ) = (k : ℚ) := by
  refine ⟨max a b, max_le ha hb, ?_⟩
  simp

private theorem size_max_neg_nat_cast (B a b : ℕ) (ha : a ≤ B) (_hb : b ≤ B) :
    ∃ k ≤ B, max (-(a : ℚ)) (-(b : ℚ)) = -(k : ℚ) := by
  refine ⟨min a b, (min_le_left _ _).trans ha, ?_⟩
  simp [max_neg_neg]

private theorem encodeRat_size_bound (B : ℕ) (q : ℚ)
    (hq : ∃ k ≤ B, q = (k : ℚ) ∨ q = -(k : ℚ)) :
    (encodeRat q).2.1 ≤ B ∧ (encodeRat q).2.2 = 1 := by
  rcases hq with ⟨k, hk, hq | hq⟩
  · rw [hq]
    constructor
    · simpa [encodeRat] using hk
    · simp [encodeRat]
  · rw [hq]
    constructor
    · simpa [encodeRat] using hk
    · simp [encodeRat]

private theorem natWireSize_le (k B : ℕ) (hk : k ≤ B) :
    natWireSize k ≤ 2 * B + 1 := by
  have hs : Nat.size k ≤ k := Nat.size_le.2 k.lt_two_pow_self
  unfold natWireSize
  omega

private theorem ratWireSize_encodeRat_le (B : ℕ) (q : ℚ)
    (hq : ∃ k ≤ B, q = (k : ℚ) ∨ q = -(k : ℚ)) :
    ratWireSize (encodeRat q) ≤ 2 * B + 5 := by
  obtain ⟨hn, hd⟩ := encodeRat_size_bound B q hq
  unfold ratWireSize
  have hnum := natWireSize_le (encodeRat q).2.1 B hn
  have hden : natWireSize (encodeRat q).2.2 = 3 := by
    rw [hd]
    have hs : Nat.size 1 = 1 := by decide
    simp [natWireSize, hs]
  omega

private theorem encodePoint_wire_le (B : ℕ) (p : Fin 2 → ℚ)
    (hp : ∀ c, ∃ k ≤ B, p c = (k : ℚ) ∨ p c = -(k : ℚ)) :
    pointWireSize (encodePoint p) ≤ 4 * B + 10 := by
  have h0 := ratWireSize_encodeRat_le B (p 0) (hp 0)
  have h1 := ratWireSize_encodeRat_le B (p 1) (hp 1)
  unfold pointWireSize encodePoint
  calc
    ratWireSize (encodeRat (p 0)) + ratWireSize (encodeRat (p 1)) ≤
        (2 * B + 5) + (2 * B + 5) := Nat.add_le_add h0 h1
    _ = 4 * B + 10 := by omega

private theorem framedSize_ofFn_le {α : Type} {m : ℕ} (f : Fin m → α)
    (size : α → ℕ) (K : ℕ) (h : ∀ i, size (f i) ≤ K) :
    framedSize size (List.ofFn f) ≤ m * (K + 1) + 1 := by
  simp only [framedSize, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
  calc
    (∑ i : Fin m, size (f i)) + m + 1 ≤ (∑ _i : Fin m, K) + m + 1 := by
      exact Nat.add_le_add_right
        (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => h i) m) 1
    _ = m * (K + 1) + 1 := by simp [Nat.mul_add, Nat.add_comm]

private theorem coefficientRows_wire_eq {m g : ℕ} (f : Fin m → Fin g → Bool) :
    framedSize (framedSize (fun _ : Bool => 1))
      (List.ofFn fun i : Fin m => List.ofFn fun j : Fin g => f i j) =
        m * (2 * g + 2) + 1 := by
  simp [framedSize, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
  ring

private theorem leftGenerator_value_form {n : ℕ} (M : Mask n)
    (j : Fin (n * width n)) (c : Fin 2) :
    ∃ k ≤ 8 * width n + 3,
      (presentation (left M)).raw.generatorGrade j c = (k : ℚ) ∨
        (presentation (left M)).raw.generatorGrade j c = -(k : ℚ) := by
  let z := (idxEquiv n (width n)).symm j
  have hj : idx z.1 z.2 = j := by
    dsimp [idx, z]
    exact (idxEquiv n (width n)).apply_symm_apply j
  rw [← hj, presentation_generatorGrade_apply]
  exact left_value_bound M z.1 z.2 c

private theorem rightGenerator_value_form {n : ℕ} (M : Mask n)
    (j : Fin (n * width n)) (c : Fin 2) :
    ∃ k ≤ 8 * width n + 3,
      (presentation (right M)).raw.generatorGrade j c = (k : ℚ) ∨
        (presentation (right M)).raw.generatorGrade j c = -(k : ℚ) := by
  let z := (idxEquiv n (width n)).symm j
  have hj : idx z.1 z.2 = j := by
    dsimp [idx, z]
    exact (idxEquiv n (width n)).apply_symm_apply j
  rw [← hj, presentation_generatorGrade_apply]
  exact right_value_bound M z.1 z.2 c

private theorem left_max_value_bound {n : ℕ} (M : Mask n) (i : Fin n)
    (t u : Fin (width n)) (c : Fin 2) :
    ∃ k ≤ 8 * width n + 3,
      max (left M i t c) (left M i u c) = (k : ℚ) ∨
        max (left M i t c) (left M i u c) = -(k : ℚ) := by
  let banG := maskBanGNat M
  have hG : ∀ p q : Fin n, M.banG p q = banG p.val q.val := by
    intro p q
    exact maskBanGNat_eq M p q
  have htform := left_apply_nat M banG hG i t
  have huform := left_apply_nat M banG hG i u
  fin_cases c
  · let a := 8 * t.val + leftOffsetNat n banG i.val t.val
    let b := 8 * u.val + leftOffsetNat n banG i.val u.val
    have ha : a ≤ 8 * width n + 3 := by
      dsimp [a]
      have ht := t.isLt
      have ho := leftOffsetNat_le_three n banG i.val t.val
      omega
    have hb : b ≤ 8 * width n + 3 := by
      dsimp [b]
      have hu := u.isLt
      have ho := leftOffsetNat_le_three n banG i.val u.val
      omega
    obtain ⟨k, hk, hmax⟩ := size_max_nat_cast (8 * width n + 3) a b ha hb
    refine ⟨k, hk, Or.inl ?_⟩
    have ht : left M i t 0 = (a : ℚ) := by
      simpa [a, Nat.cast_add, Nat.cast_mul] using congrFun htform 0
    have hu : left M i u 0 = (b : ℚ) := by
      simpa [b, Nat.cast_add, Nat.cast_mul] using congrFun huform 0
    change max (left M i t (0 : Fin 2)) (left M i u (0 : Fin 2)) = (k : ℚ)
    simpa only [ht, hu] using hmax
  · let a := 8 * t.val
    let b := 8 * u.val
    have ha : a ≤ 8 * width n + 3 := by dsimp [a]; omega
    have hb : b ≤ 8 * width n + 3 := by dsimp [b]; omega
    obtain ⟨k, hk, hmax⟩ := size_max_neg_nat_cast (8 * width n + 3) a b ha hb
    refine ⟨k, hk, Or.inr ?_⟩
    have ht : left M i t 1 = -(a : ℚ) := by
      simpa [a, Nat.cast_mul] using congrFun htform 1
    have hu : left M i u 1 = -(b : ℚ) := by
      simpa [b, Nat.cast_mul] using congrFun huform 1
    change max (left M i t (1 : Fin 2)) (left M i u (1 : Fin 2)) = -(k : ℚ)
    simpa only [ht, hu] using hmax

private theorem right_max_value_bound {n : ℕ} (M : Mask n) (j : Fin n)
    (t u : Fin (width n)) (c : Fin 2) :
    ∃ k ≤ 8 * width n + 3,
      max (right M j t c) (right M j u c) = (k : ℚ) ∨
        max (right M j t c) (right M j u c) = -(k : ℚ) := by
  let banF := maskBanFNat M
  have hF : ∀ p q : Fin n, M.banF p q = banF p.val q.val := by
    intro p q
    exact maskBanFNat_eq M p q
  have htform := right_apply_nat M banF hF j t
  have huform := right_apply_nat M banF hF j u
  fin_cases c
  · let a := 8 * t.val + rightOffsetNat n banF j.val t.val
    let b := 8 * u.val + rightOffsetNat n banF j.val u.val
    have ha : a ≤ 8 * width n + 3 := by
      dsimp [a]
      have ht := t.isLt
      have ho := rightOffsetNat_le_three n banF j.val t.val
      omega
    have hb : b ≤ 8 * width n + 3 := by
      dsimp [b]
      have hu := u.isLt
      have ho := rightOffsetNat_le_three n banF j.val u.val
      omega
    obtain ⟨k, hk, hmax⟩ := size_max_nat_cast (8 * width n + 3) a b ha hb
    refine ⟨k, hk, Or.inl ?_⟩
    have ht : right M j t 0 = (a : ℚ) := by
      simpa [a, Nat.cast_add, Nat.cast_mul] using congrFun htform 0
    have hu : right M j u 0 = (b : ℚ) := by
      simpa [b, Nat.cast_add, Nat.cast_mul] using congrFun huform 0
    change max (right M j t (0 : Fin 2)) (right M j u (0 : Fin 2)) = (k : ℚ)
    simpa only [ht, hu] using hmax
  · let a := 8 * t.val
    let b := 8 * u.val
    have ha : a ≤ 8 * width n + 3 := by dsimp [a]; omega
    have hb : b ≤ 8 * width n + 3 := by dsimp [b]; omega
    obtain ⟨k, hk, hmax⟩ := size_max_neg_nat_cast (8 * width n + 3) a b ha hb
    refine ⟨k, hk, Or.inr ?_⟩
    have ht : right M j t 1 = -(a : ℚ) := by
      simpa [a, Nat.cast_mul] using congrFun htform 1
    have hu : right M j u 1 = -(b : ℚ) := by
      simpa [b, Nat.cast_mul] using congrFun huform 1
    change max (right M j t (1 : Fin 2)) (right M j u (1 : Fin 2)) = -(k : ℚ)
    simpa only [ht, hu] using hmax

private theorem leftRelation_value_form {n : ℕ} (M : Mask n)
    (r : Fin (n * (width n * width n))) (c : Fin 2) :
    ∃ k ≤ 8 * width n + 3,
      (presentation (left M)).raw.relationGrade r c = (k : ℚ) ∨
        (presentation (left M)).raw.relationGrade r c = -(k : ℚ) := by
  let z := (ridxEquiv n (width n)).symm r
  have hr : ridx z.1 z.2.1 z.2.2 = r := by
    dsimp [ridx, z]
    exact (ridxEquiv n (width n)).apply_symm_apply r
  rw [← hr, presentation_relationGrade_apply]
  exact left_max_value_bound M z.1 z.2.1 z.2.2 c

private theorem rightRelation_value_form {n : ℕ} (M : Mask n)
    (r : Fin (n * (width n * width n))) (c : Fin 2) :
    ∃ k ≤ 8 * width n + 3,
      (presentation (right M)).raw.relationGrade r c = (k : ℚ) ∨
        (presentation (right M)).raw.relationGrade r c = -(k : ℚ) := by
  let z := (ridxEquiv n (width n)).symm r
  have hr : ridx z.1 z.2.1 z.2.2 = r := by
    dsimp [ridx, z]
    exact (ridxEquiv n (width n)).apply_symm_apply r
  rw [← hr, presentation_relationGrade_apply]
  exact right_max_value_bound M z.1 z.2.1 z.2.2 c

private theorem encodedPresentationWireSize_le (X : RawPresentation) (B : ℕ)
    (hgen : ∀ j c, ∃ k ≤ B, X.generatorGrade j c = (k : ℚ) ∨
      X.generatorGrade j c = -(k : ℚ))
    (hrel : ∀ i c, ∃ k ≤ B, X.relationGrade i c = (k : ℚ) ∨
      X.relationGrade i c = -(k : ℚ)) :
    presentationWireSize (encodePresentation X) ≤
      X.generatorCount * (4 * B + 11) + 1 +
        X.relationCount * (4 * B + 11) + 1 +
        X.relationCount * (2 * X.generatorCount + 2) + 1 := by
  have hg : ∀ j : Fin X.generatorCount,
      pointWireSize (encodePoint (X.generatorGrade j)) ≤ 4 * B + 10 := by
    intro j
    exact encodePoint_wire_le B (X.generatorGrade j) (hgen j)
  have hr : ∀ i : Fin X.relationCount,
      pointWireSize (encodePoint (X.relationGrade i)) ≤ 4 * B + 10 := by
    intro i
    exact encodePoint_wire_le B (X.relationGrade i) (hrel i)
  have hgSize := framedSize_ofFn_le
    (fun j : Fin X.generatorCount => encodePoint (X.generatorGrade j))
    pointWireSize (4 * B + 10) hg
  have hrSize := framedSize_ofFn_le
    (fun i : Fin X.relationCount => encodePoint (X.relationGrade i))
    pointWireSize (4 * B + 10) hr
  have hgSize' : framedSize pointWireSize
      (List.ofFn fun j : Fin X.generatorCount => encodePoint (X.generatorGrade j)) ≤
        X.generatorCount * (4 * B + 11) + 1 := by
    calc
      _ ≤ X.generatorCount * (4 * B + 10 + 1) + 1 := hgSize
      _ = X.generatorCount * (4 * B + 11) + 1 := by rfl
  have hrSize' : framedSize pointWireSize
      (List.ofFn fun i : Fin X.relationCount => encodePoint (X.relationGrade i)) ≤
        X.relationCount * (4 * B + 11) + 1 := by
    calc
      _ ≤ X.relationCount * (4 * B + 10 + 1) + 1 := hrSize
      _ = X.relationCount * (4 * B + 11) + 1 := by rfl
  have hrows := coefficientRows_wire_eq (fun i j => decide (X.coefficients i j = 1))
  simp only [presentationWireSize, encodePresentation]
  rw [hrows]
  calc
    _ ≤ X.generatorCount * (4 * B + 11) + 1 +
        (X.relationCount * (4 * B + 11) + 1) +
        (X.relationCount * (2 * X.generatorCount + 2) + 1) := by omega

/-- Mask emissions have quadratic presentation dimensions and cubic coefficient-row framing. -/
theorem wireSize_emitMask_bound {n : ℕ} (M : Mask n) :
    wireSize (emitMask M) ≤ 2 * (
      (n * width n) * (4 * (8 * width n + 3) + 11) + 1 +
      (n * (width n * width n)) * (4 * (8 * width n + 3) + 11) + 1 +
      (n * (width n * width n)) * (2 * (n * width n) + 2) + 1) := by
  let G := n * width n
  let R := n * (width n * width n)
  let B := 8 * width n + 3
  let P := G * (4 * B + 11) + 1 + R * (4 * B + 11) + 1 +
    R * (2 * G + 2) + 1
  have hL := encodedPresentationWireSize_le (presentation (left M)).raw B
    (leftGenerator_value_form M) (leftRelation_value_form M)
  have hR := encodedPresentationWireSize_le (presentation (right M)).raw B
    (rightGenerator_value_form M) (rightRelation_value_form M)
  have hL' : presentationWireSize (encodePresentation (presentation (left M)).raw) ≤ P := by
    simpa [G, R, B, P, presentation] using hL
  have hR' : presentationWireSize (encodePresentation (presentation (right M)).raw) ≤ P := by
    simpa [G, R, B, P, presentation] using hR
  unfold wireSize emitMask
  calc
    _ ≤ P + P := Nat.add_le_add hL' hR'
    _ = 2 * P := by omega

end TDA.Persistence.InterleavingComplexity
