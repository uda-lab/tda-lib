import TDA.Persistence.InterleavingComplexity.Wire.Emitter
import TDA.Persistence.InterleavingComplexity.Wire.Format
import TDA.Persistence.InterleavingComplexity.Wire.Mask

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

private theorem eraseDups_length_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ xs : List α, xs.eraseDups.length ≤ xs.length
  | [] => by simp
  | x :: xs => by
      rw [List.eraseDups_cons]
      calc
        (x :: (xs.filter fun y => !(y == x)).eraseDups).length =
            1 + (xs.filter fun y => !(y == x)).eraseDups.length := by
              simp [Nat.add_comm]
        _ ≤ 1 + (xs.filter fun y => !(y == x)).length :=
          Nat.add_le_add_left (eraseDups_length_le _) 1
        _ ≤ 1 + xs.length :=
          Nat.add_le_add_left (List.length_filter_le _ _) 1
        _ = (x :: xs).length := by
          simp only [List.length_cons]
          omega
termination_by xs => xs.length
decreasing_by
  exact lt_of_le_of_lt (List.length_filter_le _ _) (Nat.lt_succ_self _)

private theorem denseNames_length_le_literals (φ : CNFCode) :
    (denseNames φ).length ≤ literalCount φ := by
  calc
    (denseNames φ).length ≤ (φ.flatMap fun c => c.map Prod.fst).length := by
      exact eraseDups_length_le _
    _ = literalCount φ := by
      simp [literalCount, List.length_flatMap]

private theorem clauseCount_le_literals : ∀ φ : CNFCode,
    SyntaxOK φ → φ.length ≤ literalCount φ
  | [], _ => by simp [literalCount]
  | c :: cs, h => by
      have hc : c.length = 3 := (h c (by simp)).1
      have htail : SyntaxOK cs := by
        intro d hd
        exact h d (by simp [hd])
      have ih := clauseCount_le_literals cs htail
      calc
        (c :: cs).length = cs.length + 1 := by simp
        _ ≤ 3 + literalCount cs := by omega
        _ = literalCount (c :: cs) := by simp [literalCount, hc]

private theorem maskDimension_le (k m L : ℕ) (hk : k ≤ L) (hm : m ≤ L) :
    dim (k + 2) (2 * k + 1) (1 + 3 * k + m) ≤ 76 * (L + 1)^2 := by
  have ha : 4 * k + m + 3 ≤ 5 * L + 3 := by omega
  have hasq : (4 * k + m + 3)^2 ≤ (5 * L + 3)^2 := by
    simpa [pow_two] using Nat.mul_le_mul ha ha
  calc
    dim (k + 2) (2 * k + 1) (1 + 3 * k + m) =
        (4 * k + m + 3) + 1 + (2 * k + 1) +
          (4 * k + m + 3)^2 := by
            unfold dim
            ring
    _ ≤ (5 * L + 3) + 1 + (2 * L + 1) + (5 * L + 3)^2 := by
      omega
    _ ≤ 76 * (L + 1)^2 := by nlinarith

private theorem power_mono_add {t a b : ℕ} (ht : 1 ≤ t) :
    t^a ≤ t^(a + b) := by
  calc
    t^a = t^a * 1 := by simp
    _ ≤ t^a * t^b := Nat.mul_le_mul_left _ (Nat.one_le_pow b t ht)
    _ = t^(a + b) := by rw [← pow_add]

private theorem mask_emission_size_le {n t : ℕ} (ht : 1 ≤ t)
    (hn : n ≤ 76 * t^2) (M : Mask n) :
    wireSize (emitMask M) ≤ 10^18 * t^16 := by
  have ht4 : 1 ≤ t^4 := Nat.one_le_pow 4 t ht
  have ht6 : 1 ≤ t^6 := Nat.one_le_pow 6 t ht
  have ht16 : 1 ≤ t^16 := Nat.one_le_pow 16 t ht
  have hnsq : n * n ≤ (76 * t^2) * (76 * t^2) :=
    Nat.mul_le_mul hn hn
  have hs : width n ≤ 12000 * t^4 := by
    unfold width
    nlinarith [hnsq, ht4]
  let G := n * width n
  let R := n * (width n * width n)
  let D := 4 * (8 * width n + 3) + 11
  let H := 2 * (n * width n) + 2
  have hG : G ≤ 912000 * t^6 := by
    dsimp [G]
    calc
      n * width n ≤ (76 * t^2) * (12000 * t^4) :=
        Nat.mul_le_mul hn hs
      _ = 912000 * t^6 := by ring
  have hss : width n * width n ≤ (12000 * t^4) * (12000 * t^4) :=
    Nat.mul_le_mul hs hs
  have hR : R ≤ 10944000000 * t^10 := by
    dsimp [R]
    calc
      n * (width n * width n) ≤
          (76 * t^2) * ((12000 * t^4) * (12000 * t^4)) :=
        Nat.mul_le_mul hn hss
      _ = 10944000000 * t^10 := by ring
  have hD : D ≤ 384023 * t^4 := by
    dsimp [D]
    omega
  have hH : H ≤ 1824002 * t^6 := by
    dsimp [H]
    omega
  have hGD : G * D ≤ (912000 * 384023) * t^10 := by
    calc
      G * D ≤ (912000 * t^6) * (384023 * t^4) :=
        Nat.mul_le_mul hG hD
      _ = (912000 * 384023) * t^10 := by ring
  have hRD : R * D ≤ (10944000000 * 384023) * t^14 := by
    calc
      R * D ≤ (10944000000 * t^10) * (384023 * t^4) :=
        Nat.mul_le_mul hR hD
      _ = (10944000000 * 384023) * t^14 := by ring
  have hRH : R * H ≤ (10944000000 * 1824002) * t^16 := by
    calc
      R * H ≤ (10944000000 * t^10) * (1824002 * t^6) :=
        Nat.mul_le_mul hR hH
      _ = (10944000000 * 1824002) * t^16 := by ring
  have hmask : wireSize (emitMask M) ≤ 2 * (G * D + 1 + R * D + 1 + R * H + 1) := by
    simpa [G, R, D, H] using wireSize_emitMask_bound M
  have hpow10 : t^10 ≤ t^16 := power_mono_add (a := 10) (b := 6) ht
  have hpow14 : t^14 ≤ t^16 := power_mono_add (a := 14) (b := 2) ht
  have hcoeff :
      2 * (912000 * 384023 + 1 + 10944000000 * 384023 + 1 +
        10944000000 * 1824002 + 1) ≤ 10^18 := by
    norm_num
  calc
    wireSize (emitMask M) ≤
        2 * ((912000 * 384023) * t^10 + 1 +
          (10944000000 * 384023) * t^14 + 1 +
          (10944000000 * 1824002) * t^16 + 1) := by
      nlinarith [hmask, hGD, hRD, hRH]
    _ ≤ 2 * ((912000 * 384023) * t^16 + t^16 +
          (10944000000 * 384023) * t^16 + t^16 +
          (10944000000 * 1824002) * t^16 + t^16) := by
      have h1 := Nat.mul_le_mul_left (912000 * 384023) hpow10
      have h2 := Nat.mul_le_mul_left (10944000000 * 384023) hpow14
      omega
    _ = 2 * (912000 * 384023 + 1 + 10944000000 * 384023 + 1 +
          10944000000 * 1824002 + 1) * t^16 := by ring
    _ ≤ 10^18 * t^16 := Nat.mul_le_mul_right (t^16) hcoeff

/- The explicit coefficient below lets clients use a concrete resource bound without
unpacking the existential theorem. -/
/-- The emitted code has the explicit degree-sixteen bound with coefficient `10^18`. -/
theorem wireSize_emit_bound_explicit (φ : CNFCode) :
    wireSize (emit φ) ≤ 10^18 * (literalCount φ + 1)^16 := by
  let L := literalCount φ
  let t := L + 1
  have ht : 1 ≤ t := by omega
  by_cases hsyntax : SyntaxOK φ
  · have hk : (denseNames φ).length ≤ L := by
      dsimp [L]
      exact denseNames_length_le_literals φ
    have hm : φ.length ≤ L := by
      dsimp [L]
      exact clauseCount_le_literals φ hsyntax
    let k := (denseNames φ).length
    let n := dim (k + 2) (2 * k + 1) (1 + 3 * k + φ.length)
    have hn : n ≤ 76 * t^2 := by
      dsimp [n, t, L, k]
      exact maskDimension_le _ _ _ hk hm
    have hmask : maskOf φ = some ⟨n, corner (tests (denseFormula φ hsyntax))⟩ := by
      simpa [n, k] using maskOf_of_syntax φ hsyntax
    change wireSize (emit φ) ≤ 10^18 * t^16
    rw [emit, hmask]
    exact mask_emission_size_le ht hn _
  · have hnone : maskOf φ = none := (maskOf_none_iff φ).2 hsyntax
    have hfixed : wireSize (emit φ) ≤ 100 := wireSize_emit_none_le hnone
    have ht16 : 1 ≤ t^16 := Nat.one_le_pow 16 t ht
    calc
      wireSize (emit φ) ≤ 100 := hfixed
      _ ≤ 10^18 * t^16 := by nlinarith

/-- The emitted code length is bounded by a fixed degree-sixteen polynomial. -/
theorem wireSize_emit_bound :
    ∃ C : ℕ, ∀ φ : CNFCode,
      wireSize (emit φ) ≤ C * (literalCount φ + 1)^16 :=
  ⟨10^18, wireSize_emit_bound_explicit⟩

end TDA.Persistence.InterleavingComplexity
