import TDA.Persistence.InterleavingComplexity.Corner
import TDA.Persistence.FiniteUpsetInterleaving

/-!
# Isolated pairs of births for directed zero constraints

For a mask `M` of size `n`, `left M` and `right M` are families of `n` finite staircases in the
plane. Every staircase has one birth `(8 * t + offset, -(8 * t))` in each slot
`t`, with an offset between `0` and `3`. Under a translation by at most `3`, a birth can be
compared only with the birth in the same slot, so a directed cost is the largest offset increase
over the slots. That cost is `3` at a banned pair and `1` at every other pair, in both directions.

Slots `0` and `1` have constant offsets. The next `n * n` slots carry the forward mask and the
last `n * n` slots carry the reverse mask, both in lexicographic order of the pair
(left index, right index).
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence
open scoped NNReal

variable {n s : ℕ}

/-- The number of slots: two constant slots and one slot for every entry of each mask. -/
def width (n : ℕ) := 2 + 2*n*n

/-- A family of `n` staircases, each with `s` rational births in the plane. -/
abbrev Family (n s : ℕ) := Fin n → Fin s → Fin 2 → ℚ

private abbrev Slot (n : ℕ) := Fin 2 ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n))

private theorem slot_size_eq (n : ℕ) : 2 + (n * n + n * n) = width n := by
  unfold width
  ring

/-- Constant slots first, then the forward block and the reverse block. -/
private def slotIndex (n : ℕ) : Slot n ≃ Fin (width n) :=
  ((Equiv.refl (Fin 2)).sumCongr
    ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (slot_size_eq n)))

private def leftOffset (M : Mask n) (i : Fin n) : Slot n → ℕ
  | .inl c => if c = 0 then 0 else 1
  | .inr (.inl (p, _)) => if i = p then 0 else 2
  | .inr (.inr (p, q)) => if i = p ∧ M.banG p q = true then 3 else 1

private def rightOffset (M : Mask n) (j : Fin n) : Slot n → ℕ
  | .inl c => if c = 0 then 1 else 0
  | .inr (.inl (p, q)) => if j = q ∧ M.banF q p = true then 3 else 1
  | .inr (.inr (_, q)) => if j = q then 0 else 2

private def stair (o : Fin s → ℕ) (t : Fin s) : Fin 2 → ℚ :=
  ![8 * (t.val : ℚ) + (o t : ℚ), -(8 * (t.val : ℚ))]

/-- The staircases indexed by the columns of `banF` and the rows of `banG`.

The offset of summand `i` is `0` in slot `0` and `1` in slot `1`. In the forward slot of `(p, q)`
it is `0` if `i = p` and `2` otherwise. In the reverse slot of `(p, q)` it is `3` if `i = p` and
`M.banG p q` holds, and `1` otherwise. The forward slot of `(p, q)` is `2 + (q + n * p)` and the
reverse slot is `2 + n * n + (q + n * p)`. -/
def left (M : Mask n) : Family n (width n) :=
  fun i => stair fun t => leftOffset M i ((slotIndex n).symm t)

/-- The staircases indexed by the rows of `banF` and the columns of `banG`.

The offset of summand `j` is `1` in slot `0` and `0` in slot `1`. In the forward slot of `(p, q)`
it is `3` if `j = q` and `M.banF q p` holds, and `1` otherwise. In the reverse slot of `(p, q)`
it is `0` if `j = q` and `2` otherwise. The slots are numbered as for `left`. -/
def right (M : Mask n) : Family n (width n) :=
  fun j => stair fun t => rightOffset M j ((slotIndex n).symm t)

/-- The births of one staircase of a rational family, read as real grades. -/
def realBirth (L : Family n s) (i : Fin n) (t : Fin s) : Grade :=
  fun d => (L i t d : ℝ)

private theorem leftOffset_le (M : Mask n) (i : Fin n) (x : Slot n) :
    leftOffset M i x ≤ 3 := by
  rcases x with c | ⟨p, q⟩ | ⟨p, q⟩ <;> simp only [leftOffset] <;> split_ifs <;> omega

private theorem rightOffset_le (M : Mask n) (j : Fin n) (x : Slot n) :
    rightOffset M j x ≤ 3 := by
  rcases x with c | ⟨p, q⟩ | ⟨p, q⟩ <;> simp only [rightOffset] <;> split_ifs <;> omega

/-- Births in different slots stay incomparable under a translation by at most `3`. -/
private theorem slot_eq_of_stair_le {o o' : Fin s → ℕ} (ho : ∀ t, o t ≤ 3) {r : ℝ≥0}
    (hr : r ≤ 3) {t t' : Fin s}
    (h : (fun d => (stair o' t' d : ℝ)) ≤
      CoordinateShift.translation r (fun d => (stair o t d : ℝ))) :
    t' = t ∧ (o' t' : ℝ) ≤ o t + r := by
  have h0 : 8 * (t'.val : ℝ) + o' t' ≤ 8 * t.val + o t + r := by
    simpa [stair] using h 0
  have h1 : -(8 * (t'.val : ℝ)) ≤ -(8 * t.val) + r := by
    simpa [stair] using h 1
  have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
  have ho' : (o t : ℝ) ≤ 3 := by exact_mod_cast ho t
  have hnonneg : (0 : ℝ) ≤ o' t' := Nat.cast_nonneg _
  have hle : t.val < t'.val + 1 := by
    have : (t.val : ℝ) < t'.val + 1 := by linarith
    exact_mod_cast this
  have hge : t'.val < t.val + 1 := by
    have : (t'.val : ℝ) < t.val + 1 := by linarith
    exact_mod_cast this
  have ht : t' = t := Fin.ext (by omega)
  subst ht
  exact ⟨rfl, by linarith⟩

/-- The directed cost between two staircases is the largest offset increase, if at most `3`. -/
private theorem stair_cost (hs : 0 < s) {o o' : Fin s → ℕ} (ho : ∀ t, o t ≤ 3) {c : ℕ}
    (hc : c ≤ 3) (hle : ∀ t, o' t ≤ o t + c) (hex : ∃ t, o' t = o t + c) :
    directedFiniteUpsetCost hs hs (fun t d => (stair o t d : ℝ))
      (fun t d => (stair o' t d : ℝ)) = c := by
  have hc' : (c : ℝ≥0) ≤ 3 := by exact_mod_cast hc
  apply le_antisymm
  · rw [directedFiniteUpsetCost_le_iff]
    intro t
    refine ⟨t, fun d => ?_⟩
    have h : (o' t : ℝ) ≤ o t + c := by exact_mod_cast hle t
    fin_cases d
    · simpa [stair, add_assoc] using h
    · simp [stair]
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, ht⟩ := hex
    obtain ⟨t', h⟩ := (directedFiniteUpsetCost_le_iff hs hs _ _ _).mp le_rfl t
    obtain ⟨rfl, h⟩ := slot_eq_of_stair_le ho (hlt.le.trans hc') h
    have hlt' := NNReal.coe_lt_coe.mpr hlt
    have ht' : (o' t' : ℝ) = o t' + c := by exact_mod_cast ht
    rw [NNReal.coe_natCast] at hlt'
    linarith

/-! ### Natural-number slot indices -/

/-- The offset of summand `i` of `left M` in slot `t`, with natural indices and the reverse mask
`banG` read at natural indices. Slot `2 + (q + n * p)` is the forward slot of `(p, q)` and
slot `2 + n * n + (q + n * p)` its reverse slot. -/
def leftOffsetNat (n : ℕ) (banG : ℕ → ℕ → Bool) (i t : ℕ) : ℕ :=
  if t = 0 then 0
  else if t = 1 then 1
  else if t < 2 + n * n then (if i = (t - 2) / n then 0 else 2)
  else if i = (t - (2 + n * n)) / n then
    (if banG i ((t - (2 + n * n)) % n) then 3 else 1)
  else 1

/-- The offset of summand `j` of `right M` in slot `t`, with natural indices and the forward mask
`banF` read at natural indices. The slots are numbered as in `leftOffsetNat`. -/
def rightOffsetNat (n : ℕ) (banF : ℕ → ℕ → Bool) (j t : ℕ) : ℕ :=
  if t = 0 then 1
  else if t = 1 then 0
  else if t < 2 + n * n then
    (if j = (t - 2) % n then (if banF j ((t - 2) / n) then 3 else 1) else 1)
  else if j = (t - (2 + n * n)) % n then 0 else 2

private theorem slotIndex_const (c : Fin 2) : (slotIndex n (.inl c)).val = c.val := rfl

private theorem slotIndex_forward (p q : Fin n) :
    (slotIndex n (.inr (.inl (p, q)))).val = 2 + (q.val + n * p.val) := rfl

private theorem slotIndex_reverse (p q : Fin n) :
    (slotIndex n (.inr (.inr (p, q)))).val = 2 + (n * n + (q.val + n * p.val)) := rfl

private theorem pair_div {p q : ℕ} (hq : q < n) : (q + n * p) / n = p := by
  rw [Nat.add_mul_div_left q p (by omega), Nat.div_eq_of_lt hq, Nat.zero_add]

private theorem pair_mod {p q : ℕ} (hq : q < n) : (q + n * p) % n = q := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

private theorem pair_lt {p q : ℕ} (hp : p < n) (hq : q < n) : q + n * p < n * n := by
  have : n * p + n ≤ n * n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left n hp
  omega

private theorem leftOffset_nat (M : Mask n) (banG : ℕ → ℕ → Bool)
    (hG : ∀ p q : Fin n, M.banG p q = banG p.val q.val) (i : Fin n) (x : Slot n) :
    leftOffset M i x = leftOffsetNat n banG i.val (slotIndex n x).val := by
  rcases x with c | ⟨p, q⟩ | ⟨p, q⟩
  · rw [slotIndex_const]
    fin_cases c <;> simp [leftOffset, leftOffsetNat]
  · rw [slotIndex_forward]
    have hlt := pair_lt p.isLt q.isLt
    simp only [leftOffset, leftOffsetNat,
      ite_eq_right (by omega : ¬ 2 + (q.val + n * p.val) = 0),
      ite_eq_right (by omega : ¬ 2 + (q.val + n * p.val) = 1),
      ite_eq_left (by omega : 2 + (q.val + n * p.val) < 2 + n * n),
      show 2 + (q.val + n * p.val) - 2 = q.val + n * p.val by omega, pair_div q.isLt]
    by_cases hip : i = p
    · simp [hip]
    · have hne : i.val ≠ p.val := fun h => hip (Fin.ext h)
      simp [hip, hne]
  · rw [slotIndex_reverse]
    have hlt := pair_lt p.isLt q.isLt
    simp only [leftOffset, leftOffsetNat,
      ite_eq_right (by omega : ¬ 2 + (n * n + (q.val + n * p.val)) = 0),
      ite_eq_right (by omega : ¬ 2 + (n * n + (q.val + n * p.val)) = 1),
      ite_eq_right (by omega : ¬ 2 + (n * n + (q.val + n * p.val)) < 2 + n * n),
      show 2 + (n * n + (q.val + n * p.val)) - (2 + n * n) = q.val + n * p.val by omega,
      pair_div q.isLt, pair_mod q.isLt]
    by_cases hip : i = p
    · subst hip
      simp [hG]
    · have hne : i.val ≠ p.val := fun h => hip (Fin.ext h)
      simp [hip, hne]

private theorem rightOffset_nat (M : Mask n) (banF : ℕ → ℕ → Bool)
    (hF : ∀ p q : Fin n, M.banF p q = banF p.val q.val) (j : Fin n) (x : Slot n) :
    rightOffset M j x = rightOffsetNat n banF j.val (slotIndex n x).val := by
  rcases x with c | ⟨p, q⟩ | ⟨p, q⟩
  · rw [slotIndex_const]
    fin_cases c <;> simp [rightOffset, rightOffsetNat]
  · rw [slotIndex_forward]
    have hlt := pair_lt p.isLt q.isLt
    simp only [rightOffset, rightOffsetNat,
      ite_eq_right (by omega : ¬ 2 + (q.val + n * p.val) = 0),
      ite_eq_right (by omega : ¬ 2 + (q.val + n * p.val) = 1),
      ite_eq_left (by omega : 2 + (q.val + n * p.val) < 2 + n * n),
      show 2 + (q.val + n * p.val) - 2 = q.val + n * p.val by omega,
      pair_div q.isLt, pair_mod q.isLt]
    by_cases hjq : j = q
    · subst hjq
      simp [hF]
    · have hne : j.val ≠ q.val := fun h => hjq (Fin.ext h)
      simp [hjq, hne]
  · rw [slotIndex_reverse]
    have hlt := pair_lt p.isLt q.isLt
    simp only [rightOffset, rightOffsetNat,
      ite_eq_right (by omega : ¬ 2 + (n * n + (q.val + n * p.val)) = 0),
      ite_eq_right (by omega : ¬ 2 + (n * n + (q.val + n * p.val)) = 1),
      ite_eq_right (by omega : ¬ 2 + (n * n + (q.val + n * p.val)) < 2 + n * n),
      show 2 + (n * n + (q.val + n * p.val)) - (2 + n * n) = q.val + n * p.val by omega,
      pair_mod q.isLt]
    by_cases hjq : j = q
    · simp [hjq]
    · have hne : j.val ≠ q.val := fun h => hjq (Fin.ext h)
      simp [hjq, hne]

/-- The births of `left M` at natural indices: slot `t` of summand `i` is
`(8 t + leftOffsetNat n banG i t, -(8 t))`, for any natural-index reading `banG` of `M.banG`. -/
theorem left_apply_nat (M : Mask n) (banG : ℕ → ℕ → Bool)
    (hG : ∀ p q : Fin n, M.banG p q = banG p.val q.val) (i : Fin n) (t : Fin (width n)) :
    left M i t =
      ![8 * (t.val : ℚ) + (leftOffsetNat n banG i.val t.val : ℚ), -(8 * (t.val : ℚ))] := by
  have h := leftOffset_nat M banG hG i ((slotIndex n).symm t)
  rw [Equiv.apply_symm_apply] at h
  simp only [left, stair, h]

/-- The births of `right M` at natural indices: slot `t` of summand `j` is
`(8 t + rightOffsetNat n banF j t, -(8 t))`, for any natural-index reading `banF` of `M.banF`. -/
theorem right_apply_nat (M : Mask n) (banF : ℕ → ℕ → Bool)
    (hF : ∀ p q : Fin n, M.banF p q = banF p.val q.val) (j : Fin n) (t : Fin (width n)) :
    right M j t =
      ![8 * (t.val : ℚ) + (rightOffsetNat n banF j.val t.val : ℚ), -(8 * (t.val : ℚ))] := by
  have h := rightOffset_nat M banF hF j ((slotIndex n).symm t)
  rw [Equiv.apply_symm_apply] at h
  simp only [right, stair, h]

variable (M : Mask n)

/-- The directed cost from the left staircase `i` to the right staircase `j` is `3` when
`M.banF j i` holds and `1` otherwise. -/
theorem forward_cost (i j : Fin n) :
    directedFiniteUpsetCost (m := width n) (l := width n)
      (by unfold width; omega) (by unfold width; omega)
      (realBirth (left M) i) (realBirth (right M) j) =
      if M.banF j i then 3 else 1 := by
  refine (stair_cost (c := if M.banF j i then 3 else 1) _ (fun t => leftOffset_le M i _)
    (by split_ifs <;> omega) (fun t => ?_) ?_).trans (by split_ifs <;> simp)
  · rcases (slotIndex n).symm t with c | ⟨p, q⟩ | ⟨p, q⟩ <;>
      simp only [leftOffset, rightOffset]
    · split_ifs <;> omega
    · by_cases hi : i = p
      · subst hi
        by_cases hj : j = q
        · subst hj
          simp
        · simp [hj]
          split_ifs <;> omega
      · simp only [hi, ite_false]
        split_ifs <;> omega
    · split_ifs <;> omega
  · by_cases h : M.banF j i = true
    · exact ⟨slotIndex n (.inr (.inl (i, j))), by simp [leftOffset, rightOffset, h]⟩
    · exact ⟨slotIndex n (.inl 0), by simp [leftOffset, rightOffset, h]⟩

/-- The directed cost from the right staircase `j` to the left staircase `i` is `3` when
`M.banG i j` holds and `1` otherwise. -/
theorem reverse_cost (i j : Fin n) :
    directedFiniteUpsetCost (m := width n) (l := width n)
      (by unfold width; omega) (by unfold width; omega)
      (realBirth (right M) j) (realBirth (left M) i) =
      if M.banG i j then 3 else 1 := by
  refine (stair_cost (c := if M.banG i j then 3 else 1) _ (fun t => rightOffset_le M j _)
    (by split_ifs <;> omega) (fun t => ?_) ?_).trans (by split_ifs <;> simp)
  · rcases (slotIndex n).symm t with c | ⟨p, q⟩ | ⟨p, q⟩ <;>
      simp only [leftOffset, rightOffset]
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hj : j = q
      · subst hj
        by_cases hi : i = p
        · subst hi
          simp
        · simp [hi]
          split_ifs <;> omega
      · simp only [hj, ite_false]
        split_ifs <;> omega
  · by_cases h : M.banG i j = true
    · exact ⟨slotIndex n (.inr (.inr (i, j))), by simp [leftOffset, rightOffset, h]⟩
    · exact ⟨slotIndex n (.inl 1), by simp [leftOffset, rightOffset, h]⟩

end TDA.Persistence.InterleavingComplexity
