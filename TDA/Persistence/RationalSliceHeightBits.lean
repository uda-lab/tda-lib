import TDA.Persistence.RationalSliceHeightCosts

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence

private theorem natLog2_le_powerHeight (n H c : ℕ) (hn : n ≤ H ^ c) :
    Nat.log2 n ≤ c * (Nat.log2 H + 1) := by
  by_cases hn0 : n = 0
  · simp [hn0]
  · let k := c * (Nat.log2 H + 1)
    have hbase : H ≤ 2 ^ (Nat.log2 H + 1) := Nat.le_of_lt Nat.lt_log2_self
    have hpower : H ^ c ≤ 2 ^ k := by
      calc
        H ^ c ≤ (2 ^ (Nat.log2 H + 1)) ^ c := Nat.pow_le_pow_left hbase c
        _ = 2 ^ ((Nat.log2 H + 1) * c) := by rw [Nat.pow_mul]
        _ = 2 ^ k := by rw [Nat.mul_comm]
    have hstrict : n < 2 ^ (k + 1) := by
      calc
        n ≤ H ^ c := hn
        _ ≤ 2 ^ k := hpower
        _ < 2 ^ (k + 1) := by
          have hpos : 0 < 2 ^ k := by positivity
          calc
            2 ^ k < 2 ^ k * 2 := by omega
            _ = 2 ^ (k + 1) := by rw [Nat.pow_succ]
    have hlog : Nat.log2 n < k + 1 := (Nat.log2_lt hn0).2 hstrict
    simpa [k] using (Nat.le_of_lt_succ hlog)

/-- A rational height bound by `H ^ c` gives numerator and denominator logarithms
at most `c * (Nat.log2 H + 1)`. -/
theorem rationalHeight_num_den_log2_le
    (q : ℚ) (H c : ℕ)
    (hq : rationalHeight q ≤ H ^ c) :
    Nat.log2 q.num.natAbs ≤ c * (Nat.log2 H + 1) ∧
      Nat.log2 q.den ≤ c * (Nat.log2 H + 1) := by
  change max q.num.natAbs q.den ≤ H ^ c at hq
  exact ⟨natLog2_le_powerHeight q.num.natAbs H c
      (Nat.le_trans (Nat.le_max_left _ _) hq),
    natLog2_le_powerHeight q.den H c
      (Nat.le_trans (Nat.le_max_right _ _) hq)⟩

/-- Every rational quantity in the slice height bounds has numerator and denominator
logarithms at most `1542 * (Nat.log2 H + 1)`. -/
theorem rationalSliceHeight_num_den_log2_le
    (q : ℚ) (H : ℕ)
    (hq : rationalHeight q ≤ H ^ 1542) :
    Nat.log2 q.num.natAbs ≤ 1542 * (Nat.log2 H + 1) ∧
      Nat.log2 q.den ≤ 1542 * (Nat.log2 H + 1) :=
  rationalHeight_num_den_log2_le q H 1542 hq

end TDA.Persistence.RationalSliceMatching
