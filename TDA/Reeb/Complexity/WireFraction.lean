import TDA.Reeb.Complexity.CellShifts

namespace TDA.Reeb.Complexity

/-- A signed fraction given by its negative flag, numerator magnitude and denominator. -/
abbrev FractionCode := Bool × ℕ × ℕ

namespace WireFraction

/-- The signed numerator represented by a wire fraction's sign and magnitude. -/
def numerator (c : FractionCode) : ℤ :=
  if c.1 then -(c.2.1 : ℤ) else c.2.1

/-- Interpret a wire fraction with `mkRat`; a zero denominator yields zero. -/
def value (c : FractionCode) : ℚ :=
  mkRat (numerator c) c.2.2

private abbrev Valid (c : FractionCode) : Prop :=
  c.2.2 ≠ 0 ∧ (c.1 = true → c.2.1 ≠ 0)

private abbrev CrossLT (a b : FractionCode) : Prop :=
  numerator a * b.2.2 < numerator b * a.2.2

private theorem crossLT_iff {a b : FractionCode} (ha : a.2.2 ≠ 0) (hb : b.2.2 ≠ 0) :
    CrossLT a b ↔ value a < value b := by
  have a_pos : (0 : ℚ) < a.2.2 := by exact_mod_cast Nat.pos_of_ne_zero ha
  have b_pos : (0 : ℚ) < b.2.2 := by exact_mod_cast Nat.pos_of_ne_zero hb
  rw [value, value, Rat.mkRat_eq_div, Rat.mkRat_eq_div, div_lt_div_iff₀ a_pos b_pos]
  change (_ : ℤ) < _ ↔ (_ : ℚ) < _
  exact_mod_cast Iff.rfl

/-- Encode a rational with its canonical numerator and denominator. -/
def write (q : ℚ) : FractionCode :=
  (decide (q.num < 0), q.num.natAbs, q.den)

private theorem numerator_write (q : ℚ) : numerator (write q) = q.num := by
  by_cases h : q.num < 0
  · simp [numerator, write, h, Int.ofNat_natAbs_of_nonpos h.le]
  · simp [numerator, write, h, Int.natAbs_of_nonneg (not_lt.mp h)]

private theorem value_write (q : ℚ) : value (write q) = q := by
  rw [value, numerator_write]
  exact Rat.mkRat_self q

private theorem valid_write (q : ℚ) : Valid (write q) := by
  refine ⟨q.den_nz, ?_⟩
  simp only [write, decide_eq_true_eq, ne_eq, Int.natAbs_eq_zero]
  omega

/-- Decode a nonnegative rational radius with a positive denominator. -/
def readRadius (c : FractionCode) : Option Radius :=
  if h : c.1 = false ∧ c.2.2 ≠ 0 then
    some ⟨value c, by
      rw [value, Rat.mkRat_eq_div, numerator, h.1]
      simp only [Bool.false_eq_true, ite_false, Int.cast_natCast]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  else none

/-- Decoding the canonical fraction of a nonnegative rational recovers the radius. -/
theorem readRadius_write (r : Radius) : readRadius (write r.val) = some r := by
  have hn : 0 ≤ r.val.num := Rat.num_nonneg.mpr r.property
  have hs : (write r.val).1 = false ∧ (write r.val).2.2 ≠ 0 :=
    ⟨by simp [write, not_lt.mpr hn], r.val.den_nz⟩
  rw [readRadius, dite_eq_left hs, Option.some.injEq]
  exact Subtype.ext (value_write r.val)

/-- Read a nonempty indexed list of signed fractions with positive denominators, no negative
zero and strictly increasing heights. Adjacent heights are compared by signed cross products. -/
def readGrid {n : ℕ} (f : Fin (n + 1) → FractionCode) : Option (Grid n) :=
  if h : (∀ i, Valid (f i)) ∧ (∀ e : Fin n, CrossLT (f e.castSucc) (f e.succ)) then
    some ⟨fun i => value (f i), Fin.strictMono_iff_lt_succ.mpr fun e =>
      (crossLT_iff (h.1 e.castSucc).1 (h.1 e.succ).1).mp (h.2 e)⟩
  else none

/-- Decoding the canonical fractions at all levels recovers the grid. -/
theorem readGrid_write {n : ℕ} (g : Grid n) :
    readGrid (fun i => write (g.q i)) = some g := by
  have hv : ∀ i, Valid (write (g.q i)) := fun i => valid_write (g.q i)
  have hlt (e : Fin n) : CrossLT (write (g.q e.castSucc)) (write (g.q e.succ)) := by
    apply (crossLT_iff (hv e.castSucc).1 (hv e.succ).1).mpr
    simpa only [value_write] using g.increasing (Fin.castSucc_lt_succ (i := e))
  rw [readGrid, dite_eq_left (And.intro hv hlt), Option.some.injEq]
  have hq : (fun i => value (write (g.q i))) = g.q := funext fun i => value_write (g.q i)
  cases g
  congr

end WireFraction

end TDA.Reeb.Complexity
