import TDA.Reeb.Complexity.RoundTrip
import TDA.Reeb.Complexity.Reach

open TDA.Reeb OpenInterval

namespace TDA.Reeb.Complexity

variable {n m k : ℕ}

/-- The number of Boolean entries in the two row-major component tables, with cells and tokens
ordered by `cells` and `tokens`. -/
def proofBits (g : Grid n) (L N : Layers n) (r : Radius) : ℕ :=
  2 * (cells (around g r).1).length * (tokens L).length * (tokens N).length

private def zeroRadius : Radius := ⟨0, le_rfl⟩

private def rowBits (z : List Bool) (offset a b ci xi : ℕ) : List Bool :=
  (List.range b).map fun yi => z.getD (offset + (ci * a + xi) * b + yi) false

private def rowSelection (row : List Bool) : Option ℕ :=
  row.zipIdx.findSome? fun (bit, i) => if bit then some i else none

private def selectedToken {α : Type} (xs : List α) (row : List Bool) : Option (ℕ × α) :=
  match rowSelection row with
  | none => none
  | some i => (xs[i]?).map (i, ·)

private def oneHot (row : List Bool) : Bool := (row.filter id).length == 1

private def allFalse (row : List Bool) : Bool := row.all (! ·)

private def rowValid (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (z : List Bool) (offset ci xi : ℕ) (c : Cell m) (x : Token L) : Bool :=
  let row := rowBits z offset (tokens L).length (tokens N).length ci xi
  if activeBit g L (roundCell g t zeroRadius c) x then
    oneHot row &&
      match selectedToken (tokens N) row with
      | none => false
      | some (_, y) => activeBit g N (roundCell g t r c) y
  else allFalse row

private def rowsValid (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (z : List Bool) (offset : ℕ) : Bool :=
  (cells m).zipIdx.all fun (c, ci) =>
    (tokens L).zipIdx.all fun (x, xi) => rowValid g t r L N z offset ci xi c x

private def withinValid (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (z : List Bool) (offset : ℕ) : Bool :=
  (cells m).zipIdx.all fun (c, ci) =>
    (tokens L).zipIdx.all fun (x, xi) =>
      (tokens L).zipIdx.all fun (y, yi) =>
        if linkedBit g L (roundCell g t zeroRadius c) x y then
          match selectedToken (tokens N)
              (rowBits z offset (tokens L).length (tokens N).length ci xi),
              selectedToken (tokens N)
              (rowBits z offset (tokens L).length (tokens N).length ci yi) with
          | some (_, x'), some (_, y') =>
              linkedBit g N (roundCell g t r c) x' y'
          | _, _ => false
        else true

private def cellContained : Cell m → Cell m → Bool
  | none, _ => true
  | some _, none => false
  | some c, some d => decide (d.1.1 ≤ c.1.1 ∧ c.1.2 ≤ d.1.2)

private theorem erealInterval_subset_iff {a b c d : EReal} (hab : a < b) :
    ofEReal a b ≤ ofEReal c d ↔ c ≤ a ∧ b ≤ d := by
  rw [OpenInterval.le_iff_subset]
  change (∀ x : ℝ, a < (x : EReal) ∧ (x : EReal) < b →
      c < (x : EReal) ∧ (x : EReal) < d) ↔ _
  constructor
  · intro h
    constructor
    · by_contra hca
      have hac : a < c := lt_of_not_ge hca
      obtain ⟨x, hax, hxmin⟩ := EReal.exists_between_coe_real (lt_min hac hab)
      have hx := h x ⟨hax, (lt_min_iff.mp hxmin).2⟩
      have hxc : (x : EReal) < c := (lt_min_iff.mp hxmin).1
      exact (not_lt_of_ge hxc.le) hx.1
    · by_contra hdb
      have hdb' : d < b := lt_of_not_ge hdb
      obtain ⟨x, hmaxx, hxb⟩ := EReal.exists_between_coe_real
        (max_lt_iff.mpr ⟨hab, hdb'⟩)
      have hx := h x ⟨(le_max_left _ _).trans_lt hmaxx, hxb⟩
      have hdx : d < (x : EReal) := (le_max_right _ _).trans_lt hmaxx
      exact (not_lt_of_ge hdx.le) hx.2
  · rintro ⟨hca, hbd⟩ x ⟨hax, hxb⟩
    exact ⟨hca.trans_lt hax, hxb.trans_le hbd⟩

private theorem cellContained_iff (S : CriticalValues m) (c d : Cell m) :
    cellContained c d = true ↔ view S c ≤ view S d := by
  cases c with
  | none => simp [cellContained, view]
  | some c =>
    cases d with
    | none =>
      have hfalse : cellContained (some c) none = false := rfl
      rw [hfalse, Bool.false_eq_true]
      constructor
      · intro h
        exact h.elim
      · intro h
        have hp : cellEndpoint S c.1.1 < cellEndpoint S c.1.2 :=
          (cellEndpoint_strictMono S) c.2
        obtain ⟨x, h₁, h₂⟩ := EReal.exists_between_coe_real hp
        have hx : x ∈ view S (some c) := by
          change cellEndpoint S c.1.1 < (x : EReal) ∧ (x : EReal) < cellEndpoint S c.1.2
          exact ⟨h₁, h₂⟩
        have hx' : x ∈ view S none := (OpenInterval.le_iff_subset.mp h) hx
        change x ∈ (∅ : Set ℝ) at hx'
        simp at hx'
    | some d =>
      rw [cellContained]
      simp only [decide_eq_true_eq]
      have hcc : cellEndpoint S c.1.1 < cellEndpoint S c.1.2 :=
        (cellEndpoint_strictMono S) c.2
      have hleft : cellEndpoint S d.1.1 ≤ cellEndpoint S c.1.1 ↔ d.1.1 ≤ c.1.1 :=
        (cellEndpoint_strictMono S).le_iff_le
      have hright : cellEndpoint S c.1.2 ≤ cellEndpoint S d.1.2 ↔ c.1.2 ≤ d.1.2 :=
        (cellEndpoint_strictMono S).le_iff_le
      change (d.1.1 ≤ c.1.1 ∧ c.1.2 ≤ d.1.2) ↔
        ofEReal (cellEndpoint S c.1.1) (cellEndpoint S c.1.2) ≤
          ofEReal (cellEndpoint S d.1.1) (cellEndpoint S d.1.2)
      rw [← hleft, ← hright, erealInterval_subset_iff hcc]

private def naturalValid (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (z : List Bool) (offset : ℕ) : Bool :=
  (cells m).zipIdx.all fun (c, ci) =>
    (cells m).zipIdx.all fun (d, di) =>
      if cellContained c d then
        (tokens L).zipIdx.all fun (x, xi) =>
          if activeBit g L (roundCell g t zeroRadius c) x then
            match selectedToken (tokens N)
                (rowBits z offset (tokens L).length (tokens N).length ci xi),
                selectedToken (tokens N)
                (rowBits z offset (tokens L).length (tokens N).length di xi) with
            | some (_, x'), some (_, y') =>
                linkedBit g N (roundCell g t r d) x' y'
            | _, _ => false
          else true
      else true

private def roundTripValid (g : Grid n) (t : Grid m) (u : Grid k) (r : Radius)
    (L N : Layers n) (z : List Bool) (firstOffset secondOffset : ℕ) : Bool :=
  (cells k).all fun c =>
    (tokens L).zipIdx.all fun (x, xi) =>
      if activeBit g L (roundCell g u zeroRadius c) x then
        let c₀ := roundCell t u zeroRadius c
        let c₁ := roundCell t u r c
        let c₂ := roundCell g u (doubleRadius r) c
        let i₀ := (cells m).idxOf c₀
        let i₁ := (cells m).idxOf c₁
        let a := (tokens L).length
        let b := (tokens N).length
        match selectedToken (tokens N) (rowBits z firstOffset a b i₀ xi) with
        | none => false
        | some (yi, _) =>
          match selectedToken (tokens L) (rowBits z secondOffset b a i₁ yi) with
          | none => false
          | some (_, x') => linkedBit g L c₂ x' x
      else true

/-- Check the two exact-length one-hot tables for activity, connectedness, naturality and both
round trips. The first block maps `L` to `N`; the second maps `N` to `L`. Each block is ordered
by rounded target cell, source token and target token. For `q` rounded cells and token counts `a`
and `b`, the scan visits `q * (a + b)` rows, `2 * q * a * b` certificate slots,
`q * (a^2 + b^2)` within-cell tests, `q^2 * (a + b)` naturality tests, and
`v * (a + b)` round-trip tests, where `v` is the number of second-grid cells. For `s = n + 1`,
`q ≤ 1 + (3 * s + 2)^2` and `v ≤ 1 + (5 * s + 2)^2`. Each reachability check has at most
`t` pivot passes and `t^2` update slots per pass for a token count `t`; each indexed list read
scans at most `t` entries at each list level. -/
def checkReeb (g : Grid n) (L N : Layers n) (r : Radius) : List Bool → Bool
  | z =>
    let t := (around g r).2
    let u := (around t r).2
    let q := (cells (around g r).1).length
    let a := (tokens L).length
    let b := (tokens N).length
    let block := q * a * b
    if _hlen : z.length = proofBits g L N r then
      rowsValid g t r L N z 0 &&
      rowsValid g t r N L z block &&
      withinValid g t r L N z 0 &&
      withinValid g t r N L z block &&
      naturalValid g t r L N z 0 &&
      naturalValid g t r N L z block &&
      roundTripValid g t u r L N z 0 block &&
      roundTripValid g t u r N L z block 0
    else false

/-- Any accepted certificate has exactly the number of entries required by its two tables. -/
theorem checkReeb_length (g : Grid n) (L N : Layers n) (r : Radius)
    (z : List Bool) (h : checkReeb g L N r z = true) :
    z.length = proofBits g L N r := by
  by_cases hlen : z.length = proofBits g L N r
  · exact hlen
  · simp [checkReeb, hlen] at h

end TDA.Reeb.Complexity
