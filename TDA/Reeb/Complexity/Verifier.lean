import TDA.Reeb.Complexity.RoundTrip
import TDA.Reeb.Complexity.Reach

open TDA.Reeb OpenInterval
open scoped NNReal

namespace TDA.Reeb.Complexity

variable {n m k : ℕ}

/-- The number of Boolean entries in the two row-major component tables, with cells and tokens
ordered by `cells` and `tokens`. -/
def proofBits (g : Grid n) (L N : Layers n) (r : Radius) : ℕ :=
  2 * (cells (around g r).1).length * (tokens L).length * (tokens N).length

/-- For each cell and source token, the selected target tokens. -/
abbrev Rows (m : ℕ) (L N : Layers n) := Cell m → Token L → List (Token N)

/-- Read a block of `z` starting at `offset`: for each cell `c` and source token `x`, return the
targets whose corresponding bits are true. Missing bits are read as `false`; `checkReeb` checks
the exact certificate length. -/
def readRows (L N : Layers n) (z : List Bool) (offset : ℕ) : Rows m L N :=
  fun c x =>
    let start := offset + ((cells m).idxOf c * (tokens L).length +
      (tokens L).idxOf x) * (tokens N).length
    (tokens N).zipIdx.filterMap fun (y, yi) =>
      if z.getD (start + yi) false then some y else none

/-- An active source selects exactly one target, active at the shifted cell; an inactive source
selects none. -/
def rowValid (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) (c : Cell m) (x : Token L) : Bool :=
  if activeBit g L (roundCell g t ⟨0, le_rfl⟩ c) x then
    match row c x with
    | [y] => activeBit g N (roundCell g t r c) y
    | _ => false
  else (row c x).isEmpty

/-- Every cell and source token has a valid row. -/
def rowsValid (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) : Bool :=
  (cells m).all fun c =>
    (tokens L).all fun x => rowValid g t r L N row c x

/-- Whether two selected tokens exist and are linked on a cell. -/
def selectedLinked (g : Grid n) (L : Layers n) (c : Cell n)
    (x y : Option (Token L)) : Bool :=
  match x, y with
  | some x, some y => linkedBit g L c x y
  | _, _ => false

/-- Sources linked on a cell select targets linked at the shifted cell. -/
def withinValid (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) : Bool :=
  (cells m).all fun c =>
    (tokens L).all fun x =>
      (tokens L).all fun y =>
        if linkedBit g L (roundCell g t ⟨0, le_rfl⟩ c) x y then
          selectedLinked g N (roundCell g t r c) (row c x).head? (row c y).head?
        else true

/-- Containment of cells by endpoint positions. -/
def cellContained : Cell m → Cell m → Bool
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

/-- For nested cells, the two selections of an active source are linked at the larger shifted
cell. -/
def naturalValid (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) : Bool :=
  (cells m).all fun c =>
    (cells m).all fun d =>
      if cellContained c d then
        (tokens L).all fun x =>
          if activeBit g L (roundCell g t ⟨0, le_rfl⟩ c) x then
            selectedLinked g N (roundCell g t r d) (row c x).head? (row d x).head?
          else true
      else true

/-- Following both blocks returns an active source to a token linked to it at twice the radius. -/
def roundTripValid (g : Grid n) (t : Grid m) (u : Grid k) (r : Radius)
    (L N : Layers n) (a : Rows m L N) (b : Rows m N L) : Bool :=
  (cells k).all fun c =>
    (tokens L).all fun x =>
      if activeBit g L (roundCell g u ⟨0, le_rfl⟩ c) x then
        let c₀ := roundCell t u ⟨0, le_rfl⟩ c
        let c₁ := roundCell t u r c
        let c₂ := roundCell g u (doubleRadius r) c
        selectedLinked g L c₂ ((a c₀ x).head?.bind fun y => (b c₁ y).head?) (some x)
      else true

/-- All row, within-cell, naturality and round-trip checks of two blocks. -/
def checkRows (g : Grid n) (t : Grid m) (u : Grid k) (r : Radius)
    (L N : Layers n) (ab : Rows m L N) (ba : Rows m N L) : Bool :=
  rowsValid g t r L N ab &&
  rowsValid g t r N L ba &&
  withinValid g t r L N ab &&
  withinValid g t r N L ba &&
  naturalValid g t r L N ab &&
  naturalValid g t r N L ba &&
  roundTripValid g t u r L N ab ba &&
  roundTripValid g t u r N L ba ab

/-- Check exact-length Boolean tables for activity, connectedness, naturality, and both round
trips. An inactive source has an all-zero row. An active source has exactly one true bit,
selecting an active token at the shifted cell.

The first block maps `L` to `N` and the second maps `N` to `L`. Within each block, entries
follow the `cells` and `tokens` enumerations in cell, source, and target order. For source and
target counts `p` and `d`, zero-based entry `(ci, xi, yi)` sits at block offset plus
`(ci * p + xi) * d + yi`. The second block starts immediately after the first.

For `q` first-grid cells, `v` second-grid cells, and token counts `a` and `b`, the bounds are
`q * (a + b)` row validity tests, `2 * q * a * b` certificate slots,
`q * (a^2 + b^2)` within-cell tests, `q^2 * (a + b)` naturality tests, and
`v * (a + b)` round-trip tests. For `s = n + 1`, `q ≤ 1 + (3 * s + 2)^2` and
`v ≤ 1 + (5 * s + 2)^2`. Each within-cell, naturality, or round-trip test reads at most two
rows. After the length check, each row read looks up a cell and a source token, scanning at
most `q` cells and `a` or `b` tokens, respectively. It reads `a` or `b` target bits, with
each `getD` scanning at most `2 * q * a * b` certificate entries. For reachability on `t`
tokens (`t = a` or `t = b`), the token lookups scan at most `t` entries, and each matrix
read scans at most `t` entries at each of two list levels. A reachability table takes at most
`t` pivot passes with `t^2` update slots per pass. -/
def checkReeb (g : Grid n) (L N : Layers n) (r : Radius) : List Bool → Bool
  | z =>
    let t := (around g r).2
    let u := (around t r).2
    let q := (cells (around g r).1).length
    let a := (tokens L).length
    let b := (tokens N).length
    let block := q * a * b
    let ab : Rows (around g r).1 L N := readRows L N z 0
    let ba : Rows (around g r).1 N L := readRows N L z block
    if z.length = proofBits g L N r then
      checkRows g t u r L N ab ba
    else false

/-- Any accepted certificate has exactly the number of entries required by its two tables. -/
theorem checkReeb_length (g : Grid n) (L N : Layers n) (r : Radius)
    (z : List Bool) (h : checkReeb g L N r z = true) :
    z.length = proofBits g L N r := by
  by_cases hlen : z.length = proofBits g L N r
  · exact hlen
  · simp [checkReeb, hlen] at h

private theorem active_source (g : Grid n) (t : Grid m) (L : Layers n)
    (c : Cell m) (x : Token L) :
    activeBit g L (roundCell g t ⟨0, le_rfl⟩ c) x = true ↔
      support g.real L x ≤ g.real.envelope (view t.real c) := by
  rw [activeBit_roundCell_iff, eps_zero, thicken_zero]

private theorem linked_rounded (g : Grid n) (t : Grid m) (r : Radius) (L : Layers n)
    (c : Cell m) (x y : Active g.real L (thicken (eps r) (view t.real c))) :
    linkedBit g L (roundCell g t r c) x.val y.val = true ↔ Quot.mk link x = Quot.mk link y :=
  linkedBit_iff_of_view_eq g L (roundCell_spec g t r c) x y

private theorem allCells {f : Cell m → Bool} : (cells m).all f = true ↔ ∀ c, f c = true :=
  List.all_eq_true.trans ⟨fun h c => h c (mem_cells c), fun h c _ => h c⟩

private theorem allTokens {L : Layers n} {f : Token L → Bool} :
    (tokens L).all f = true ↔ ∀ x, f x = true :=
  List.all_eq_true.trans ⟨fun h x => h x (mem_tokens L x), fun h x _ => h x⟩

private abbrev Representatives (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n) :=
  ∀ c : Cell m, Active g.real L (view t.real c) →
    Active g.real N (thicken (eps r) (view t.real c))

private def Represents (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) (f : Representatives g t r L N) : Prop :=
  ∀ c x, row c x.val = [(f c x).val]

private theorem rowValid_active (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) (c : Cell m) (x : Active g.real L (view t.real c))
    (h : rowValid g t r L N row c x.val = true) :
    ∃ y : Active g.real N (thicken (eps r) (view t.real c)), row c x.val = [y.val] := by
  simp only [rowValid, (active_source g t L c x.val).2 x.property, ite_true] at h
  cases hr : row c x.val with
  | nil => simp [hr] at h
  | cons y ys =>
    cases ys with
    | nil => exact ⟨⟨y, (activeBit_roundCell_iff g t r N c y).1 (by simpa [hr] using h)⟩, rfl⟩
    | cons z zs => simp [hr] at h

private theorem rowsValid_iff (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) :
    rowsValid g t r L N row = true ↔
      (∃ f : Representatives g t r L N, Represents g t r L N row f) ∧
      ∀ c x, activeBit g L (roundCell g t ⟨0, le_rfl⟩ c) x = false → row c x = [] := by
  simp only [rowsValid, allCells, allTokens]
  constructor
  · intro h
    have hex c x := rowValid_active g t r L N row c x (h c x.val)
    exact ⟨⟨fun c x => (hex c x).choose, fun c x => (hex c x).choose_spec⟩,
      fun c x hx => by simpa [rowValid, hx, List.isEmpty_iff] using h c x⟩
  · rintro ⟨⟨f, hf⟩, hz⟩ c x
    cases hx : activeBit g L (roundCell g t ⟨0, le_rfl⟩ c) x with
    | false => simp [rowValid, hx, hz c x hx]
    | true =>
      let a : Active g.real L (view t.real c) := ⟨x, (active_source g t L c x).1 hx⟩
      have hr : row c x = [(f c a).val] := hf c a
      simpa [rowValid, hx, hr] using
        (activeBit_roundCell_iff g t r N c (f c a).val).2 (f c a).property

private theorem guard_true {P : Prop} [Decidable P] {b : Bool} :
    (if P then b else true) = true ↔ (P → b = true) := by
  by_cases h : P <;> simp [h]

private theorem withinValid_iff (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) (f : Representatives g t r L N)
    (hf : Represents g t r L N row f) :
    withinValid g t r L N row = true ↔
      ∀ c (x y : Active g.real L (view t.real c)), Quot.mk link x = Quot.mk link y →
        Quot.mk link (f c x) = Quot.mk link (f c y) := by
  simp only [withinValid, allCells, allTokens, guard_true]
  have source c (x y : Active g.real L (view t.real c)) :
      linkedBit g L (roundCell g t ⟨0, le_rfl⟩ c) x.val y.val = true ↔
        Quot.mk link x = Quot.mk link y :=
    linkedBit_iff_of_view_eq g L (by rw [roundCell_spec, eps_zero, thicken_zero]) x y
  constructor
  · intro h c x y e
    apply (linked_rounded g t r N c _ _).1
    simpa only [hf c x, hf c y, List.head?_cons, selectedLinked] using
      h c x.val y.val ((source c x y).2 e)
  · intro h c x y e
    obtain ⟨hx, hy⟩ := activeBit_of_linkedBit g L _ e
    let a : Active g.real L (view t.real c) := ⟨x, (active_source g t L c x).1 hx⟩
    let b : Active g.real L (view t.real c) := ⟨y, (active_source g t L c y).1 hy⟩
    have hra : row c x = [(f c a).val] := hf c a
    have hrb : row c y = [(f c b).val] := hf c b
    simpa only [hra, hrb, List.head?_cons, selectedLinked] using
      (linked_rounded g t r N c _ _).2 (h c a b ((source c a b).1 e))

private theorem naturalValid_iff (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) (f : Representatives g t r L N)
    (hf : Represents g t r L N row f) :
    naturalValid g t r L N row = true ↔
      ∀ c d (h : view t.real c ≤ view t.real d) (x : Active g.real L (view t.real c)),
        push g.real N (thicken_mono h) (Quot.mk link (f c x)) =
          Quot.mk link (f d ⟨x.val, x.property.trans (g.real.envelope_mono h)⟩) := by
  simp only [naturalValid, allCells, allTokens, guard_true]
  have step c d (h : view t.real c ≤ view t.real d) (x : Active g.real L (view t.real c)) :
      selectedLinked g N (roundCell g t r d) (row c x.val).head? (row d x.val).head? = true ↔
        push g.real N (thicken_mono h) (Quot.mk link (f c x)) =
          Quot.mk link (f d ⟨x.val, x.property.trans (g.real.envelope_mono h)⟩) := by
    let x' : Active g.real L (view t.real d) :=
      ⟨x.val, x.property.trans (g.real.envelope_mono h)⟩
    let y := f c x
    let y' : Active g.real N (thicken (eps r) (view t.real d)) :=
      ⟨y.val, y.property.trans (g.real.envelope_mono (thicken_mono h))⟩
    have hr : row d x.val = [(f d x').val] := hf d x'
    rw [hf c x, hr]
    exact linked_rounded g t r N d y' (f d x')
  exact ⟨fun h c d e x => (step c d e x).1 (h c d ((cellContained_iff t.real c d).2 e) x.val
      ((active_source g t L c x.val).2 x.property)),
    fun h c d e x hx => by
      have e' := (cellContained_iff t.real c d).1 e
      exact (step c d e' ⟨x, (active_source g t L c x).1 hx⟩).2 (h c d e' _)⟩

private def RunsBy (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (a : Table g.real t.real L N (eps r)) (f : Representatives g t r L N) : Prop :=
  ∀ c x, a.run c (Quot.mk link x) = Quot.mk link (f c x)

private theorem table_iff (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) (f : Representatives g t r L N)
    (hf : Represents g t r L N row f) :
    withinValid g t r L N row = true ∧ naturalValid g t r L N row = true ↔
      ∃ a : Table g.real t.real L N (eps r), RunsBy g t r L N a f := by
  rw [withinValid_iff g t r L N row f hf, naturalValid_iff g t r L N row f hf]
  constructor
  · rintro ⟨hw, hn⟩
    let a : Table g.real t.real L N (eps r) :=
      { run := fun c => Quot.lift (fun x => Quot.mk link (f c x))
          (fun x y h => hw c x y (Quot.sound h))
        natural := by
          intro c d h x
          induction x using Quot.ind with
          | mk x => exact hn c d h x }
    exact ⟨a, fun _ _ => rfl⟩
  · rintro ⟨a, ha⟩
    constructor
    · intro c x y e
      rw [← ha c x, ← ha c y, e]
    · intro c d h x
      simpa only [ha c x, push_mk, ha d] using a.natural c d h (Quot.mk link x)

private theorem roundTripValid_iff (g : Grid n) (t : Grid m) (u : Grid k) (r : Radius)
    (L N : Layers n) (h : Adequate g.real t.real (eps r))
    (a : Table g.real t.real L N (eps r)) (b : Table g.real t.real N L (eps r))
    (ab : Rows m L N) (ba : Rows m N L)
    (f : Representatives g t r L N) (j : Representatives g t r N L)
    (hf : Represents g t r L N ab f) (hj : Represents g t r N L ba j)
    (ha : RunsBy g t r L N a f) (hb : RunsBy g t r N L b j) :
    roundTripValid g t u r L N ab ba = true ↔ Round h u.real a b := by
  rw [round_iff_selectedRunTokens g t u r h a b f j ha hb]
  simp only [roundTripValid, allCells, allTokens, guard_true]
  have step (c : Cell k) (x : Active g.real L (view u.real c)) :
      let c₀ := roundCell t u ⟨0, le_rfl⟩ c
      let c₁ := roundCell t u r c
      let c₂ := roundCell g u (doubleRadius r) c
      let x₀ : Active g.real L (view t.real c₀) := ⟨x.val, x.property.trans (show _ = _ by
        rw [roundCell_spec, eps_zero, thicken_zero]
        exact (envelope_refine h.base _).symm).le⟩
      let y₀ := f c₀ x₀
      let y₁ : Active g.real N (view t.real c₁) := ⟨y₀.val, y₀.property.trans (show _ = _ by
        rw [roundCell_spec, eps_zero, thicken_zero, roundCell_spec,
          envelope_shift h.shift, envelope_refine h.base]).le⟩
      selectedLinked g L c₂ ((ab c₀ x.val).head?.bind fun y => (ba c₁ y).head?)
        (some x.val) = linkedBit g L c₂ (j c₁ y₁).val x.val := by
    intro c₀ c₁ c₂ x₀ y₀ y₁
    have hab : ab c₀ x.val = [y₀.val] := hf c₀ x₀
    have hba : ba c₁ y₀.val = [(j c₁ y₁).val] := hj c₁ y₁
    rw [hab, List.head?_cons, Option.bind_some, hba]
    rfl
  constructor
  · intro htest c x
    have e := htest c x.val ((active_source g u L c x.val).2 x.property)
    rw [step c x] at e
    exact (linkedBit_iff g L _ _ _).1 e
  · intro hr c x hx
    let a₀ : Active g.real L (view u.real c) := ⟨x, (active_source g u L c x).1 hx⟩
    have he := hr c a₀
    rw [step c a₀]
    exact (linkedBit_iff g L _ _ _).2 he

private def writeBlock {L N : Layers n} (row : Rows m L N) : List Bool :=
  let cs := cells m
  let xs := tokens L
  let ys := tokens N
  List.ofFn (n := cs.length * xs.length * ys.length) fun i =>
    let src := i.val / ys.length
    ((do
      let c ← cs[src / xs.length]?
      let x ← xs[src % xs.length]?
      let y ← ys[i.val % ys.length]?
      pure ((row c x).contains y)) : Option Bool).getD false

private theorem writeBlock_length {L N : Layers n} (row : Rows m L N) :
    (writeBlock row).length = (cells m).length * (tokens L).length * (tokens N).length := by
  simp [writeBlock]

private theorem matrixIndex_lt {a b i j : ℕ} (hi : i < a) (hj : j < b) :
    i * b + j < a * b := by
  calc
    i * b + j < (i + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ a * b := Nat.mul_le_mul_right b hi

private theorem writeBlock_entry {L N : Layers n} (row : Rows m L N)
    (c : Cell m) (x : Token L) (y : Token N) :
    ∃ h : ((cells m).idxOf c * (tokens L).length + (tokens L).idxOf x) *
          (tokens N).length + (tokens N).idxOf y < (writeBlock row).length,
      (writeBlock row)[((cells m).idxOf c * (tokens L).length + (tokens L).idxOf x) *
        (tokens N).length + (tokens N).idxOf y]'h = (row c x).contains y := by
  have hc := List.idxOf_lt_length_iff.2 (mem_cells c)
  have hx := List.idxOf_lt_length_iff.2 (mem_tokens L x)
  have hy := List.idxOf_lt_length_iff.2 (mem_tokens N y)
  refine ⟨(writeBlock_length row).symm ▸ matrixIndex_lt (matrixIndex_lt hc hx) hy, ?_⟩
  have divIndex {b i j : ℕ} (hj : j < b) : (i * b + j) / b = i := by
    rw [Nat.mul_comm i b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have modIndex {b i j : ℕ} (hj : j < b) : (i * b + j) % b = j := by
    rw [Nat.mul_comm i b, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [writeBlock, List.getElem_ofFn, divIndex hx, divIndex hy, modIndex hx, modIndex hy,
    List.getElem?_idxOf (mem_cells c), List.getElem?_idxOf (mem_tokens L x),
    List.getElem?_idxOf (mem_tokens N y)]
  rfl

private theorem filterMap_zipIdx {α : Type} [BEq α] [LawfulBEq α] (xs : List α)
    (hxs : xs.Nodup) (bit : ℕ → Bool) :
    xs.zipIdx.filterMap (fun (x, i) => if bit i then some x else none) =
      xs.filter (fun x => bit (xs.idxOf x)) := by
  calc
    _ = (xs.zipIdx.map Prod.fst).filter (fun x => bit (xs.idxOf x)) := by
      rw [← List.filterMap_eq_filter, List.filterMap_map]
      apply List.filterMap_congr rfl
      rintro ⟨x, i⟩ hxi
      obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hxi)
      have hindex : xs.idxOf x = i := by rw [← he, hxs.idxOf_getElem]
      simp only [Function.comp_apply, Option.guard, hindex]
    _ = _ := by rw [List.zipIdx_map_fst]

private theorem map_idxOf_self {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (hxs : xs.Nodup) :
    xs.map xs.idxOf = List.range xs.length := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [hxs.idxOf_getElem]

/-- The positions of the enumerated tokens are the numbers below their count, in order. -/
theorem tokens_map_idxOf (L : Layers n) :
    (tokens L).map (tokens L).idxOf = List.range (tokens L).length :=
  map_idxOf_self (tokens_nodup L)

/-- The target positions selected by one row are the positions of its true bits. -/
theorem readRows_map_idxOf (L N : Layers n) (z : List Bool) (offset : ℕ) (c : Cell m)
    (x : Token L) :
    (readRows L N z offset c x).map (tokens N).idxOf =
      (List.range (tokens N).length).filter fun y =>
        z.getD (offset + ((cells m).idxOf c * (tokens L).length + (tokens L).idxOf x) *
          (tokens N).length + y) false := by
  rw [← tokens_map_idxOf, List.filter_map]
  exact congrArg (List.map _) (filterMap_zipIdx (tokens N) (tokens_nodup N) fun y =>
    z.getD (offset + ((cells m).idxOf c * (tokens L).length + (tokens L).idxOf x) *
      (tokens N).length + y) false)

private theorem readRows_of_entries {L N : Layers n} (row : Rows m L N)
    (z : List Bool) (offset : ℕ) (shape : ∀ c x, row c x = [] ∨ ∃ y, row c x = [y])
    (entry : ∀ c x y, z.getD (offset + ((cells m).idxOf c * (tokens L).length +
      (tokens L).idxOf x) * (tokens N).length + (tokens N).idxOf y) false =
      (row c x).contains y) :
    readRows L N z offset = row := by
  funext c x
  dsimp only [readRows]
  rw [filterMap_zipIdx (tokens N) (tokens_nodup N) (fun i => z.getD
    (offset + ((cells m).idxOf c * (tokens L).length + (tokens L).idxOf x) *
      (tokens N).length + i) false)]
  rw [List.filter_congr (fun y _ => entry c x y)]
  rcases shape c x with he | ⟨y, he⟩
  · simp [he]
  · rw [he]
    have h : (tokens N).filter (fun l => [y].contains l) = (tokens N).filter (· == y) := by
      apply List.filter_congr
      intro l _
      simp [Bool.beq_eq_decide_eq, eq_comm]
    rw [h, List.filter_beq, List.count_eq_one_of_mem (tokens_nodup N) (mem_tokens N y)]
    rfl

private theorem readRows_append {L N : Layers n} (ab : Rows m L N) (ba : Rows m N L)
    (shapeA : ∀ c x, ab c x = [] ∨ ∃ y, ab c x = [y])
    (shapeB : ∀ c x, ba c x = [] ∨ ∃ y, ba c x = [y]) :
    readRows L N (writeBlock ab ++ writeBlock ba) 0 = ab ∧
      readRows N L (writeBlock ab ++ writeBlock ba) (writeBlock ab).length = ba := by
  constructor
  · apply readRows_of_entries ab _ _ shapeA
    intro c x y
    obtain ⟨hi, he⟩ := writeBlock_entry ab c x y
    rw [Nat.zero_add, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
    exact he
  · apply readRows_of_entries ba _ _ shapeB
    intro c x y
    obtain ⟨hi, he⟩ := writeBlock_entry ba c x y
    rw [Nat.add_assoc, List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
      Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi]
    exact he

private def rowsOf (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (f : Representatives g t r L N) : Rows m L N := fun c x =>
  if h : activeBit g L (roundCell g t ⟨0, le_rfl⟩ c) x = true then
    [(f c ⟨x, (active_source g t L c x).1 h⟩).val]
  else []

private theorem rowsOf_rep (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (f : Representatives g t r L N) : Represents g t r L N (rowsOf g t r L N f) f := by
  intro c x
  rw [rowsOf, dite_eq_left ((active_source g t L c x.val).2 x.property)]

private theorem rowsOf_valid (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (f : Representatives g t r L N) : rowsValid g t r L N (rowsOf g t r L N f) = true :=
  (rowsValid_iff g t r L N _).2
    ⟨⟨f, rowsOf_rep g t r L N f⟩, fun c x hx => by simp [rowsOf, hx]⟩

private theorem rows_shape (g : Grid n) (t : Grid m) (r : Radius) (L N : Layers n)
    (row : Rows m L N) (hr : rowsValid g t r L N row = true) :
    ∀ c x, row c x = [] ∨ ∃ y, row c x = [y] := by
  obtain ⟨⟨f, hf⟩, hz⟩ := (rowsValid_iff g t r L N row).1 hr
  intro c x
  cases hx : activeBit g L (roundCell g t ⟨0, le_rfl⟩ c) x with
  | false => exact .inl (hz c x hx)
  | true =>
    let a : Active g.real L (view t.real c) := ⟨x, (active_source g t L c x).1 hx⟩
    exact .inr ⟨(f c a).val, hf c a⟩

private theorem checkRows_iff (g : Grid n) (t : Grid m) (u : Grid k) (r : Radius)
    (L N : Layers n) (h : Adequate g.real t.real (eps r)) :
    (∃ ab ba, checkRows g t u r L N ab ba = true) ↔
      ∃ a : Table g.real t.real L N (eps r), ∃ b : Table g.real t.real N L (eps r),
        Round h u.real a b ∧ Round h u.real b a := by
  simp only [checkRows, Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨ab, ba, hra, hrb, hwa, hwb, hna, hnb, hta, htb⟩
    obtain ⟨⟨f, hf⟩, _⟩ := (rowsValid_iff g t r L N ab).1 hra
    obtain ⟨⟨j, hj⟩, _⟩ := (rowsValid_iff g t r N L ba).1 hrb
    obtain ⟨a, ha⟩ := (table_iff g t r L N ab f hf).1 ⟨hwa, hna⟩
    obtain ⟨b, hb⟩ := (table_iff g t r N L ba j hj).1 ⟨hwb, hnb⟩
    exact ⟨a, b, (roundTripValid_iff g t u r L N h a b ab ba f j hf hj ha hb).1 hta,
      (roundTripValid_iff g t u r N L h b a ba ab j f hj hf hb ha).1 htb⟩
  · rintro ⟨a, b, hta, htb⟩
    let f : Representatives g t r L N := fun c x => (a.run c (Quot.mk link x)).out
    let j : Representatives g t r N L := fun c x => (b.run c (Quot.mk link x)).out
    have ha : RunsBy g t r L N a f := fun c x => (Quot.out_eq (a.run c (Quot.mk link x))).symm
    have hb : RunsBy g t r N L b j := fun c x => (Quot.out_eq (b.run c (Quot.mk link x))).symm
    let ab := rowsOf g t r L N f
    let ba := rowsOf g t r N L j
    have hf : Represents g t r L N ab f := rowsOf_rep g t r L N f
    have hj : Represents g t r N L ba j := rowsOf_rep g t r N L j
    obtain ⟨hwa, hna⟩ := (table_iff g t r L N ab f hf).2 ⟨a, ha⟩
    obtain ⟨hwb, hnb⟩ := (table_iff g t r N L ba j hj).2 ⟨b, hb⟩
    exact ⟨ab, ba, rowsOf_valid g t r L N f, rowsOf_valid g t r N L j, hwa, hwb, hna, hnb,
      (roundTripValid_iff g t u r L N h a b ab ba f j hf hj ha hb).2 hta,
      (roundTripValid_iff g t u r N L h b a ba ab j f hj hf hb ha).2 htb⟩

/-- An exact-length certificate of the two one-hot tables exists precisely when the two
component cosheaves have an interleaving at the specified radius. -/
theorem checkReeb_iff (g : Grid n) (L N : Layers n) (r : Radius) :
    (∃ z, checkReeb g L N r z = true) ↔ ReebAt g L N (eps r) := by
  let t := (around g r).2
  let u := (around t r).2
  have ht : Adequate g.real t.real (eps r) := adequate_around g r
  have hu : Adequate t.real u.real (eps r) := adequate_around t r
  rw [ReebAt, tables_iff ht hu, ← checkRows_iff g t u r L N ht]
  let block := (cells (around g r).1).length * (tokens L).length * (tokens N).length
  constructor
  · rintro ⟨z, hz⟩
    have hlen := checkReeb_length g L N r z hz
    exact ⟨readRows L N z 0, readRows N L z block, by simpa only [checkReeb, hlen, ite_true] using hz⟩
  · rintro ⟨ab, ba, h⟩
    have hv := h
    simp only [checkRows, Bool.and_eq_true, and_assoc] at hv
    obtain ⟨ha, hb⟩ := readRows_append ab ba
      (rows_shape g t r L N ab hv.1) (rows_shape g t r N L ba hv.2.1)
    let z := writeBlock ab ++ writeBlock ba
    have hlen : z.length = proofBits g L N r := by
      simp only [z, List.length_append, writeBlock_length, proofBits]
      ring
    have hoff : (writeBlock ab).length = block := writeBlock_length ab
    refine ⟨z, ?_⟩
    simp only [checkReeb, hlen, ite_true]
    change checkRows g t u r L N (readRows L N z 0) (readRows N L z block) = true
    rw [← hoff, ha, hb]
    exact h

end TDA.Reeb.Complexity
