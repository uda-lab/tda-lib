import Mathlib.Data.List.GetD
import TDA.Reeb.Complexity.Cells
import TDA.Reeb.Complexity.Tokens

open TDA.Reeb OpenInterval

namespace TDA.Reeb.Complexity

variable {n m : ℕ}

/-- Whether a vertex star or open arc gap is contained in the interval represented by a cell.

The decision uses endpoint positions in `Nat`: vertex `i` lies strictly between positions
`lo` and `hi` when `lo < i + 1 < hi`; gap `e` meets the cell when `lo < e + 2` and
`e + 1 < hi`. A bottom cell has no active tokens. -/
def activeBit (_g : Grid n) (L : Layers n) (c : Cell n) (x : Token L) : Bool :=
  match c, x with
  | none, _ => false
  | some p, .inl ⟨i, _⟩ =>
      decide (p.1.1.val < i.val + 1 ∧ i.val + 1 < p.1.2.val)
  | some p, .inr ⟨e, _⟩ =>
      decide (p.1.1.val < e.val + 2 ∧ e.val + 1 < p.1.2.val)

private theorem ofEReal_intersects_iff {a b c d : EReal} (hab : a < b) (hcd : c < d) :
    (∃ x : ℝ, x ∈ ofEReal a b ∧ x ∈ ofEReal c d) ↔ a < d ∧ c < b := by
  constructor
  · rintro ⟨x, hxI, hxJ⟩
    rcases mem_ofEReal.mp hxI with ⟨hax, hxb⟩
    rcases mem_ofEReal.mp hxJ with ⟨hcx, hxd⟩
    exact ⟨hax.trans hxd, hcx.trans hxb⟩
  · rintro ⟨had, hcb⟩
    have hmaxb : max a c < b := max_lt_iff.mpr ⟨hab, hcb⟩
    have hmaxd : max a c < d := max_lt_iff.mpr ⟨had, hcd⟩
    obtain ⟨x, hmaxx, hxmin⟩ := EReal.exists_between_coe_real (lt_min hmaxb hmaxd)
    refine ⟨x, mem_ofEReal.mpr ⟨(le_max_left _ _).trans_lt hmaxx,
      (lt_min_iff.mp hxmin).1⟩, mem_ofEReal.mpr ⟨(le_max_right _ _).trans_lt hmaxx,
      (lt_min_iff.mp hxmin).2⟩⟩

private theorem cell_value_lower_iff (g : Grid n) (lo : Fin (n + 3)) (i : Fin (n + 1)) :
    cellEndpoint g.real lo < (g.real.value i : EReal) ↔ lo.val < i.val + 1 := by
  rw [← cellEndpoint_level (S := g.real) i]
  constructor
  · intro h
    have hp : lo < i.castSucc.succ :=
      (cellEndpoint_strictMono g.real).lt_iff_lt.mp h
    have hv := Fin.lt_def.1 hp
    simpa only [Fin.val_succ, Fin.val_castSucc] using hv
  · intro h
    apply (cellEndpoint_strictMono g.real).lt_iff_lt.mpr
    apply Fin.lt_def.mpr
    simpa only [Fin.val_succ, Fin.val_castSucc] using h

private theorem cell_value_upper_iff (g : Grid n) (hi : Fin (n + 3)) (i : Fin (n + 1)) :
    (g.real.value i : EReal) < cellEndpoint g.real hi ↔ i.val + 1 < hi.val := by
  rw [← cellEndpoint_level (S := g.real) i]
  constructor
  · intro h
    have hp : i.castSucc.succ < hi :=
      (cellEndpoint_strictMono g.real).lt_iff_lt.mp h
    have hv := Fin.lt_def.1 hp
    simpa only [Fin.val_succ, Fin.val_castSucc] using hv
  · intro h
    apply (cellEndpoint_strictMono g.real).lt_iff_lt.mpr
    apply Fin.lt_def.mpr
    simpa only [Fin.val_succ, Fin.val_castSucc] using h

private theorem cell_gap_meets_iff (g : Grid n) (lo hi : Fin (n + 3)) (hlohi : lo < hi)
    (e : Fin n) :
    (∃ t ∈ view g.real (some ⟨(lo, hi), hlohi⟩), t ∈ g.real.K e) ↔
      lo.val < e.val + 2 ∧ e.val + 1 < hi.val := by
  rw [g.real.K_eq_ofEReal e, view]
  have hlohi' : cellEndpoint g.real lo < cellEndpoint g.real hi :=
    (cellEndpoint_strictMono g.real) hlohi
  have hgap : (g.real.value e.castSucc : EReal) < (g.real.value e.succ : EReal) :=
    EReal.coe_lt_coe_iff.mpr (g.real.strictMono Fin.castSucc_lt_succ)
  rw [ofEReal_intersects_iff hlohi' hgap]
  have hleft : cellEndpoint g.real lo < (g.real.value e.succ : EReal) ↔
      lo.val < e.val + 2 := by
    exact (cell_value_lower_iff g lo e.succ).trans (by
      simp only [Fin.val_succ])
  have hright : (g.real.value e.castSucc : EReal) < cellEndpoint g.real hi ↔
      e.val + 1 < hi.val := by
    exact (cell_value_upper_iff g hi e.castSucc).trans (by
      simp only [Fin.val_castSucc])
  exact and_congr hleft hright

/-- The executable activity test agrees with containment of the token support in the cell
envelope. -/
theorem activeBit_iff (g : Grid n) (L : Layers n) (c : Cell n) (x : Token L) :
    activeBit g L c x = true ↔
      support g.real L x ≤ g.real.envelope (view g.real c) := by
  cases x with
  | inl v =>
    rw [support_inl_le_envelope_iff]
    cases c with
    | none =>
      simp [activeBit, view]
      change (g.real.value v.1 : ℝ) ∉ ((⊥ : OpenInterval) : Set ℝ)
      simp
    | some p =>
      simp only [activeBit, decide_eq_true_eq, view, mem_ofEReal]
      exact and_congr (cell_value_lower_iff g p.1.1 v.1).symm
        (cell_value_upper_iff g p.1.2 v.1).symm
  | inr a =>
    rw [support_inr_le_envelope_iff]
    cases c with
    | none =>
      simp [activeBit, view]
      intro t ht
      change (t : ℝ) ∈ ((⊥ : OpenInterval) : Set ℝ) at ht
      simp at ht
    | some p =>
      simp only [activeBit, decide_eq_true_eq]
      exact (cell_gap_meets_iff g p.1.1 p.1.2 p.2 a.1).symm

/-- Activity on a cell rounded from another grid agrees with activity on the thickened source
interval. -/
theorem activeBit_roundCell_iff (g : Grid n) (t : Grid m) (r : Radius) (L : Layers n)
    (c : Cell m) (x : Token L) :
    activeBit g L (roundCell g t r c) x = true ↔
      support g.real L x ≤ g.real.envelope (thicken (eps r) (view t.real c)) := by
  rw [activeBit_iff, roundCell_spec, g.real.envelope_envelope]

/-- Read one row-major entry of a Boolean table, with false outside its stored dimensions. -/
def reachEntry (M : List (List Bool)) (i j : ℕ) : Bool :=
  (M.getD i []).getD j false

/-- Seed token reachability by active equality and active incidence. -/
def reachSeed (g : Grid n) (L : Layers n) (c : Cell n) : List (List Bool) :=
  let xs := tokens L
  xs.map fun x =>
    xs.map fun y =>
      (activeBit g L c x && activeBit g L c y) && (decide (x = y) || incident L x y)

/-- One Floyd--Warshall-style pivot update, materializing a fresh row-major table. -/
def reachStep (M : List (List Bool)) (p : ℕ) : List (List Bool) :=
  (List.range M.length).map fun i =>
    (List.range M.length).map fun j =>
      reachEntry M i j || (reachEntry M i p && reachEntry M p j)

/-- The row-major table after the first `min k t` token pivots, where
`t = (tokens L).length`.

The seed forms `t²` Boolean entries; a full run has `t³` update slots. With nested lists, each
indexed read scans at most `t` entries in each accessed list. -/
def reachTable (g : Grid n) (L : Layers n) (c : Cell n) (k : ℕ) : List (List Bool) :=
  (List.range (min k (tokens L).length)).foldl (fun M p => reachStep M p) (reachSeed g L c)

/-- Read the final reachability entry for two tokens in the order of `tokens L`. -/
def linkedBit (g : Grid n) (L : Layers n) (c : Cell n) (x y : Token L) : Bool :=
  reachEntry (reachTable g L c (tokens L).length) ((tokens L).idxOf x) ((tokens L).idxOf y)

/-- Zero pivots leave the active equality and incidence seed unchanged. -/
theorem reachTable_zero (g : Grid n) (L : Layers n) (c : Cell n) :
    reachTable g L c 0 = reachSeed g L c := by
  simp [reachTable]

/-- Processing pivot `k` applies exactly one whole-table update when that pivot exists. -/
theorem reachTable_succ (g : Grid n) (L : Layers n) (c : Cell n) (k : ℕ)
    (hk : k < (tokens L).length) :
    reachTable g L c (k + 1) = reachStep (reachTable g L c k) k := by
  have hk₀ : k ≤ (tokens L).length := Nat.le_of_lt hk
  have hk₁ : k + 1 ≤ (tokens L).length := Nat.succ_le_of_lt hk
  simp [reachTable, Nat.min_eq_left hk₀, Nat.min_eq_left hk₁, List.range_succ,
    List.foldl_append]

private def SquareTable (t : ℕ) (M : List (List Bool)) : Prop :=
  M.length = t ∧ ∀ row, row ∈ M → row.length = t

private theorem reachSeed_square (g : Grid n) (L : Layers n) (c : Cell n) :
    SquareTable (tokens L).length (reachSeed g L c) := by
  constructor
  · simp [reachSeed]
  · intro row hrow
    simp only [reachSeed, List.mem_map] at hrow
    rcases hrow with ⟨x, hx, rfl⟩
    simp [reachSeed]

private theorem reachStep_square {t : ℕ} (M : List (List Bool)) (p : ℕ)
    (hM : SquareTable t M) : SquareTable t (reachStep M p) := by
  constructor
  · simp [reachStep, hM.1]
  · intro row hrow
    simp only [reachStep, List.mem_map] at hrow
    rcases hrow with ⟨i, hi, rfl⟩
    simp [reachStep, hM.1]

private theorem reachFold_square (t : ℕ) (ps : List ℕ) (M : List (List Bool))
    (hM : SquareTable t M) :
    SquareTable t (ps.foldl (fun A p => reachStep A p) M) := by
  induction ps generalizing M with
  | nil => simpa using hM
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih (reachStep M p) (reachStep_square M p hM)

/-- Every prefix table has one row and one column per enumerated token. -/
theorem reachTable_shape (g : Grid n) (L : Layers n) (c : Cell n) (k : ℕ) :
    (reachTable g L c k).length = (tokens L).length ∧
      ∀ row, row ∈ reachTable g L c k → row.length = (tokens L).length := by
  unfold reachTable
  exact reachFold_square _ _ _ (reachSeed_square g L c)

/-- Each seed entry is true exactly for active equal or incident tokens. -/
theorem reachTable_seed_entry (g : Grid n) (L : Layers n) (c : Cell n) (x y : Token L) :
    reachEntry (reachTable g L c 0) ((tokens L).idxOf x) ((tokens L).idxOf y) =
      ((activeBit g L c x && activeBit g L c y) &&
        (decide (x = y) || incident L x y)) := by
  have hx : (tokens L).idxOf x < (tokens L).length :=
    List.idxOf_lt_length_iff.mpr (mem_tokens L x)
  have hy : (tokens L).idxOf y < (tokens L).length :=
    List.idxOf_lt_length_iff.mpr (mem_tokens L y)
  rw [reachTable_zero]
  simp [reachSeed, reachEntry, List.getD_eq_getElem, List.getElem_map, hx, hy]

private theorem getD_range_map {α : Type} (f : ℕ → α) {n i : ℕ} (d : α)
    (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  have hi' : i < ((List.range n).map f).length := by
    simp
    exact hi
  rw [List.getD_eq_getElem _ d hi']
  simp

/-- A pivot entry is the old entry or a route through that pivot. -/
theorem reachStep_entry (M : List (List Bool)) (p i j : ℕ)
    (hi : i < M.length) (hj : j < M.length) :
    reachEntry (reachStep M p) i j =
      (reachEntry M i j || (reachEntry M i p && reachEntry M p j)) := by
  unfold reachStep
  change (((List.range M.length).map (fun i =>
    (List.range M.length).map (fun j =>
      reachEntry M i j || (reachEntry M i p && reachEntry M p j)))).getD i []).getD j false = _
  rw [getD_range_map (fun i =>
    (List.range M.length).map fun j =>
      reachEntry M i j || (reachEntry M i p && reachEntry M p j)) (d := []) hi]
  rw [getD_range_map (fun j =>
    reachEntry M i j || (reachEntry M i p && reachEntry M p j)) (d := false) hj]

private def tokenEquiv (L : Layers n) : Fin (tokens L).length ≃ Token L :=
  List.Nodup.getEquivOfForallMemList _ (tokens_nodup L) (mem_tokens L)

private def tokenPosition (L : Layers n) (x : Token L) : Fin (tokens L).length :=
  (tokenEquiv L).symm x

private def tokenAt (L : Layers n) (i : Fin (tokens L).length) : Token L :=
  tokenEquiv L i

private theorem tokenPosition_val (L : Layers n) (x : Token L) :
    (tokenPosition L x).val = (tokens L).idxOf x := by
  have h := congrArg ((tokens L).idxOf) ((tokenEquiv L).apply_symm_apply x)
  change (tokens L).idxOf ((tokens L).get (tokenPosition L x)) = (tokens L).idxOf x at h
  rw [List.get_idxOf (tokens_nodup L) (tokenPosition L x)] at h
  exact h

private theorem tokenPosition_tokenAt (L : Layers n) (i : Fin (tokens L).length) :
    tokenPosition L (tokenAt L i) = i :=
  (tokenEquiv L).symm_apply_apply i

private theorem tokenAt_tokenPosition (L : Layers n) (x : Token L) :
    tokenAt L (tokenPosition L x) = x :=
  (tokenEquiv L).apply_symm_apply x

private def seedRel (g : Grid n) (L : Layers n) (c : Cell n) (x y : Token L) : Prop :=
  (activeBit g L c x = true ∧ activeBit g L c y = true) ∧
    (x = y ∨ incident L x y = true)

private inductive BoundedWalk {α : Type} (B : α → α → Prop) (P : α → Prop) :
    α → α → Prop
  | base {x y} : B x y → BoundedWalk B P x y
  | snoc {x y z} : BoundedWalk B P x y → P y → B y z → BoundedWalk B P x z

private theorem boundedWalk_mono {α : Type} {B : α → α → Prop} {P Q : α → Prop}
    (hPQ : ∀ x, P x → Q x) {x y : α} (h : BoundedWalk B P x y) :
    BoundedWalk B Q x y := by
  induction h with
  | base h => exact .base h
  | snoc hxy hy h ih => exact .snoc ih (hPQ _ hy) h

private theorem boundedWalk_join {α : Type} {B : α → α → Prop} {P : α → Prop}
    {x y z : α} (hxy : BoundedWalk B P x y) (hy : P y)
    (hyz : BoundedWalk B P y z) : BoundedWalk B P x z := by
  induction hyz generalizing x hxy hy with
  | base h => exact .snoc hxy hy h
  | snoc hyw hw hwz ih => exact .snoc (ih hxy hy) hw hwz

private theorem boundedWalk_pivot {α : Type} {B : α → α → Prop} {P : α → Prop}
    (p x y : α) :
    BoundedWalk B (fun z => P z ∨ z = p) x y ↔
      BoundedWalk B P x y ∨ (BoundedWalk B P x p ∧ BoundedWalk B P p y) := by
  constructor
  · intro h
    induction h with
    | base hxy => exact Or.inl (.base hxy)
    | @snoc y z hxy hy hyz ih =>
      rcases hy with hy | rfl
      · rcases ih with hold | ⟨hxp, hpy⟩
        · exact Or.inl (.snoc hold hy hyz)
        · exact Or.inr ⟨hxp, .snoc hpy hy hyz⟩
      · rcases ih with hold | ⟨hxp, _⟩
        · exact Or.inr ⟨hold, .base hyz⟩
        · exact Or.inr ⟨hxp, .base hyz⟩
  · rintro (h | ⟨hxp, hpy⟩)
    · exact boundedWalk_mono (fun _ hz => Or.inl hz) h
    · exact boundedWalk_join
        (boundedWalk_mono (fun _ hz => Or.inl hz) hxp) (Or.inr rfl)
        (boundedWalk_mono (fun _ hz => Or.inl hz) hpy)

private theorem boundedWalk_symm {α : Type} {B : α → α → Prop} {P : α → Prop}
    (hB : ∀ {x y}, B x y → B y x) {x y : α} (h : BoundedWalk B P x y) :
    BoundedWalk B P y x := by
  induction h with
  | base hxy => exact .base (hB hxy)
  | snoc hxy hy hyz ih => exact boundedWalk_join (.base (hB hyz)) hy ih

private theorem seedRel_symm (g : Grid n) (L : Layers n) (c : Cell n) {x y : Token L}
    (h : seedRel g L c x y) : seedRel g L c y x := by
  rcases h with ⟨⟨hx, hy⟩, hxy | hxy⟩
  · exact ⟨⟨hy, hx⟩, Or.inl hxy.symm⟩
  · have hrev : incident L y x = true := by
      rw [← incident_symm L x y]
      exact hxy
    exact ⟨⟨hy, hx⟩, Or.inr hrev⟩

private theorem tokenPosition_lt (L : Layers n) (x : Token L) :
    (tokenPosition L x).val < (tokens L).length :=
  (tokenPosition L x).isLt

private theorem boundedWalk_active (g : Grid n) (L : Layers n) (c : Cell n)
    {P : Token L → Prop} {x y : Token L}
    (h : BoundedWalk (seedRel g L c) P x y) :
    activeBit g L c x = true ∧ activeBit g L c y = true := by
  induction h with
  | base hxy => exact ⟨hxy.1.1, hxy.1.2⟩
  | snoc hxy hy hyz ih => exact ⟨ih.1, hyz.1.2⟩

private theorem reachTable_path_iff (g : Grid n) (L : Layers n) (c : Cell n)
    (k : ℕ) (hk : k ≤ (tokens L).length) (x y : Token L) :
    reachEntry (reachTable g L c k) (tokenPosition L x).val (tokenPosition L y).val = true ↔
      BoundedWalk (seedRel g L c) (fun z => (tokenPosition L z).val < k) x y := by
  induction k generalizing x y with
  | zero =>
    simp only [tokenPosition_val]
    have hseed := reachTable_seed_entry g L c x y
    rw [hseed]
    constructor
    · intro h
      apply BoundedWalk.base
      simpa [seedRel] using h
    · intro h
      induction h with
      | base h => simpa [seedRel] using h
      | snoc hxy hz hyz => omega
  | succ k ih =>
    have hklt : k < (tokens L).length := by omega
    have hkprev : k ≤ (tokens L).length := by omega
    let p : Token L := tokenAt L ⟨k, hklt⟩
    have hpos : (tokenPosition L p).val = k := by
      simpa [p] using congrArg Fin.val (tokenPosition_tokenAt L ⟨k, hklt⟩)
    have hpos_eq (z : Token L) : (tokenPosition L z).val = k ↔ z = p := by
      change ((tokenEquiv L).symm z).val = k ↔ z = p
      constructor
      · intro hz
        have hfin : tokenPosition L z = tokenPosition L p :=
          Fin.ext (hz.trans hpos.symm)
        exact (tokenEquiv L).symm.injective hfin
      · rintro rfl
        exact hpos
    have hallowed (z : Token L) : (tokenPosition L z).val < k + 1 ↔
        (tokenPosition L z).val < k ∨ z = p := by
      constructor
      · intro hz
        by_cases hzlt : (tokenPosition L z).val < k
        · exact Or.inl hzlt
        · exact Or.inr ((hpos_eq z).mp (by omega))
      · rintro (hz | rfl)
        · omega
        · rw [hpos]
          omega
    have hallowed_eq : (fun z => (tokenPosition L z).val < k + 1) =
        fun z => (tokenPosition L z).val < k ∨ z = p :=
      funext fun z => propext (hallowed z)
    have hshape := (reachTable_shape g L c k).1
    have hi : (tokenPosition L x).val < (reachTable g L c k).length := by
      rw [hshape]
      exact tokenPosition_lt L x
    have hj : (tokenPosition L y).val < (reachTable g L c k).length := by
      rw [hshape]
      exact tokenPosition_lt L y
    have hstep := reachStep_entry (reachTable g L c k) k
      (tokenPosition L x).val (tokenPosition L y).val hi hj
    rw [reachTable_succ g L c k hklt]
    rw [hstep]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    have hxy := ih hkprev x y
    have hxp := ih hkprev x p
    have hpy := ih hkprev p y
    rw [hpos] at hxp hpy
    rw [hxy, hxp, hpy]
    rw [hallowed_eq]
    exact (boundedWalk_pivot p x y).symm

/-- An inactive token has a false row and column in every prefix table. -/
theorem reachTable_inactive_entry (g : Grid n) (L : Layers n) (c : Cell n) (k : ℕ)
    (x y : Token L)
    (hinactive : activeBit g L c x = false ∨ activeBit g L c y = false) :
    reachEntry (reachTable g L c k) ((tokens L).idxOf x) ((tokens L).idxOf y) = false := by
  let q := min k (tokens L).length
  have hq : q ≤ (tokens L).length := Nat.min_le_right _ _
  have htab : reachTable g L c k = reachTable g L c q := by
    simp [reachTable, q, Nat.min_assoc, Nat.min_left_comm, Nat.min_comm]
  cases hv : reachEntry (reachTable g L c k) ((tokens L).idxOf x) ((tokens L).idxOf y) with
  | false => rfl
  | true =>
    have hpath : BoundedWalk (seedRel g L c) (fun z => (tokenPosition L z).val < q) x y := by
      apply (reachTable_path_iff g L c q hq x y).mp
      rw [← htab, tokenPosition_val, tokenPosition_val]
      exact hv
    obtain ⟨hx, hy⟩ := boundedWalk_active g L c hpath
    rcases hinactive with h | h
    · rw [h] at hx
      contradiction
    · rw [h] at hy
      contradiction

private theorem seedRel_closure (g : Grid n) (L : Layers n) (c : Cell n)
    {x y : Token L} (h : seedRel g L c x y) :
    Relation.ReflTransGen (link (S := g.real) (L := L) (I := view g.real c))
      ⟨x, (activeBit_iff g L c x).1 h.1.1⟩
      ⟨y, (activeBit_iff g L c y).1 h.1.2⟩ := by
  rcases h.2 with hxy | hxy
  · have hEq : (⟨x, (activeBit_iff g L c x).1 h.1.1⟩ :
        Active g.real L (view g.real c)) = ⟨y, (activeBit_iff g L c y).1 h.1.2⟩ :=
      Subtype.ext hxy
    exact hEq ▸ Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (link_iff.2 hxy)

private theorem boundedWalk_closure (g : Grid n) (L : Layers n) (c : Cell n)
    {P : Token L → Prop} {x y : Token L} (h : BoundedWalk (seedRel g L c) P x y)
    (hx : activeBit g L c x = true) (hy : activeBit g L c y = true) :
    Relation.ReflTransGen (link (S := g.real) (L := L) (I := view g.real c))
      ⟨x, (activeBit_iff g L c x).1 hx⟩ ⟨y, (activeBit_iff g L c y).1 hy⟩ := by
  induction h generalizing hx with
  | base hxy => exact seedRel_closure g L c hxy
  | @snoc z y hxy hz hzy ih =>
    have hleft := ih hx hzy.1.1
    have hright := seedRel_closure g L c hzy
    exact hleft.trans hright

private theorem link_closure_boundedWalk (g : Grid n) (L : Layers n) (c : Cell n)
    {x y : Active g.real L (view g.real c)}
    (h : Relation.ReflTransGen (link (S := g.real) (L := L) (I := view g.real c)) x y) :
    BoundedWalk (seedRel g L c) (fun z => (tokenPosition L z).val < (tokens L).length)
      x.val y.val := by
  have hx : activeBit g L c x.val = true := (activeBit_iff g L c x.val).2 x.property
  have hy : activeBit g L c y.val = true := (activeBit_iff g L c y.val).2 y.property
  induction h with
  | refl => exact BoundedWalk.base ⟨⟨hx, hx⟩, Or.inl rfl⟩
  | @tail b d hab hbd ih =>
    have hb : activeBit g L c b.val = true :=
      (activeBit_iff g L c b.val).2 b.property
    have hd : activeBit g L c d.val = true :=
      (activeBit_iff g L c d.val).2 d.property
    exact BoundedWalk.snoc (ih hb) (tokenPosition_lt L b.val)
      ⟨⟨hb, hd⟩, Or.inr (link_iff.mp hbd)⟩

/-- Every prefix table is symmetric in its two token positions. -/
theorem reachTable_entry_symm (g : Grid n) (L : Layers n) (c : Cell n)
    (k : ℕ) (i j : Fin (tokens L).length) :
    reachEntry (reachTable g L c k) i.val j.val =
      reachEntry (reachTable g L c k) j.val i.val := by
  let x := tokenAt L i
  let y := tokenAt L j
  let q := min k (tokens L).length
  have hq : q ≤ (tokens L).length := Nat.min_le_right _ _
  have htab : reachTable g L c k = reachTable g L c q := by
    simp [reachTable, q, Nat.min_assoc, Nat.min_left_comm, Nat.min_comm]
  have hix : (tokenPosition L x).val = i.val :=
    congrArg Fin.val (tokenPosition_tokenAt L i)
  have hjy : (tokenPosition L y).val = j.val :=
    congrArg Fin.val (tokenPosition_tokenAt L j)
  have hxy :
      reachEntry (reachTable g L c k) i.val j.val = true ↔
        BoundedWalk (seedRel g L c) (fun z => (tokenPosition L z).val < q) x y := by
    rw [htab, ← hix, ← hjy]
    exact reachTable_path_iff g L c q hq x y
  have hyx :
      reachEntry (reachTable g L c k) j.val i.val = true ↔
        BoundedWalk (seedRel g L c) (fun z => (tokenPosition L z).val < q) y x := by
    rw [htab, ← hjy, ← hix]
    exact reachTable_path_iff g L c q hq y x
  have hpaths :
      BoundedWalk (seedRel g L c) (fun z => (tokenPosition L z).val < q) x y ↔
        BoundedWalk (seedRel g L c) (fun z => (tokenPosition L z).val < q) y x :=
    ⟨boundedWalk_symm (seedRel_symm g L c), boundedWalk_symm (seedRel_symm g L c)⟩
  have hbits := hxy.trans (hpaths.trans hyx.symm)
  cases hL : reachEntry (reachTable g L c k) i.val j.val <;>
    cases hR : reachEntry (reachTable g L c k) j.val i.val <;> simp_all

/-- The computed final reachability bit is true exactly for tokens in the same incidence class. -/
theorem linkedBit_iff (g : Grid n) (L : Layers n) (c : Cell n)
    (x y : Active g.real L (view g.real c)) :
    linkedBit g L c x.val y.val = true ↔ Quot.mk link x = Quot.mk link y := by
  rw [mk_eq_mk_iff]
  unfold linkedBit
  rw [← tokenPosition_val, ← tokenPosition_val]
  rw [reachTable_path_iff g L c (tokens L).length le_rfl x.val y.val]
  constructor
  · intro h
    exact boundedWalk_closure g L c h
      ((activeBit_iff g L c x.val).2 x.property)
      ((activeBit_iff g L c y.val).2 y.property)
  · exact link_closure_boundedWalk g L c

/-- A true reachability bit has both of its tokens active in the cell. -/
theorem activeBit_of_linkedBit (g : Grid n) (L : Layers n) (c : Cell n) {x y : Token L}
    (h : linkedBit g L c x y = true) :
    activeBit g L c x = true ∧ activeBit g L c y = true := by
  constructor
  · by_contra hx
    exact Bool.false_ne_true ((reachTable_inactive_entry g L c _ x y
      (.inl (Bool.eq_false_iff.2 hx))).symm.trans h)
  · by_contra hy
    exact Bool.false_ne_true ((reachTable_inactive_entry g L c _ x y
      (.inr (Bool.eq_false_iff.2 hy))).symm.trans h)

/-- `linkedBit_iff` for an arbitrary open interval `I`: the bit is read at a cell representing
the envelope of `I`, which exists by `envelope_cell`. -/
theorem linkedBit_iff_of_view_eq (g : Grid n) (L : Layers n) {c : Cell n} {I : OpenInterval}
    (h : view g.real c = g.real.envelope I) (x y : Active g.real L I) :
    linkedBit g L c x.val y.val = true ↔ Quot.mk link x = Quot.mk link y := by
  have hE : g.real.envelope I = g.real.envelope (view g.real c) := by
    rw [h, g.real.envelope_envelope]
  rw [← (moveEq g.real L hE).injective.eq_iff, moveEq_mk, moveEq_mk]
  exact linkedBit_iff g L c ⟨x.val, _⟩ ⟨y.val, _⟩

/-- The computed reachability table is symmetric in its two token arguments. -/
theorem linkedBit_symm (g : Grid n) (L : Layers n) (c : Cell n) (x y : Token L) :
    linkedBit g L c x y = linkedBit g L c y x := by
  unfold linkedBit
  rw [← tokenPosition_val, ← tokenPosition_val]
  exact reachTable_entry_symm g L c (tokens L).length
    (tokenPosition L x) (tokenPosition L y)

end TDA.Reeb.Complexity
