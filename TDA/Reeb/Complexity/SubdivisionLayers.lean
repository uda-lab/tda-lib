import TDA.Reeb.Complexity.SubdivisionGrid
import TDA.Reeb.RGraphRefinement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic

open Set
open scoped BigOperators

namespace TDA.Reeb.Complexity

variable {n m : ℕ}

namespace Subdivision

/-- The original block copied at a refined level, with its location certificate. -/
inductive VertexBlock (g : Grid n) (x : ℚ)
  | old (i : Fin (n + 1)) (hx : (x : ℝ) = g.real.value i)
  | inside (e : Fin n) (hx : (x : ℝ) ∈ (g.real.K e : Set ℝ))
  | outside (hx : (x : ℝ) ∉ Icc (g.real.value 0) (g.real.value (Fin.last n)))

/-- The original arc block copied across a refined gap, with its location certificate. -/
inductive ArcBlock (g : Grid n) (t : Grid m) (j : Fin m)
  | inside (e : Fin n) (hx : (RGraph.basePt t.real j : ℝ) ∈ (g.real.K e : Set ℝ))
  | outside
      (hx : (RGraph.basePt t.real j : ℝ) ∉ Icc (g.real.value 0) (g.real.value (Fin.last n)))

private def InGap (g : Grid n) (x : ℚ) (e : Fin n) : Prop :=
  g.q e.castSucc < x ∧ x < g.q e.succ

private instance (g : Grid n) (x : ℚ) : DecidablePred (InGap g x) :=
  fun e => inferInstanceAs (Decidable (g.q e.castSucc < x ∧ x < g.q e.succ))

/-- Locate a rational height by finite searches with exact rational comparisons. -/
def vertexBlock (g : Grid n) (x : ℚ) : VertexBlock g x :=
  if hv : ∃ i, x = g.q i then
    .old (Fin.find (fun i => x = g.q i) hv)
      (congrArg (fun q : ℚ => (q : ℝ)) (Fin.find_spec hv))
  else if he : ∃ e, InGap g x e then
    .inside (Fin.find (InGap g x) he) (by
      have h := Fin.find_spec he
      exact g.real.mem_K.2 ⟨Rat.cast_lt.2 h.1, Rat.cast_lt.2 h.2⟩)
  else
    .outside (by
      intro hx
      have hne (i : Fin (n + 1)) : g.real.value i ≠ (x : ℝ) := by
        intro h
        exact hv ⟨i, (Rat.cast_injective h).symm⟩
      obtain ⟨e, h⟩ := CriticalValues.exists_mem_K_of_mem_Icc hx hne
      have hk := g.real.mem_K.1 h
      exact he ⟨e, Rat.cast_lt.1 hk.1, Rat.cast_lt.1 hk.2⟩)

private def midpoint (t : Grid m) (j : Fin m) : ℚ :=
  (t.q j.castSucc + t.q j.succ) / 2

private theorem midpoint_mem (t : Grid m) (j : Fin m) :
    (midpoint t j : ℝ) ∈ (t.real.K j : Set ℝ) := by
  have h := t.increasing (Fin.castSucc_lt_succ (i := j))
  have h' := (Rat.cast_lt (K := ℝ)).2 h
  apply t.real.mem_K.2
  change (t.q j.castSucc : ℝ) < (midpoint t j : ℝ) ∧
    (midpoint t j : ℝ) < (t.q j.succ : ℝ)
  push_cast [midpoint]
  constructor <;> linarith

private theorem basePt_exterior {g : Grid n} {t : Grid m} (h : Extends g t) (j : Fin m)
    (hx : (midpoint t j : ℝ) ∉ Icc (g.real.value 0) (g.real.value (Fin.last n))) :
    (RGraph.basePt t.real j : ℝ) ∉ Icc (g.real.value 0) (g.real.value (Fin.last n)) := by
  intro hy
  obtain ⟨e, he⟩ := CriticalValues.exists_mem_K_of_mem_Icc hy
    (RGraph.value_ne h.real (RGraph.basePt t.real j).2)
  have hmid := RGraph.mem_K_of_ne
    (RGraph.Icc_subset_of_mem h.real (Ioo_subset_Icc_self (RGraph.basePt t.real j).2) he
      (Ioo_subset_Icc_self (midpoint_mem t j)))
    (RGraph.value_ne h.real (midpoint_mem t j))
  have hm := g.real.mem_K.1 hmid
  exact hx ⟨(g.real.strictMono.monotone (Fin.zero_le _)).trans hm.1.le,
    hm.2.le.trans (g.real.strictMono.monotone (Fin.le_last _))⟩

/-- Classify a refined gap using its rational midpoint. -/
def arcBlock (g : Grid n) (t : Grid m) (h : Extends g t) (j : Fin m) : ArcBlock g t j :=
  match vertexBlock g (midpoint t j) with
  | .old i hi => False.elim (RGraph.value_ne h.real (midpoint_mem t j) i hi.symm)
  | .inside e he => .inside e (RGraph.mem_K_of_ne
      (RGraph.Icc_subset_of_mem h.real (Ioo_subset_Icc_self (midpoint_mem t j)) he
        (Ioo_subset_Icc_self (RGraph.basePt t.real j).2))
      (RGraph.value_ne h.real (RGraph.basePt t.real j).2))
  | .outside hx => .outside (basePt_exterior h j hx)

/-- Number of labels in the selected level block. -/
def VertexBlock.width {g : Grid n} {x : ℚ} (L : Layers n) : VertexBlock g x → ℕ
  | .old i _ => L.verts i
  | .inside e _ => L.arcs e
  | .outside _ => 0

/-- Number of labels in the selected arc block. -/
def ArcBlock.width {g : Grid n} {t : Grid m} {j : Fin m} (L : Layers n) :
    ArcBlock g t j → ℕ
  | .inside e _ => L.arcs e
  | .outside _ => 0

private theorem endpoint_closed {g : Grid n} {t : Grid m} (h : Extends g t) {j : Fin m}
    {e : Fin n} (he : (RGraph.basePt t.real j : ℝ) ∈ (g.real.K e : Set ℝ)) :
    Icc (t.real.value j.castSucc) (t.real.value j.succ) ⊆
      Icc (g.real.value e.castSucc) (g.real.value e.succ) :=
  RGraph.Icc_subset_of_mem h.real (Ioo_subset_Icc_self (RGraph.basePt t.real j).2) he

private def copyEndpoint {g : Grid n} {x : ℚ} (L : Layers n) (e : Fin n) (i : Fin (n + 1))
    (inc : Fin (L.arcs e) → Fin (L.verts i))
    (old : ∀ k, (x : ℝ) = g.real.value k → k = i)
    (inside : ∀ f, (x : ℝ) ∈ (g.real.K f : Set ℝ) → f = e)
    (closed : (x : ℝ) ∈ Icc (g.real.value 0) (g.real.value (Fin.last n)))
    (v : VertexBlock g x) (z : Fin (L.arcs e)) : Fin (v.width L) :=
  match v with
  | .old k hk => Fin.cast (congrArg L.verts (old k hk).symm) (inc z)
  | .inside f hf => Fin.cast (congrArg L.arcs (inside f hf).symm) z
  | .outside hx => (hx closed).elim

private theorem endpoint_in_span {g : Grid n} {e : Fin n} {x : ℝ}
    (hx : x ∈ Icc (g.real.value e.castSucc) (g.real.value e.succ)) :
    x ∈ Icc (g.real.value 0) (g.real.value (Fin.last n)) :=
  ⟨(g.real.strictMono.monotone (Fin.zero_le _)).trans hx.1,
    hx.2.trans (g.real.strictMono.monotone (Fin.le_last _))⟩

/-- Copy the left incidence at an old level or the arc label at an inserted level. -/
def leftToken {g : Grid n} {t : Grid m} (h : Extends g t) (L : Layers n) (j : Fin m)
    (v : VertexBlock g (t.q j.castSucc)) (a : ArcBlock g t j)
    (z : Fin (a.width L)) : Fin (v.width L) :=
  match a with
  | .outside _ => z.elim0
  | .inside e he =>
    have hx := endpoint_closed h he (left_mem_Icc.2 (t.real.value_castSucc_lt_succ j).le)
    copyEndpoint L e e.castSucc (L.left e) (RGraph.old_level_castSucc h.real j e he)
      (fun _ hf => g.real.eq_of_mem_K_of_mem_Icc hf hx) (endpoint_in_span hx) v z

/-- Copy the right incidence at an old level or the arc label at an inserted level. -/
def rightToken {g : Grid n} {t : Grid m} (h : Extends g t) (L : Layers n) (j : Fin m)
    (v : VertexBlock g (t.q j.succ)) (a : ArcBlock g t j)
    (z : Fin (a.width L)) : Fin (v.width L) :=
  match a with
  | .outside _ => z.elim0
  | .inside e he =>
    have hx := endpoint_closed h he (right_mem_Icc.2 (t.real.value_castSucc_lt_succ j).le)
    copyEndpoint L e e.succ (L.right e) (RGraph.old_level_succ h.real j e he)
      (fun _ hf => g.real.eq_of_mem_K_of_mem_Icc hf hx) (endpoint_in_span hx) v z

end Subdivision

open Subdivision

/-- Subdivide rational layer data, preserving each old arc label across its copied blocks. -/
def splitLayers (g : Grid n) (t : Grid m) (h : Extends g t) (L : Layers n) : Layers m where
  verts j := (vertexBlock g (t.q j)).width L
  arcs j := (arcBlock g t h j).width L
  left j := leftToken h L j (vertexBlock g (t.q j.castSucc)) (arcBlock g t h j)
  right j := rightToken h L j (vertexBlock g (t.q j.succ)) (arcBlock g t h j)

/-- Each refined vertex block is bounded by the total number of original labels. -/
theorem splitLayers_verts_le (g : Grid n) (t : Grid m) (h : Extends g t)
    (L : Layers n) (j : Fin (m + 1)) :
    (splitLayers g t h L).verts j ≤ (∑ i, L.verts i) + ∑ e, L.arcs e := by
  change (vertexBlock g (t.q j)).width L ≤ _
  cases vertexBlock g (t.q j) with
  | old i _ =>
    exact le_trans
      (Finset.single_le_sum (f := L.verts) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Nat.le_add_right _ _)
  | inside e _ =>
    exact le_trans
      (Finset.single_le_sum (f := L.arcs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
      (Nat.le_add_left _ _)
  | outside _ => exact Nat.zero_le _

/-- Each refined arc block is bounded by the total number of original labels. -/
theorem splitLayers_arcs_le (g : Grid n) (t : Grid m) (h : Extends g t)
    (L : Layers n) (j : Fin m) :
    (splitLayers g t h L).arcs j ≤ (∑ i, L.verts i) + ∑ e, L.arcs e := by
  change (arcBlock g t h j).width L ≤ _
  cases arcBlock g t h j with
  | inside e _ =>
    exact le_trans
      (Finset.single_le_sum (f := L.arcs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
      (Nat.le_add_left _ _)
  | outside _ => exact Nat.zero_le _

end TDA.Reeb.Complexity
