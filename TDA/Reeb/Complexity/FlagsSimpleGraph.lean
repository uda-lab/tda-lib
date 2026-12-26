import Mathlib.Combinatorics.SimpleGraph.Maps
import TDA.Reeb.Complexity.Flags

/-!
# Boolean adjacency tables and simple graphs

`Adj.ofSimpleGraph G e` is the positional Boolean table of a simple graph `G` read through an
enumeration `e : V ≃ Fin n` of its vertices. `sameAdj_iff_nonempty_iso` identifies `SameAdj`
with the existence of a mathlib graph isomorphism `G ≃g H`, for Boolean relations that decide
the adjacency of `G` and `H`. `flags_ofSimpleGraph_iff` states `flags_iff` for simple graphs:
their flag diagrams have isomorphic realizations exactly when the graphs are isomorphic,
whichever enumerations are used.
-/

set_option autoImplicit false

universe u v

namespace TDA.Reeb.Complexity

/-- The positional Boolean adjacency table of `G` under the vertex enumeration `e`. -/
def Adj.ofSimpleGraph {V : Type u} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin n) : Adj n where
  bit i j := decide (G.Adj (e.symm i) (e.symm j))
  symm i j := by simp only [G.adj_comm]
  loopless i := by simp

/-- The bit at two positions is true exactly when `G` joins the vertices at those positions. -/
theorem Adj.ofSimpleGraph_bit {V : Type u} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin n) (i j : Fin n) :
    (Adj.ofSimpleGraph G e).bit i j = true ↔ G.Adj (e.symm i) (e.symm j) :=
  decide_eq_true_iff

/-- For Boolean relations deciding the adjacency of two simple graphs, `SameAdj` is the existence
of a graph isomorphism. -/
theorem sameAdj_iff_nonempty_iso {α β : Type} {a : α → α → Bool} {b : β → β → Bool}
    {G : SimpleGraph α} {H : SimpleGraph β} (hG : ∀ x y, a x y = true ↔ G.Adj x y)
    (hH : ∀ x y, b x y = true ↔ H.Adj x y) : SameAdj a b ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, fun {x y} => by rw [← hG, ← hH, hp]⟩
  · rintro ⟨i⟩
    exact ⟨i.toEquiv, fun x y => Bool.eq_iff_iff.2 (by rw [hG, hH]; exact i.map_rel_iff)⟩

/-- The flag diagrams of two enumerated simple graphs have isomorphic realizations exactly when
the graphs are isomorphic. -/
theorem flags_ofSimpleGraph_iff {V : Type u} {W : Type v} {n m : ℕ} (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (e : V ≃ Fin n)
    (f : W ≃ Fin m) :
    IsoYes levels01 (flags (Adj.ofSimpleGraph G e)) (flags (Adj.ofSimpleGraph H f)) ↔
      Nonempty (G ≃g H) := by
  rw [flags_iff, sameAdj_iff_nonempty_iso (G := G.comap e.symm) (H := H.comap f.symm)
    (Adj.ofSimpleGraph_bit G e) (Adj.ofSimpleGraph_bit H f)]
  let i := SimpleGraph.Iso.comap e.symm G
  let j := SimpleGraph.Iso.comap f.symm H
  exact ⟨fun ⟨k⟩ => ⟨i.symm.trans (k.trans j)⟩, fun ⟨k⟩ => ⟨i.trans (k.trans j.symm)⟩⟩

end TDA.Reeb.Complexity
