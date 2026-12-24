import TDA.Reeb.Complexity.Flags

namespace TDA.Reeb.Complexity

variable {n : ℕ}

/-- The vertex and arc occurrences of a layered diagram, tagged by their positions. -/
abbrev Token (L : Layers n) :=
  (Σ i : Fin (n + 1), Fin (L.verts i)) ⊕ (Σ e : Fin n, Fin (L.arcs e))

/-- Vertex levels have even colors and arc gaps have odd colors. -/
def color (L : Layers n) : Token L → ℕ
  | .inl v => 2 * v.1.val
  | .inr e => 2 * e.1.val + 1

/-- A vertex token and arc token are incident when the vertex is one of the two endpoints. -/
def incident (L : Layers n) : Token L → Token L → Bool
  | .inl v, .inr ⟨e, z⟩ | .inr ⟨e, z⟩, .inl v =>
    decide (v = ⟨e.castSucc, L.left e z⟩) || decide (v = ⟨e.succ, L.right e z⟩)
  | _, _ => false

/-- A node is a center token or one of its `color + 2` pendant leaves. -/
abbrev Node (L : Layers n) := Token L ⊕ (Σ x : Token L, Fin (color L x + 2))

/-- Centers retain the incidence relation, and each leaf is adjacent to its own center. -/
def plain (L : Layers n) : Node L → Node L → Bool
  | .inl x, .inl y => incident L x y
  | .inl x, .inr y | .inr y, .inl x => decide (x = y.1)
  | .inr _, .inr _ => false

/-- Incidence is symmetric in its two tokens. -/
theorem incident_symm (L : Layers n) (x y : Token L) :
    incident L x y = incident L y x := by
  cases x <;> cases y <;> rfl

/-- A token is never incident to itself. -/
theorem incident_loopless (L : Layers n) (x : Token L) : incident L x x = false := by
  cases x <;> rfl

/-- The uncolored adjacency relation is symmetric. -/
theorem plain_symm (L : Layers n) (x y : Node L) : plain L x y = plain L y x := by
  cases x <;> cases y
  · exact incident_symm L _ _
  all_goals rfl

/-- The uncolored adjacency relation has no loops. -/
theorem plain_loopless (L : Layers n) (x : Node L) : plain L x x = false := by
  cases x
  · exact incident_loopless L _
  · rfl

end TDA.Reeb.Complexity
