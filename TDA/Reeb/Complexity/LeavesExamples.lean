import TDA.Reeb.Complexity.Leaves

namespace TDA.Reeb.Complexity

private def isolates (low high : ℕ) : Layers 1 where
  verts i := if i = 0 then low else high
  arcs _ := 0
  left _ := Fin.elim0
  right _ := Fin.elim0

private def parallel (count : ℕ) : Layers 1 where
  verts _ := 1
  arcs _ := count
  left _ _ := 0
  right _ _ := 0

private def separatedIsolates : Layers 2 where
  verts i := if i = 1 then 0 else 1
  arcs _ := 0
  left _ := Fin.elim0
  right _ := Fin.elim0

private def empty : Layers 0 where
  verts _ := 0
  arcs e := Fin.elim0 e
  left e := Fin.elim0 e
  right e := Fin.elim0 e

example : (tokens separatedIsolates).map (color separatedIsolates) = [0, 4] := rfl

example : ((nodes empty).length, (plainEdges empty).length) = (0, 0) := rfl

example : (nodes empty).length ≤ 3 * (tokens empty).length :=
  nodes_length_le empty

example : (nodes (isolates 1 0)).length ≤ 5 * (tokens (isolates 1 0)).length :=
  nodes_length_le (isolates 1 0)

example : ((nodes (isolates 1 0)).length, (plainEdges (isolates 1 0)).length) =
    (3, 2) := rfl

example : ((nodes (isolates 0 1)).length, (plainEdges (isolates 0 1)).length) =
    (5, 4) := rfl

example : ((⟨0, by decide⟩, ⟨1, by decide⟩) : Fin (nodes (isolates 1 0)).length ×
    Fin (nodes (isolates 1 0)).length) ∈ plainEdges (isolates 1 0) :=
  (mem_plainEdges (isolates 1 0) _ _).2 ⟨by decide, rfl⟩

example : ¬ SameAdj (plain (isolates 0 1)) (plain (isolates 1 0)) := by
  intro h
  obtain ⟨f, _, _⟩ := (isoYes_iff_bijective _ _ _).1 ((plain_iff levels01 _ _).1 h)
  exact Fin.elim0 (f.v 1 (0 : Fin 1))

example : ((nodes (parallel 2)).length, (plainEdges (parallel 2)).length) =
    (16, 16) := rfl

example : ((nodes (parallel 1)).length, (plainEdges (parallel 1)).length) =
    (12, 11) := rfl

example : ¬ SameAdj (plain (parallel 2)) (plain (parallel 1)) := by
  intro h
  obtain ⟨f, _, he⟩ := (isoYes_iff_bijective _ _ _).1 ((plain_iff levels01 _ _).1 h)
  have h01 : f.e 0 (0 : Fin 2) = f.e 0 (1 : Fin 2) :=
    Subsingleton.elim (α := Fin 1) _ _
  have hne : (0 : Fin 2) ≠ 1 := by decide
  exact hne ((he 0).1 h01)

example : SameAdj (plain (parallel 2)) (plain (parallel 2)) := by
  let f : (parallel 2).data.Hom (parallel 2).data := {
    v := fun _ => id
    e := fun _ => Equiv.swap (0 : Fin 2) 1
    left_comm := fun _ _ => rfl
    right_comm := fun _ _ => rfl }
  have h : IsoYes levels01 (parallel 2) (parallel 2) :=
    (isoYes_iff_bijective _ _ _).2 ⟨f, fun _ => Function.bijective_id,
      fun _ => (Equiv.swap (0 : Fin 2) 1).bijective⟩
  exact (plain_iff levels01 _ _).2 h

end TDA.Reeb.Complexity
