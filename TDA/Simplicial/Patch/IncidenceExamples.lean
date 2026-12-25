import TDA.Simplicial.Patch.Incidence

set_option autoImplicit false

namespace TDA.Simplicial.Patch.IncidenceExamples

open TDA.Simplicial TDA.Simplicial.Patch

/-- Two rows and the columns `[]`, `[0]` and `[0, 0]`. -/
private def three : Ports 2 3 := ⟨![[], [0], [0, 0]]⟩

private def noPorts : Ports 0 0 := ⟨fun j => Fin.elim0 j⟩

private theorem three_get (j : Fin 3) (s : Occ three j) : (three.rows j).get s = 0 := by
  obtain ⟨s, hs⟩ := s
  fin_cases j
  · change s < 0 at hs
    omega
  · change s < 1 at hs
    have hs0 : s = 0 := by omega
    subst s
    rfl
  · change s < 2 at hs
    by_cases hs0 : s = 0
    · subst s
      rfl
    · have hs1 : s = 1 := by omega
      subst s
      rfl

/-! Each edge of row `0` lies in three triangles: one in column `1` and two in column `2`. -/

example (h : Fin 3) (t : Tri three) :
    incident three (.inl (0, h)) t ↔
      t = portFace three 1 ⟨0, by decide⟩ h ∨ t = portFace three 2 ⟨0, by decide⟩ h ∨
        t = portFace three 2 ⟨1, by decide⟩ h := by
  constructor
  · intro hi
    obtain ⟨j, s, -, rfl⟩ := (row_incident_iff three 0 h t).1 hi
    obtain ⟨s, hsBound⟩ := s
    fin_cases j
    · change s < 0 at hsBound
      omega
    · change s < 1 at hsBound
      have hs0 : s = 0 := by omega
      subst s
      simp
    · change s < 2 at hsBound
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> simp
  · intro ht
    rcases ht with ht | ht | ht
    · rw [ht]
      exact (row_incident_iff three 0 h _).2 ⟨1, ⟨0, by decide⟩, by decide, rfl⟩
    · rw [ht]
      exact (row_incident_iff three 0 h _).2 ⟨2, ⟨0, by decide⟩, by decide, rfl⟩
    · rw [ht]
      exact (row_incident_iff three 0 h _).2 ⟨2, ⟨1, by decide⟩, by decide, rfl⟩

example (h : Fin 3) : Nat.card {t : Tri three // incident three (.inl (0, h)) t} = 3 := by
  rw [← Nat.card_congr (rowStarEquiv three 0 h), Nat.card_eq_fintype_card]
  decide

example (h : Fin 3) :
    (rowStarEquiv three 0 h ⟨⟨1, ⟨0, by decide⟩⟩, by decide⟩).val =
      portFace three 1 ⟨0, by decide⟩ h := by
  exact rowStarEquiv_val three 0 h _

example (j : Fin 3) (s : Occ three j) (h : Fin 3) :
    edge three (.inl ((three.rows j).get s, h)) =
      stripEdge (collarRing three j s) (rowRing three ((three.rows j).get s)) (1, h) := by
  calc
    edge three (.inl ((three.rows j).get s, h)) =
        rowEdge three ((three.rows j).get s) h := edge_row three _ h
    _ = {rowRing three ((three.rows j).get s) h,
        rowRing three ((three.rows j).get s) (cycNext h)} := rowEdge_eq_pair three _ h
    _ = stripEdge (collarRing three j s) (rowRing three ((three.rows j).get s)) (1, h) := by
      rw [stripEdge_inner_eq_rowEdge, rowEdge_eq_pair]

example (j : Fin 3) (s : Occ three j) (h : Fin 3) :
    tri three (portFace three j s h) =
      {collarRing three j s h, rowRing three ((three.rows j).get s) h,
        rowRing three ((three.rows j).get s) (cycNext h)} :=
  tri_portFace three j s h

/-- The two ports of column `2` give distinct triangles. -/
example (h : Fin 3) : portFace three 2 ⟨0, by decide⟩ h ≠ portFace three 2 ⟨1, by decide⟩ h := by
  simp [portFace]

/-! Row `1` is hit by no column, and its edges lie in no triangle. -/

example (h : Fin 3) (t : Tri three) : ¬ incident three (.inl (1, h)) t := by
  rw [row_incident_iff]
  rintro ⟨j, s, hs, -⟩
  rw [three_get] at hs
  exact absurd hs (by decide)

/-! The empty column `0`: a bottom and a top triangle are joined, and the rim edge at `0` lies
in the bottom triangle at `0` and the top triangle `0`. -/

example : Relation.ReflTransGen (adjacent three 0) (.inl 0) (.inr (.inl 0)) :=
  connected three 0 _ _

example (t : Tri three) :
    incident three (.inr (.inl ⟨0, .inl (0, 0)⟩)) t ↔
      t = .inl ⟨0, .inl 0⟩ ∨ t = .inl ⟨0, .inr (.inl 0)⟩ := by
  rw [privateStar_incident_iff]
  rfl

/-! Column `2`: the top spoke at rim vertex `1` lies exactly in the outer first-strip triangles
at slot `2` of port `0` and at slot `0` of port `1`; the private ring edge at `2` of port `1`
lies in the inner first-strip and the outer second-strip triangle at `2`. -/

example (t : Tri three) :
    incident three (.inr (.inl ⟨2, .inl (1, 1)⟩)) t ↔
      t = .inl ⟨2, .inr (.inr (⟨0, by decide⟩, false, false, 2))⟩ ∨
        t = .inl ⟨2, .inr (.inr (⟨1, by decide⟩, false, false, 0))⟩ := by
  have hstar : privateStar three 2 (.inl (1, 1)) =
      (.inr (.inr (⟨1, by decide⟩, false, false, 0)),
        .inr (.inr (⟨0, by decide⟩, false, false, 2))) := by
    rfl
  rw [privateStar_incident_iff, hstar, or_comm]

example (t : Tri three) :
    incident three (.inr (.inl ⟨2, .inr (⟨1, by decide⟩, 0, 2)⟩)) t ↔
      t = .inl ⟨2, .inr (.inr (⟨1, by decide⟩, false, true, 2))⟩ ∨
        t = .inl ⟨2, .inr (.inr (⟨1, by decide⟩, true, false, 2))⟩ :=
  privateStar_incident_iff three 2 _ t

example (e : LocalEdge three 2) : ∃ x y : PatchTri three 2, x ≠ y ∧
    ∀ t : Tri three, incident three (.inr (.inl ⟨2, e⟩)) t ↔
      t = .inl ⟨2, x⟩ ∨ t = .inl ⟨2, y⟩ :=
  private_incident_iff three 2 e

example (g : Rim three 2) : cycNext g ≠ g := cycNext_ne_self g

/-! Empty input: each padding edge lies in the padding triangle alone. -/

example (h : Fin 3) (t : Tri noPorts) : incident noPorts (.inr (.inr h)) t ↔ t = .inr () :=
  pad_incident_iff noPorts h t

end TDA.Simplicial.Patch.IncidenceExamples
