import TDA.Simplicial.Patch.Index

set_option autoImplicit false

namespace TDA.Simplicial.Patch.IndexExamples

open TDA.Simplicial TDA.Simplicial.Patch

private def noPorts : Ports 0 0 := ⟨fun j => Fin.elim0 j⟩

private def unusedRow : Ports 1 0 := ⟨fun j => Fin.elim0 j⟩

private def emptyColumn : Ports 0 1 := ⟨fun _ => []⟩

private def onePort : Ports 1 1 := ⟨fun _ => [0]⟩

private def twoPorts : Ports 1 1 := ⟨fun _ => [0, 0]⟩

private def spareRow : Ports 2 1 := ⟨fun _ => [0]⟩

/-! One row and one column with one port: counts `(15, 33, 20)` and 68 faces. -/

example : Nat.card (Face (K onePort) 0) = 15 := by
  rw [card_face_zero]
  simp [size, mass, onePort]

example : Nat.card (Face (K onePort) 1) = 33 := by
  rw [card_face_one]
  simp [mass, onePort]

example : Nat.card (Face (K onePort) 2) = 20 := by
  rw [card_face_two]
  simp [mass, onePort]

example : (complex onePort).faces.card = 68 := by
  rw [faces_card]
  simp [mass, onePort]

/-! Two ports of the same row in one column: counts `(19, 51, 33)` and 103 faces. -/

example : Nat.card (Face (K twoPorts) 0) = 19 := by
  rw [card_face_zero]
  simp [size, mass, twoPorts]

example : Nat.card (Face (K twoPorts) 1) = 51 := by
  rw [card_face_one]
  simp [mass, twoPorts]

example : Nat.card (Face (K twoPorts) 2) = 33 := by
  rw [card_face_two]
  simp [mass, twoPorts]

example : (complex twoPorts).faces.card = 103 := by
  rw [faces_card]
  simp [mass, twoPorts]

/-! Empty input: the padding triangle alone, counts `(3, 3, 1)`. -/

example : Nat.card (Face (K noPorts) 0) = 3 := by
  rw [card_face_zero]
  simp [size, mass]

example : Nat.card (Face (K noPorts) 1) = 3 := by
  rw [card_face_one]
  simp [mass]

example : Nat.card (Face (K noPorts) 2) = 1 := by
  rw [card_face_two]
  simp [mass]

example : (complex noPorts).faces.card = 7 := by
  rw [faces_card]
  simp [mass]

/-! One empty column: counts `(8, 12, 7)`. -/

example : Nat.card (Face (K emptyColumn) 0) = 8 := by
  rw [card_face_zero]
  simp [size, mass, emptyColumn]

example : Nat.card (Face (K emptyColumn) 1) = 12 := by
  rw [card_face_one]
  simp [mass, emptyColumn]

example : Nat.card (Face (K emptyColumn) 2) = 7 := by
  rw [card_face_two]
  simp [mass, emptyColumn]

/-! One unused row and no column: counts `(6, 6, 1)`. -/

example : Nat.card (Face (K unusedRow) 0) = 6 := by
  rw [card_face_zero]
  simp [size, mass]

example : Nat.card (Face (K unusedRow) 1) = 6 := by
  rw [card_face_one]
  simp [mass]

example : Nat.card (Face (K unusedRow) 2) = 1 := by
  rw [card_face_two]
  simp [mass]

/-! An unused row beside a used one adds three vertices, three edges and no triangle. -/

example : Nat.card (Face (K spareRow) 0) = 18 := by
  rw [card_face_zero]
  simp [size, mass, spareRow]

example : Nat.card (Face (K spareRow) 1) = 36 := by
  rw [card_face_one]
  simp [mass, spareRow]

example : Nat.card (Face (K spareRow) 2) = 20 := by
  rw [card_face_two]
  simp [mass, spareRow]

example (h : Fin 3) : (edgeEquiv spareRow (Sum.inl (1, h))).val = rowEdge spareRow 1 h := by
  rw [edgeEquiv_val]
  rfl

/-! The three row edges of the twice-attached row occur once each in the enumeration, although
each lies in an inner second-strip triangle of both ports. -/

private def occ0 : Occ twoPorts 0 := ⟨0, by simp [twoPorts]⟩

private def occ1 : Occ twoPorts 0 := ⟨1, by simp [twoPorts]⟩

private def innerSecond (s : Occ twoPorts 0) (h : Fin 3) : Tri twoPorts :=
  Sum.inl ⟨0, Sum.inr (Sum.inr (s, true, true, h))⟩

example (h : Fin 3) (e : Edge twoPorts) :
    edge twoPorts e = rowEdge twoPorts 0 h ↔ e = Sum.inl (0, h) :=
  ⟨fun he => edge_injective twoPorts (a₂ := Sum.inl (0, h)) he, fun he => he ▸ rfl⟩

example (h : Fin 3) :
    (edgeEquiv twoPorts).symm
        ⟨rowEdge twoPorts 0 h, rowEdge_mem twoPorts 0 h, rowEdge_card twoPorts 0 h⟩ =
      Sum.inl (0, h) := by
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  rw [edgeEquiv_val]
  rfl

example (h : Fin 3) : rowEdge twoPorts 0 h ⊆ (triEquiv twoPorts (innerSecond occ0 h)).val := by
  rw [triEquiv_val]
  exact rowEdge_subset_tri twoPorts 0 occ0 h

example (h : Fin 3) : rowEdge twoPorts 0 h ⊆ (triEquiv twoPorts (innerSecond occ1 h)).val := by
  rw [triEquiv_val]
  exact rowEdge_subset_tri twoPorts 0 occ1 h

example (h : Fin 3) : tri twoPorts (innerSecond occ0 h) ≠ tri twoPorts (innerSecond occ1 h) :=
  (tri_injective twoPorts).ne (by simp [innerSecond, occ0, occ1])

/-! The edge tags read back on concrete labels: the first strip of a port starts at the top
pole, the private ring joins consecutive collar vertices, the second-strip radial and diagonal
end at row vertices `h` and `cycNext h`, and the padding label `2` closes the padding cycle. -/

private def onlyOcc : Occ onePort 0 := ⟨0, by simp [onePort]⟩

example : edge onePort (Sum.inr (Sum.inl ⟨0, Sum.inr (onlyOcc, 1, 0)⟩)) =
    {topPole onePort 0, collarRing onePort 0 onlyOcc 0} := rfl

example : edge onePort (Sum.inr (Sum.inl ⟨0, Sum.inr (onlyOcc, 0, 1)⟩)) =
    {collarRing onePort 0 onlyOcc 1, collarRing onePort 0 onlyOcc 2} := rfl

example : edge onePort (Sum.inr (Sum.inl ⟨0, Sum.inr (onlyOcc, 3, 0)⟩)) =
    {collarRing onePort 0 onlyOcc 0, rowRing onePort 0 0} := rfl

example : edge onePort (Sum.inr (Sum.inl ⟨0, Sum.inr (onlyOcc, 4, 0)⟩)) =
    {collarRing onePort 0 onlyOcc 0, rowRing onePort 0 1} := rfl

example : (edge onePort (Sum.inr (Sum.inr 2))).image Fin.val = {14, 12} := by
  decide +kernel

/-! The shell tags `1` and `2` are the top and bottom spokes. A top spoke and the rim edge on the
replaced top gap are faces, covered by the first strip. -/

private def oneRim0 : Rim onePort 0 := ⟨0, by omega⟩

example : edge onePort (Sum.inr (Sum.inl ⟨0, Sum.inl (1, oneRim0)⟩)) =
    {topPole onePort 0, rimVertex onePort 0 oneRim0} := rfl

example : edge onePort (Sum.inr (Sum.inl ⟨0, Sum.inl (2, oneRim0)⟩)) =
    {bottomPole onePort 0, rimVertex onePort 0 oneRim0} := rfl

example : edge onePort (Sum.inr (Sum.inl ⟨0, Sum.inl (1, oneRim0)⟩)) ∈ K onePort := by
  rw [← edgeEquiv_val]
  exact (edgeEquiv onePort _).2.1

example : edge onePort (Sum.inr (Sum.inl ⟨0, Sum.inl (0, oneRim0)⟩)) ∈ K onePort :=
  edge_mem onePort _

example : (edge onePort (Sum.inr (Sum.inl ⟨0, Sum.inl (0, oneRim0)⟩))).card = 2 :=
  edge_card onePort _

end TDA.Simplicial.Patch.IndexExamples
