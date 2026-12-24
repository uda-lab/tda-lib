import TDA.Simplicial.Patch.Complex

set_option autoImplicit false

namespace TDA.Simplicial.Patch.ComplexExamples

open TDA.Simplicial TDA.Simplicial.Patch

/-! Face counts by cardinality, read off the generators through the public theorems. -/

private theorem vertices_card {r c : ℕ} (P : Ports r c) :
    ((complex P).faces.filter (fun s => s.card = 1)).card = size P := by
  have hset : (complex P).faces.filter (fun s => s.card = 1) =
      (Finset.univ : Finset (Fin (size P))).image (fun v => {v}) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, hs⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨singleton_mem P v, Finset.card_singleton v⟩
  rw [hset, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
    Fintype.card_fin]

private theorem edges_eq {r c : ℕ} (P : Ports r c) :
    (complex P).faces.filter (fun s => s.card = 2) =
      (Finset.univ : Finset (Fin r × Fin 3)).image (fun e => rowEdge P e.1 e.2) ∪
        (Finset.univ : Finset (Tri P)).biUnion (fun z => (tri P z).powersetCard 2) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_powersetCard, Prod.exists]
  constructor
  · rintro ⟨hs, h2⟩
    rcases (mem_iff_of_card_eq_two P h2).1 hs with ⟨i, t, rfl⟩ | ⟨z, h⟩
    · exact Or.inl ⟨i, t, rfl⟩
    · exact Or.inr ⟨z, h, h2⟩
  · rintro (⟨i, t, rfl⟩ | ⟨z, h, h2⟩)
    · exact ⟨rowEdge_mem P i t, rowEdge_card P i t⟩
    · exact ⟨(mem_iff_of_card_eq_two P h2).2 (Or.inr ⟨z, h⟩), h2⟩

private theorem triangles_eq {r c : ℕ} (P : Ports r c) :
    (complex P).faces.filter (fun s => s.card = 3) =
      (Finset.univ : Finset (Tri P)).image (tri P) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hs, h3⟩
    obtain ⟨z, rfl⟩ := (mem_iff_of_card_eq_three P h3).1 hs
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨tri_mem P z, tri_card P z⟩

private def noPorts : Ports 0 0 := ⟨fun j => Fin.elim0 j⟩

private def unusedRow : Ports 1 0 := ⟨fun j => Fin.elim0 j⟩

private def emptyColumn : Ports 0 1 := ⟨fun _ => []⟩

private def onePort : Ports 1 1 := ⟨fun _ => [0]⟩

private def twoPorts : Ports 1 1 := ⟨fun _ => [0, 0]⟩

/-! Zero rows and columns: the filled padding triangle alone. -/

example : ((complex noPorts).faces.filter (fun s => s.card = 1)).card = 3 := by
  rw [vertices_card]
  norm_num [size, mass]

example : ((complex noPorts).faces.filter (fun s => s.card = 2)).card = 3 := by
  rw [edges_eq]
  decide +kernel

example : ((complex noPorts).faces.filter (fun s => s.card = 3)).card = 1 := by
  rw [triangles_eq]
  decide +kernel

example : (tri noPorts (Sum.inr ())).card = 3 := tri_card noPorts (Sum.inr ())

example : tri noPorts (Sum.inr ()) ∈ K noPorts := tri_mem noPorts (Sum.inr ())

example : (∅ : Finset (Fin (size noPorts))) ∉ K noPorts := by
  rw [mem_complex]
  simp

/-! One unused row adds three vertices and three edges and no triangle. -/

example : ((complex unusedRow).faces.filter (fun s => s.card = 1)).card = 6 := by
  rw [vertices_card]
  norm_num [size, mass]

example : ((complex unusedRow).faces.filter (fun s => s.card = 2)).card = 6 := by
  rw [edges_eq]
  decide +kernel

example : ((complex unusedRow).faces.filter (fun s => s.card = 3)).card = 1 := by
  rw [triangles_eq]
  decide +kernel

example (t : Fin 3) : rowEdge unusedRow 0 t ∈ K unusedRow := rowEdge_mem unusedRow 0 t

/-! One empty column: eight vertices, twelve edges and seven triangles. -/

example : ((complex emptyColumn).faces.filter (fun s => s.card = 1)).card = 8 := by
  rw [vertices_card]
  norm_num [size, mass, emptyColumn]

example : ((complex emptyColumn).faces.filter (fun s => s.card = 2)).card = 12 := by
  rw [edges_eq]
  decide +kernel

example : ((complex emptyColumn).faces.filter (fun s => s.card = 3)).card = 7 := by
  rw [triangles_eq]
  decide +kernel

example : {topPole emptyColumn 0} ∈ K emptyColumn := singleton_mem emptyColumn _

/-! One port: counts `(15, 33, 20)`; the removed top face and the filled row triangle are
absent. -/

example : ((complex onePort).faces.filter (fun s => s.card = 1)).card = 15 := by
  rw [vertices_card]
  norm_num [size, mass, onePort]

example : ((complex onePort).faces.filter (fun s => s.card = 2)).card = 33 := by
  rw [edges_eq]
  decide +kernel

example : ((complex onePort).faces.filter (fun s => s.card = 3)).card = 20 := by
  rw [triangles_eq]
  decide +kernel

private def oneRim0 : Rim onePort 0 := ⟨0, by omega⟩

private def oneRim1 : Rim onePort 0 := ⟨1, by omega⟩

private def removedCap : Finset (Fin (size onePort)) :=
  {topPole onePort 0, rimVertex onePort 0 oneRim0, rimVertex onePort 0 oneRim1}

private def rowTriangle : Finset (Fin (size onePort)) :=
  {rowRing onePort 0 0, rowRing onePort 0 1, rowRing onePort 0 2}

example : removedCap.image Fin.val = {3, 5, 6} := by
  decide +kernel

example : rowTriangle.image Fin.val = {0, 1, 2} := by
  decide +kernel

example : removedCap ∉ K onePort := by
  rw [mem_iff_of_card_eq_three onePort (by decide +kernel)]
  decide +kernel

example : rowTriangle ∉ K onePort := by
  rw [mem_iff_of_card_eq_three onePort (by decide +kernel)]
  decide +kernel

example : ({rowRing onePort 0 0, rowRing onePort 0 1} : Finset (Fin (size onePort))) ∈
    K onePort :=
  (mem_iff_of_card_eq_two onePort (by decide +kernel)).2 (Or.inl ⟨0, 0, rfl⟩)

example : ({topPole onePort 0, bottomPole onePort 0} : Finset (Fin (size onePort))) ∉
    K onePort := by
  rw [mem_iff_of_card_eq_two onePort (by decide +kernel)]
  decide +kernel

example : insert (bottomPole onePort 0) removedCap ∉ K onePort := fun h =>
  absurd (card_le_three_of_mem onePort h) (by decide +kernel)

/-! Two ports of the same row: counts `(19, 51, 33)`; the inner second-strip triangles at
local index `0` are distinct. -/

private def occ0 : Occ twoPorts 0 := ⟨0, by simp [twoPorts]⟩

private def occ1 : Occ twoPorts 0 := ⟨1, by simp [twoPorts]⟩

private def innerSecond (s : Occ twoPorts 0) : Tri twoPorts :=
  Sum.inl ⟨0, Sum.inr (Sum.inr (s, true, true, 0))⟩

example : ((complex twoPorts).faces.filter (fun s => s.card = 1)).card = 19 := by
  rw [vertices_card]
  norm_num [size, mass, twoPorts]

example : ((complex twoPorts).faces.filter (fun s => s.card = 2)).card = 51 := by
  rw [edges_eq]
  decide +kernel

example : ((complex twoPorts).faces.filter (fun s => s.card = 3)).card = 33 := by
  rw [triangles_eq]
  decide +kernel

example : tri twoPorts (innerSecond occ0) ≠ tri twoPorts (innerSecond occ1) := by
  decide +kernel

example : rowEdge twoPorts 0 0 ⊆ tri twoPorts (innerSecond occ0) :=
  rowEdge_subset_tri twoPorts 0 occ0 0

example : rowEdge twoPorts 0 0 ⊆ tri twoPorts (innerSecond occ1) :=
  rowEdge_subset_tri twoPorts 0 occ1 0

example : tri twoPorts (innerSecond occ0) ∈ K twoPorts := tri_mem twoPorts _

example : tri twoPorts (innerSecond occ1) ∈ K twoPorts := tri_mem twoPorts _

end TDA.Simplicial.Patch.ComplexExamples
