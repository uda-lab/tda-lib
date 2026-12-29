import TDA.Reeb.Complexity.Flags

namespace TDA.Reeb.Complexity.Examples

/-- The empty simple graph. -/
def emptyGraph : Adj 0 where
  bit i := Fin.elim0 i
  symm i := Fin.elim0 i
  loopless i := Fin.elim0 i

/-- The one-vertex simple graph. -/
def singletonGraph : Adj 1 where
  bit _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

/-- The graph with the single edge `0 — 1` on three positions. -/
def edge01 : Adj 3 where
  bit i j := decide ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
  symm := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  loopless := by
    intro i
    fin_cases i <;> decide

/-- The graph with the single edge `1 — 2` on three positions. -/
def edge12 : Adj 3 where
  bit i j := decide ((i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1))
  symm := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  loopless := by
    intro i
    fin_cases i <;> decide

/-- The three-vertex path `0 — 1 — 2`. -/
def path3 : Adj 3 where
  bit i j := decide
    ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
      (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1))
  symm := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  loopless := by
    intro i
    fin_cases i <;> decide

/-- The complete simple graph on three positions. -/
def triangle3 : Adj 3 where
  bit i j := decide (i ≠ j)
  symm := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  loopless := by
    intro i
    fin_cases i <;> decide

/-- The explicit vertex reversal `i ↦ 2 - i` of `Fin 3`. -/
def reverse3 : Fin 3 ≃ Fin 3 where
  toFun i := ⟨2 - i.val, by omega⟩
  invFun i := ⟨2 - i.val, by omega⟩
  left_inv i := by
    apply Fin.ext
    fin_cases i <;> rfl
  right_inv i := by
    apply Fin.ext
    fin_cases i <;> rfl

/-- Reversal carries the sole edge `0 — 1` to the sole edge `1 — 2`. -/
theorem reversal_adj : ∀ i j, edge12.bit (reverse3 i) (reverse3 j) = edge01.bit i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem edge01_edge_count : (edgePairs edge01).length = 1 := by decide
private theorem edge12_edge_count : (edgePairs edge12).length = 1 := by decide
private theorem edge01_edge_pairs :
    edgePairs edge01 = [((0 : Fin 3), (1 : Fin 3))] := by decide

/-- The empty graph has zero low vertices, high vertices and flags. -/
theorem emptyGraph_sizes :
    (flags emptyGraph).verts 0 = 0 ∧ (flags emptyGraph).verts 1 = 0 ∧
      (flags emptyGraph).arcs 0 = 0 := by
  constructor
  · exact flags_verts_zero emptyGraph
  constructor
  · simpa [edgePairs, emptyGraph] using flags_verts_one emptyGraph
  · simpa [edgePairs, emptyGraph] using flags_arcs emptyGraph

/-- The one-vertex graph has one low vertex and no high vertices or flags. -/
theorem singletonGraph_sizes :
    (flags singletonGraph).verts 0 = 1 ∧ (flags singletonGraph).verts 1 = 0 ∧
      (flags singletonGraph).arcs 0 = 0 := by
  constructor
  · exact flags_verts_zero singletonGraph
  constructor
  · simpa [edgePairs, singletonGraph] using flags_verts_one singletonGraph
  · simpa [edgePairs, singletonGraph] using flags_arcs singletonGraph

/-- The empty and singleton graphs give nonisomorphic two-level realizations. -/
theorem empty_not_iso_singleton :
    ¬ IsoYes levels01 (flags emptyGraph) (flags singletonGraph) := by
  intro h
  obtain ⟨p, _⟩ := (flags_iff emptyGraph singletonGraph).1 h
  exact Fin.elim0 (p.symm 0)

/-- The positional reversal witnesses isomorphism of the two single-edge graphs. -/
theorem reversal_sameAdj : SameAdj edge01.bit edge12.bit := ⟨reverse3, reversal_adj⟩

/-- Both edge-reversal examples have three vertices, one edge and two flags. -/
theorem reversal_sizes :
    (flags edge01).verts 0 = 3 ∧ (flags edge01).verts 1 = 1 ∧
      (flags edge01).arcs 0 = 2 ∧ (flags edge12).verts 0 = 3 ∧
      (flags edge12).verts 1 = 1 ∧ (flags edge12).arcs 0 = 2 := by
  exact ⟨flags_verts_zero edge01,
    by simpa [edge01_edge_count] using flags_verts_one edge01,
    by simpa [edge01_edge_count] using flags_arcs edge01,
    flags_verts_zero edge12,
    by simpa [edge12_edge_count] using flags_verts_one edge12,
    by simpa [edge12_edge_count] using flags_arcs edge12⟩

/-- The incidence map induced by the explicit reversal witness. -/
def reversalHom : (flags edge01).data.Hom (flags edge12).data :=
  flagsHomOfEquiv edge01 edge12 reverse3 reversal_adj

private theorem reversal_edge_index :
    edgeIndexEquiv edge01 edge12 reverse3 reversal_adj ⟨0, by decide⟩ =
      ⟨0, by decide⟩ := by
  apply Fin.ext
  have hlt := (edgeIndexEquiv edge01 edge12 reverse3 reversal_adj
    (⟨0, by decide⟩ : Fin (edgePairs edge01).length)).isLt
  simpa [edge12_edge_count] using hlt

private theorem reversal_side_swap :
    sideEquiv edge01 reverse3 ⟨0, by decide⟩ = Equiv.swap 0 1 := by
  simp [sideEquiv, edge01_edge_pairs, reverse3]

/-- The reversal swaps the two positional flags. -/
theorem reversal_flag_swap :
    reversalHom.e 0 (flagIndex edge01 ⟨0, by decide⟩ 0) =
        flagIndex edge12 ⟨0, by decide⟩ 1 ∧
      reversalHom.e 0 (flagIndex edge01 ⟨0, by decide⟩ 1) =
        flagIndex edge12 ⟨0, by decide⟩ 0 := by
  constructor
  · apply Fin.ext
    change (reversalHom.e 0 (flagIndex edge01 ⟨0, by decide⟩ 0)).val =
      (flagIndex edge12 ⟨0, by decide⟩ 1).val
    rw [reversalHom, flagsHomOfEquiv_flagIndex, reversal_edge_index, reversal_side_swap]
    decide
  · apply Fin.ext
    change (reversalHom.e 0 (flagIndex edge01 ⟨0, by decide⟩ 1)).val =
      (flagIndex edge12 ⟨0, by decide⟩ 0).val
    rw [reversalHom, flagsHomOfEquiv_flagIndex, reversal_edge_index, reversal_side_swap]
    decide

/-- The induced reversal map commutes with the left endpoint of flag zero. -/
theorem reversal_left_comm_zero :
    (flags edge12).left 0 (reversalHom.e 0 (flagIndex edge01 ⟨0, by decide⟩ 0)) =
      reversalHom.v 0 ((flags edge01).left 0 (flagIndex edge01 ⟨0, by decide⟩ 0)) :=
  by simpa using reversalHom.left_comm 0 (flagIndex edge01 ⟨0, by decide⟩ 0)

/-- The induced reversal map commutes with the right endpoint of flag zero. -/
theorem reversal_right_comm_zero :
    (flags edge12).right 0 (reversalHom.e 0 (flagIndex edge01 ⟨0, by decide⟩ 0)) =
      reversalHom.v 1 ((flags edge01).right 0 (flagIndex edge01 ⟨0, by decide⟩ 0)) :=
  reversalHom.right_comm 0 (flagIndex edge01 ⟨0, by decide⟩ 0)

/-- The induced reversal map commutes with the left endpoint of flag one. -/
theorem reversal_left_comm_one :
    (flags edge12).left 0 (reversalHom.e 0 (flagIndex edge01 ⟨0, by decide⟩ 1)) =
      reversalHom.v 0 ((flags edge01).left 0 (flagIndex edge01 ⟨0, by decide⟩ 1)) :=
  by simpa using reversalHom.left_comm 0 (flagIndex edge01 ⟨0, by decide⟩ 1)

/-- The induced reversal map commutes with the right endpoint of flag one. -/
theorem reversal_right_comm_one :
    (flags edge12).right 0 (reversalHom.e 0 (flagIndex edge01 ⟨0, by decide⟩ 1)) =
      reversalHom.v 1 ((flags edge01).right 0 (flagIndex edge01 ⟨0, by decide⟩ 1)) :=
  reversalHom.right_comm 0 (flagIndex edge01 ⟨0, by decide⟩ 1)

/-- The lexicographic edge list of the three-vertex path has two entries. -/
theorem path_edge_count : (edgePairs path3).length = 2 := by
  decide

/-- The lexicographic edge list of the three-vertex triangle has three entries. -/
theorem triangle_edge_count : (edgePairs triangle3).length = 3 := by
  decide

/-- The path flag encoding has three low vertices, two high vertices and four flags. -/
theorem path_sizes :
    (flags path3).verts 0 = 3 ∧ (flags path3).verts 1 = 2 ∧
      (flags path3).arcs 0 = 4 := by
  exact ⟨flags_verts_zero path3,
    by simpa [path_edge_count] using flags_verts_one path3,
    by simpa [path_edge_count] using flags_arcs path3⟩

/-- The triangle flag encoding has three low vertices, three high vertices and six flags. -/
theorem triangle_sizes :
    (flags triangle3).verts 0 = 3 ∧ (flags triangle3).verts 1 = 3 ∧
      (flags triangle3).arcs 0 = 6 := by
  exact ⟨flags_verts_zero triangle3,
    by simpa [triangle_edge_count] using flags_verts_one triangle3,
    by simpa [triangle_edge_count] using flags_arcs triangle3⟩

private theorem path_edge_pairs :
    edgePairs path3 = [((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))] := by
  decide

/-- The two distinct path-edge flags at vertex `1` have the same low endpoint. -/
theorem path_repeated_low_endpoint :
    flagIndex path3 ⟨0, by decide⟩ 1 ≠ flagIndex path3 ⟨1, by decide⟩ 0 ∧
      (flags path3).left 0 (flagIndex path3 ⟨0, by decide⟩ 1) = (1 : Fin 3) ∧
      (flags path3).left 0 (flagIndex path3 ⟨1, by decide⟩ 0) = (1 : Fin 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hval := congrArg Fin.val h
    simp only [flagIndex_val] at hval
    norm_num at hval
  · have hs : (1 : Fin 2) ≠ 0 := by decide
    apply Fin.ext
    rw [flags_left_eq path3 ⟨0, by decide⟩ (1 : Fin 2), if_neg hs]
    simp [path_edge_pairs]
  · have hs : (0 : Fin 2) = 0 := rfl
    apply Fin.ext
    rw [flags_left_eq path3 ⟨1, by decide⟩ (0 : Fin 2), if_pos hs]
    simp [path_edge_pairs]

/-- The path and triangle encodings are nonisomorphic because their high levels differ. -/
theorem path_not_iso_triangle :
    ¬ IsoYes levels01 (flags path3) (flags triangle3) := by
  intro h
  obtain ⟨f, hv, _⟩ := (isoYes_iff_bijective levels01 (flags path3) (flags triangle3)).1 h
  have hcard := Fintype.card_congr (Equiv.ofBijective (f.v 1) (hv 1))
  have hlen : (edgePairs path3).length = (edgePairs triangle3).length := by
    simpa [flags_verts_one] using hcard
  rw [path_edge_count, triangle_edge_count] at hlen
  omega

/-- The two relabelled single-edge graphs give isomorphic Reeb realizations. -/
example : IsoYes levels01 (flags edge01) (flags edge12) :=
  (flags_iff edge01 edge12).mpr reversal_sameAdj

private def triangleAndPoint : Adj 4 where
  bit i j := decide (i.val < 3 ∧ j.val < 3 ∧ i ≠ j)
  symm i j := by fin_cases i <;> fin_cases j <;> decide
  loopless i := by fin_cases i <;> decide

private def starFour : Adj 4 where
  bit i j := decide ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0))
  symm i j := by fin_cases i <;> fin_cases j <;> decide
  loopless i := by fin_cases i <;> decide

/-- A triangle with an isolated vertex and the four-vertex star have four vertices and three
edges each. Their flag realizations distinguish the isolated vertex. -/
example :
    (flags triangleAndPoint).verts 0 = 4 ∧ (flags starFour).verts 0 = 4 ∧
      (flags triangleAndPoint).verts 1 = 3 ∧ (flags starFour).verts 1 = 3 ∧
      ¬ IsoYes levels01 (flags triangleAndPoint) (flags starFour) := by
  refine ⟨flags_verts_zero _, flags_verts_zero _, ?_, ?_, ?_⟩
  · rw [flags_verts_one]
    decide
  · rw [flags_verts_one]
    decide
  · intro h
    obtain ⟨p, hp⟩ := (flags_iff triangleAndPoint starFour).mp h
    have neighbor (i : Fin 4) : ∃ j, starFour.bit i j = true := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨j, hj⟩ := neighbor (p 3)
    have isolated (i : Fin 4) : triangleAndPoint.bit 3 i = false := by
      fin_cases i <;> decide
    have hbit := hp 3 (p.symm j)
    rw [p.apply_symm_apply, hj, isolated] at hbit
    contradiction

end TDA.Reeb.Complexity.Examples
