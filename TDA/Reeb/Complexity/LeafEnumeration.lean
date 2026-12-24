import TDA.Reeb.Complexity.LeafAdjacency

namespace TDA.Reeb.Complexity

variable {n : ℕ}

/-- Vertex tokens in layer and position order, followed by arc tokens in gap and position order. -/
def tokens (L : Layers n) : List (Token L) :=
  ((List.finRange (n + 1)).sigma (fun i => List.finRange (L.verts i))).map Sum.inl ++
    ((List.finRange n).sigma (fun e => List.finRange (L.arcs e))).map Sum.inr

/-- Centers in token order, followed by leaves in center and leaf position order. -/
def nodes (L : Layers n) : List (Node L) :=
  (tokens L).map Sum.inl ++
    ((tokens L).sigma (fun x => List.finRange (color L x + 2))).map Sum.inr

private theorem nodup_sigma_finRange {α : Type} (l : List α) (h : l.Nodup) (size : α → ℕ) :
    (l.sigma (fun a => List.finRange (size a))).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [List.sigma_cons, List.nodup_append']
    refine ⟨(List.nodup_finRange _).map sigma_mk_injective, ih hl, ?_⟩
    intro x hx hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact ha ((List.mem_sigma.mp hy).1)

private theorem nodup_sum {α β : Type} (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) : (xs.map Sum.inl ++ ys.map Sum.inr).Nodup := by
  rw [List.nodup_append']
  exact ⟨hx.map Sum.inl_injective, hy.map Sum.inr_injective, by simp [List.disjoint_left]⟩

/-- The token list contains every vertex and arc occurrence. -/
theorem mem_tokens (L : Layers n) (x : Token L) : x ∈ tokens L := by
  rcases x with ⟨i, v⟩ | ⟨e, z⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem (by simp))
  · exact List.mem_append_right _ (List.mem_map_of_mem (by simp))

/-- Each token occurs exactly once in the token list. -/
theorem tokens_nodup (L : Layers n) : (tokens L).Nodup :=
  nodup_sum _ _ (nodup_sigma_finRange _ (List.nodup_finRange _) _)
    (nodup_sigma_finRange _ (List.nodup_finRange _) _)

/-- The node list contains every center and leaf. -/
theorem mem_nodes (L : Layers n) (x : Node L) : x ∈ nodes L := by
  rcases x with x | ⟨x, j⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem (mem_tokens L x))
  · exact List.mem_append_right _ (List.mem_map_of_mem (by simp [mem_tokens]))

/-- Each center and leaf occurs exactly once in the node list. -/
theorem nodes_nodup (L : Layers n) : (nodes L).Nodup :=
  nodup_sum _ _ (tokens_nodup L) (nodup_sigma_finRange _ (tokens_nodup L) _)

/-- The equivalence taking each enumerated position to its node. -/
def nodeEquiv (L : Layers n) : Fin (nodes L).length ≃ Node L :=
  List.Nodup.getEquivOfForallMemList _ (nodes_nodup L) (mem_nodes L)

/-- The forward map of `nodeEquiv` reads the node list at the given position. -/
theorem nodeEquiv_apply (L : Layers n) (i : Fin (nodes L).length) :
    nodeEquiv L i = (nodes L).get i := rfl

private def positionalPlain (L : Layers n) : Adj (nodes L).length where
  bit i j := plain L (nodeEquiv L i) (nodeEquiv L j)
  symm i j := plain_symm L (nodeEquiv L i) (nodeEquiv L j)
  loopless i := plain_loopless L (nodeEquiv L i)

/-- The true adjacency entries in the upper triangle of the enumerated nodes. -/
def plainEdges (L : Layers n) : List (Fin (nodes L).length × Fin (nodes L).length) :=
  edgePairs (positionalPlain L)

/-- Each enumerated edge position pair occurs exactly once. -/
theorem plainEdges_nodup (L : Layers n) : (plainEdges L).Nodup :=
  edgePairs_nodup (positionalPlain L)

/-- An ordered position pair is emitted precisely when it lies strictly above the diagonal
and the corresponding nodes are adjacent. -/
theorem mem_plainEdges (L : Layers n) (i j : Fin (nodes L).length) :
    (i, j) ∈ plainEdges L ↔ i < j ∧ plain L (nodeEquiv L i) (nodeEquiv L j) = true :=
  mem_edgePairs (positionalPlain L) i j

private theorem leaves_length_le (L : Layers n) (l : List (Token L)) :
    (l.sigma (fun x => List.finRange (color L x + 2))).length ≤ (2 * n + 2) * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hc : color L x + 2 ≤ 2 * n + 2 := by
      rcases x with ⟨i, v⟩ | ⟨e, z⟩
      · have := i.isLt
        change 2 * i.val + 2 ≤ 2 * n + 2
        omega
      · have := e.isLt
        change (2 * e.val + 1) + 2 ≤ 2 * n + 2
        omega
    rw [List.sigma_cons, List.length_append, List.length_map, List.length_finRange,
      List.length_cons, Nat.mul_succ, Nat.add_comm ((2 * n + 2) * l.length)]
    exact Nat.add_le_add hc ih

/-- Every token contributes at most `2*n+3` nodes, counting its center and leaves. -/
theorem nodes_length_le (L : Layers n) :
    (nodes L).length ≤ (2 * n + 3) * (tokens L).length := by
  rw [show 2 * n + 3 = 1 + (2 * n + 2) by omega, Nat.add_mul, Nat.one_mul]
  simpa only [nodes, List.length_append, List.length_map] using
    Nat.add_le_add_left (leaves_length_le L (tokens L)) (tokens L).length

end TDA.Reeb.Complexity
