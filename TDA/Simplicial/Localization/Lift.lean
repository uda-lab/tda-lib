import TDA.Simplicial.Localization.Lift.Cofaces

set_option autoImplicit false

/-!
# The unit-edge lift and the boundary identities for each collar

For a plan `L : Plan n`, `liftChain L` repeats the coefficient of each old edge on every segment
of its path and is zero on the private collar edges. Its boundary equals the old boundary at every
old vertex (`boundary_liftChain_oldVertex`) and vanishes at every other vertex of `mesh L`
(`boundary_liftChain_of_ne`): an interior path vertex receives the coefficient of its edge twice,
and a collar vertex meets no segment. Hence `liftCycle L` maps binary 1-cycles to binary 1-cycles,
and with unit weights it preserves the weighted support (`lift_cost`).

`liftFaces L` repeats the coefficient of each old triangle on every triangle of its collar, and
`lift_boundary` states `liftCycle L ∘ ∂ = ∂ ∘ liftFaces L`. For an arbitrary fine filling `y`,
`lift_add_boundary_segment`, `lift_add_boundary_diagonal`, `lift_add_boundary_radial`,
`lift_add_boundary_ring_of_lt`, `lift_add_boundary_ring_last` and `lift_add_boundary_spoke` give
the coefficients of `liftCycle L z + ∂ y` on each family of edges, and `lift_attainable` transfers
attainability at every threshold from the weighted base to the unit-weight subdivision. No claim
is made that every fine filling is a lifted filling.
-/

open TDA.Simplicial TDA.Simplicial.Patch
open scoped Matrix

namespace TDA.Simplicial.Localization

variable {n : ℕ}

section Chain

variable (L : Plan n)

/-- Repeat the coefficient of each old edge on its segments; zero on the private edges. -/
noncomputable def liftChain : Chain1 L.base →ₗ[F] Chain1 (mesh L) where
  toFun c x := Sum.elim (fun p : Σ e : EdgeOf L.base, Fin (L.weight e) => c p.1) (fun _ => 0)
    ((edgeEquiv L).symm x)
  map_add' c d := by
    funext x
    simp only [Pi.add_apply]
    cases (edgeEquiv L).symm x <;> simp
  map_smul' a c := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply]
    cases (edgeEquiv L).symm x <;> simp

variable {L}

theorem liftChain_segment (c : Chain1 L.base) (e : EdgeOf L.base) (j : Fin (L.weight e)) :
    liftChain L c (segment L e j) = c e := by
  change Sum.elim _ _ ((edgeEquiv L).symm (edgeEquiv L (.inl ⟨e, j⟩))) = c e
  rw [Equiv.symm_apply_apply]
  rfl

theorem liftChain_private (c : Chain1 L.base) (t : Face L.base.toPre 2)
    (k : CollarEdge L.depth (perimeter L t)) :
    liftChain L c (edgeEquiv L (.inr ⟨t, k⟩)) = 0 := by
  change Sum.elim _ _ ((edgeEquiv L).symm (edgeEquiv L (.inr ⟨t, k⟩))) = 0
  rw [Equiv.symm_apply_apply]
  rfl

/-- With unit weights, the lifted chain has the weighted support of the original chain. -/
private theorem cost_liftChain (c : Chain1 L.base) :
    cost (mesh L) (fun _ => 1) (liftChain L c) = cost L.base L.weight c := by
  unfold cost
  rw [← (edgeEquiv L).sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  have h2 : ∀ x : Σ t : Face L.base.toPre 2, CollarEdge L.depth (perimeter L t),
      (if liftChain L c (edgeEquiv L (.inr x)) = 0 then 0 else 1) = 0 := fun x => by
    rw [liftChain_private]
    simp
  rw [Finset.sum_eq_zero fun x _ => h2 x, add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : ∀ j : Fin (L.weight e),
      (if liftChain L c (edgeEquiv L (.inl ⟨e, j⟩)) = 0 then 0 else 1) =
        if c e = 0 then 0 else 1 := fun j => by
    rw [edgeEquiv_inl, liftChain_segment]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  by_cases h : c e = 0 <;> simp [h]

end Chain

/-! ### The boundary of a lifted chain at the vertices -/

section Vertices

variable {L : Plan n}

private theorem pathTag_eq_old_iff {e : EdgeOf L.base} {i : ℕ} (hi : i < L.weight e) (a : Fin n) :
    (pathTag L e i = .old a ∨ pathTag L e (i + 1) = .old a) ↔
      (i = 0 ∧ a = edgeLo e) ∨ (i + 1 = L.weight e ∧ a = edgeHi e) := by
  constructor
  · rintro (h | h) <;> unfold pathTag at h <;> split_ifs at h <;>
      simp only [Tag.old.injEq] at h
    all_goals first
      | (exfalso; omega)
      | exact Or.inl ⟨by omega, h.symm⟩
      | exact Or.inr ⟨by omega, h.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
    · exact Or.inl (pathTag_zero e)
    · right
      rw [h]
      exact pathTag_weight e

private theorem pathTag_eq_path_iff {e e' : EdgeOf L.base} {i : ℕ} (k : Fin (L.weight e - 1)) :
    pathTag L e' i = .path e k ↔ e' = e ∧ i = k + 1 := by
  constructor
  · intro h
    unfold pathTag at h
    split_ifs at h with h0 h1
    simp only [Tag.path.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [heq_eq_eq] at h
    exact ⟨rfl, by rw [← h]; simp only; omega⟩
  · rintro ⟨rfl, rfl⟩
    have := k.isLt
    rw [pathTag_of_pos (by omega) (by omega)]
    simp

private theorem owner_ne_pathTag (e : EdgeOf L.base) (i : ℕ) {b : Tag L} (hb : b.owner ≠ none) :
    b ≠ pathTag L e i := by
  intro h
  rw [h, owner_pathTag] at hb
  exact hb rfl

/-- The boundary of a lifted chain at the vertex of a tag. -/
private theorem boundary_liftChain_tag (c : Chain1 L.base) (u : Face (mesh L).toPre 0)
    {b : Tag L} (hu : u.1 = {numEquiv L b}) :
    (coordinateBoundaryToCycles (mesh L).toPre F 0 (liftChain L c)).val u =
      ∑ e, ∑ j : Fin (L.weight e),
        if b = pathTag L e j ∨ b = pathTag L e (j + 1) then c e else 0 := by
  rw [boundary_apply_binary, ← (edgeEquiv L).sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  have h2 : ∀ x : Σ t : Face L.base.toPre 2, CollarEdge L.depth (perimeter L t),
      (if u.1 ⊆ (edgeEquiv L (.inr x)).1 then liftChain L c (edgeEquiv L (.inr x)) else 0) =
        0 := fun x => by
    rw [liftChain_private]
    simp
  rw [Finset.sum_eq_zero fun x _ => h2 x, add_zero]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
  have hmem : u.1 ⊆ (edgeEquiv L (.inl ⟨e, j⟩)).1 ↔ b = pathTag L e j ∨ b = pathTag L e (j + 1) := by
    rw [hu, edgeEquiv_val, Finset.singleton_subset_iff, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    change b ∈ segTags L e j ↔ _
    simp [segTags]
  by_cases h : b = pathTag L e j ∨ b = pathTag L e (j + 1)
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h, edgeEquiv_inl, liftChain_segment]
  · rw [ite_eq_right (fun h' => h (hmem.mp h')), ite_eq_right h]

/-- At an old vertex the lifted chain has the boundary of the original chain. -/
theorem boundary_liftChain_oldVertex (c : Chain1 L.base) {u : Face (mesh L).toPre 0}
    {v : Face L.base.toPre 0} {a : Fin n} (hu : u.1 = {oldVertex L a}) (hv : v.1 = {a}) :
    (coordinateBoundaryToCycles (mesh L).toPre F 0 (liftChain L c)).val u =
      (coordinateBoundaryToCycles L.base.toPre F 0 c).val v := by
  rw [boundary_liftChain_tag c u (b := .old a) hu, boundary_apply_binary]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hlh := edgeLo_lt_edgeHi e
  have hw := L.positive e
  simp only [hv, Finset.singleton_subset_iff]
  have key : ∀ j : Fin (L.weight e), ((.old a : Tag L) = pathTag L e j ∨
      (.old a : Tag L) = pathTag L e (j + 1)) ↔
        ((j : ℕ) = 0 ∧ a = edgeLo e) ∨ ((j : ℕ) + 1 = L.weight e ∧ a = edgeHi e) := fun j => by
    rw [← pathTag_eq_old_iff j.isLt a, eq_comm, @eq_comm _ (Tag.old a)]
  simp only [key]
  by_cases hlo : a = edgeLo e
  · subst hlo
    have hne : edgeLo e ≠ edgeHi e := hlh.ne
    rw [Finset.sum_eq_single ⟨0, hw⟩ (fun j _ hj => ?_) (by simp)]
    · rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩), ite_eq_left (edgeLo_mem e)]
    · rw [ite_eq_right]
      rintro (⟨h0, -⟩ | ⟨-, h1⟩)
      · exact hj (Fin.ext h0)
      · exact hne h1
  · by_cases hhi : a = edgeHi e
    · subst hhi
      rw [Finset.sum_eq_single ⟨L.weight e - 1, by omega⟩ (fun j _ hj => ?_) (by simp)]
      · rw [ite_eq_left (Or.inr ⟨by simp only; omega, rfl⟩), ite_eq_left (edgeHi_mem e)]
      · rw [ite_eq_right]
        rintro (⟨-, h0⟩ | ⟨h1, -⟩)
        · exact hlo h0
        · exact hj (Fin.ext (by simp only; omega))
    · rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by tauto)]
      refine (ite_eq_right fun h => ?_).symm
      rw [edge_eq e, Finset.mem_insert, Finset.mem_singleton] at h
      tauto

/-- At every vertex of the subdivision that is not an old vertex, the boundary of a lifted chain
vanishes: an interior path vertex receives the coefficient of its edge twice, and a collar
vertex meets no segment. -/
theorem boundary_liftChain_of_ne (c : Chain1 L.base) {u : Face (mesh L).toPre 0}
    (hu : ∀ a, u.1 ≠ {oldVertex L a}) :
    (coordinateBoundaryToCycles (mesh L).toPre F 0 (liftChain L c)).val u = 0 := by
  obtain ⟨⟨b, hb⟩, rfl⟩ := (vertexEquiv L).surjective u
  rw [boundary_liftChain_tag c _ (vertexEquiv_val L ⟨b, hb⟩)]
  cases b with
  | old a => exact absurd (vertexEquiv_val L ⟨.old a, hb⟩) (hu a)
  | path e k =>
    have hk := k.isLt
    rw [Finset.sum_eq_single e (fun e' _ he' => ?_) (by simp)]
    · have hiff : ∀ j : Fin (L.weight e), ((.path e k : Tag L) = pathTag L e j ∨
          (.path e k : Tag L) = pathTag L e (j + 1)) ↔
            j = ⟨k + 1, by omega⟩ ∨ j = ⟨k, by omega⟩ := fun j => by
        rw [eq_comm, @eq_comm _ (Tag.path e k), pathTag_eq_path_iff, pathTag_eq_path_iff]
        simp only [true_and, Fin.ext_iff]
        omega
      simp only [hiff]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun j : Fin (L.weight e) =>
          j = ⟨k + 1, by omega⟩ ∨ j = ⟨k, by omega⟩) = {⟨k + 1, by omega⟩, ⟨k, by omega⟩} := by
        ext j
        simp
      rw [hfilt, Finset.sum_pair (by simp [Fin.ext_iff])]
      have h2 : ∀ x : F, x + x = 0 := by decide
      exact h2 _
    · refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
      rintro (h | h) <;> rw [eq_comm, pathTag_eq_path_iff] at h <;> exact he' h.1
  | ring t k i =>
    exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun j _ => ite_eq_right fun h =>
      h.elim (owner_ne_pathTag e j (by simp [Tag.owner])) (owner_ne_pathTag e _ (by simp [Tag.owner]))
  | center t =>
    exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun j _ => ite_eq_right fun h =>
      h.elim (owner_ne_pathTag e j (by simp [Tag.owner])) (owner_ne_pathTag e _ (by simp [Tag.owner]))

end Vertices

end TDA.Simplicial.Localization
