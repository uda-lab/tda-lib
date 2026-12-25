import TDA.Simplicial.Localization.Lift.Cofaces

set_option autoImplicit false

/-!
# The unit-edge lift and the boundary identities for each collar

For a plan `L : Plan n`, `liftChain L` repeats the coefficient of each old edge on every segment
of its path and is zero on the private collar edges. Its boundary equals the old boundary at every
old vertex (`boundary_liftChain_oldVertex`) and vanishes at every other vertex of `mesh L`
(`boundary_liftChain_of_ne`): an interior path vertex receives the coefficient of its edge twice,
and a collar vertex meets no segment. An old label `a` with `{a}` not a face of `L.base` is not a
vertex of `mesh L`: `oldVertex L a` lies in no edge of `mesh L` (`oldVertex_not_mem_edge`), so the
incidence sum of `liftChain L c` at it is zero (`sum_liftChain_unused`). Hence `liftCycle L` maps
binary 1-cycles to binary 1-cycles, and with unit weights it preserves the weighted support
(`lift_cost`).

`liftFaces L` repeats the coefficient of each old triangle on every triangle of its collar, and
`lift_boundary` states `liftCycle L ∘ ∂ = ∂ ∘ liftFaces L`. For an arbitrary fine filling `y`,
`lift_add_boundary_segment`, `lift_add_boundary_diagonal`, `lift_add_boundary_radial`,
`lift_add_boundary_ring_of_lt`, `lift_add_boundary_ring_last` and `lift_add_boundary_spoke` give
the coefficients of `liftCycle L z + ∂ y` on each family of edges, and `lift_attainable` transfers
attainability at every threshold from the weighted base to the unit-weight subdivision.
-/

open TDA.Simplicial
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

private theorem add_self_F (a : F) : a + a = 0 := by
  have h : ∀ x : F, x + x = 0 := by decide
  exact h a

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
  have hmem : u.1 ⊆ (edgeEquiv L (.inl ⟨e, j⟩)).1 ↔
      b = pathTag L e j ∨ b = pathTag L e (j + 1) := by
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
      exact add_self_F _
    · refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
      rintro (h | h) <;> rw [eq_comm, pathTag_eq_path_iff] at h <;> exact he' h.1
  | ring t k i =>
    exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun j _ => ite_eq_right fun h =>
      h.elim (owner_ne_pathTag e j (by simp [Tag.owner]))
        (owner_ne_pathTag e _ (by simp [Tag.owner]))
  | center t =>
    exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun j _ => ite_eq_right fun h =>
      h.elim (owner_ne_pathTag e j (by simp [Tag.owner]))
        (owner_ne_pathTag e _ (by simp [Tag.owner]))

/-- If `{a}` is not a face of `L.base`, then `oldVertex L a` lies in no edge of `mesh L`. -/
theorem oldVertex_not_mem_edge {a : Fin n} (ha : {a} ∉ L.base.faces) (e : EdgeOf (mesh L)) :
    oldVertex L a ∉ e.1 := by
  intro h
  apply ha
  rw [← singleton_oldVertex_mem_iff]
  exact (mesh L).downClosed ((FiniteComplex.mem_toPre _ _).mp e.2.1)
    (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr h)

/-- If `{a}` is not a face of `L.base`, the sum of `liftChain L c` over the edges of `mesh L`
containing the ambient vertex `oldVertex L a` is zero, because there are no such edges. -/
theorem sum_liftChain_unused (c : Chain1 L.base) {a : Fin n} (ha : {a} ∉ L.base.faces) :
    ∑ e : EdgeOf (mesh L), (if oldVertex L a ∈ e.1 then liftChain L c e else 0) = 0 :=
  Finset.sum_eq_zero fun e _ => ite_eq_right (oldVertex_not_mem_edge ha e)

end Vertices

/-! ### The lifted cycle and the lifted filling -/

section Cycle

variable (L : Plan n)

private theorem liftChain_mem (z : Cycle1 L.base) : liftChain L z.val ∈ Cycle1 (mesh L) := by
  have hz := z.2
  change z.val ∈ coordinateCycles L.base.toPre F (0 + 1) at hz
  change liftChain L z.val ∈ coordinateCycles (mesh L).toPre F (0 + 1)
  rw [coordinateCycles_succ] at hz ⊢
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hz ⊢
  funext u
  change (coordinateBoundaryToCycles (mesh L).toPre F 0 (liftChain L z.val)).val u = 0
  by_cases hu : ∃ a, u.1 = {oldVertex L a}
  · obtain ⟨a, ha⟩ := hu
    have hmem : {a} ∈ L.base.faces :=
      (singleton_oldVertex_mem_iff L a).mp (by rw [← ha]; exact u.2.1)
    rw [boundary_liftChain_oldVertex z.val ha (v := ⟨{a}, hmem, Finset.card_singleton a⟩) rfl]
    exact congrFun hz _
  · exact boundary_liftChain_of_ne z.val fun a h => hu ⟨a, h⟩

/-- The unit-edge lift of binary 1-cycles: each old edge coefficient is repeated on the segments
of its path, and the private collar edges get zero. -/
noncomputable def liftCycle : Cycle1 L.base →ₗ[F] Cycle1 (mesh L) :=
  LinearMap.codRestrict (Cycle1 (mesh L)) (liftChain L ∘ₗ (Cycle1 L.base).subtype)
    fun z => liftChain_mem L z

/-- The lift of binary 2-chains: each old triangle coefficient is repeated on every triangle of
its collar. -/
noncomputable def liftFaces : (Face L.base.toPre 2 → F) →ₗ[F] (Face (mesh L).toPre 2 → F) :=
  LinearMap.funLeft F F fun σ => ((triEquiv L).symm σ).1

variable {L}

theorem liftCycle_val (z : Cycle1 L.base) : (liftCycle L z).val = liftChain L z.val := rfl

theorem liftFaces_apply (x : Face L.base.toPre 2 → F) (t : Face L.base.toPre 2)
    (c : CollarTri L.depth (perimeter L t)) : liftFaces L x (triEquiv L ⟨t, c⟩) = x t := by
  simp [liftFaces, LinearMap.funLeft_apply]

/-- With unit weights on the subdivision, the lifted cycle has the weighted support of the
original cycle. -/
theorem lift_cost (z : Cycle1 L.base) :
    cost (mesh L) (fun _ => 1) (liftCycle L z).val = cost L.base L.weight z.val :=
  cost_liftChain z.val

/-- Lifting commutes with the boundary of 2-chains. -/
theorem lift_boundary (x : Face L.base.toPre 2 → F) :
    liftCycle L (coordinateBoundaryToCycles L.base.toPre F 1 x) =
      coordinateBoundaryToCycles (mesh L).toPre F 1 (liftFaces L x) := by
  apply Subtype.ext
  funext ex
  obtain ⟨lbl, rfl⟩ := (edgeEquiv L).surjective ex
  rw [liftCycle_val]
  rcases lbl with ⟨e, j⟩ | ⟨t, k⟩
  · change liftChain L _ (segment L e j) =
      (coordinateBoundaryToCycles (mesh L).toPre F 1 (liftFaces L x)).val (segment L e j)
    rw [liftChain_segment, boundary_apply_binary, boundary_segment]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [liftFaces_apply]
    by_cases ht : e.1 ⊆ t.1
    · obtain ⟨p, hp, huniq⟩ := existsUnique_perimSegment_eq ht j
      rw [ite_eq_left ht, Finset.sum_eq_single p
        (fun b _ hb => ite_eq_right fun h => hb (huniq b h)) (by simp), ite_eq_left hp]
    · rw [ite_eq_right ht]
      exact (Finset.sum_eq_zero fun p _ => ite_eq_right (perimSegment_ne_segment ht p j)).symm
  · rw [liftChain_private]
    cases k with
    | diagonal b i => rw [boundary_diagonal, liftFaces_apply, liftFaces_apply, add_self_F]
    | radial b i => rw [boundary_radial, liftFaces_apply, liftFaces_apply, add_self_F]
    | ring b i =>
      rcases Nat.lt_or_ge ((b : ℕ) + 1) L.depth with hb | hb
      · rw [boundary_ring_of_lt _ _ b hb, liftFaces_apply, liftFaces_apply, add_self_F]
      · rw [boundary_ring_last _ _ b (by have := b.isLt; omega), liftFaces_apply,
          liftFaces_apply, add_self_F]
    | spoke i => rw [boundary_spoke, liftFaces_apply, liftFaces_apply, add_self_F]

end Cycle

/-! ### Coefficients of a lifted cycle plus the boundary of an arbitrary fine filling -/

section Coefficients

variable {L : Plan n} (z : Cycle1 L.base) (y : Face (mesh L).toPre 2 → F)

/-- On segment `j` of `e`: the coefficient of `e`, plus `y` on the outer triangle of band `0` at
the position of that segment on the perimeter of each old triangle containing `e`. -/
theorem lift_add_boundary_segment (e : EdgeOf L.base) (j : Fin (L.weight e)) :
    (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val (segment L e j) =
      z.val e + ∑ t, ∑ p, if perimSegment L t p = segment L e j then
        y (triEquiv L ⟨t, .band ⟨0, L.depth_pos⟩ false p⟩) else 0 := by
  rw [Submodule.coe_add, Pi.add_apply, liftCycle_val, liftChain_segment, boundary_segment]

variable (t : Face L.base.toPre 2)

/-- On the diagonal at position `i` of band `j`: `y` on the outer and inner triangles
`(j, i)`. -/
theorem lift_add_boundary_diagonal (j : Fin L.depth) (i : Fin (perimeter L t)) :
    (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val
        (edgeEquiv L (.inr ⟨t, .diagonal j i⟩)) =
      y (triEquiv L ⟨t, .band j false i⟩) + y (triEquiv L ⟨t, .band j true i⟩) := by
  rw [Submodule.coe_add, Pi.add_apply, liftCycle_val, liftChain_private, boundary_diagonal,
    zero_add]

/-- On the radial edge at position `i` of band `j`: `y` on the inner triangle `(j, i)` and the
outer triangle `(j, i - 1)`. -/
theorem lift_add_boundary_radial (j : Fin L.depth) (i : Fin (perimeter L t)) :
    (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val
        (edgeEquiv L (.inr ⟨t, .radial j i⟩)) =
      y (triEquiv L ⟨t, .band j true i⟩) +
        y (triEquiv L ⟨t, .band j false ((finRotate _).symm i)⟩) := by
  rw [Submodule.coe_add, Pi.add_apply, liftCycle_val, liftChain_private, boundary_radial,
    zero_add]

/-- On edge `i` of ring `k + 1` when band `k + 1` exists: `y` on the inner triangle `(k, i)` and
the outer triangle `(k + 1, i)`. -/
theorem lift_add_boundary_ring_of_lt (k : Fin L.depth) (hk : (k : ℕ) + 1 < L.depth)
    (i : Fin (perimeter L t)) :
    (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val
        (edgeEquiv L (.inr ⟨t, .ring k i⟩)) =
      y (triEquiv L ⟨t, .band k true i⟩) + y (triEquiv L ⟨t, .band ⟨k + 1, hk⟩ false i⟩) := by
  rw [Submodule.coe_add, Pi.add_apply, liftCycle_val, liftChain_private,
    boundary_ring_of_lt y t k hk, zero_add]

/-- On edge `i` of the last ring: `y` on the inner triangle `(k, i)` of the last band and on
cap `i`. -/
theorem lift_add_boundary_ring_last (k : Fin L.depth) (hk : (k : ℕ) + 1 = L.depth)
    (i : Fin (perimeter L t)) :
    (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val
        (edgeEquiv L (.inr ⟨t, .ring k i⟩)) =
      y (triEquiv L ⟨t, .band k true i⟩) + y (triEquiv L ⟨t, .cap i⟩) := by
  rw [Submodule.coe_add, Pi.add_apply, liftCycle_val, liftChain_private,
    boundary_ring_last y t k hk, zero_add]

/-- On spoke `i`: `y` on caps `i - 1` and `i`. -/
theorem lift_add_boundary_spoke (i : Fin (perimeter L t)) :
    (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val
        (edgeEquiv L (.inr ⟨t, .spoke i⟩)) =
      y (triEquiv L ⟨t, .cap ((finRotate _).symm i)⟩) + y (triEquiv L ⟨t, .cap i⟩) := by
  rw [Submodule.coe_add, Pi.add_apply, liftCycle_val, liftChain_private, boundary_spoke,
    zero_add]

end Coefficients

/-- If some binary 1-cycle homologous to `z` has weighted support at most `k` in the base, then
some binary 1-cycle homologous to the lift of `z` has unit-weight support at most `k` in the
subdivision. -/
theorem lift_attainable (L : Plan n) (z : Cycle1 L.base) (k : ℕ) :
    attainable L.base L.weight z k → attainable (mesh L) (fun _ => 1) (liftCycle L z) k := by
  intro h
  obtain ⟨x, hx⟩ := (attainable_iff_filling L.base L.weight z k).mp h
  refine (attainable_iff_filling (mesh L) _ _ k).mpr ⟨liftFaces L x, ?_⟩
  have key : (liftCycle L z).val + boundaryMatrix (mesh L).toPre F 1 *ᵥ liftFaces L x =
      (liftCycle L (z + coordinateBoundaryToCycles L.base.toPre F 1 x)).val := by
    rw [map_add, lift_boundary, Submodule.coe_add, coordinateBoundaryToCycles_coe]
  rw [key, lift_cost, Submodule.coe_add, coordinateBoundaryToCycles_coe]
  exact hx

end TDA.Simplicial.Localization
