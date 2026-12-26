import TDA.Simplicial.Localization.Subdivision

set_option autoImplicit false

/-!
# Cofaces of the edges of the unit-edge subdivision

Over `F = ZMod 2` the boundary matrix is the incidence matrix (`boundaryMatrix_binary`), so the
boundary of a binary `(d + 1)`-chain at a `d`-face is the sum of its values over the
`(d + 1)`-faces containing that face (`boundary_apply_binary`). For the subdivision `mesh L` the
triangles containing each edge are listed, for an arbitrary fine 2-chain `y`:

* segment `j` of the path of an old edge `e`: for each old triangle `t` containing `e`, the outer
  triangle of band `0` of the collar of `t` at the unique perimeter position `p` whose segment
  `perimSegment L t p` is that segment (`boundary_segment`, `existsUnique_perimSegment_eq`,
  `perimSegment_ne_segment`, `card_segment_cofaces`); the third side of a triangle is traversed
  backwards, so its segments appear in reverse order;
* the diagonal at position `i` of band `b`: the outer and inner triangles `(b, i)`
  (`boundary_diagonal`);
* the radial edge at position `i` of band `b`: the inner triangle `(b, i)` and the outer triangle
  `(b, i - 1)` (`boundary_radial`);
* edge `i` of ring `k + 1`: the inner triangle `(k, i)` and the outer triangle `(k + 1, i)` when
  band `k + 1` exists (`boundary_ring_of_lt`), otherwise cap `i` (`boundary_ring_last`);
* spoke `i`: caps `i - 1` and `i` (`boundary_spoke`).

Positions around a ring are cyclic: `i - 1` is `(finRotate _).symm i`.
-/

open TDA.Simplicial.Patch (cycNext cycNext_ne cycPair_injective diagonal_incident_iff inner
  innerEdge_incident_iff outer outerEdge_incident_iff radial_incident_iff stripEdge stripTri)
open scoped Matrix

namespace TDA.Simplicial

open TDA.Simplicial.Localization

section Binary

variable {V : Type*} [LinearOrder V] (K : PreAbstractSimplicialComplex V) (d : ℕ)
  [Fintype (Face K (d + 1))] [DecidableEq (Face K (d + 1))] [Finite (Face K d)]

/-- Over `F` the boundary matrix is the incidence matrix of faces. -/
theorem boundaryMatrix_binary (τ : Face K d) (σ : Face K (d + 1)) :
    boundaryMatrix K F d τ σ = if τ.1 ⊆ σ.1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨v, hvσ, hvτ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := τ.1) (t := σ.1) (by rw [τ.2.2, σ.2.2]; omega)
    have hv : v ∈ Set.range (σ.1.orderEmbOfFin σ.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hvσ
    obtain ⟨i, hi⟩ := hv
    have hdel : deletedFace K d σ i = τ := by
      apply Subtype.ext
      change σ.1.erase (σ.1.orderEmbOfFin σ.2.2 i) = τ.1
      rw [hi]
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        exact Finset.mem_erase.mpr ⟨fun hav => hvτ (hav ▸ ha), h ha⟩
      · rw [Finset.card_erase_of_mem hvσ, τ.2.2, σ.2.2]
        omega
    rw [← hdel, boundaryMatrix_deletedFace]
    have hneg : (-1 : F) = 1 := rfl
    rw [hneg, one_pow]
  · apply boundaryMatrix_eq_zero_of_not_deletedFace
    intro i hi
    apply h
    rw [← hi]
    exact Finset.erase_subset _ _

/-- Over `F` the boundary of a `(d + 1)`-chain at a `d`-face is the sum of its values over the
`(d + 1)`-faces containing that face. -/
theorem boundary_apply_binary (x : Face K (d + 1) → F) (τ : Face K d) :
    (coordinateBoundaryToCycles K F d x : Face K d → F) τ =
      ∑ σ, if τ.1 ⊆ σ.1 then x σ else 0 := by
  rw [coordinateBoundaryToCycles_coe]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [boundaryMatrix_binary]
  split_ifs <;> simp

omit [DecidableEq (Face K (d + 1))] in
/-- Over `F` a `(d + 1)`-chain is a cycle exactly when, at each `d`-face, its values over the
`(d + 1)`-faces containing that face sum to zero. -/
theorem mem_coordinateCycles_binary (x : Face K (d + 1) → F) :
    x ∈ coordinateCycles K F (d + 1) ↔
      ∀ τ : Face K d, ∑ σ : Face K (d + 1), (if τ.1 ⊆ σ.1 then x σ else 0) = 0 := by
  classical
  rw [mem_coordinateCycles_succ_iff, funext_iff]
  refine forall_congr' fun τ => ?_
  rw [← boundary_apply_binary, coordinateBoundaryToCycles_coe, Pi.zero_apply]

end Binary

end TDA.Simplicial

namespace TDA.Simplicial.Localization

open TDA.Simplicial

variable {n : ℕ} {L : Plan n}

/-! ### Owners and levels of the tags of a collar triangle -/

private theorem strip_hyps' (t : Face L.base.toPre 2) (j : Fin L.depth) :
    3 ≤ perimeter L t ∧ Function.Injective (ringTag L t j.castSucc) ∧
      Function.Injective (ringTag L t j.succ) ∧
      Disjoint (Set.range (ringTag L t j.castSucc)) (Set.range (ringTag L t j.succ)) :=
  ⟨three_le_perimeter L t, ringTag_injective _, ringTag_injective _, ringTag_disjoint j⟩

private theorem band_mem {t : Face L.base.toPre 2} {j : Fin L.depth} {s : Bool}
    {i : Fin (perimeter L t)} {a : Tag L} (ha : a ∈ triTags L ⟨t, .band j s i⟩) :
    (a.owner = none ∨ a.owner = some t) ∧ (a.level = j ∨ a.level = j + 1) := by
  cases s <;> simp only [triTags, stripTri, outer, inner, Finset.mem_insert,
    Finset.mem_singleton] at ha <;> rcases ha with rfl | rfl | rfl <;>
    exact ⟨owner_ringTag _ _, by simp [level_ringTag]⟩

private theorem cap_mem {t : Face L.base.toPre 2} {i : Fin (perimeter L t)} {a : Tag L}
    (ha : a ∈ triTags L ⟨t, .cap i⟩) :
    a.owner = some t ∧ (a.level = L.depth ∨ a.level = L.depth + 1) := by
  have := L.depth_pos
  simp only [triTags, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨rfl, Or.inr rfl⟩
  · refine ⟨rfl, Or.inl ?_⟩
    show L.depth - 1 + 1 = L.depth
    omega
  · refine ⟨rfl, Or.inl ?_⟩
    show L.depth - 1 + 1 = L.depth
    omega

/-- A tag owned by `t` lies only in triangles of the collar of `t`. -/
private theorem owner_tri {t t' : Face L.base.toPre 2} {c : CollarTri L.depth (perimeter L t')}
    {a : Tag L} (ha : a ∈ triTags L ⟨t', c⟩) (hown : a.owner = some t) : t' = t := by
  cases c with
  | band j s i =>
    rcases (band_mem ha).1 with h | h
    · rw [hown] at h
      cases h
    · rw [hown] at h
      exact (Option.some.inj h).symm
  | cap i =>
    have h := (cap_mem ha).1
    rw [hown] at h
    exact (Option.some.inj h).symm

private theorem ring_level (t : Face L.base.toPre 2) (k : Fin L.depth)
    (i : Fin (perimeter L t)) : (Tag.ring t k i : Tag L).level = k + 1 := rfl

/-! ### Cofaces of the private edges of a collar -/

section Private

variable (t : Face L.base.toPre 2)

private theorem diagonal_subset_iff (j : Fin L.depth) (i : Fin (perimeter L t))
    (τ : TriLabel L) :
    edgeTags L (.inr ⟨t, .diagonal j i⟩) ⊆ triTags L τ ↔
      τ = ⟨t, .band j false i⟩ ∨ τ = ⟨t, .band j true i⟩ := by
  obtain ⟨hm, ha, hb, hab⟩ := strip_hyps' t j
  have key := diagonal_incident_iff _ _ hm ha hb hab i
  constructor
  · rcases τ with ⟨t', c⟩
    intro h
    have hin : (Tag.ring t j (cycNext i) : Tag L) ∈ triTags L ⟨t', c⟩ :=
      h (by simp [edgeTags, stripEdge, ringTag_succ])
    have hout : ringTag L t j.castSucc i ∈ triTags L ⟨t', c⟩ :=
      h (by simp [edgeTags, stripEdge])
    obtain rfl := owner_tri hin rfl
    cases c with
    | band j' s i' =>
      have h1 := (band_mem hout).2
      have h2 := (band_mem hin).2
      rw [level_ringTag, Fin.val_castSucc] at h1
      rw [ring_level] at h2
      obtain rfl : j' = j := Fin.ext (by omega)
      rcases (key (s, i')).mp h with h' | h' <;> simp only [Prod.mk.injEq] at h' <;>
        obtain ⟨rfl, rfl⟩ := h' <;> simp
    | cap i' =>
      have h1 := (cap_mem hout).2
      rw [level_ringTag, Fin.val_castSucc] at h1
      have := j.isLt
      omega
  · rintro (rfl | rfl)
    · exact (key (false, i)).mpr (Or.inl rfl)
    · exact (key (true, i)).mpr (Or.inr rfl)

private theorem radial_subset_iff (j : Fin L.depth) (i : Fin (perimeter L t))
    (τ : TriLabel L) :
    edgeTags L (.inr ⟨t, .radial j i⟩) ⊆ triTags L τ ↔
      τ = ⟨t, .band j true i⟩ ∨ τ = ⟨t, .band j false ((finRotate _).symm i)⟩ := by
  obtain ⟨hm, ha, hb, hab⟩ := strip_hyps' t j
  have key := radial_incident_iff _ _ hm ha hb hab i
  constructor
  · rcases τ with ⟨t', c⟩
    intro h
    have hin : (Tag.ring t j i : Tag L) ∈ triTags L ⟨t', c⟩ :=
      h (by simp [edgeTags, stripEdge, ringTag_succ])
    have hout : ringTag L t j.castSucc i ∈ triTags L ⟨t', c⟩ :=
      h (by simp [edgeTags, stripEdge])
    obtain rfl := owner_tri hin rfl
    cases c with
    | band j' s i' =>
      have h1 := (band_mem hout).2
      have h2 := (band_mem hin).2
      rw [level_ringTag, Fin.val_castSucc] at h1
      rw [ring_level] at h2
      obtain rfl : j' = j := Fin.ext (by omega)
      rcases (key (s, i')).mp h with h' | h' <;> simp only [Prod.mk.injEq] at h' <;>
        obtain ⟨rfl, rfl⟩ := h' <;> simp
    | cap i' =>
      have h1 := (cap_mem hout).2
      rw [level_ringTag, Fin.val_castSucc] at h1
      have := j.isLt
      omega
  · rintro (rfl | rfl)
    · exact (key (true, i)).mpr (Or.inl rfl)
    · exact (key (false, _)).mpr (Or.inr rfl)

private theorem ring_eq_inner (k : Fin L.depth) (i : Fin (perimeter L t)) :
    edgeTags L (.inr ⟨t, .ring k i⟩) =
      stripEdge (ringTag L t k.castSucc) (ringTag L t k.succ) (1, i) := by
  simp [edgeTags, stripEdge, ringTag_succ]

private theorem ring_eq_outer (k : Fin L.depth) (i : Fin (perimeter L t)) (j : Fin L.depth)
    (hj : (j : ℕ) = k + 1) :
    edgeTags L (.inr ⟨t, .ring k i⟩) =
      stripEdge (ringTag L t j.castSucc) (ringTag L t j.succ) (0, i) := by
  have hc : j.castSucc = k.succ := Fin.ext (by simp [hj])
  simp [edgeTags, stripEdge, hc, ringTag_succ]

private theorem ring_subset_iff (k : Fin L.depth) (i : Fin (perimeter L t)) (τ : TriLabel L) :
    edgeTags L (.inr ⟨t, .ring k i⟩) ⊆ triTags L τ ↔
      τ = ⟨t, .band k true i⟩ ∨
        (∃ hk : (k : ℕ) + 1 < L.depth, τ = ⟨t, .band ⟨k + 1, hk⟩ false i⟩) ∨
        ((k : ℕ) + 1 = L.depth ∧ τ = ⟨t, .cap i⟩) := by
  have hm := three_le_perimeter L t
  constructor
  · rcases τ with ⟨t', c⟩
    intro h
    have hin : (Tag.ring t k i : Tag L) ∈ triTags L ⟨t', c⟩ := h (by simp [edgeTags])
    obtain rfl := owner_tri hin rfl
    cases c with
    | band j' s i' =>
      have h2 := (band_mem hin).2
      rw [ring_level] at h2
      rcases h2 with h2 | h2
      · obtain ⟨-, ha, hb, hab⟩ := strip_hyps' t' j'
        rw [ring_eq_outer t' k i j' h2.symm] at h
        have := (outerEdge_incident_iff _ _ hm ha hb hab i (s, i')).mp h
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        have hk' : (k : ℕ) + 1 < L.depth := by have := j'.isLt; omega
        refine Or.inr (Or.inl ⟨hk', ?_⟩)
        have hj : j' = ⟨k + 1, hk'⟩ := Fin.ext h2.symm
        rw [hj]
      · obtain rfl : j' = k := Fin.ext (by omega)
        obtain ⟨-, ha, hb, hab⟩ := strip_hyps' t' j'
        rw [ring_eq_inner t' j' i] at h
        have := (innerEdge_incident_iff _ _ hm ha hb hab i (s, i')).mp h
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact Or.inl rfl
    | cap i' =>
      have h2 := (cap_mem hin).2
      rw [ring_level] at h2
      have hk : (k : ℕ) + 1 = L.depth := by have := k.isLt; omega
      obtain rfl : k = lastBand L := Fin.ext (by simp only [lastBand]; omega)
      refine Or.inr (Or.inr ⟨hk, ?_⟩)
      have hsub : edgeTags L (.inr ⟨t', .ring (lastBand L) i⟩) ⊆
          {.ring t' (lastBand L) i', .ring t' (lastBand L) (cycNext i')} := by
        intro a ha
        have ha' := h ha
        simp only [edgeTags, Finset.mem_insert, Finset.mem_singleton] at ha
        simp only [triTags, Finset.mem_insert, Finset.mem_singleton] at ha' ⊢
        rcases ha with rfl | rfl <;> simpa using ha'
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [edgeTags_card]; exact Finset.card_le_two)
      have hii := cycPair_injective (fun i => (Tag.ring t' (lastBand L) i : Tag L)) hm
        (fun a b h => by simpa using h) (a₁ := i) (a₂ := i') (by simpa [edgeTags] using heq)
      rw [hii]
  · rintro (rfl | ⟨hk, rfl⟩ | ⟨hk, rfl⟩)
    · obtain ⟨-, ha, hb, hab⟩ := strip_hyps' t k
      rw [ring_eq_inner t k i]
      exact (innerEdge_incident_iff _ _ hm ha hb hab i (true, i)).mpr rfl
    · obtain ⟨-, ha, hb, hab⟩ := strip_hyps' t ⟨k + 1, hk⟩
      rw [ring_eq_outer t k i ⟨k + 1, hk⟩ rfl]
      exact (outerEdge_incident_iff _ _ hm ha hb hab i (false, i)).mpr rfl
    · obtain rfl : k = lastBand L := Fin.ext (by simp only [lastBand]; omega)
      intro a ha
      simp only [edgeTags, Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [triTags, Finset.mem_insert, Finset.mem_singleton]
      rcases ha with rfl | rfl <;> simp

private theorem spoke_subset_iff (i : Fin (perimeter L t)) (τ : TriLabel L) :
    edgeTags L (.inr ⟨t, .spoke i⟩) ⊆ triTags L τ ↔
      τ = ⟨t, .cap ((finRotate _).symm i)⟩ ∨ τ = ⟨t, .cap i⟩ := by
  constructor
  · rcases τ with ⟨t', c⟩
    intro h
    have hc : (Tag.center t : Tag L) ∈ triTags L ⟨t', c⟩ := h (by simp [edgeTags])
    have hr : (Tag.ring t (lastBand L) i : Tag L) ∈ triTags L ⟨t', c⟩ := h (by simp [edgeTags])
    obtain rfl := owner_tri hc rfl
    cases c with
    | band j' s i' =>
      have h2 := (band_mem hc).2
      simp only [Tag.level] at h2
      have := j'.isLt
      omega
    | cap i' =>
      simp only [triTags, Finset.mem_insert, Finset.mem_singleton, Tag.ring.injEq, heq_eq_eq,
        true_and, reduceCtorEq, false_or] at hr
      rcases hr with rfl | hr
      · exact Or.inr rfl
      · left
        have : (finRotate _).symm i = i' := by
          rw [Equiv.symm_apply_eq]
          exact hr
        rw [this]
  · have hnext : cycNext ((finRotate (perimeter L t)).symm i) = i :=
      (finRotate _).apply_symm_apply i
    rintro (rfl | rfl) <;> intro a ha <;>
      simp only [edgeTags, Finset.mem_insert, Finset.mem_singleton] at ha <;>
      simp only [triTags, Finset.mem_insert, Finset.mem_singleton, hnext] <;>
      rcases ha with rfl | rfl <;> simp

end Private

/-! ### Coefficients of the boundary of a fine filling on the private edges -/

/-- The boundary of a fine filling at an edge label, summed over the triangle labels. -/
private theorem boundary_eq_sum (y : Face (mesh L).toPre 2 → F) (x : EdgeLabel L) :
    (coordinateBoundaryToCycles (mesh L).toPre F 1 y).val (edgeEquiv L x) =
      ∑ τ, if edgeTags L x ⊆ triTags L τ then y (triEquiv L τ) else 0 := by
  rw [boundary_apply_binary, ← (triEquiv L).sum_comp]
  simp only [edgeEquiv_val, triEquiv_val, Finset.map_subset_map]

private theorem sum_ite_two {τ₁ τ₂ : TriLabel L} (hne : τ₁ ≠ τ₂) (P : TriLabel L → Prop)
    [DecidablePred P] (hP : ∀ τ, P τ ↔ τ = τ₁ ∨ τ = τ₂) (g : TriLabel L → F) :
    (∑ τ, if P τ then g τ else 0) = g τ₁ + g τ₂ := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter P = {τ₁, τ₂} := by
    ext τ
    simp [hP]
  rw [h, Finset.sum_pair hne]

section PrivateFormulas

variable (y : Face (mesh L).toPre 2 → F) (t : Face L.base.toPre 2)

/-- The diagonal at position `i` of band `j` lies in the outer and inner triangles `(j, i)`. -/
theorem boundary_diagonal (j : Fin L.depth) (i : Fin (perimeter L t)) :
    (coordinateBoundaryToCycles (mesh L).toPre F 1 y).val
        (edgeEquiv L (.inr ⟨t, .diagonal j i⟩)) =
      y (triEquiv L ⟨t, .band j false i⟩) + y (triEquiv L ⟨t, .band j true i⟩) := by
  rw [boundary_eq_sum]
  exact sum_ite_two (by simp) _ (diagonal_subset_iff t j i) fun τ => y (triEquiv L τ)

/-- The radial edge at position `i` of band `j` lies in the inner triangle `(j, i)` and the
outer triangle `(j, i - 1)`. -/
theorem boundary_radial (j : Fin L.depth) (i : Fin (perimeter L t)) :
    (coordinateBoundaryToCycles (mesh L).toPre F 1 y).val
        (edgeEquiv L (.inr ⟨t, .radial j i⟩)) =
      y (triEquiv L ⟨t, .band j true i⟩) +
        y (triEquiv L ⟨t, .band j false ((finRotate _).symm i)⟩) := by
  rw [boundary_eq_sum]
  exact sum_ite_two (by simp) _ (radial_subset_iff t j i) fun τ => y (triEquiv L τ)

/-- Edge `i` of ring `k + 1`, when band `k + 1` exists, lies in the inner triangle `(k, i)` and
the outer triangle `(k + 1, i)`. -/
theorem boundary_ring_of_lt (k : Fin L.depth) (hk : (k : ℕ) + 1 < L.depth)
    (i : Fin (perimeter L t)) :
    (coordinateBoundaryToCycles (mesh L).toPre F 1 y).val
        (edgeEquiv L (.inr ⟨t, .ring k i⟩)) =
      y (triEquiv L ⟨t, .band k true i⟩) + y (triEquiv L ⟨t, .band ⟨k + 1, hk⟩ false i⟩) := by
  rw [boundary_eq_sum]
  refine sum_ite_two (by simp) _ (fun τ => ?_) fun τ => y (triEquiv L τ)
  rw [ring_subset_iff]
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hk, h⟩)

/-- Edge `i` of the last ring lies in the inner triangle `(k, i)` of the last band and cap
`i`. -/
theorem boundary_ring_last (k : Fin L.depth) (hk : (k : ℕ) + 1 = L.depth)
    (i : Fin (perimeter L t)) :
    (coordinateBoundaryToCycles (mesh L).toPre F 1 y).val
        (edgeEquiv L (.inr ⟨t, .ring k i⟩)) =
      y (triEquiv L ⟨t, .band k true i⟩) + y (triEquiv L ⟨t, .cap i⟩) := by
  rw [boundary_eq_sum]
  refine sum_ite_two (by simp) _ (fun τ => ?_) fun τ => y (triEquiv L τ)
  rw [ring_subset_iff]
  constructor
  · rintro (h | ⟨h', -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · omega
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hk, h⟩)

/-- Spoke `i` lies in caps `i - 1` and `i`. -/
theorem boundary_spoke (i : Fin (perimeter L t)) :
    (coordinateBoundaryToCycles (mesh L).toPre F 1 y).val (edgeEquiv L (.inr ⟨t, .spoke i⟩)) =
      y (triEquiv L ⟨t, .cap ((finRotate _).symm i)⟩) + y (triEquiv L ⟨t, .cap i⟩) := by
  rw [boundary_eq_sum]
  have hne : (finRotate (perimeter L t)).symm i ≠ i := by
    intro h
    have h' : i = cycNext i := by
      rw [cycNext, ← h, Equiv.apply_symm_apply, h]
    exact cycNext_ne (by have := three_le_perimeter L t; omega) i h'.symm
  exact sum_ite_two (by simpa using hne) _ (spoke_subset_iff t i) fun τ => y (triEquiv L τ)

end PrivateFormulas

/-! ### Cofaces of the segments -/

/-- The segment at position `p` of the perimeter of `t`; on the third side the segment index
runs backwards (`perimEquiv`). -/
noncomputable def perimSegment (L : Plan n) (t : Face L.base.toPre 2)
    (p : Fin (perimeter L t)) : EdgeOf (mesh L) :=
  segment L (side L t (perimEquiv p).1) (perimEquiv p).2

/-- The segment at position `p` joins the perimeter vertices `p` and `p + 1`. -/
theorem perimSegment_val (t : Face L.base.toPre 2) (p : Fin (perimeter L t)) :
    (perimSegment L t p).1 = {perimVertex L t p, perimVertex L t (cycNext p)} :=
  segment_perimEquiv t p

private theorem pair_of_subset_triple' {α : Type*} [DecidableEq α] {u : Finset α}
    {x y z : α} (hc : u.card = 2) (hsub : u ⊆ {x, y, z}) :
    u = {x, y} ∨ u = {x, z} ∨ u = {y, z} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ ({x, y, z} : Finset α) := hsub (by simp)
  have hb : b ∈ ({x, y, z} : Finset α) := hsub (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | (left; rfl)
    | (right; left; rfl)
    | (right; right; rfl)
    | (left; exact Finset.pair_comm _ _)
    | (right; left; exact Finset.pair_comm _ _)
    | (right; right; exact Finset.pair_comm _ _)

/-- An old edge contained in an old triangle is one of its sides. -/
private theorem exists_side {e : EdgeOf L.base} {t : Face L.base.toPre 2} (h : e.1 ⊆ t.1) :
    ∃ s, side L t s = e := by
  rw [triangle_eq t] at h
  rcases pair_of_subset_triple' e.2.2 h with h' | h' | h'
  · exact ⟨0, Subtype.ext (by rw [side_zero_val, h'])⟩
  · exact ⟨2, Subtype.ext (by rw [side_two_val, h'])⟩
  · exact ⟨1, Subtype.ext (by rw [side_one_val, h'])⟩

private theorem segment_eq_segment {e e' : EdgeOf L.base} {j : Fin (L.weight e)}
    {j' : Fin (L.weight e')} (h : segment L e j = segment L e' j') :
    (⟨e, j⟩ : Σ e : EdgeOf L.base, Fin (L.weight e)) = ⟨e', j'⟩ :=
  segment_injective L h

private theorem perimSegment_injective (t : Face L.base.toPre 2) :
    Function.Injective (perimSegment L t) := by
  intro p p' h
  have h' := segment_eq_segment h
  apply (perimEquiv (L := L) (t := t)).injective
  revert h'
  generalize perimEquiv (L := L) (t := t) p = a
  generalize perimEquiv (L := L) (t := t) p' = b
  intro h'
  obtain ⟨s, q⟩ := a
  obtain ⟨s', q'⟩ := b
  simp only [Sigma.mk.inj_iff] at h'
  obtain ⟨hs, hq⟩ := h'
  obtain rfl := side_injective L t hs
  rw [heq_eq_eq] at hq
  rw [hq]

/-- Each segment of an old edge `e` of an old triangle `t` occurs at exactly one position of the
perimeter of `t`. -/
theorem existsUnique_perimSegment_eq {e : EdgeOf L.base} {t : Face L.base.toPre 2}
    (h : e.1 ⊆ t.1) (j : Fin (L.weight e)) : ∃! p, perimSegment L t p = segment L e j := by
  obtain ⟨s, rfl⟩ := exists_side h
  have hp : perimSegment L t ((perimEquiv (L := L) (t := t)).symm ⟨s, j⟩) = segment L _ j := by
    unfold perimSegment
    rw [Equiv.apply_symm_apply]
  exact ⟨_, hp, fun p h' => perimSegment_injective t (h'.trans hp.symm)⟩

/-- No segment of an old edge outside `t` occurs on the perimeter of `t`. -/
theorem perimSegment_ne_segment {e : EdgeOf L.base} {t : Face L.base.toPre 2}
    (h : ¬ e.1 ⊆ t.1) (p : Fin (perimeter L t)) (j : Fin (L.weight e)) :
    perimSegment L t p ≠ segment L e j := by
  intro hp
  have h' := segment_eq_segment hp
  simp only [Sigma.mk.inj_iff] at h'
  exact h (h'.1 ▸ side_subset L t _)

private theorem segTags_eq_iff {e e' : EdgeOf L.base} {j : Fin (L.weight e)}
    {j' : Fin (L.weight e')} :
    segTags L e j = segTags L e' j' ↔ segment L e j = segment L e' j' := by
  constructor
  · intro h
    apply Subtype.ext
    change (edgeEquiv L (.inl ⟨e, j⟩)).1 = (edgeEquiv L (.inl ⟨e', j'⟩)).1
    rw [edgeEquiv_val, edgeEquiv_val]
    exact congrArg (Finset.map _) h
  · intro h
    have h' := congrArg Subtype.val h
    change (edgeEquiv L (.inl ⟨e, j⟩)).1 = (edgeEquiv L (.inl ⟨e', j'⟩)).1 at h'
    rw [edgeEquiv_val, edgeEquiv_val, Finset.map_inj] at h'
    exact h'

private theorem perimSegment_tags (t : Face L.base.toPre 2) (p : Fin (perimeter L t)) :
    {perimTag L t p, perimTag L t (cycNext p)} =
      segTags L (side L t (perimEquiv p).1) (perimEquiv p).2 := by
  rw [perimEquiv_apply, segTags_perimSeg, perimTag_cycNext]

private theorem segment_subset_iff (e : EdgeOf L.base) (j : Fin (L.weight e))
    (t : Face L.base.toPre 2) (c : CollarTri L.depth (perimeter L t)) :
    edgeTags L (.inl ⟨e, j⟩) ⊆ triTags L ⟨t, c⟩ ↔
      ∃ p, c = .band ⟨0, L.depth_pos⟩ false p ∧ perimSegment L t p = segment L e j := by
  have hc0 : (⟨0, L.depth_pos⟩ : Fin L.depth).castSucc = 0 := Fin.ext rfl
  constructor
  · intro h
    have h0 : pathTag L e j ∈ triTags L ⟨t, c⟩ := h (by simp [edgeTags, segTags])
    have h1 : pathTag L e (j + 1) ∈ triTags L ⟨t, c⟩ := h (by simp [edgeTags, segTags])
    have hne : pathTag L e j ≠ pathTag L e (j + 1) := by
      intro hh
      have hc := segTags_card (L := L) j.isLt
      rw [segTags, hh, Finset.pair_eq_singleton, Finset.card_singleton] at hc
      omega
    have lv : ∀ i, (pathTag L e i).level = 0 := level_pathTag e
    have lr : ∀ (k : Fin L.depth) (i : Fin (perimeter L t)), pathTag L e j ≠ .ring t k i ∧
        pathTag L e (j + 1) ≠ .ring t k i := fun k i =>
      ⟨fun hh => by have := lv j; rw [hh] at this; simp [Tag.level] at this,
        fun hh => by have := lv (j + 1); rw [hh] at this; simp [Tag.level] at this⟩
    cases c with
    | cap i =>
      have := (cap_mem h0).2
      rw [lv] at this
      have := L.depth_pos
      omega
    | band j' s i =>
      have hl := (band_mem h0).2
      rw [lv] at hl
      have hj : (j' : ℕ) = 0 := by omega
      obtain rfl : j' = ⟨0, L.depth_pos⟩ := Fin.ext hj
      cases s with
      | true =>
        exfalso
        simp only [triTags, stripTri, inner, Finset.mem_insert, Finset.mem_singleton,
          ringTag_succ] at h0 h1
        rcases h0 with h0 | h0 | h0
        · rcases h1 with h1 | h1 | h1
          · exact hne (h0.trans h1.symm)
          · exact (lr _ _).2 h1
          · exact (lr _ _).2 h1
        · exact (lr _ _).1 h0
        · exact (lr _ _).1 h0
      | false =>
        refine ⟨i, rfl, ?_⟩
        unfold perimSegment
        rw [← segTags_eq_iff, ← perimSegment_tags]
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          simp only [segTags, Finset.mem_insert, Finset.mem_singleton] at ha
          simp only [triTags, stripTri, outer, Finset.mem_insert, Finset.mem_singleton,
            ringTag_succ, hc0, ringTag_zero] at h0 h1
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases ha with rfl | rfl
          · rcases h0 with h0 | h0 | h0
            · exact Or.inl h0
            · exact Or.inr h0
            · exact absurd h0 (lr _ _).1
          · rcases h1 with h1 | h1 | h1
            · exact Or.inl h1
            · exact Or.inr h1
            · exact absurd h1 (lr _ _).2
        · rw [segTags_card j.isLt]
          exact Finset.card_le_two
  · rintro ⟨p, rfl, hp⟩
    unfold perimSegment at hp
    rw [← segTags_eq_iff, ← perimSegment_tags] at hp
    intro a ha
    change a ∈ segTags L e j at ha
    rw [← hp] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [triTags, stripTri, outer, Finset.mem_insert, Finset.mem_singleton, hc0,
      ringTag_zero]
    rcases ha with rfl | rfl <;> simp

private theorem sum_collar_segment {M : Type*} [AddCommMonoid M] (e : EdgeOf L.base)
    (j : Fin (L.weight e)) (t : Face L.base.toPre 2)
    (g : CollarTri L.depth (perimeter L t) → M) :
    (∑ c, if edgeTags L (.inl ⟨e, j⟩) ⊆ triTags L ⟨t, c⟩ then g c else 0) =
      ∑ p, if perimSegment L t p = segment L e j then
        g (.band ⟨0, L.depth_pos⟩ false p) else 0 := by
  let emb : Fin (perimeter L t) ↪ CollarTri L.depth (perimeter L t) :=
    ⟨fun p => .band ⟨0, L.depth_pos⟩ false p, fun a b h => (CollarTri.band.inj h).2.2⟩
  have hsub : ∀ c ∈ Finset.univ, c ∉ Finset.univ.map emb →
      (if edgeTags L (.inl ⟨e, j⟩) ⊆ triTags L ⟨t, c⟩ then g c else 0) = 0 := by
    intro c _ hc
    rw [ite_eq_right]
    intro h
    obtain ⟨p, rfl, -⟩ := (segment_subset_iff e j t c).mp h
    exact hc (Finset.mem_map_of_mem emb (Finset.mem_univ p))
  rw [← Finset.sum_subset (Finset.subset_univ _) hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  have key : edgeTags L (.inl ⟨e, j⟩) ⊆ triTags L ⟨t, emb p⟩ ↔
      perimSegment L t p = segment L e j := by
    rw [segment_subset_iff]
    constructor
    · rintro ⟨p', hp', h⟩
      obtain ⟨-, -, rfl⟩ := CollarTri.band.inj hp'
      exact h
    · intro h
      exact ⟨p, rfl, h⟩
  by_cases hp : perimSegment L t p = segment L e j
  · rw [ite_eq_left (key.mpr hp), ite_eq_left hp]
    rfl
  · rw [ite_eq_right (fun h => hp (key.mp h)), ite_eq_right hp]

/-- Segment `j` of the path of `e` lies, for each old triangle `t` containing `e`, in the outer
triangle of band `0` at the perimeter position of that segment, and in no other triangle. -/
theorem boundary_segment (y : Face (mesh L).toPre 2 → F) (e : EdgeOf L.base)
    (j : Fin (L.weight e)) :
    (coordinateBoundaryToCycles (mesh L).toPre F 1 y).val (segment L e j) =
      ∑ t, ∑ p, if perimSegment L t p = segment L e j then
        y (triEquiv L ⟨t, .band ⟨0, L.depth_pos⟩ false p⟩) else 0 := by
  change (coordinateBoundaryToCycles (mesh L).toPre F 1 y).val (edgeEquiv L (.inl ⟨e, j⟩)) = _
  rw [boundary_eq_sum, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun t _ => sum_collar_segment e j t _

/-- A segment of `e` lies in as many triangles of the subdivision as `e` lies in old
triangles. -/
theorem card_segment_cofaces (e : EdgeOf L.base) (j : Fin (L.weight e)) :
    (Finset.univ.filter fun σ : Face (mesh L).toPre 2 => (segment L e j).1 ⊆ σ.1).card =
      (Finset.univ.filter fun t : Face L.base.toPre 2 => e.1 ⊆ t.1).card := by
  rw [Finset.card_filter, Finset.card_filter, ← (triEquiv L).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : ∀ c, (segment L e j).1 ⊆ (triEquiv L ⟨t, c⟩).1 ↔
      edgeTags L (.inl ⟨e, j⟩) ⊆ triTags L ⟨t, c⟩ := fun c => by
    change (edgeEquiv L _).1 ⊆ _ ↔ _
    rw [edgeEquiv_val, triEquiv_val, Finset.map_subset_map]
  simp only [h1]
  rw [sum_collar_segment e j t (fun _ => 1)]
  by_cases ht : e.1 ⊆ t.1
  · obtain ⟨p, hp, huniq⟩ := existsUnique_perimSegment_eq ht j
    rw [ite_eq_left ht, Finset.sum_eq_single p
      (fun b _ hb => ite_eq_right (fun h => hb (huniq b h))) (by simp), ite_eq_left hp]
  · rw [ite_eq_right ht]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right (perimSegment_ne_segment ht p j)

end TDA.Simplicial.Localization
