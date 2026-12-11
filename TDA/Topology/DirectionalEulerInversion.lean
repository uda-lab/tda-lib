import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TDA.Topology.DirectionalLowerStar
import TDA.Topology.SignCell

/-!
# Sign-cell Euler inversion for directional lower-star curves

For a finite geometric simplicial complex `K` in a finite-dimensional real inner product space
`E`, a probe point `x` and a direction `u`, the directional Euler curve at the probe height is the
Euler characteristic of the closed lower-star subcomplex `complex K u (height u x)`. It depends
only on the sign pattern of `u` against any finite family of normals containing `v - x` for every
vertex `v` of `K`, so its weighted sign-cell sum `signCellEulerSum K n x` is well defined. The
inversion identity `signCellEulerSum_eq` states

`signCellEulerSum K n x = eulerChar K - (-1) ^ finrank ℝ E * K.space.indicator 1 x`

for every probe point and every such family, extra normals included.
-/

set_option autoImplicit false
universe u

namespace TDA.Topology.DirectionalLowerStar

open Module TDA.Topology.SignCell
open scoped RealInnerProductSpace Classical

variable {E : Type u}

section Euler

variable [AddCommGroup E] [Module ℝ E]

/-- The Euler characteristic of a geometric simplicial complex: the alternating count
`∑ (-1) ^ dim s` of its faces. It is `0` by the `finsum` convention when the complex has
infinitely many faces. -/
noncomputable def eulerChar (L : Geometry.SimplicialComplex ℝ E) : ℤ :=
  ∑ᶠ s ∈ L.faces, (-1) ^ (s.card - 1)

/-- A geometric simplicial complex with finitely many vertices has finitely many faces. -/
theorem faces_finite (K : Geometry.SimplicialComplex ℝ E) [Finite (Vertex K)] :
    K.faces.Finite := by
  refine (Set.finite_range
    (fun s : Finset (Vertex K) => s.map (Function.Embedding.subtype _))).subset ?_
  intro s hs
  have hv : ∀ v ∈ s, v ∈ K.vertices := fun v hv =>
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _)
  exact ⟨s.subtype (· ∈ K.vertices), Finset.subtype_map_of_mem hv⟩

/-- Two geometric simplicial complexes with finite vertex sets have a common bound
`N + 1` on the cardinalities of their faces. -/
theorem exists_common_face_card_bound (K L : Geometry.SimplicialComplex ℝ E)
    [Finite (Vertex K)] [Finite (Vertex L)] :
    ∃ N : ℕ, (∀ s ∈ K.faces, s.card ≤ N + 1) ∧ ∀ s ∈ L.faces, s.card ≤ N + 1 := by
  have hK := faces_finite K
  have hL := faces_finite L
  let N := (hK.toFinset ∪ hL.toFinset).sup Finset.card
  refine ⟨N, fun s hs => ?_, fun s hs => ?_⟩
  · exact (Finset.le_sup (f := Finset.card)
      (Finset.mem_union_left _ (hK.mem_toFinset.2 hs))).trans (Nat.le_succ _)
  · exact (Finset.le_sup (f := Finset.card)
      (Finset.mem_union_right _ (hL.mem_toFinset.2 hs))).trans (Nat.le_succ _)

/-- An open face containing `x`: `x` lies in the convex hull of `s` but of no proper subset. -/
private def IsOpenFace (s : Finset E) (x : E) : Prop :=
  x ∈ convexHull ℝ (s : Set E) ∧ ∀ t ⊂ s, x ∉ convexHull ℝ (t : Set E)

private theorem exists_openFace {K : Geometry.SimplicialComplex ℝ E} {x : E} {s : Finset E}
    (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ R ⊆ s, IsOpenFace R x ∧ ∀ T ⊆ s, (x ∈ convexHull ℝ (T : Set E) ↔ R ⊆ T) := by
  have hface : ∀ T ⊆ s, x ∈ convexHull ℝ (T : Set E) → T ∈ K.faces := by
    intro T hT hxT
    refine K.down_closed hs hT ?_
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hxT
  obtain ⟨R, hR, hmin⟩ := Finset.exists_min_image
    (s.powerset.filter fun T : Finset E => x ∈ convexHull ℝ (T : Set E)) Finset.card
    ⟨s, by simp [hx]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hR
  have hopen : IsOpenFace R x := by
    refine ⟨hR.2, fun t ht hxt => ?_⟩
    have := hmin t (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨ht.subset.trans hR.1, hxt⟩)
    exact absurd (Finset.card_lt_card ht) (not_lt.2 this)
  refine ⟨R, hR.1, hopen, fun T hT => ⟨fun hxT => ?_, fun hRT => ?_⟩⟩
  · have hTf := hface T hT hxT
    have hRf := hface R hR.1 hR.2
    have hmem : x ∈ convexHull ℝ ((T ∩ R : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull hTf hRf ⟨hxT, hR.2⟩
    by_contra hRT
    have hss : T ∩ R ⊂ R := by
      refine Finset.inter_subset_right.ssubset_of_ne fun h => hRT ?_
      rw [← h]
      exact Finset.inter_subset_left
    exact hopen.2 _ hss hmem
  · exact convexHull_mono (by exact_mod_cast hRT) hopen.1

private theorem sum_neg_one_pow_card_supersets {α : Type*} {R s : Finset α} (hRs : R ⊆ s) :
    ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (if R ⊆ T then 1 else 0) =
      if R = s then (-1) ^ R.card else 0 := by
  have h1 : ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (if R ⊆ T then 1 else 0) =
      ∑ T ∈ s.powerset.filter (R ⊆ ·), (-1 : ℤ) ^ T.card := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
  have h2 : ∑ T ∈ s.powerset.filter (R ⊆ ·), (-1 : ℤ) ^ T.card =
      ∑ U ∈ (s \ R).powerset, (-1 : ℤ) ^ (R ∪ U).card := by
    refine Finset.sum_nbij' (fun T => T \ R) (fun U => R ∪ U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hT.1 le_rfl
    · intro U hU
      rw [Finset.mem_powerset] at hU
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hRs (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro T hT
      rw [Finset.mem_filter] at hT
      exact Finset.union_sdiff_of_subset hT.2
    · intro U hU
      rw [Finset.mem_powerset] at hU
      exact Finset.union_sdiff_cancel_left
        (Finset.disjoint_of_subset_right hU Finset.disjoint_sdiff)
    · intro T hT
      rw [Finset.mem_filter] at hT
      rw [Finset.union_sdiff_of_subset hT.2]
  have h3 : ∀ U ∈ (s \ R).powerset, (-1 : ℤ) ^ (R ∪ U).card = (-1) ^ R.card * (-1) ^ U.card := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_right hU Finset.disjoint_sdiff), pow_add]
  rw [h1, h2, Finset.sum_congr rfl h3, ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
  by_cases hR : R = s
  · subst hR; simp
  · have : ¬ s \ R = ∅ := fun h =>
      hR (Finset.Subset.antisymm hRs (Finset.sdiff_eq_empty_iff_subset.1 h))
    simp [hR, this]

private theorem sum_powerset_hull {K : Geometry.SimplicialComplex ℝ E} {x : E} {s : Finset E}
    (hs : s ∈ K.faces) :
    ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (if x ∈ convexHull ℝ (T : Set E) then 1 else 0) =
      (-1) ^ s.card * (if IsOpenFace s x then 1 else 0) := by
  by_cases hx : x ∈ convexHull ℝ (s : Set E)
  · obtain ⟨R, hRs, hR, hiff⟩ := exists_openFace hs hx
    have h1 : ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card *
          (if x ∈ convexHull ℝ (T : Set E) then 1 else 0) =
        ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (if R ⊆ T then 1 else 0) :=
      Finset.sum_congr rfl fun T hT => by
        rw [Finset.mem_powerset] at hT
        simp only [hiff T hT]
    rw [h1, sum_neg_one_pow_card_supersets hRs]
    have h2 : IsOpenFace s x ↔ R = s := by
      constructor
      · intro h
        by_contra hne
        exact h.2 R (Finset.ssubset_iff_subset_ne.2 ⟨hRs, hne⟩) hR.1
      · rintro rfl; exact hR
    by_cases hRs' : R = s
    · subst hRs'; simp [h2]
    · simp [hRs', h2]
  · have h1 : ¬ IsOpenFace s x := fun h => hx h.1
    simp only [h1, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [Finset.mem_powerset] at hT
    have : x ∉ convexHull ℝ (T : Set E) := fun h =>
      hx (convexHull_mono (by exact_mod_cast hT) h)
    simp [this]

private theorem sum_openFace {K : Geometry.SimplicialComplex ℝ E} {x : E} {F : Finset (Finset E)}
    (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) :
    ∑ s ∈ F, (if IsOpenFace s x then (1 : ℤ) else 0) = K.space.indicator 1 x := by
  by_cases hx : x ∈ K.space
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    obtain ⟨s₀, hs₀, hxs₀⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨R, hRs, hR, -⟩ := exists_openFace hs₀ hxs₀
    have hRne : R.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have := hR.1
      subst hne
      simp at this
    have hRf : R ∈ K.faces := K.down_closed hs₀ hRs hRne
    have huniq : ∀ s ∈ K.faces, IsOpenFace s x → s = R := by
      intro s hs hso
      have hmem : x ∈ convexHull ℝ ((s ∩ R : Finset E) : Set E) := by
        rw [Finset.coe_inter]
        exact K.inter_subset_convexHull hs hRf ⟨hso.1, hR.1⟩
      have h1 : s ∩ R = s := by
        by_contra hne
        exact hso.2 _ (Finset.inter_subset_left.ssubset_of_ne hne) hmem
      have h2 : s ∩ R = R := by
        by_contra hne
        exact hR.2 _ (Finset.inter_subset_right.ssubset_of_ne hne) hmem
      rw [← h1, h2]
    rw [Finset.sum_eq_single R]
    · simp [hR]
    · intro s hsF hne
      have : ¬ IsOpenFace s x := fun h => hne (huniq s ((hF s).1 hsF) h)
      simp [this]
    · intro h
      exact absurd ((hF R).2 hRf) h
  · rw [Set.indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun s hs => ?_
    have : ¬ IsOpenFace s x := fun h =>
      hx (Geometry.SimplicialComplex.convexHull_subset_space ((hF s).1 hs) h.1)
    simp [this]

end Euler

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directional Euler curve: the Euler characteristic of the closed lower-star subcomplex of
`K` at threshold `t` in direction `u`. -/
noncomputable def eulerCurve (K : Geometry.SimplicialComplex ℝ E) (u : E) (t : ℝ) : ℤ :=
  eulerChar (complex K u t)

/-- The weighted sign-cell sum `J_K(x)` of the directional Euler curve at the probe height
`height u x`, over the realizable sign cells of the family of normals `n`. -/
noncomputable def signCellEulerSum (K : Geometry.SimplicialComplex ℝ E) {ι : Type*}
    (n : ι → E) (x : E) : ℤ :=
  cellSum n (fun u => eulerCurve K u (height u x))

private theorem height_le_iff {u : E} (x v : E) :
    height u v ≤ height u x ↔ ¬ 0 < ⟪v - x, u⟫ := by
  rw [inner_sub_left, not_lt, sub_nonpos, real_inner_comm u v, real_inner_comm u x]
  rfl

private theorem pos_iff_of_signPattern_eq {ι : Type*} {n : ι → E} {u u' : E}
    (h : signPattern n u = signPattern n u') (i : ι) : 0 < ⟪n i, u⟫ ↔ 0 < ⟪n i, u'⟫ := by
  have := congrFun h i
  simp only [signPattern] at this
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, this]

/-- If the family `n` contains `v - x` for every vertex `v` of `K`, then directions with the same
sign pattern have the same closed lower-star subcomplex at the probe height. -/
theorem complex_eq_of_signPattern_eq (K : Geometry.SimplicialComplex ℝ E) (x : E) {ι : Type*}
    (n : ι → E) (hn : ∀ v ∈ K.vertices, ∃ i, n i = v - x) {u u' : E}
    (h : signPattern n u = signPattern n u') :
    complex K u (height u x) = complex K u' (height u' x) := by
  ext s
  rw [mem_complex_iff, mem_complex_iff]
  refine and_congr_right fun hs => forall₂_congr fun v hv => ?_
  have hvK : v ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _)
  obtain ⟨i, hi⟩ := hn v hvK
  have := pos_iff_of_signPattern_eq h i
  rw [hi] at this
  rw [height_le_iff, height_le_iff, this]

/-- The directional Euler curve at the probe height is constant on the sign cells of any family
containing `v - x` for every vertex `v` of `K`. -/
theorem isCellConstant_eulerCurve (K : Geometry.SimplicialComplex ℝ E) (x : E) {ι : Type*}
    (n : ι → E) (hn : ∀ v ∈ K.vertices, ∃ i, n i = v - x) :
    IsCellConstant n (fun u => eulerCurve K u (height u x)) := by
  intro u u' _ _ h
  simp only [eulerCurve, complex_eq_of_signPattern_eq K x n hn h]

private theorem exists_pos_iff_notMem_convexHull [FiniteDimensional ℝ E] (x : E)
    (T : Finset E) :
    (∃ u : E, ∀ v ∈ T, 0 < ⟪v - x, u⟫) ↔ x ∉ convexHull ℝ (T : Set E) := by
  constructor
  · rintro ⟨u, hu⟩ hx
    have hconv : Convex ℝ {y : E | ⟪u, x⟫ < ⟪u, y⟫} :=
      convex_halfSpace_gt (innerₛₗ ℝ u).isLinear _
    have hsub : (T : Set E) ⊆ {y : E | ⟪u, x⟫ < ⟪u, y⟫} := by
      intro v hv
      have := hu v hv
      rw [inner_sub_left, real_inner_comm u v, real_inner_comm u x] at this
      show ⟪u, x⟫ < ⟪u, v⟫
      linarith
    have := convexHull_min hsub hconv hx
    exact lt_irrefl _ (show ⟪u, x⟫ < ⟪u, x⟫ from this)
  · intro hx
    have hcl : IsClosed (convexHull ℝ (T : Set E)) :=
      (T.finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, c, hfx, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl hx
    refine ⟨(InnerProductSpace.toDual ℝ E).symm f, fun v hv => ?_⟩
    have := hfb v (subset_convexHull ℝ _ hv)
    rw [inner_sub_left, real_inner_comm ((InnerProductSpace.toDual ℝ E).symm f) v,
      real_inner_comm ((InnerProductSpace.toDual ℝ E).symm f) x,
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    linarith

private theorem cellSum_hemisphere [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] (n : ι → E)
    (x : E) (T : Finset E) (hT : ∀ v ∈ T, ∃ i, n i = v - x) :
    cellSum n (fun u => if ∀ v ∈ T, 0 < ⟪v - x, u⟫ then 1 else 0) =
      -(-1) ^ finrank ℝ E * (1 - (if x ∈ convexHull ℝ (T : Set E) then 1 else 0)) +
        (if T = ∅ then 1 else 0) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.notMem_empty, false_imp_iff, implies_true, ite_true, cellSum_one,
      Finset.coe_empty, convexHull_empty, Set.mem_empty_iff_false, ite_false]
    ring
  · have hA : ∀ a ∈ T.image (· - x), ∃ i, n i = a := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact hT v hv
    have key := cellSum_openHemispheres n (T.image (· - x)) (hne.image _) hA
    have hfun : (fun u : E => if ∀ v ∈ T, 0 < ⟪v - x, u⟫ then (1 : ℤ) else 0) =
        fun u => if ∀ a ∈ T.image (· - x), 0 < ⟪a, u⟫ then 1 else 0 := by
      funext u
      simp only [Finset.forall_mem_image]
    have hex : (∃ u : E, ∀ a ∈ T.image (· - x), 0 < ⟪a, u⟫) ↔
        x ∉ convexHull ℝ (T : Set E) := by
      rw [← exists_pos_iff_notMem_convexHull]
      simp only [Finset.forall_mem_image]
    rw [hfun, key]
    by_cases hx : x ∈ convexHull ℝ (T : Set E)
    · have : ¬ ∃ u : E, ∀ a ∈ T.image (· - x), 0 < ⟪a, u⟫ := fun h => hex.1 h hx
      simp only [this, hx, hne.ne_empty, ite_true, ite_false]
      ring
    · obtain ⟨u, hu⟩ := hex.2 hx
      obtain ⟨v, hv⟩ := hne
      have hu0 : u ≠ 0 := by
        rintro rfl
        have := hu (v - x) (Finset.mem_image_of_mem _ hv)
        simp at this
      have : Nontrivial E := ⟨⟨u, 0, hu0⟩⟩
      obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
      have hne' : T ≠ ∅ := Finset.ne_empty_of_mem hv
      simp only [hex.2 hx, hx, hne', hk, ite_true, ite_false]
      rw [Nat.add_sub_cancel]
      ring

private theorem indicator_expand (s : Finset E) (x u : E) :
    (if ∀ v ∈ s, height u v ≤ height u x then (1 : ℤ) else 0) =
      ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (if ∀ v ∈ T, 0 < ⟪v - x, u⟫ then 1 else 0) := by
  have h1 : (if ∀ v ∈ s, height u v ≤ height u x then (1 : ℤ) else 0) =
      ∏ v ∈ s, (1 - if 0 < ⟪v - x, u⟫ then (1 : ℤ) else 0) := by
    have : ∀ v ∈ s, (1 - if 0 < ⟪v - x, u⟫ then (1 : ℤ) else 0) =
        if ¬ 0 < ⟪v - x, u⟫ then 1 else 0 := fun v _ => by split_ifs <;> simp_all
    rw [Finset.prod_congr rfl this, Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, height_le_iff]
  have h2 : ∏ v ∈ s, (1 - if 0 < ⟪v - x, u⟫ then (1 : ℤ) else 0) =
      ∏ v ∈ s, (-(if 0 < ⟪v - x, u⟫ then (1 : ℤ) else 0) + 1) :=
    Finset.prod_congr rfl fun v _ => by ring
  rw [h1, h2, Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_neg, Finset.prod_const_one, mul_one, Finset.prod_ite_zero, Finset.prod_const_one]

private theorem eulerCurve_eq_sum {K : Geometry.SimplicialComplex ℝ E} {F : Finset (Finset E)}
    (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) (x u : E) :
    eulerCurve K u (height u x) = ∑ s ∈ F, (-1 : ℤ) ^ (s.card - 1) *
      ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (if ∀ v ∈ T, 0 < ⟪v - x, u⟫ then 1 else 0) := by
  have hfin : (complex K u (height u x)).faces.Finite :=
    F.finite_toSet.subset fun s hs => (hF s).2 ((mem_complex_iff K u _ s).1 hs).1
  rw [eulerCurve, eulerChar, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hset : hfin.toFinset = F.filter fun s => ∀ v ∈ s, height u v ≤ height u x := by
    ext s
    simp [Set.Finite.mem_toFinset, mem_complex_iff, hF]
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← indicator_expand]
  split_ifs <;> simp

private theorem eulerChar_eq_sum {K : Geometry.SimplicialComplex ℝ E} {F : Finset (Finset E)}
    (hF : ∀ s, s ∈ F ↔ s ∈ K.faces) :
    eulerChar K = ∑ s ∈ F, (-1 : ℤ) ^ (s.card - 1) := by
  have hfin : K.faces.Finite := F.finite_toSet.subset fun s hs => (hF s).2 hs
  rw [eulerChar, finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact Finset.sum_congr (by ext s; simp [hF]) fun _ _ => rfl

private theorem cellSum_face_term [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}
    {ι : Type*} [Finite ι] (n : ι → E) (x : E)
    (hn : ∀ v ∈ K.vertices, ∃ i, n i = v - x) {s : Finset E} (hs : s ∈ K.faces) :
    cellSum n (fun u => (-1 : ℤ) ^ (s.card - 1) *
        ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (if ∀ v ∈ T, 0 < ⟪v - x, u⟫ then 1 else 0)) =
      (-1) ^ (s.card - 1) *
        (1 + (-1) ^ finrank ℝ E * ((-1) ^ s.card * (if IsOpenFace s x then 1 else 0))) := by
  rw [cellSum_const_mul, cellSum_sum]
  congr 1
  have hT : ∀ T ∈ s.powerset, cellSum n (fun u => (-1 : ℤ) ^ T.card *
      (if ∀ v ∈ T, 0 < ⟪v - x, u⟫ then 1 else 0)) =
      (-1) ^ T.card * (-(-1) ^ finrank ℝ E *
        (1 - (if x ∈ convexHull ℝ (T : Set E) then 1 else 0)) + (if T = ∅ then 1 else 0)) := by
    intro T hTs
    rw [Finset.mem_powerset] at hTs
    rw [cellSum_const_mul, cellSum_hemisphere n x T fun v hv => hn v
      (K.down_closed hs (Finset.singleton_subset_iff.2 (hTs hv)) (Finset.singleton_nonempty _))]
  rw [Finset.sum_congr rfl hT]
  have hexp : ∀ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (-(-1) ^ finrank ℝ E *
        (1 - (if x ∈ convexHull ℝ (T : Set E) then 1 else 0)) + (if T = ∅ then 1 else 0)) =
      -(-1) ^ finrank ℝ E * (-1) ^ T.card +
        ((-1) ^ finrank ℝ E * ((-1) ^ T.card * (if x ∈ convexHull ℝ (T : Set E) then 1 else 0)) +
          (if T = ∅ then 1 else 0)) := by
    intro T hTs
    have : (-1 : ℤ) ^ T.card * (if T = ∅ then 1 else 0) = if T = ∅ then 1 else 0 := by
      split_ifs with h <;> simp [h]
    linear_combination this
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_powerset_hull hs,
    Finset.sum_powerset_neg_one_pow_card_of_nonempty (K.nonempty_of_mem_faces hs)]
  simp only [Finset.sum_ite_eq', Finset.mem_powerset, Finset.empty_subset, ite_true, mul_zero,
    zero_add]
  ring

/-- **Sign-cell Euler inversion.** For a geometric simplicial complex `K` with finitely many
vertices in a finite-dimensional real inner product space `E`, every probe point `x` and every
finite family of normals containing `v - x` for each vertex `v` of `K`, the weighted sign-cell sum
of the directional Euler curve at the probe height is
`χ(K) - (-1) ^ finrank ℝ E * 1_{|K|}(x)`. -/
theorem signCellEulerSum_eq [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite (Vertex K)] (x : E) {ι : Type*} [Finite ι] (n : ι → E)
    (hn : ∀ v ∈ K.vertices, ∃ i, n i = v - x) :
    signCellEulerSum K n x = eulerChar K - (-1) ^ finrank ℝ E * K.space.indicator 1 x := by
  have hK := faces_finite K
  have hF : ∀ s, s ∈ hK.toFinset ↔ s ∈ K.faces := fun s => hK.mem_toFinset
  have hfun : (fun u => eulerCurve K u (height u x)) = fun u => ∑ s ∈ hK.toFinset,
      (-1 : ℤ) ^ (s.card - 1) * ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card *
        (if ∀ v ∈ T, 0 < ⟪v - x, u⟫ then 1 else 0) :=
    funext fun u => eulerCurve_eq_sum hF x u
  have hterm : ∀ s ∈ hK.toFinset, cellSum n (fun u => (-1 : ℤ) ^ (s.card - 1) *
      ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (if ∀ v ∈ T, 0 < ⟪v - x, u⟫ then 1 else 0)) =
      (-1) ^ (s.card - 1) - (-1) ^ finrank ℝ E * (if IsOpenFace s x then 1 else 0) := by
    intro s hs
    rw [cellSum_face_term n x hn ((hF s).1 hs)]
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 (K.nonempty_of_mem_faces ((hF s).1 hs))).ne'
    have hsq : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rw [hk, Nat.add_sub_cancel]
    linear_combination (-(-1 : ℤ) ^ finrank ℝ E * (if IsOpenFace s x then 1 else 0)) * hsq
  rw [signCellEulerSum, hfun, cellSum_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_openFace hF, eulerChar_eq_sum hF]

end TDA.Topology.DirectionalLowerStar
