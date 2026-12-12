import Mathlib.Algebra.Field.ULift
import TDA.Topology.DirectionalBettiInversion
import TDA.Topology.RealizationEulerPoincare

/-!
# Support recovery from singular homology of geometric height sublevels

Let `K` be a geometric simplicial complex with finitely many vertices in a real inner product space
`E`, let `u : E` be a direction and `t : ℝ` a threshold. The geometric height
sublevel `(geometricSublevelFiltration u).obj t` is the space
`GeometricSublevel u t = {x : E // x ∈ K.space ∧ height u x ≤ t}` with the subspace topology,
where `height u x = ⟪u, x⟫`. Write `Hₙ(−; k)` for the singular homology
`((singularHomologyFunctor (ModuleCat k) n).obj (ModuleCat.of k k)).obj` with coefficients in a
division ring `k`; the singular homology API requires `k` to lie in the universe of `E`.

* `bijOn_image_val_faces_labelSubcomplex`: taking images under `Subtype.val` is a bijection from
  the faces of the label lower-star subcomplex `labelSubcomplex K u t`, a complex on `Vertex K`,
  onto the faces of the geometric lower-star subcomplex `complex K u t`; it preserves the number of
  vertices. Hence `finsum_faces_labelSubcomplex`: the alternating face count of
  `labelSubcomplex K u t` is `eulerCurve K u t`.
* Through the homology isomorphism `lowerStarHomologyComparison` and the singular Euler–Poincaré
  formula for `Realization (labelSubcomplex K u t)`: `Hₙ` of the geometric sublevel vanishes in
  every degree above `N` when every face of `complex K u t` has at most `N + 1` vertices
  (`isZero_singularHomology_geometricSublevel`), is finite-dimensional over `k`
  (`finiteDimensional_singularHomology_geometricSublevel`), and its dimensions have alternating sum
  `eulerCurve K u t` over the degrees `0, …, N` for every such `N`
  (`sum_finrank_singularHomology_geometricSublevel`). This last identity compares the alternating
  sum of singular Betti numbers with the alternating face count of `complex K u t`.
* `eulerCurve_eq_of_space_eq`: two complexes with finitely many vertices and equal supports have
  equal Euler curves at every direction and threshold.
* `space_eq_of_finrank_singularHomology_geometricSublevel_eq`: for `K` and `L` with finitely many
  vertices in a finite-dimensional real inner product space `E` with `0 < finrank ℝ E`, if the
  dimensions over `k` of `Hₙ(−; k)` of the geometric sublevels of `K` and of `L` agree for every
  unit vector `u`, every `t : ℝ` and every `n : ℕ`, then `K.space = L.space`.
  `space_eq_of_finrank_singularHomology_geometricSublevel_eq_of_le` gives equality of supports from
  rank equality through degree `N` when every face of either complex has at most `N + 1` vertices.
  `space_eq_of_singularHomology_geometricSublevelFiltration_iso` gives equality of supports from
  isomorphic singular homology functors `ℝ ⥤ ModuleCat k` of the geometric sublevel filtrations
  in every degree and every unit direction.
-/

set_option autoImplicit false

universe u

namespace TDA.Topology.DirectionalLowerStar

open CategoryTheory Limits AlgebraicTopology Module

variable {E : Type u}

section FaceCorrespondence

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The faces of the label lower-star subcomplex `labelSubcomplex K u t` (finsets of `Vertex K`)
correspond to the faces of the geometric lower-star subcomplex `complex K u t` (finsets of `E`)
by taking images under `Subtype.val`. The correspondence preserves the number of vertices, since
`Subtype.val` is injective. -/
theorem bijOn_image_val_faces_labelSubcomplex [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) (u : E) (t : ℝ) :
    Set.BijOn (Finset.image Subtype.val) (labelSubcomplex K u t).faces
      (complex K u t).faces := by
  classical
  have hmem : ∀ s : Finset (Vertex K), s ∈ (labelSubcomplex K u t).faces ↔
      s.image Subtype.val ∈ (complex K u t).faces := by
    intro s
    rw [mem_labelSubcomplex_iff, mem_complex_iff]
    refine and_congr ?_ ?_
    · unfold labelComplex
      simp only [Set.mem_ofPred_eq]
      convert Iff.rfl
    · simp only [Finset.forall_mem_image]
  refine ⟨fun s hs => (hmem s).1 hs, ?_, fun s hs => ?_⟩
  · intro a _ b _ hab
    exact Finset.image_injective Subtype.val_injective hab
  · have hv : ∀ v ∈ s, v ∈ K.vertices := fun v hv =>
      K.down_closed ((mem_complex_iff K u t s).1 hs).1 (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty _)
    have himage : (s.subtype (· ∈ K.vertices)).image Subtype.val = s := by
      have h := Finset.subtype_map_of_mem hv
      rw [Finset.map_eq_image] at h
      exact h
    exact ⟨s.subtype (· ∈ K.vertices), (hmem _).2 (himage.symm ▸ hs), himage⟩

end FaceCorrespondence

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The alternating face count `∑ᶠ s ∈ faces, (-1) ^ (s.card - 1)` of the label lower-star
subcomplex `labelSubcomplex K u t` is the directional Euler curve `eulerCurve K u t`, the same
count for the geometric lower-star subcomplex `complex K u t`. This includes thresholds at which
both complexes have no faces, where both counts are `0`. -/
theorem finsum_faces_labelSubcomplex (K : Geometry.SimplicialComplex ℝ E) (u : E) (t : ℝ) :
    ∑ᶠ s ∈ (labelSubcomplex K u t).faces, (-1 : ℤ) ^ (s.card - 1) = eulerCurve K u t := by
  classical
  rw [eulerCurve, eulerChar]
  exact finsum_mem_eq_of_bijOn _ (bijOn_image_val_faces_labelSubcomplex K u t) fun s _ => by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]

/-- A bound on the number of vertices of the faces of `complex K u t` bounds those of
`labelSubcomplex K u t`. -/
private theorem card_le_of_mem_labelSubcomplex {K : Geometry.SimplicialComplex ℝ E} {u : E}
    {t : ℝ} {N : ℕ} (hN : ∀ s ∈ (complex K u t).faces, s.card ≤ N + 1)
    {s : Finset (Vertex K)} (hs : s ∈ (labelSubcomplex K u t).faces) : s.card ≤ N + 1 := by
  classical
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  exact hN _ ((bijOn_image_val_faces_labelSubcomplex K u t).mapsTo hs)

variable {K : Geometry.SimplicialComplex ℝ E}

/-- The singular homology of the geometric sublevel is isomorphic to that of the realization of
the label lower-star subcomplex (`lowerStarHomologyComparison`). -/
private noncomputable def geometricSublevelHomologyIso [Finite (Vertex K)] {k : Type u} [Ring k]
    (M : ModuleCat.{u} k) (u : E) (t : ℝ) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj
        (TopCat.of (Realization (labelSubcomplex K u t))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj
        ((geometricSublevelFiltration (K := K) u).obj t) :=
  (lowerStarHomologyComparison (K := K) u M n).app t

/-- **Vanishing above the dimension.** Let `K` have finitely many vertices, `k` a ring in the
universe of `E` and `M` a `k`-module. If every face of the closed lower-star subcomplex
`complex K u t` has at most `N + 1` vertices, the singular homology with coefficients in `M` of
the geometric sublevel `{x ∈ K.space | height u x ≤ t}` vanishes in every degree `n > N`. -/
theorem isZero_singularHomology_geometricSublevel [Finite (Vertex K)] {k : Type u} [Ring k]
    (M : ModuleCat.{u} k) (u : E) (t : ℝ) (N : ℕ)
    (hN : ∀ s ∈ (complex K u t).faces, s.card ≤ N + 1) (n : ℕ) (hn : N < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj
      ((geometricSublevelFiltration (K := K) u).obj t)) :=
  (isZero_singularHomology_realization M (labelSubcomplex K u t) N
    (fun _ hs => card_le_of_mem_labelSubcomplex hN hs) n hn).of_iso
    (geometricSublevelHomologyIso M u t n).symm

/-- **Finiteness.** For `K` with finitely many vertices and a division ring `k` in the universe of
`E`, the singular homology with coefficients in `k` of the geometric sublevel
`{x ∈ K.space | height u x ≤ t}` is finite-dimensional over `k` in every degree. -/
theorem finiteDimensional_singularHomology_geometricSublevel [Finite (Vertex K)] (k : Type u)
    [DivisionRing k] (u : E) (t : ℝ) (n : ℕ) :
    FiniteDimensional k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k)).obj ((geometricSublevelFiltration (K := K) u).obj t)) := by
  have := finiteDimensional_singularHomology_realization k (labelSubcomplex K u t) n
  exact (geometricSublevelHomologyIso (ModuleCat.of k k) u t n).toLinearEquiv.finiteDimensional

/-- **Euler curve from singular homology of the geometric sublevels.** Let `K` have finitely many
vertices, let `k` be a division ring in the universe of `E`, and let `N` be such that every face
of the closed lower-star subcomplex `complex K u t` has at most `N + 1` vertices. The alternating
sum over the degrees `0, …, N` of the dimensions over `k` of the singular homology with
coefficients in `k` of the geometric sublevel `{x ∈ K.space | height u x ≤ t}` is
`eulerCurve K u t`.

The identity holds for every such `N`; any bound on the faces of `K` is one. It is an equality of
alternating sums only: it does not identify the singular Betti numbers of the geometric sublevel
with the simplicial Betti numbers of `complex K u t` degree by degree. -/
theorem sum_finrank_singularHomology_geometricSublevel [Finite (Vertex K)] (k : Type u)
    [DivisionRing k] (u : E) (t : ℝ) (N : ℕ)
    (hN : ∀ s ∈ (complex K u t).faces, s.card ≤ N + 1) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
        (finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
          (ModuleCat.of k k)).obj ((geometricSublevelFiltration (K := K) u).obj t)) : ℤ) =
      eulerCurve K u t := by
  rw [← finsum_faces_labelSubcomplex, ← sum_finrank_singularHomology_realization k
    (labelSubcomplex K u t) N fun _ hs => card_le_of_mem_labelSubcomplex hN hs]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [(geometricSublevelHomologyIso (ModuleCat.of k k) u t n).toLinearEquiv.finrank_eq]

/-- Two geometric simplicial complexes with finitely many vertices in the same real inner product
space and equal supports have equal directional Euler curve values at every direction and
threshold. -/
theorem eulerCurve_eq_of_space_eq (K L : Geometry.SimplicialComplex ℝ E)
    [Finite (Vertex K)] [Finite (Vertex L)] (hspace : K.space = L.space) (u : E) (t : ℝ) :
    eulerCurve K u t = eulerCurve L u t := by
  obtain ⟨N, hK, hL⟩ := exists_common_face_card_bound K L
  have hsub : (geometricSublevelFiltration (K := K) u).obj t =
      (geometricSublevelFiltration (K := L) u).obj t := by
    change TopCat.of {x : E // x ∈ K.space ∧ height u x ≤ t} =
      TopCat.of {x : E // x ∈ L.space ∧ height u x ≤ t}
    rw [hspace]
  rw [← sum_finrank_singularHomology_geometricSublevel (K := K) (ULift.{u} ℚ) u t N
      (fun s hs => hK s ((mem_complex_iff K u t s).mp hs).1),
    ← sum_finrank_singularHomology_geometricSublevel (K := L) (ULift.{u} ℚ) u t N
      (fun s hs => hL s ((mem_complex_iff L u t s).mp hs).1),
    hsub]

/-- **Support recovery from singular homology of the geometric sublevels.** Let `K` and `L` be
geometric simplicial complexes with finitely many vertices in a finite-dimensional real inner
product space `E` with `0 < finrank ℝ E`, and let `k` be a division ring (for instance a field) in
the universe of `E`, as the singular homology API requires. Suppose that for every unit vector
`u`, every threshold `t : ℝ` and every degree `n : ℕ`, the singular homology with coefficients in
`k` of the geometric sublevel `{x ∈ K.space | ⟪u, x⟫ ≤ t}` has the same dimension over `k` as that
of `{x ∈ L.space | ⟪u, x⟫ ≤ t}`. Then `K.space = L.space`.

The hypothesis gives equal directional Euler curves through
`sum_finrank_singularHomology_geometricSublevel`, with one degree bound for the faces of both
complexes, and `space_eq_of_eulerCurve_eq` applies. Only the alternating sums of the singular
Betti numbers enter; no degreewise identification with simplicial Betti numbers, no comparison
map and no statement about barcodes is involved. The hypothesis `0 < finrank ℝ E` cannot be
dropped: in the zero space there is no unit vector, so the hypothesis holds vacuously, while the
single point and the empty complex have different supports. -/
theorem space_eq_of_finrank_singularHomology_geometricSublevel_eq [FiniteDimensional ℝ E]
    (hE : 0 < finrank ℝ E) (K L : Geometry.SimplicialComplex ℝ E) [Finite (Vertex K)]
    [Finite (Vertex L)] (k : Type u) [DivisionRing k]
    (h : ∀ u : E, ‖u‖ = 1 → ∀ (t : ℝ) (n : ℕ),
      finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
          ((geometricSublevelFiltration (K := K) u).obj t)) =
        finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
          ((geometricSublevelFiltration (K := L) u).obj t))) :
    K.space = L.space := by
  classical
  refine space_eq_of_eulerCurve_eq hE K L fun u hu t => ?_
  obtain ⟨N, hNK, hNL⟩ := exists_common_face_card_bound K L
  rw [← sum_finrank_singularHomology_geometricSublevel k u t N
      (fun s hs => hNK s ((mem_complex_iff K u t s).1 hs).1),
    ← sum_finrank_singularHomology_geometricSublevel k u t N
      (fun s hs => hNL s ((mem_complex_iff L u t s).1 hs).1)]
  exact Finset.sum_congr rfl fun n _ => by rw [h u hu t n]

/-- Under the ambient space, vertex finiteness and coefficient hypotheses of
`space_eq_of_finrank_singularHomology_geometricSublevel_eq`, let every face of either complex
have at most `N + 1` vertices. Equality of the singular homology dimensions of their geometric
sublevels for every unit vector, every real threshold and every degree `n ≤ N` implies
`K.space = L.space`. -/
theorem space_eq_of_finrank_singularHomology_geometricSublevel_eq_of_le [FiniteDimensional ℝ E]
    (hE : 0 < finrank ℝ E) (K L : Geometry.SimplicialComplex ℝ E) [Finite (Vertex K)]
    [Finite (Vertex L)] (k : Type u) [DivisionRing k] (N : ℕ)
    (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) (hL : ∀ s ∈ L.faces, s.card ≤ N + 1)
    (h : ∀ u : E, ‖u‖ = 1 → ∀ (t : ℝ) (n : ℕ), n ≤ N →
      finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
          ((geometricSublevelFiltration (K := K) u).obj t)) =
        finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
          ((geometricSublevelFiltration (K := L) u).obj t))) :
    K.space = L.space := by
  refine space_eq_of_finrank_singularHomology_geometricSublevel_eq hE K L k ?_
  intro u hu t n
  by_cases hn : n ≤ N
  · exact h u hu t n hn
  · have zeroRank (J : Geometry.SimplicialComplex ℝ E) [Finite (Vertex J)]
        (hJ : ∀ s ∈ J.faces, s.card ≤ N + 1) :
        finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
          (ModuleCat.of k k)).obj ((geometricSublevelFiltration (K := J) u).obj t)) = 0 := by
      have hzero := isZero_singularHomology_geometricSublevel (K := J) (ModuleCat.of k k) u t N
        (fun s hs => hJ s ((mem_complex_iff J u t s).mp hs).1) n (lt_of_not_ge hn)
      have := ModuleCat.isZero_iff_subsingleton.mp hzero
      exact finrank_zero_of_subsingleton
    rw [zeroRank K hK, zeroRank L hL]

/-- **Support recovery from isomorphic singular homology of the geometric sublevel
filtrations.** Under the hypotheses of
`space_eq_of_finrank_singularHomology_geometricSublevel_eq` on `E`, `K`, `L` and `k`, suppose
that for every unit vector `u` and every degree `n : ℕ` the functors `ℝ ⥤ ModuleCat k` sending
`t` to the singular homology in degree `n` with coefficients in `k` of the geometric sublevel of
`K`, resp. `L`, are isomorphic. Then `K.space = L.space`. These functors are persistence modules
`TDA.Persistence.PModule k ℝ`; isomorphic functors have equal dimensions at every threshold. -/
theorem space_eq_of_singularHomology_geometricSublevelFiltration_iso [FiniteDimensional ℝ E]
    (hE : 0 < finrank ℝ E) (K L : Geometry.SimplicialComplex ℝ E) [Finite (Vertex K)]
    [Finite (Vertex L)] (k : Type u) [DivisionRing k]
    (h : ∀ u : E, ‖u‖ = 1 → ∀ n : ℕ,
      Nonempty ((geometricSublevelFiltration (K := K) u ⋙
          (singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)) ≅
        (geometricSublevelFiltration (K := L) u ⋙
          (singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)))) :
    K.space = L.space :=
  space_eq_of_finrank_singularHomology_geometricSublevel_eq hE K L k fun u hu t n =>
    ((h u hu n).some.app t).toLinearEquiv.finrank_eq

end TDA.Topology.DirectionalLowerStar
