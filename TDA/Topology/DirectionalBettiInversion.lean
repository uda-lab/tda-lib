import TDA.Simplicial.EulerPoincare
import TDA.Topology.DirectionalEulerInversion

/-!
# Support recovery from directional simplicial Betti numbers

For a finite geometric simplicial complex `L`, the Euler characteristic `eulerChar L` is the
alternating sum of the dimensions of the unreduced simplicial homology of its face complex
(`eulerChar_eq_sum_finrank_simplicialHomologyOrderFree`); the homology is
`simplicialHomologyOrderFree L.toPreAbstractSimplicialComplex k n` over a field `k`, the homology
of the ordered face chain complex with the vertex order chosen internally.

Let `K` and `L` be geometric simplicial complexes with finitely many vertices in a
finite-dimensional real inner product space `E` with `0 < finrank ℝ E`.

* `space_eq_of_eulerCurve_eq`: if the directional Euler curves `eulerCurve K u t` and
  `eulerCurve L u t` agree for every unit vector `u` and every threshold `t`, then
  `K.space = L.space`.
* `space_eq_of_finrank_simplicialHomologyOrderFree_eq`: if, for every unit vector `u`, every
  threshold `t : ℝ` and every degree `n : ℕ`, the closed lower-star subcomplexes `complex K u t`
  and `complex L u t` have unreduced simplicial homology of the same dimension over `k`, then
  `K.space = L.space`.

The Euler characteristics agree at a threshold above every vertex height of `K` and `L`. For a
probe point `x`, `signCellEulerSum_eq` applied to `K` and to `L` with the same family of normals,
the displacements `v - x` of the vertices of both complexes, recovers the indicators of the
supports (`space_indicator_eq`).
-/

set_option autoImplicit false

universe u v

namespace TDA.Topology.DirectionalLowerStar

open Module TDA.Simplicial TDA.Topology.SignCell

variable {E : Type u}

section Euler

variable [AddCommGroup E] [Module ℝ E]

/-- **Euler–Poincaré formula** for a geometric simplicial complex `L` with finitely many faces:
for a field `k` and a degree `N` such that every face of `L` has at most `N + 1` vertices,
`eulerChar L` is the alternating sum of the dimensions over `k` of the unreduced simplicial
homology of the face complex of `L` in degrees `0, …, N`. -/
theorem eulerChar_eq_sum_finrank_simplicialHomologyOrderFree
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces.Finite) (k : Type v) [Field k] (N : ℕ)
    (hN : ∀ s ∈ L.faces, s.card ≤ N + 1) :
    eulerChar L = ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
      (finrank k (simplicialHomologyOrderFree L.toPreAbstractSimplicialComplex k n) : ℤ) :=
  finsum_faces_eq_sum_finrank_simplicialHomologyOrderFree L.toPreAbstractSimplicialComplex k hL
    N hN

end Euler

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a threshold at or above the height of every vertex, the closed lower-star subcomplex is
the whole complex. -/
theorem complex_eq_self_of_forall_height_le (K : Geometry.SimplicialComplex ℝ E) {u : E} {t : ℝ}
    (h : ∀ v ∈ K.vertices, height u v ≤ t) : complex K u t = K := by
  refine Geometry.SimplicialComplex.ext (Set.ext fun s => ?_)
  rw [mem_complex_iff]
  exact ⟨fun hs => hs.1, fun hs => ⟨hs, fun v hv => h v
    (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _))⟩⟩

/-- **Recovered indicator.** For a geometric simplicial complex `K` with finitely many vertices in
a finite-dimensional real inner product space, a probe point `x` and a finite family of normals
containing `v - x` for every vertex `v` of `K`, the indicator of the support of `K` at `x` is
`(-1) ^ finrank ℝ E * (χ(K) - J_K(x))`, where `J_K(x) = signCellEulerSum K n x`. -/
theorem space_indicator_eq [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite (Vertex K)] (x : E) {ι : Type*} [Finite ι] (n : ι → E)
    (hn : ∀ v ∈ K.vertices, ∃ i, n i = v - x) :
    K.space.indicator 1 x = (-1) ^ finrank ℝ E * (eulerChar K - signCellEulerSum K n x) := by
  have hJ := signCellEulerSum_eq K x n hn
  have hs : ((-1 : ℤ) ^ finrank ℝ E) * (-1) ^ finrank ℝ E = 1 := by
    rw [← mul_pow]
    simp
  linear_combination (-1 : ℤ) ^ finrank ℝ E * hJ - K.space.indicator 1 x * hs

/-- The weighted sign-cell sum only evaluates its function at unit vectors. -/
private theorem cellSum_congr_of_norm_eq_one {ι : Type*} (n : ι → E) {f g : E → ℤ}
    (h : ∀ u : E, ‖u‖ = 1 → f u = g u) : cellSum n f = cellSum n g := by
  unfold cellSum
  exact finsum_congr fun σ => finsum_congr fun hσ => by rw [h _ (norm_cellPoint hσ)]

/-- **Support recovery from Euler curves.** Let `K` and `L` be geometric simplicial complexes with
finitely many vertices in a finite-dimensional real inner product space `E` with
`0 < finrank ℝ E`. If their directional Euler curves agree for every unit vector `u` and every
threshold `t`, then their supports are equal.

The hypothesis `0 < finrank ℝ E` provides a unit vector, which gives `χ(K) = χ(L)`. It cannot be
dropped: in the zero space there is no unit vector, so the hypothesis on the curves holds
vacuously, while the single point and the empty complex have different supports. -/
theorem space_eq_of_eulerCurve_eq [FiniteDimensional ℝ E] (hE : 0 < finrank ℝ E)
    (K L : Geometry.SimplicialComplex ℝ E) [Finite (Vertex K)] [Finite (Vertex L)]
    (h : ∀ u : E, ‖u‖ = 1 → ∀ t : ℝ, eulerCurve K u t = eulerCurve L u t) :
    K.space = L.space := by
  have : Nontrivial E := Module.finrank_pos_iff.1 hE
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq E zero_le_one
  -- The Euler characteristics agree at a threshold above every vertex height.
  have hχ : eulerChar K = eulerChar L := by
    have hfin : (K.vertices ∪ L.vertices).Finite :=
      (Set.toFinite K.vertices).union (Set.toFinite L.vertices)
    obtain ⟨t₀, ht₀⟩ := (hfin.image (height u₀)).bddAbove
    have hK : complex K u₀ t₀ = K := complex_eq_self_of_forall_height_le K fun v hv =>
      ht₀ (Set.mem_image_of_mem _ (Or.inl hv))
    have hL : complex L u₀ t₀ = L := complex_eq_self_of_forall_height_le L fun v hv =>
      ht₀ (Set.mem_image_of_mem _ (Or.inr hv))
    have := h u₀ hu₀ t₀
    rwa [eulerCurve, eulerCurve, hK, hL] at this
  ext x
  -- One family of normals for both complexes: the vertex displacements of `K` and of `L`.
  let n : Vertex K ⊕ Vertex L → E := Sum.elim (fun v => v.1 - x) (fun v => v.1 - x)
  have hIK := space_indicator_eq K x n fun v hv => ⟨Sum.inl ⟨v, hv⟩, rfl⟩
  have hIL := space_indicator_eq L x n fun v hv => ⟨Sum.inr ⟨v, hv⟩, rfl⟩
  have hJ : signCellEulerSum K n x = signCellEulerSum L n x :=
    cellSum_congr_of_norm_eq_one n fun u hu => h u hu _
  have hI : K.space.indicator (1 : E → ℤ) x = L.space.indicator 1 x := by
    rw [hIK, hIL, hχ, hJ]
  constructor
  · intro hxK
    by_contra hxL
    rw [Set.indicator_of_mem hxK, Set.indicator_of_notMem hxL] at hI
    exact one_ne_zero hI
  · intro hxL
    by_contra hxK
    rw [Set.indicator_of_mem hxL, Set.indicator_of_notMem hxK] at hI
    exact zero_ne_one hI

/-- **Support recovery from directional simplicial Betti numbers.** Let `K` and `L` be geometric
simplicial complexes with finitely many vertices in a finite-dimensional real inner product space
`E` with `0 < finrank ℝ E`, and let `k` be a field. Suppose that for every unit vector `u`, every
threshold `t : ℝ` and every degree `n : ℕ`, the unreduced simplicial homology over `k` of the
closed lower-star subcomplexes `complex K u t` and `complex L u t` has the same dimension. Then
`K.space = L.space`.

The homology is `simplicialHomologyOrderFree` of the face complex, the homology of the ordered
face chain complex with the vertex order chosen internally; degree `0` is included. By the
Euler–Poincaré formula the hypothesis gives equal directional Euler curves, and
`space_eq_of_eulerCurve_eq` applies. The hypothesis `0 < finrank ℝ E` cannot be dropped, for the
reason stated there. -/
theorem space_eq_of_finrank_simplicialHomologyOrderFree_eq [FiniteDimensional ℝ E]
    (hE : 0 < finrank ℝ E) (K L : Geometry.SimplicialComplex ℝ E) [Finite (Vertex K)]
    [Finite (Vertex L)] (k : Type v) [Field k]
    (h : ∀ u : E, ‖u‖ = 1 → ∀ (t : ℝ) (n : ℕ),
      finrank k (simplicialHomologyOrderFree (complex K u t).toPreAbstractSimplicialComplex k n) =
        finrank k (simplicialHomologyOrderFree (complex L u t).toPreAbstractSimplicialComplex k n)) :
    K.space = L.space := by
  classical
  refine space_eq_of_eulerCurve_eq hE K L fun u hu t => ?_
  have hKf := faces_finite K
  have hLf := faces_finite L
  -- A degree bound for the faces of both complexes.
  let N := (hKf.toFinset ∪ hLf.toFinset).sup Finset.card
  have hNK : ∀ s ∈ K.faces, s.card ≤ N + 1 := fun s hs =>
    (Finset.le_sup (f := Finset.card) (Finset.mem_union_left _ (hKf.mem_toFinset.2 hs))).trans
      (Nat.le_succ _)
  have hNL : ∀ s ∈ L.faces, s.card ≤ N + 1 := fun s hs =>
    (Finset.le_sup (f := Finset.card) (Finset.mem_union_right _ (hLf.mem_toFinset.2 hs))).trans
      (Nat.le_succ _)
  have hsubK : (complex K u t).faces ⊆ K.faces := fun s hs => ((mem_complex_iff K u t s).1 hs).1
  have hsubL : (complex L u t).faces ⊆ L.faces := fun s hs => ((mem_complex_iff L u t s).1 hs).1
  rw [eulerCurve, eulerCurve,
    eulerChar_eq_sum_finrank_simplicialHomologyOrderFree (complex K u t) (hKf.subset hsubK) k N
      fun s hs => hNK s (hsubK hs),
    eulerChar_eq_sum_finrank_simplicialHomologyOrderFree (complex L u t) (hLf.subset hsubL) k N
      fun s hs => hNL s (hsubL hs)]
  exact Finset.sum_congr rfl fun n _ => by rw [h u hu t n]

end TDA.Topology.DirectionalLowerStar
