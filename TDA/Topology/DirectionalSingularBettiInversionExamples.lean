import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import TDA.Topology.DirectionalSingularBettiInversion
import TDA.Topology.DirectionalBettiInversionExamples

/-!
# Fixtures for support recovery from singular homology of geometric sublevels

The square fixtures use `unitSquareACComplex` and `unitSquareBDComplex`, the triangulations of
the filled unit square across opposite diagonals, and `unitSquareBoundary`, its boundary.
Their coefficients lie in a division ring `k : Type`.

* The two triangulations have the same support (`unitSquare_space_eq`), hence the same geometric
  sublevel at every direction and threshold, and singular homology of the same dimension in every
  degree (`unitSquare_geometricSublevel_eq`, `unitSquare_finrank_singularHomology_eq`): they satisfy
  the hypothesis of `space_eq_of_finrank_singularHomology_geometricSublevel_eq`, although their
  closed lower-star subcomplexes differ in the unit diagonal direction at the height of the
  midpoint (`unitSquare_lowerStar_ne_at_midpoint`). This fixture is read off from the equality of
  supports, not computed from homology.
* Clients of the Euler-curve identity `sum_finrank_singularHomology_geometricSublevel`: in the unit
  direction `xDirection` of the first coordinate at threshold `1`, every corner lies in the
  sublevel, and the alternating sum of the dimensions of the singular homology of the geometric
  sublevel over the degrees `0, 1, 2` is `1` for the filled square and `0` for its boundary
  (`unitSquare_sum_finrank_singularHomology_geometricSublevel`). The Euler curves are evaluated from
  the faces at that threshold, so these fixtures test the identity and do not use the inversion.
  Hence the dimensions differ in some degree (`unitSquare_finrank_singularHomology_ne_boundary`),
  so the filled square and its boundary are distinguished by the input of the main theorem.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicTopology Module
open TDA.Topology.DirectionalLowerStar TDA.Topology.DirectionalLowerStarExamples
open TDA.Topology.DirectionalEulerInversionExamples TDA.Topology.DirectionalBettiInversionExamples
open TDA.Filtration.RationalAlpha

namespace TDA.Topology.DirectionalSingularBettiInversionExamples

/-! ### The two diagonal triangulations of the filled square -/

/-- The two triangulations of the filled square have the same geometric sublevel in every
direction `u` at every threshold `t`. -/
theorem unitSquare_geometricSublevel_eq (u : Plane) (t : ℝ) :
    (geometricSublevelFiltration (K := unitSquareACComplex) u).obj t =
      (geometricSublevelFiltration (K := unitSquareBDComplex) u).obj t := by
  change TopCat.of {x : Plane // x ∈ unitSquareACComplex.space ∧ height u x ≤ t} =
    TopCat.of {x : Plane // x ∈ unitSquareBDComplex.space ∧ height u x ≤ t}
  rw [unitSquare_space_eq]

/-- The two triangulations of the filled square satisfy the hypothesis of
`space_eq_of_finrank_singularHomology_geometricSublevel_eq`: for every direction `u`, threshold
`t` and degree `n`, the singular homology over `k` of their geometric sublevels has the same
dimension. -/
theorem unitSquare_finrank_singularHomology_eq (k : Type) [DivisionRing k] (u : Plane) (t : ℝ)
    (n : ℕ) :
    finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        ((geometricSublevelFiltration (K := unitSquareACComplex) u).obj t)) =
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        ((geometricSublevelFiltration (K := unitSquareBDComplex) u).obj t)) := by
  rw [unitSquare_geometricSublevel_eq]

/-- The main theorem applies to the two triangulations of the filled square. -/
example (k : Type) [DivisionRing k] : unitSquareACComplex.space = unitSquareBDComplex.space := by
  have := unitSquare_vertices_finite.1
  have := unitSquare_vertices_finite.2
  exact space_eq_of_finrank_singularHomology_geometricSublevel_eq
    (by rw [finrank_euclideanSpace_fin]; norm_num) _ _ k fun u _ t n =>
      unitSquare_finrank_singularHomology_eq k u t n

/-! ### The filled square and its boundary -/

/-- The unit vector of the first coordinate of the plane. -/
noncomputable def xDirection : Plane := EuclideanSpace.single 0 1

/-- `xDirection` is a unit vector. -/
theorem norm_xDirection : ‖xDirection‖ = 1 := by
  simp [xDirection]

/-- Every corner of the square has height at most `1` in direction `xDirection`. -/
private theorem height_xDirection_corner_le (j : Fin 4) :
    height xDirection (unitSquareVertex j) ≤ 1 := by
  rw [height, xDirection, EuclideanSpace.inner_single_left]
  fin_cases j <;>
    norm_num [unitSquareVertex, unitSquareSite, castPoint_apply_zero]

/-- Every face of a closed lower-star subcomplex of a complex in the plane has at most three
vertices. -/
private theorem card_le_three_of_mem_faces {K : Geometry.SimplicialComplex ℝ Plane} {u : Plane}
    {t : ℝ} {s : Finset Plane} (hs : s ∈ (complex K u t).faces) : s.card ≤ 2 + 1 := by
  have hind := K.indep ((mem_complex_iff K u t s).1 hs).1
  have := hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [finrank_euclideanSpace_fin, Fintype.card_coe] at this
  exact this

/-- **Client of the Euler-curve identity.** In direction `xDirection` at threshold `1`, the
alternating sum over the degrees `0, 1, 2` of the dimensions over `k` of the singular homology of
the geometric sublevel is `1` for the filled square `unitSquareACComplex` and `0` for its
boundary `unitSquareBoundary`. -/
theorem unitSquare_sum_finrank_singularHomology_geometricSublevel (k : Type) [DivisionRing k] :
    ∑ n ∈ Finset.range 3, (-1 : ℤ) ^ n *
        (finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
          ((geometricSublevelFiltration (K := unitSquareACComplex) xDirection).obj 1)) : ℤ) = 1 ∧
      ∑ n ∈ Finset.range 3, (-1 : ℤ) ^ n *
        (finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
          ((geometricSublevelFiltration (K := unitSquareBoundary) xDirection).obj 1)) : ℤ) =
        0 := by
  have := unitSquare_vertices_finite.1
  have := unitSquareBoundary_vertices_finite
  refine ⟨?_, ?_⟩
  · rw [sum_finrank_singularHomology_geometricSublevel k xDirection 1 2
      fun _ hs => card_le_three_of_mem_faces hs]
    exact unitSquareAC_eulerCurve_of_forall_height_le height_xDirection_corner_le
  · rw [sum_finrank_singularHomology_geometricSublevel k xDirection 1 2
      fun _ hs => card_le_three_of_mem_faces hs]
    exact unitSquareBoundary_eulerCurve_of_forall_height_le height_xDirection_corner_le

/-- The filled square and its boundary are distinguished by the input of
`space_eq_of_finrank_singularHomology_geometricSublevel_eq`: in direction `xDirection` at threshold
`1`, the singular homology over `k` of their geometric sublevels has different dimensions in some
degree. -/
theorem unitSquare_finrank_singularHomology_ne_boundary (k : Type) [DivisionRing k] :
    ∃ n : ℕ,
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
          ((geometricSublevelFiltration (K := unitSquareACComplex) xDirection).obj 1)) ≠
        finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
          ((geometricSublevelFiltration (K := unitSquareBoundary) xDirection).obj 1)) := by
  by_contra! h
  obtain ⟨hAC, hB⟩ := unitSquare_sum_finrank_singularHomology_geometricSublevel k
  simp only [h] at hAC
  rw [hAC] at hB
  exact one_ne_zero hB

/-! ### An edge and its subdivision on the real line -/

section
open TDA.Simplicial
open scoped Classical

private noncomputable def edge (a b : ℝ) (hab : a < b) : Geometry.SimplicialComplex ℝ ℝ := by
  let faces : PreAbstractSimplicialComplex ℝ :=
    { faces := {s | s ⊆ {a, b} ∧ s.Nonempty}
      isRelLowerSet_faces := fun _ hs => ⟨hs.2, fun _ ht hne => ⟨ht.trans hs.1, hne⟩⟩ }
  refine Geometry.SimplicialComplex.ofAffineIndependent faces
    ((affineIndepOn_of_ne ℝ hab.ne).mono ?_)
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
  simpa only [Finset.coe_insert, Finset.coe_singleton] using Finset.coe_subset.mpr hs.1 hxs

private theorem mem_edge_faces {a b : ℝ} (hab : a < b) (s : Finset ℝ) :
    s ∈ (edge a b hab).faces ↔ s ⊆ {a, b} ∧ s.Nonempty :=
  Iff.rfl

private theorem edge_space {a b : ℝ} (hab : a < b) : (edge a b hab).space = Set.Icc a b := by
  have hpair : ({a, b} : Finset ℝ) ∈ (edge a b hab).faces :=
    (mem_edge_faces hab _).mpr ⟨Finset.Subset.rfl, by simp⟩
  have hhull : convexHull ℝ ({a, b} : Finset ℝ) = Set.Icc a b := by
    simp [convexHull_pair, segment_eq_Icc hab.le]
  rw [← hhull]
  refine Set.Subset.antisymm (fun x hx => ?_) ((edge a b hab).convexHull_subset_space hpair)
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact convexHull_mono (Finset.coe_subset.mpr ((mem_edge_faces hab s).mp hs).1) hx

private theorem edge_vertex {a b : ℝ} (hab : a < b) {x : ℝ} :
    x ∈ (edge a b hab).vertices ↔ x ∈ ({a, b} : Finset ℝ) := by
  rw [Geometry.SimplicialComplex.mem_vertices, mem_edge_faces]
  simp

private noncomputable def subdivided (a b c : ℝ) (hab : a < b) (hbc : b < c) :
    Geometry.SimplicialComplex ℝ ℝ := by
  let left := edge a b hab
  let right := edge b c hbc
  have cross {s t : Finset ℝ} (hs : s ∈ left.faces) (ht : t ∈ right.faces) :
      convexHull ℝ (s : Set ℝ) ∩ convexHull ℝ (t : Set ℝ) ⊆
        convexHull ℝ (s ∩ t : Set ℝ) := by
    rintro x ⟨hxs, hxt⟩
    have hx : x ∈ Set.Icc a b ∩ Set.Icc b c :=
      ⟨edge_space hab ▸ left.convexHull_subset_space hs hxs,
        edge_space hbc ▸ right.convexHull_subset_space ht hxt⟩
    rw [Set.Icc_inter_Icc_eq_singleton hab.le hbc.le, Set.mem_singleton_iff] at hx
    subst x
    have hbl : b ∈ left.vertices := (edge_vertex hab).mpr (by simp)
    have hbr : b ∈ right.vertices := (edge_vertex hbc).mpr (by simp)
    exact subset_convexHull ℝ _
      ⟨(left.vertex_mem_convexHull_iff hbl hs).mp hxs,
        (right.vertex_mem_convexHull_iff hbr ht).mp hxt⟩
  exact {
    faces := left.faces ∪ right.faces
    indep := fun hs => hs.elim left.indep right.indep
    isRelLowerSet_faces := fun _ hs =>
      hs.elim (fun h => ⟨left.nonempty_of_mem_faces h,
        fun _ ht hne => Or.inl (left.down_closed h ht hne)⟩)
        (fun h => ⟨right.nonempty_of_mem_faces h,
        fun _ ht hne => Or.inr (right.down_closed h ht hne)⟩)
    inter_subset_convexHull := fun {s t} hs ht =>
      hs.elim (fun h => ht.elim (left.inter_subset_convexHull h) (cross h))
        (fun h => ht.elim (fun h' x hx => by
          rw [Set.inter_comm (s : Set ℝ) (t : Set ℝ)]
          exact cross h' h ⟨hx.2, hx.1⟩)
          (right.inter_subset_convexHull h)) }

private theorem subdivided_space {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (subdivided a b c hab hbc).space = Set.Icc a c := by
  rw [← Set.Icc_union_Icc_eq_Icc hab.le hbc.le, ← edge_space hab, ← edge_space hbc]
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, Set.mem_union]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact hs.elim (fun h => Or.inl ⟨s, h, hx⟩) (fun h => Or.inr ⟨s, h, hx⟩)
  · rintro (⟨s, hs, hx⟩ | ⟨s, hs, hx⟩)
    · exact ⟨s, Or.inl hs, hx⟩
    · exact ⟨s, Or.inr hs, hx⟩

private instance edge_finite {a b : ℝ} (hab : a < b) : Finite (Vertex (edge a b hab)) :=
  (({a, b} : Finset ℝ).finite_toSet.subset fun _ hx => (edge_vertex hab).mp hx).to_subtype

private noncomputable abbrev coarseEdge := edge 0 2 (by norm_num)
private noncomputable abbrev dividedEdge := subdivided 0 1 2 (by norm_num) (by norm_num)

private instance : Finite (Vertex dividedEdge) :=
  (Set.Finite.union (Set.toFinite (edge 0 1 (by norm_num)).vertices)
    (Set.toFinite (edge 1 2 (by norm_num)).vertices)).to_subtype

private theorem coarseEdge_space_eq_dividedEdge :
    coarseEdge.space = dividedEdge.space := by
  change (edge 0 2 _).space = (subdivided 0 1 2 _ _).space
  rw [edge_space, subdivided_space]

example (u t : ℝ) : eulerCurve coarseEdge u t = eulerCurve dividedEdge u t :=
  eulerCurve_eq_of_space_eq coarseEdge dividedEdge coarseEdge_space_eq_dividedEdge u t

example : coarseEdge ≠ dividedEdge ∧
    eulerCurve coarseEdge 1 (height (1 : ℝ) 1) =
      eulerCurve dividedEdge 1 (height (1 : ℝ) 1) := by
  refine ⟨?_, eulerCurve_eq_of_space_eq coarseEdge dividedEdge
    coarseEdge_space_eq_dividedEdge 1 (height (1 : ℝ) 1)⟩
  intro h
  have hm : (1 : ℝ) ∈ dividedEdge.vertices :=
    Or.inl ((edge_vertex (show (0 : ℝ) < 1 by norm_num)).mpr (by simp))
  rw [← h] at hm
  change (1 : ℝ) ∈ (edge 0 2 _).vertices at hm
  have hm' := (edge_vertex _).mp hm
  norm_num at hm'

/-! ### Bounded Betti ranks distinguish translated edges -/

private noncomputable abbrev firstEdge := edge 0 1 (by norm_num)
private noncomputable abbrev secondEdge := edge 1 2 (by norm_num)

private theorem edge_card_le_two {a b : ℝ} (hab : a < b) (s : Finset ℝ)
    (hs : s ∈ (edge a b hab).faces) : s.card ≤ 1 + 1 :=
  (Finset.card_le_card ((mem_edge_faces hab s).mp hs).1).trans (Finset.card_insert_le _ _)

private noncomputable abbrev edgeBetti (K : Geometry.SimplicialComplex ℝ ℝ) (u t : ℝ)
    (n : ℕ) : ℕ :=
  finrank ℚ (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
    ((geometricSublevelFiltration (K := K) u).obj t))

example : ∃ u : ℝ, ‖u‖ = 1 ∧ ∃ (t : ℝ) (n : ℕ), n ≤ 1 ∧
    edgeBetti firstEdge u t n ≠ edgeBetti secondEdge u t n := by
  by_contra! h
  have hspace := space_eq_of_finrank_singularHomology_geometricSublevel_eq_of_le
    (by simp) firstEdge secondEdge ℚ 1 (edge_card_le_two _) (edge_card_le_two _) h
  change (edge 0 1 _).space = (edge 1 2 _).space at hspace
  rw [edge_space, edge_space] at hspace
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [hspace] at hzero
  norm_num at hzero

end

end TDA.Topology.DirectionalSingularBettiInversionExamples
