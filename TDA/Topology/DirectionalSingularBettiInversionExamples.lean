import TDA.Topology.DirectionalSingularBettiInversion
import TDA.Topology.DirectionalBettiInversionExamples

/-!
# Fixtures for support recovery from singular homology of geometric sublevels

All fixtures use the triangulations `unitSquareACComplex` and `unitSquareBDComplex` of the filled
unit square across opposite diagonals and its boundary `unitSquareBoundary`, with coefficients in
a division ring `k : Type`.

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

end TDA.Topology.DirectionalSingularBettiInversionExamples
