import TDA.Filtration.RationalAlpha.TriangulationAssemblyExamples
import TDA.Topology.DirectionalLowerStar

set_option autoImplicit false

open Set
open CategoryTheory AlgebraicTopology
open scoped Matrix
open TDA.Filtration.RationalAlpha
open TDA.Filtration.RationalAlpha.SignedBoundary
open TDA.Filtration.RationalAlpha.SignedBoundaryExamples
open TDA.Filtration.RationalAlpha.TriangleIncidence
open TDA.Filtration.RationalAlpha.TriangulationAssembly
open TDA.Topology.DirectionalLowerStar hiding labelComplex

namespace TDA.Topology.DirectionalLowerStarExamples

/-- The unit-square corners in cyclic order `A, B, C, D`. -/
def unitSquareSite : Fin 4 → Point := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The four unit-square corners embedded in the Euclidean plane. -/
abbrev unitSquareVertex (j : Fin 4) : Plane := castPoint (unitSquareSite j)

/-- The two triangles along the diagonal from `(1,0)` to `(0,1)`, in corner labels. -/
def unitSquareBDTriangles : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 3], bcd]

private theorem site_inj : Function.Injective unitSquareSite := by
  change ∀ a b : Fin 4, unitSquareSite a = unitSquareSite b → a = b
  decide +kernel

/-- The four corner labels give distinct vertices in the plane. -/
theorem unitSquareVertex_injective : Function.Injective unitSquareVertex :=
  castPoint_injective.comp site_inj

private theorem checked : cornerHullCheck unitSquareSite cycle = true := by
  decide +kernel

private theorem contained (j : Fin 4) :
    unitSquareVertex j ∈ siteHull unitSquareSite cycle :=
  subset_convexHull ℝ _ ⟨j, rfl⟩

private theorem generalPos : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    orient (unitSquareSite a) (unitSquareSite b) (unitSquareSite c) ≠ 0 := by
  decide +kernel

private abbrev CCW (T : Fin 2 → Fin 3 → Fin 4) :=
  ∀ i, 0 < orient (unitSquareSite (T i 0))
    (unitSquareSite (T i 1)) (unitSquareSite (T i 2))

private theorem ccwAC : CCW good := by decide +kernel

private theorem ccwBD : CCW unitSquareBDTriangles := by decide +kernel

private theorem bd_boundary : suppliedBoundary unitSquareBDTriangles = hullBoundary cycle := by
  have hc : ∀ e : Label × Label,
      listCoeff (suppliedEdges unitSquareBDTriangles) e = listCoeff (hullEdges cycle) e := by
    decide +kernel
  ext e
  rw [supplied_boundary_coeff, hull_boundary_coeff]
  exact hc e

private noncomputable def assembled (T : Fin 2 → Fin 3 → Fin 4) (ccw : CCW T)
    (hb : suppliedBoundary T = hullBoundary cycle) : Geometry.SimplicialComplex ℝ Plane :=
  certifiedComplex unitSquareSite site_inj cycle
    (show Function.Injective cycle from Function.injective_id) T
    (cornerHullCheck_sound unitSquareSite cycle checked).1 contained ccw generalPos hb

/-- The unit square triangulated along the diagonal from `(0,0)` to `(1,1)`. -/
noncomputable abbrev unitSquareACComplex := assembled good ccwAC good_boundary

/-- The unit square triangulated along the diagonal from `(1,0)` to `(0,1)`. -/
noncomputable abbrev unitSquareBDComplex := assembled unitSquareBDTriangles ccwBD bd_boundary

private theorem assembled_faces (T : Fin 2 → Fin 3 → Fin 4)
    (ccw : CCW T) (hb : suppliedBoundary T = hullBoundary cycle) :
    (assembled T ccw hb).faces =
      ((faceFinset T).image (pointVertices unitSquareSite) : Set (Finset Plane)) := by
  unfold assembled certifiedComplex
  exact geometric_faces_finite unitSquareSite site_inj T ccw _

/-- The AC and BD triangulations of the square have the images of their labelled faces
as their geometric faces. -/
theorem unitSquare_faces :
    unitSquareACComplex.faces =
        ((faceFinset good).image (pointVertices unitSquareSite) : Set (Finset Plane)) ∧
      unitSquareBDComplex.faces =
        ((faceFinset unitSquareBDTriangles).image
          (pointVertices unitSquareSite) : Set (Finset Plane)) :=
  ⟨assembled_faces good ccwAC good_boundary,
    assembled_faces unitSquareBDTriangles ccwBD bd_boundary⟩

private theorem assembled_vertices_finite (T : Fin 2 → Fin 3 → Fin 4)
    (ccw : CCW T) (hb : suppliedBoundary T = hullBoundary cycle) :
    Finite (Vertex (assembled T ccw hb)) := by
  have hfaces : Set.Finite (assembled T ccw hb).faces := by
    rw [assembled_faces]
    exact Finset.finite_toSet _
  exact (hfaces.preimage Finset.singleton_injective.injOn).to_subtype

/-- Both unit-square triangulations have finite vertex sets for the homology examples. -/
theorem unitSquare_vertices_finite :
    Finite (Vertex unitSquareACComplex) ∧ Finite (Vertex unitSquareBDComplex) := by
  exact ⟨assembled_vertices_finite good ccwAC good_boundary,
    assembled_vertices_finite unitSquareBDTriangles ccwBD bd_boundary⟩

/-- The common geometric sublevel at height `x + y ≤ 1`. -/
abbrev unitSquareSublevelTriangle : Set Plane :=
  convexHull ℝ ({unitSquareVertex 0, unitSquareVertex 1, unitSquareVertex 3} : Set Plane)

private theorem space_eq (T : Fin 2 → Fin 3 → Fin 4) (ccw : CCW T)
    (hb : suppliedBoundary T = hullBoundary cycle) :
    (assembled T ccw hb).space = siteHull unitSquareSite cycle :=
  certified_space_eq_siteHull unitSquareSite site_inj cycle (fun _ _ h => h) T
    (cornerHullCheck_sound unitSquareSite cycle checked).1 contained ccw generalPos hb

private theorem height_xy (x : Plane) :
    height (unitSquareVertex 2) x = x 0 + x 1 := by
  rw [height, PiLp.inner_apply, Fin.sum_univ_two]
  change x 0 * (starRingEnd ℝ) (unitSquareVertex 2 0) +
    x 1 * (starRingEnd ℝ) (unitSquareVertex 2 1) = _
  norm_num [unitSquareVertex, castPoint_apply_zero, castPoint_apply_one, unitSquareSite]

private theorem low_site (j : Fin 4) :
    height (unitSquareVertex 2) (unitSquareVertex j) ≤ 1 ↔ j ≠ 2 := by
  rw [height_xy]
  fin_cases j <;>
    norm_num [unitSquareVertex, unitSquareSite, castPoint_apply_zero, castPoint_apply_one]

private theorem filled_iff (x : Plane) : x ∈ unitSquareSublevelTriangle ↔
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  have hccw : 0 < edgeSide (unitSquareVertex 0, unitSquareVertex 1)
      (unitSquareVertex 3) := by
    norm_num [edgeSide, unitSquareVertex, castPoint_apply_zero, castPoint_apply_one,
      unitSquareSite]
  rw [unitSquareSublevelTriangle, triangle_mem_iff _ _ _ _ hccw]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  norm_num [triangleEdges, edgeSide, unitSquareVertex, castPoint_apply_zero,
    castPoint_apply_one, unitSquareSite]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

private theorem geo (T : Fin 2 → Fin 3 → Fin 4) (ccw : CCW T)
    (hb : suppliedBoundary T = hullBoundary cycle) :
    {x : Plane | x ∈ (assembled T ccw hb).space ∧
      height (unitSquareVertex 2) x ≤ 1} = unitSquareSublevelTriangle := by
  ext x
  change (x ∈ (assembled T ccw hb).space ∧ height (unitSquareVertex 2) x ≤ 1) ↔
    x ∈ unitSquareSublevelTriangle
  rw [space_eq T ccw hb, height_xy]
  constructor
  · rintro ⟨hx, hxy⟩
    have hc := (cornerHullCheck_sound unitSquareSite cycle checked).1
    have hy := hc.left 0 x hx
    have hx' := hc.left 3 x hx
    change 0 ≤ edgeSide (unitSquareVertex 0, unitSquareVertex 1) x at hy
    change 0 ≤ edgeSide (unitSquareVertex 3, unitSquareVertex 0) x at hx'
    norm_num [edgeSide, unitSquareVertex, castPoint_apply_zero, castPoint_apply_one,
      unitSquareSite] at hx' hy
    exact (filled_iff x).2
      ⟨by linarith, by linarith, hxy⟩
  · intro hx
    refine ⟨?_, ((filled_iff x).1 hx).2.2⟩
    apply convexHull_min _ (convex_convexHull ℝ _) hx
    intro v hv
    rcases hv with h | h | h
    · exact h ▸ contained 0
    · exact h ▸ contained 1
    · exact (Set.mem_singleton_iff.mp h) ▸ contained 3

private abbrev clipped (T : Fin 2 → Fin 3 → Fin 4) (i : Fin 2) :=
  (labelVertices (T i)).erase 2

private noncomputable abbrev pts (l : Finset (Fin 4)) := pointVertices unitSquareSite l

private noncomputable abbrev low (T : Fin 2 → Fin 3 → Fin 4) (ccw : CCW T)
    (hb : suppliedBoundary T = hullBoundary cycle) :=
  complex (assembled T ccw hb) (unitSquareVertex 2) 1

private theorem low_faces (T : Fin 2 → Fin 3 → Fin 4) (ccw : CCW T)
    (hb : suppliedBoundary T = hullBoundary cycle) (s : Finset Plane) :
    s ∈ (low T ccw hb).faces ↔ s.Nonempty ∧ ∃ i, s ⊆ pts (clipped T i) := by
  classical
  rw [low, mem_complex_iff]
  constructor
  · rintro ⟨⟨l, ⟨hn, i, hsub⟩, rfl⟩, hheight⟩
    refine ⟨hn.image _, i, Finset.image_subset_image ?_⟩
    intro a ha
    apply Finset.mem_erase.mpr
    refine ⟨(low_site a).mp ?_, hsub ha⟩
    exact hheight _ (Finset.mem_image_of_mem _ ha)
  · rintro ⟨hn, i, hs⟩
    have hf : pts (labelVertices (T i)) ∈ (assembled T ccw hb).faces :=
      ⟨labelVertices (T i),
        ⟨⟨T i 0, mem_labelVertices.mpr ⟨0, rfl⟩⟩, i, Finset.Subset.rfl⟩, rfl⟩
    refine ⟨(assembled T ccw hb).down_closed hf
      (hs.trans (Finset.image_subset_image (Finset.erase_subset _ _))) hn, ?_⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hs hx)
    exact (low_site a).mpr (Finset.mem_erase.mp ha).1

private theorem clipsAC : clipped good 0 = {0, 1} ∧ clipped good 1 = {0, 3} :=
  by decide +kernel

private theorem clipsBD :
    clipped unitSquareBDTriangles 0 = {0, 1, 3} ∧ clipped unitSquareBDTriangles 1 = {1, 3} :=
  by decide +kernel

private theorem ac_faces (s : Finset Plane) :
    s ∈ (complex unitSquareACComplex (unitSquareVertex 2) 1).faces ↔
      s.Nonempty ∧ (s ⊆ pts {0, 1} ∨ s ⊆ pts {0, 3}) := by
  rw [low_faces, Fin.exists_fin_two, clipsAC.1, clipsAC.2]

private theorem bd_faces (s : Finset Plane) :
    s ∈ (complex unitSquareBDComplex (unitSquareVertex 2) 1).faces ↔
      s.Nonempty ∧ s ⊆ pts {0, 1, 3} := by
  rw [low_faces, Fin.exists_fin_two, clipsBD.1, clipsBD.2]
  have h : pts {1, 3} ⊆ pts {0, 1, 3} :=
    Finset.image_subset_image (by decide : ({1, 3} : Finset (Fin 4)) ⊆ {0, 1, 3})
  exact and_congr_right fun _ =>
    ⟨fun hc => hc.elim id (fun h' => h'.trans h), Or.inl⟩

private theorem ac_low_space :
    (complex unitSquareACComplex (unitSquareVertex 2) 1).space =
      segment ℝ (unitSquareVertex 0) (unitSquareVertex 1) ∪
        segment ℝ (unitSquareVertex 0) (unitSquareVertex 3) := by
  classical
  have hAB : convexHull ℝ (pts {0, 1} : Set Plane) =
      segment ℝ (unitSquareVertex 0) (unitSquareVertex 1) := by
    simp [pts, pointVertices, embedSite, unitSquareVertex, unitSquareSite, convexHull_pair]
  have hAD : convexHull ℝ (pts {0, 3} : Set Plane) =
      segment ℝ (unitSquareVertex 0) (unitSquareVertex 3) := by
    simp [pts, pointVertices, embedSite, unitSquareVertex, unitSquareSite, convexHull_pair]
  rw [← hAB, ← hAD]
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨_, h | h⟩ := (ac_faces s).mp hs
    · exact Or.inl (convexHull_mono (Finset.coe_subset.mpr h) hxs)
    · exact Or.inr (convexHull_mono (Finset.coe_subset.mpr h) hxs)
  · rintro (hx | hx)
    · exact (complex unitSquareACComplex (unitSquareVertex 2) 1).convexHull_subset_space
        ((ac_faces _).mpr ⟨by simp [pts, pointVertices], Or.inl Finset.Subset.rfl⟩) hx
    · exact (complex unitSquareACComplex (unitSquareVertex 2) 1).convexHull_subset_space
        ((ac_faces _).mpr ⟨by simp [pts, pointVertices], Or.inr Finset.Subset.rfl⟩) hx

private theorem bd_low_space :
    (complex unitSquareBDComplex (unitSquareVertex 2) 1).space = unitSquareSublevelTriangle := by
  classical
  have hf : convexHull ℝ (pts {0, 1, 3} : Set Plane) = unitSquareSublevelTriangle := by
    simp [pts, pointVertices, embedSite, unitSquareVertex, unitSquareSite,
      unitSquareSublevelTriangle]
  rw [← hf]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr ((bd_faces s).mp hs).2) hxs
  · exact (complex unitSquareBDComplex (unitSquareVertex 2) 1).convexHull_subset_space
      ((bd_faces _).mpr ⟨by simp [pts, pointVertices], Finset.Subset.rfl⟩)

/-- The midpoint of the diagonal `AC`. -/
abbrev unitSquareMidpoint : Plane := castPoint ((1 / 2, 1 / 2) : Point)

private theorem midpoint_distinguishes :
    unitSquareMidpoint ∈ (complex unitSquareBDComplex (unitSquareVertex 2) 1).space ∧
      unitSquareMidpoint ∉ (complex unitSquareACComplex (unitSquareVertex 2) 1).space := by
  rw [ac_low_space, bd_low_space, filled_iff]
  constructor
  · norm_num [unitSquareMidpoint, castPoint_apply_zero, castPoint_apply_one]
  · rintro (⟨a, b, ha, hb, hab, he⟩ | ⟨a, b, ha, hb, hab, he⟩)
    · have h := congrArg (fun x : Plane => x 1) he
      change a * (unitSquareVertex 0 1) + b * (unitSquareVertex 1 1) =
        unitSquareMidpoint 1 at h
      norm_num [unitSquareVertex, unitSquareSite, unitSquareMidpoint,
        castPoint_apply_one] at h
    · have h := congrArg (fun x : Plane => x 0) he
      change a * (unitSquareVertex 0 0) + b * (unitSquareVertex 3 0) =
        unitSquareMidpoint 0 at h
      norm_num [unitSquareVertex, unitSquareSite, unitSquareMidpoint,
        castPoint_apply_zero] at h

/-- At height `x + y` and threshold `1`, the two lower-star carriers differ, while both
geometric sublevels are the same filled triangle. -/
theorem unitSquare_xPlusY_thresholdOne :
    (complex unitSquareACComplex (unitSquareVertex 2) 1).space =
      segment ℝ (unitSquareVertex 0) (unitSquareVertex 1) ∪
        segment ℝ (unitSquareVertex 0) (unitSquareVertex 3) ∧
    (complex unitSquareBDComplex (unitSquareVertex 2) 1).space = unitSquareSublevelTriangle ∧
    {x : Plane | x ∈ unitSquareACComplex.space ∧
      height (unitSquareVertex 2) x ≤ 1} = unitSquareSublevelTriangle ∧
    {x : Plane | x ∈ unitSquareBDComplex.space ∧
      height (unitSquareVertex 2) x ≤ 1} = unitSquareSublevelTriangle ∧
    unitSquareMidpoint ∈ (complex unitSquareBDComplex (unitSquareVertex 2) 1).space ∧
      unitSquareMidpoint ∉ (complex unitSquareACComplex (unitSquareVertex 2) 1).space := by
  exact ⟨ac_low_space, bd_low_space, geo good ccwAC good_boundary,
    geo unitSquareBDTriangles ccwBD bd_boundary, midpoint_distinguishes⟩

/-- The two triangulations of the unit square have the same support. -/
theorem unitSquare_space_eq : unitSquareACComplex.space = unitSquareBDComplex.space :=
  (space_eq good ccwAC good_boundary).trans (space_eq unitSquareBDTriangles ccwBD bd_boundary).symm

/-- The degree-zero integer singular homology comparison for the AC triangulation. -/
noncomputable def unitSquareAC_integerHomologyComparison :
    (lowerStarRealizationFiltration (K := unitSquareACComplex) (unitSquareVertex 2) ⋙
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)) ≅
      (geometricSublevelFiltration (K := unitSquareACComplex) (unitSquareVertex 2) ⋙
        (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)) := by
  letI : Finite (Vertex unitSquareACComplex) := unitSquare_vertices_finite.1
  exact lowerStarHomologyComparison (K := unitSquareACComplex) (unitSquareVertex 2)
    (ModuleCat.of ℤ ℤ) 0

/-- The degree-zero integer singular homology comparison for the BD triangulation. -/
noncomputable def unitSquareBD_integerHomologyComparison :
    (lowerStarRealizationFiltration (K := unitSquareBDComplex) (unitSquareVertex 2) ⋙
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)) ≅
      (geometricSublevelFiltration (K := unitSquareBDComplex) (unitSquareVertex 2) ⋙
        (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)) := by
  letI : Finite (Vertex unitSquareBDComplex) := unitSquare_vertices_finite.2
  exact lowerStarHomologyComparison (K := unitSquareBDComplex) (unitSquareVertex 2)
    (ModuleCat.of ℤ ℤ) 0

/-- At threshold `1`, both integer degree-zero comparison maps are induced by their
realization inclusions into the geometric height sublevels. -/
theorem unitSquare_integerDegreeZeroComparison_maps :
    unitSquareAC_integerHomologyComparison.hom.app 1 =
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)).map
          ((lowerStarRealizationInclusionNatTrans (K := unitSquareACComplex)
            (unitSquareVertex 2)).app 1) ∧
    unitSquareBD_integerHomologyComparison.hom.app 1 =
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)).map
          ((lowerStarRealizationInclusionNatTrans (K := unitSquareBDComplex)
            (unitSquareVertex 2)).app 1) := by
  constructor
  · letI : Finite (Vertex unitSquareACComplex) := unitSquare_vertices_finite.1
    simp [unitSquareAC_integerHomologyComparison, lowerStarHomologyComparison_hom,
      Functor.whiskerRight_app]
  · letI : Finite (Vertex unitSquareBDComplex) := unitSquare_vertices_finite.2
    simp [unitSquareBD_integerHomologyComparison, lowerStarHomologyComparison_hom,
      Functor.whiskerRight_app]

end TDA.Topology.DirectionalLowerStarExamples
