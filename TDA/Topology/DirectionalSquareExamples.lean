import TDA.Topology.DirectionalBettiInversion
import TDA.Topology.DirectionalLowerStarExamples
import TDA.Topology.DirectionalSingularBettiInversion

/-!
# Directional Euler and Betti inversion on the unit square

The filled square and its boundary are compared at an interior point, an edge point, a corner
and an exterior point. The two diagonal triangulations have equal Euler curves at the midpoint
height in every direction, as computed from their faces. The midpoint indicators of the AC
triangulation and the boundary agree with their known values. The midpoint indicator
of the BD triangulation is recovered from the equality of the Euler curves.
-/

set_option autoImplicit false

open Module
open TDA.Topology.SignCell TDA.Topology.DirectionalLowerStar
open TDA.Topology.DirectionalLowerStarExamples
open TDA.Filtration.RationalAlpha
open TDA.Filtration.RationalAlpha.SignedBoundaryExamples (good)
open TDA.Filtration.RationalAlpha.TriangulationAssembly (faceFinset)
open scoped RealInnerProductSpace

namespace TDA.Topology.DirectionalEulerInversionExamples

/-! ### The filled unit square and its boundary in the plane -/

/-- The first coordinates of the corners. -/
private def xCoord : Fin 4 → ℕ := ![0, 1, 1, 0]

/-- The second coordinates of the corners. -/
private def yCoord : Fin 4 → ℕ := ![0, 0, 1, 1]

private theorem vertex_zero (j : Fin 4) : unitSquareVertex j 0 = (xCoord j : ℝ) := by
  fin_cases j <;> simp [unitSquareVertex, unitSquareSite, castPoint_apply_zero, xCoord]

private theorem vertex_one (j : Fin 4) : unitSquareVertex j 1 = (yCoord j : ℝ) := by
  fin_cases j <;> simp [unitSquareVertex, unitSquareSite, castPoint_apply_one, yCoord]

/-- The faces of `unitSquareACComplex` are the images of the nonempty subsets of the two
triangles `{0, 1, 2}` and `{0, 2, 3}` of corner labels. -/
private theorem mem_unitSquareAC_faces_iff (s : Finset Plane) :
    s ∈ unitSquareACComplex.faces ↔
      ∃ l ∈ faceFinset good, s = l.image unitSquareVertex := by
  rw [unitSquare_faces.1, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩

/-- The boundary of the unit square: the four corners and the four sides of the triangulation
`unitSquareACComplex`, without its diagonal and its two triangles. -/
noncomputable def unitSquareBoundary : Geometry.SimplicialComplex ℝ Plane where
  faces := {s | s ∈ unitSquareACComplex.faces ∧ s.card ≤ 2 ∧
    s ≠ {unitSquareVertex 0, unitSquareVertex 2}}
  indep hs := unitSquareACComplex.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨unitSquareACComplex.nonempty_of_mem_faces hs.1, fun t hts ht => ⟨?_, ?_, ?_⟩⟩
    · exact unitSquareACComplex.down_closed hs.1 hts ht
    · exact (Finset.card_le_card hts).trans hs.2.1
    · rintro rfl
      refine hs.2.2 (Finset.eq_of_subset_of_card_le hts ?_).symm
      rw [Finset.card_pair (unitSquareVertex_injective.ne (by decide))]
      exact hs.2.1
  inter_subset_convexHull hs ht := unitSquareACComplex.inter_subset_convexHull hs.1 ht.1

theorem mem_unitSquareBoundary_faces (s : Finset Plane) :
    s ∈ unitSquareBoundary.faces ↔
      s ∈ unitSquareACComplex.faces ∧ s.card ≤ 2 ∧
        s ≠ {unitSquareVertex 0, unitSquareVertex 2} := Iff.rfl

/-- The corner labels of the faces of the boundary: the corners and the four sides. -/
private def boundaryLabels : Finset (Finset (Fin 4)) :=
  (faceFinset good).filter fun l => l.card ≤ 2 ∧ l ≠ {0, 2}

private theorem mem_unitSquareBoundary_faces_iff (s : Finset Plane) :
    s ∈ unitSquareBoundary.faces ↔ ∃ l ∈ boundaryLabels, s = l.image unitSquareVertex := by
  have hdiag : ({0, 2} : Finset (Fin 4)).image unitSquareVertex =
      {unitSquareVertex 0, unitSquareVertex 2} := by
    rw [Finset.image_insert, Finset.image_singleton]
  rw [mem_unitSquareBoundary_faces, mem_unitSquareAC_faces_iff]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hc, hne⟩
    refine ⟨l, Finset.mem_filter.mpr ⟨hl, ?_, ?_⟩, rfl⟩
    · rwa [Finset.card_image_of_injective _ unitSquareVertex_injective] at hc
    · rintro rfl
      exact hne hdiag
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hl, hc, hne⟩ := Finset.mem_filter.mp hl
    refine ⟨⟨l, hl, rfl⟩, ?_, fun h => hne ?_⟩
    · rwa [Finset.card_image_of_injective _ unitSquareVertex_injective]
    · exact Finset.image_injective unitSquareVertex_injective (h.trans hdiag.symm)

/-- The Euler characteristic of a complex whose faces are the images of listed label sets. -/
private theorem eulerChar_of_labels {K : Geometry.SimplicialComplex ℝ Plane}
    {G : Finset (Finset (Fin 4))}
    (h : ∀ s, s ∈ K.faces ↔ ∃ l ∈ G, s = l.image unitSquareVertex) :
    eulerChar K = ∑ l ∈ G, (-1 : ℤ) ^ (l.card - 1) := by
  have hf : K.faces = ((G.image fun l => l.image unitSquareVertex : Finset (Finset Plane)) :
      Set (Finset Plane)) := by
    ext s
    rw [h, Finset.mem_coe, Finset.mem_image]
    exact exists_congr fun l => and_congr_right fun _ => eq_comm
  rw [eulerChar, hf, finsum_mem_coe_finset, Finset.sum_image fun a _ b _ hab =>
    Finset.image_injective unitSquareVertex_injective hab]
  exact Finset.sum_congr rfl fun l _ => by
    rw [Finset.card_image_of_injective _ unitSquareVertex_injective]

/-- Every vertex of a complex built from label sets is a corner of the square. -/
private theorem exists_corner_of_labels {K : Geometry.SimplicialComplex ℝ Plane}
    {G : Finset (Finset (Fin 4))}
    (h : ∀ s, s ∈ K.faces ↔ ∃ l ∈ G, s = l.image unitSquareVertex) {v : Plane}
    (hv : v ∈ K.vertices) : ∃ j, unitSquareVertex j = v := by
  obtain ⟨l, -, hl⟩ := (h _).mp hv
  have : v ∈ l.image unitSquareVertex := hl ▸ Finset.mem_singleton_self v
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp this
  exact ⟨j, hj⟩

/-- A complex built from label sets has finitely many vertices. -/
private theorem finite_vertex_of_labels {K : Geometry.SimplicialComplex ℝ Plane}
    {G : Finset (Finset (Fin 4))}
    (h : ∀ s, s ∈ K.faces ↔ ∃ l ∈ G, s = l.image unitSquareVertex) :
    Finite (Vertex K) := by
  have hfin : K.faces.Finite := by
    refine (Finset.finite_toSet (G.image fun l => l.image unitSquareVertex)).subset fun s hs => ?_
    obtain ⟨l, hl, rfl⟩ := (h s).mp hs
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl)
  exact (hfin.preimage Finset.singleton_injective.injOn).to_subtype

end TDA.Topology.DirectionalEulerInversionExamples

namespace TDA.Topology.DirectionalBettiInversionExamples

open DirectionalEulerInversionExamples

/-- The Euler characteristic of the triangulation `unitSquareACComplex` is `1`. -/
theorem eulerChar_unitSquareAC : eulerChar unitSquareACComplex = 1 := by
  rw [eulerChar_of_labels mem_unitSquareAC_faces_iff]
  decide

/-- The Euler characteristic of the boundary of the square is `0`. -/
theorem eulerChar_unitSquareBoundary : eulerChar unitSquareBoundary = 0 := by
  rw [eulerChar_of_labels mem_unitSquareBoundary_faces_iff]
  decide

/-- The boundary of the square has finitely many vertices. -/
theorem unitSquareBoundary_vertices_finite : Finite (Vertex unitSquareBoundary) :=
  finite_vertex_of_labels mem_unitSquareBoundary_faces_iff

end TDA.Topology.DirectionalBettiInversionExamples

namespace TDA.Topology.DirectionalEulerInversionExamples

open DirectionalBettiInversionExamples (eulerChar_unitSquareAC eulerChar_unitSquareBoundary)

/-- The normals `v - x` for the four corners of the unit square. -/
noncomputable def squareNormals (x : Plane) : Fin 4 → Plane := fun j => unitSquareVertex j - x

/-- The four probe points: interior `(1/2, 1/2)`, edge point `(1/2, 0)`, corner `(0, 0)` and
exterior point `(2, 1/2)`. -/
noncomputable def squareProbe : Fin 4 → Plane :=
  ![!₂[1 / 2, 1 / 2], !₂[1 / 2, 0], !₂[0, 0], !₂[2, 1 / 2]]

private theorem isLinearMap_coord (c : Fin 2) : IsLinearMap ℝ (fun x : Plane => x c) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- A face of the boundary has all its corners on one of the four lines `x = 0`, `x = 1`,
`y = 0`, `y = 1`. -/
private theorem boundaryLabels_on_line : ∀ l ∈ boundaryLabels,
    (∃ b ∈ ({0, 1} : Finset ℕ), ∀ j ∈ l, xCoord j = b) ∨
      ∃ b ∈ ({0, 1} : Finset ℕ), ∀ j ∈ l, yCoord j = b := by
  decide

private theorem probe0_mem_AC : squareProbe 0 ∈ unitSquareACComplex.space := by
  refine unitSquareACComplex.convexHull_subset_space
    (s := {unitSquareVertex 0, unitSquareVertex 2}) ?_ ?_
  · rw [mem_unitSquareAC_faces_iff]
    exact ⟨{0, 2}, by decide, by rw [Finset.image_insert, Finset.image_singleton]⟩
  · rw [Finset.coe_pair, convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [squareProbe, vertex_zero, vertex_one, xCoord, yCoord]

private theorem probe1_mem_AC : squareProbe 1 ∈ unitSquareACComplex.space := by
  refine unitSquareACComplex.convexHull_subset_space
    (s := {unitSquareVertex 0, unitSquareVertex 1}) ?_ ?_
  · rw [mem_unitSquareAC_faces_iff]
    exact ⟨{0, 1}, by decide, by rw [Finset.image_insert, Finset.image_singleton]⟩
  · rw [Finset.coe_pair, convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [squareProbe, vertex_zero, vertex_one, xCoord, yCoord]

private theorem probe2_mem_AC : squareProbe 2 ∈ unitSquareACComplex.space := by
  refine unitSquareACComplex.convexHull_subset_space (s := {unitSquareVertex 0}) ?_ ?_
  · rw [mem_unitSquareAC_faces_iff]
    exact ⟨{0}, by decide, by rw [Finset.image_singleton]⟩
  · rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
    ext i
    fin_cases i <;> simp [squareProbe, vertex_zero, vertex_one, xCoord, yCoord]

private theorem probe3_notMem_AC : squareProbe 3 ∉ unitSquareACComplex.space := by
  intro h
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp h
  obtain ⟨l, -, rfl⟩ := (mem_unitSquareAC_faces_iff s).mp hs
  have hsub : ((l.image unitSquareVertex : Finset Plane) : Set Plane) ⊆
      {x : Plane | x 0 ≤ 1} := by
    intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    show unitSquareVertex j 0 ≤ 1
    rw [vertex_zero]
    fin_cases j <;> norm_num [xCoord]
  have h3 : squareProbe 3 0 ≤ 1 :=
    convexHull_min hsub (convex_halfSpace_le (isLinearMap_coord 0) 1) hx
  norm_num [squareProbe] at h3

private theorem boundary_space_subset : unitSquareBoundary.space ⊆ unitSquareACComplex.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs.1, hxs⟩

private theorem probe1_mem_boundary : squareProbe 1 ∈ unitSquareBoundary.space := by
  refine unitSquareBoundary.convexHull_subset_space
    (s := {unitSquareVertex 0, unitSquareVertex 1}) ?_ ?_
  · rw [mem_unitSquareBoundary_faces_iff]
    exact ⟨{0, 1}, by decide, by rw [Finset.image_insert, Finset.image_singleton]⟩
  · rw [Finset.coe_pair, convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [squareProbe, vertex_zero, vertex_one, xCoord, yCoord]

private theorem probe2_mem_boundary : squareProbe 2 ∈ unitSquareBoundary.space := by
  refine unitSquareBoundary.convexHull_subset_space (s := {unitSquareVertex 0}) ?_ ?_
  · rw [mem_unitSquareBoundary_faces_iff]
    exact ⟨{0}, by decide, by rw [Finset.image_singleton]⟩
  · rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
    ext i
    fin_cases i <;> simp [squareProbe, vertex_zero, vertex_one, xCoord, yCoord]

private theorem probe0_notMem_boundary : squareProbe 0 ∉ unitSquareBoundary.space := by
  intro h
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp h
  obtain ⟨l, hl, rfl⟩ := (mem_unitSquareBoundary_faces_iff s).mp hs
  rcases boundaryLabels_on_line l hl with ⟨b, hb, hxb⟩ | ⟨b, hb, hxb⟩
  · have hsub : ((l.image unitSquareVertex : Finset Plane) : Set Plane) ⊆
        {x : Plane | x 0 = b} := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      show unitSquareVertex j 0 = b
      rw [vertex_zero, hxb j hj]
    have h0 : squareProbe 0 0 = b :=
      convexHull_min hsub (convex_hyperplane (isLinearMap_coord 0) _) hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num [squareProbe] at h0
  · have hsub : ((l.image unitSquareVertex : Finset Plane) : Set Plane) ⊆
        {x : Plane | x 1 = b} := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      show unitSquareVertex j 1 = b
      rw [vertex_one, hxb j hj]
    have h0 : squareProbe 0 1 = b :=
      convexHull_min hsub (convex_hyperplane (isLinearMap_coord 1) _) hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num [squareProbe] at h0

private theorem probe3_notMem_boundary : squareProbe 3 ∉ unitSquareBoundary.space :=
  fun h => probe3_notMem_AC (boundary_space_subset h)

private theorem square_inversion {K : Geometry.SimplicialComplex ℝ Plane}
    {G : Finset (Finset (Fin 4))}
    (h : ∀ s, s ∈ K.faces ↔ ∃ l ∈ G, s = l.image unitSquareVertex) (x : Plane) :
    signCellEulerSum K (squareNormals x) x =
      eulerChar K - K.space.indicator 1 x := by
  have := finite_vertex_of_labels h
  rw [signCellEulerSum_eq K x (squareNormals x) fun v hv => ?_, finrank_euclideanSpace_fin]
  · norm_num
  · obtain ⟨j, rfl⟩ := exists_corner_of_labels h hv
    exact ⟨j, rfl⟩

private theorem unitSquareAC_value_of_mem {j : Fin 4}
    (h : squareProbe j ∈ unitSquareACComplex.space) :
    signCellEulerSum unitSquareACComplex (squareNormals (squareProbe j)) (squareProbe j) = 0 := by
  rw [square_inversion mem_unitSquareAC_faces_iff, eulerChar_unitSquareAC,
    Set.indicator_of_mem h]
  rfl

private theorem unitSquareAC_value_of_notMem {j : Fin 4}
    (h : squareProbe j ∉ unitSquareACComplex.space) :
    signCellEulerSum unitSquareACComplex (squareNormals (squareProbe j)) (squareProbe j) = 1 := by
  rw [square_inversion mem_unitSquareAC_faces_iff, eulerChar_unitSquareAC,
    Set.indicator_of_notMem h]
  rfl

private theorem unitSquareBoundary_value_of_mem {j : Fin 4}
    (h : squareProbe j ∈ unitSquareBoundary.space) :
    signCellEulerSum unitSquareBoundary (squareNormals (squareProbe j)) (squareProbe j) = -1 := by
  rw [square_inversion mem_unitSquareBoundary_faces_iff, eulerChar_unitSquareBoundary,
    Set.indicator_of_mem h]
  rfl

private theorem unitSquareBoundary_value_of_notMem {j : Fin 4}
    (h : squareProbe j ∉ unitSquareBoundary.space) :
    signCellEulerSum unitSquareBoundary (squareNormals (squareProbe j)) (squareProbe j) = 0 := by
  rw [square_inversion mem_unitSquareBoundary_faces_iff, eulerChar_unitSquareBoundary,
    Set.indicator_of_notMem h]
  rfl

/-- At the four `squareProbe` points, the filled square has sign-cell Euler sum `0` at the
interior point, edge point and corner, and `1` at the exterior point. -/
theorem unitSquareAC_signCellEulerSum :
    (fun j => signCellEulerSum unitSquareACComplex (squareNormals (squareProbe j))
      (squareProbe j)) = ![0, 0, 0, 1] := by
  funext j
  fin_cases j
  exacts [unitSquareAC_value_of_mem probe0_mem_AC, unitSquareAC_value_of_mem probe1_mem_AC,
    unitSquareAC_value_of_mem probe2_mem_AC, unitSquareAC_value_of_notMem probe3_notMem_AC]

/-- At the four `squareProbe` points, the boundary has sign-cell Euler sum `-1` at the edge
point and corner, and `0` at the interior and exterior points. -/
theorem unitSquareBoundary_signCellEulerSum :
    (fun j => signCellEulerSum unitSquareBoundary (squareNormals (squareProbe j))
      (squareProbe j)) = ![0, -1, -1, 0] := by
  funext j
  fin_cases j
  exacts [unitSquareBoundary_value_of_notMem probe0_notMem_boundary,
    unitSquareBoundary_value_of_mem probe1_mem_boundary,
    unitSquareBoundary_value_of_mem probe2_mem_boundary,
    unitSquareBoundary_value_of_notMem probe3_notMem_boundary]

end TDA.Topology.DirectionalEulerInversionExamples

namespace TDA.Topology.DirectionalBettiInversionExamples

open DirectionalEulerInversionExamples

/-! ### The two diagonal triangulations of the filled unit square -/

private theorem mem_unitSquareBD_faces_iff (s : Finset Plane) :
    s ∈ unitSquareBDComplex.faces ↔
      ∃ l ∈ faceFinset unitSquareBDTriangles, s = l.image unitSquareVertex := by
  rw [unitSquare_faces.2, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩

/-- The Euler characteristic of the triangulation `unitSquareBDComplex` is `1`. -/
private theorem eulerChar_unitSquareBD : eulerChar unitSquareBDComplex = 1 := by
  rw [eulerChar_of_labels mem_unitSquareBD_faces_iff]
  decide

/-- At a threshold at or above the heights of the four corners in direction `u`, the Euler curve
of `unitSquareACComplex` is its Euler characteristic `1`. -/
theorem unitSquareAC_eulerCurve_of_forall_height_le {u : Plane} {t : ℝ}
    (h : ∀ j, height u (unitSquareVertex j) ≤ t) : eulerCurve unitSquareACComplex u t = 1 := by
  rw [eulerCurve, complex_eq_self_of_forall_height_le _ fun v hv => by
    obtain ⟨j, rfl⟩ := exists_corner_of_labels mem_unitSquareAC_faces_iff hv
    exact h j]
  exact eulerChar_unitSquareAC

/-- At a threshold at or above the heights of the four corners in direction `u`, the Euler curve
of `unitSquareBoundary` is its Euler characteristic `0`. -/
theorem unitSquareBoundary_eulerCurve_of_forall_height_le {u : Plane} {t : ℝ}
    (h : ∀ j, height u (unitSquareVertex j) ≤ t) : eulerCurve unitSquareBoundary u t = 0 := by
  rw [eulerCurve, complex_eq_self_of_forall_height_le _ fun v hv => by
    obtain ⟨j, rfl⟩ := exists_corner_of_labels mem_unitSquareBoundary_faces_iff hv
    exact h j]
  exact eulerChar_unitSquareBoundary

/-- The height in direction `u` in coordinates. -/
private theorem height_eq (u x : Plane) : height u x = u 0 * x 0 + u 1 * x 1 := by
  simp [height, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The heights of the four corners and of the midpoint in direction `u`. -/
private theorem height_corners (u : Plane) :
    height u (unitSquareVertex 0) = 0 ∧ height u (unitSquareVertex 1) = u 0 ∧
      height u (unitSquareVertex 2) = u 0 + u 1 ∧ height u (unitSquareVertex 3) = u 1 ∧
      height u unitSquareMidpoint = (u 0 + u 1) / 2 := by
  simp only [height_eq, unitSquareVertex, unitSquareSite, unitSquareMidpoint,
    castPoint_apply_zero, castPoint_apply_one]
  norm_num
  ring

/-- The unit vector along the diagonal `AC` of the unit square. -/
noncomputable def diagonalDirection : Plane := ‖unitSquareVertex 2‖⁻¹ • unitSquareVertex 2

/-- The corner `C = (1, 1)` is not the origin. -/
private theorem norm_unitSquareVertex_two_ne_zero : ‖unitSquareVertex 2‖ ≠ 0 := by
  refine norm_ne_zero_iff.mpr fun h => ?_
  have := congrArg (fun p : Plane => p 0) h
  norm_num [unitSquareVertex, unitSquareSite, castPoint_apply_zero] at this

/-- `diagonalDirection` is a unit vector. -/
theorem norm_diagonalDirection : ‖diagonalDirection‖ = 1 := by
  rw [diagonalDirection, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ norm_unitSquareVertex_two_ne_zero]

/-- Rescaling the direction by a positive factor rescales the threshold and keeps the lower-star
complex. -/
private theorem complex_smul (K : Geometry.SimplicialComplex ℝ Plane) (u : Plane) {c : ℝ}
    (hc : 0 < c) (t : ℝ) : complex K (c • u) (c * t) = complex K u t := by
  refine Geometry.SimplicialComplex.ext (Set.ext fun s => ?_)
  rw [mem_complex_iff, mem_complex_iff]
  refine and_congr_right fun _ => forall₂_congr fun v _ => ?_
  rw [height, real_inner_smul_left, ← height]
  exact mul_le_mul_iff_of_pos_left hc

/-- In the unit diagonal direction, at the height of the midpoint, the closed lower-star
subcomplexes of the two triangulations differ: for `BD` it is a filled triangle, for `AC` a path
of two edges. -/
theorem unitSquare_lowerStar_ne_at_midpoint :
    complex unitSquareACComplex diagonalDirection
        (height diagonalDirection unitSquareMidpoint) ≠
      complex unitSquareBDComplex diagonalDirection
        (height diagonalDirection unitSquareMidpoint) := by
  have hpos : 0 < ‖unitSquareVertex 2‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (norm_ne_zero_iff.mp norm_unitSquareVertex_two_ne_zero))
  have hc : ∀ K : Geometry.SimplicialComplex ℝ Plane,
      complex K diagonalDirection (height diagonalDirection unitSquareMidpoint) =
        complex K (unitSquareVertex 2) 1 := fun K => by
    have h := complex_smul K (unitSquareVertex 2) hpos 1
    rw [mul_one] at h
    have hm : height (unitSquareVertex 2) unitSquareMidpoint = 1 := by
      rw [(height_corners _).2.2.2.2]
      norm_num [unitSquareVertex, unitSquareSite, castPoint_apply_zero, castPoint_apply_one]
    rw [diagonalDirection, height, real_inner_smul_left, ← height, hm, mul_one, ← h]
  intro h
  rw [hc, hc] at h
  obtain ⟨hBD, hAC⟩ := unitSquare_xPlusY_thresholdOne.2.2.2.2
  exact hAC (by rw [h]; exact hBD)

/-- The Euler curve at the height of a probe point of a complex built from label sets: the signed
count of the label sets all of whose corners are at most that high. -/
private theorem eulerCurve_of_labels {K : Geometry.SimplicialComplex ℝ Plane}
    {G : Finset (Finset (Fin 4))}
    (h : ∀ s, s ∈ K.faces ↔ ∃ l ∈ G, s = l.image unitSquareVertex) (u : Plane) (t : ℝ)
    (S : Finset (Fin 4)) (hS : ∀ j, j ∈ S ↔ height u (unitSquareVertex j) ≤ t) :
    eulerCurve K u t = ∑ l ∈ G.filter (· ⊆ S), (-1 : ℤ) ^ (l.card - 1) := by
  refine eulerChar_of_labels fun s => ?_
  rw [mem_complex_iff, h]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hv⟩
    exact ⟨l, Finset.mem_filter.mpr ⟨hl, fun j hj =>
      (hS j).2 (hv _ (Finset.mem_image_of_mem _ hj))⟩, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hl, hsub⟩ := Finset.mem_filter.mp hl
    refine ⟨⟨l, hl, rfl⟩, fun v hv => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact (hS j).1 (hsub hj)

/-- The two triangulations have the same signed count of label sets below every set of corners
that contains one of the corners `0, 2` and one of the corners `1, 3`. -/
private theorem sum_good_eq_sum_bd :
    ∀ S : Finset (Fin 4), (0 ∈ S ∨ 2 ∈ S) → (1 ∈ S ∨ 3 ∈ S) →
      ∑ l ∈ (faceFinset good).filter (· ⊆ S), (-1 : ℤ) ^ (l.card - 1) =
        ∑ l ∈ (faceFinset unitSquareBDTriangles).filter (· ⊆ S), (-1 : ℤ) ^ (l.card - 1) := by
  decide

/-- In every direction, the Euler curves of the two triangulations at the height of the midpoint
agree. This is checked from the faces, without the inversion theorem. -/
theorem unitSquare_eulerCurve_midpoint_eq (u : Plane) :
    eulerCurve unitSquareACComplex u (height u unitSquareMidpoint) =
      eulerCurve unitSquareBDComplex u (height u unitSquareMidpoint) := by
  classical
  obtain ⟨h0, h1, h2, h3, hm⟩ := height_corners u
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 4), ∀ j, j ∈ S ↔
      height u (unitSquareVertex j) ≤ height u unitSquareMidpoint :=
    ⟨Finset.univ.filter fun j => height u (unitSquareVertex j) ≤ height u unitSquareMidpoint,
      fun j => by simp⟩
  rw [eulerCurve_of_labels mem_unitSquareAC_faces_iff u _ S hS,
    eulerCurve_of_labels mem_unitSquareBD_faces_iff u _ S hS]
  refine sum_good_eq_sum_bd S ?_ ?_
  · rw [hS, hS, h0, h2, hm]
    rcases le_total 0 (u 0 + u 1) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rw [hS, hS, h1, h3, hm]
    rcases le_total (u 0) (u 1) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- The midpoint is the probe `0` of the fixtures of the sign-cell Euler inversion. -/
private theorem midpoint_eq_probe : unitSquareMidpoint = squareProbe 0 := by
  ext i
  fin_cases i <;> simp [unitSquareMidpoint, squareProbe, castPoint_apply_zero,
    castPoint_apply_one]

/-- The sign-cell sum of the filled square at the midpoint is `0`. -/
private theorem unitSquareAC_signCellEulerSum_midpoint :
    signCellEulerSum unitSquareACComplex (squareNormals unitSquareMidpoint)
      unitSquareMidpoint = 0 := by
  rw [midpoint_eq_probe]
  exact congrFun unitSquareAC_signCellEulerSum 0

/-- The sign-cell sum of the boundary of the square at the midpoint is `0`. -/
private theorem unitSquareBoundary_signCellEulerSum_midpoint :
    signCellEulerSum unitSquareBoundary (squareNormals unitSquareMidpoint)
      unitSquareMidpoint = 0 := by
  rw [midpoint_eq_probe]
  exact congrFun unitSquareBoundary_signCellEulerSum 0

/-- A test of the inversion step: with the common family of the corner displacements, the
indicators recovered at the midpoint from the Euler characteristic and the sign-cell sum agree for
the two triangulations and equal `1`. -/
theorem unitSquare_recoveredIndicator_midpoint :
    (-1) ^ finrank ℝ Plane * (eulerChar unitSquareACComplex -
        signCellEulerSum unitSquareACComplex (squareNormals unitSquareMidpoint)
          unitSquareMidpoint) = 1 ∧
      (-1) ^ finrank ℝ Plane * (eulerChar unitSquareBDComplex -
        signCellEulerSum unitSquareBDComplex (squareNormals unitSquareMidpoint)
          unitSquareMidpoint) = 1 := by
  have hJ : signCellEulerSum unitSquareBDComplex (squareNormals unitSquareMidpoint)
      unitSquareMidpoint = signCellEulerSum unitSquareACComplex
        (squareNormals unitSquareMidpoint) unitSquareMidpoint := by
    unfold signCellEulerSum
    congr 1
    funext u
    exact (unitSquare_eulerCurve_midpoint_eq u).symm
  rw [eulerChar_unitSquareAC, eulerChar_unitSquareBD, hJ,
    unitSquareAC_signCellEulerSum_midpoint, finrank_euclideanSpace_fin]
  norm_num

/-- The indicator of the support of a complex built from label sets at the midpoint is read off
from its Euler characteristic and its sign-cell sum with the corner displacements. -/
private theorem midpoint_indicator_eq {K : Geometry.SimplicialComplex ℝ Plane}
    {G : Finset (Finset (Fin 4))}
    (h : ∀ s, s ∈ K.faces ↔ ∃ l ∈ G, s = l.image unitSquareVertex) :
    K.space.indicator (1 : Plane → ℤ) unitSquareMidpoint =
      (-1) ^ finrank ℝ Plane * (eulerChar K -
        signCellEulerSum K (squareNormals unitSquareMidpoint) unitSquareMidpoint) := by
  have := finite_vertex_of_labels h
  refine space_indicator_eq K unitSquareMidpoint (squareNormals unitSquareMidpoint) fun v hv => ?_
  obtain ⟨j, rfl⟩ := exists_corner_of_labels h hv
  exact ⟨j, rfl⟩

/-- Both triangulations contain the midpoint, as read off from the recovered indicators. -/
theorem unitSquare_midpoint_mem_space :
    unitSquareMidpoint ∈ unitSquareACComplex.space ∧
      unitSquareMidpoint ∈ unitSquareBDComplex.space := by
  obtain ⟨hAC, hBD⟩ := unitSquare_recoveredIndicator_midpoint
  rw [← midpoint_indicator_eq mem_unitSquareAC_faces_iff] at hAC
  rw [← midpoint_indicator_eq mem_unitSquareBD_faces_iff] at hBD
  refine ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
  · rw [Set.indicator_of_notMem h] at hAC
    exact zero_ne_one hAC
  · rw [Set.indicator_of_notMem h] at hBD
    exact zero_ne_one hBD

/-- The recovered indicator of the boundary of the square at the midpoint is `0`. -/
theorem unitSquareBoundary_recoveredIndicator_midpoint :
    (-1) ^ finrank ℝ Plane * (eulerChar unitSquareBoundary -
        signCellEulerSum unitSquareBoundary (squareNormals unitSquareMidpoint)
          unitSquareMidpoint) = 0 := by
  rw [eulerChar_unitSquareBoundary, unitSquareBoundary_signCellEulerSum_midpoint]
  norm_num

/-- The boundary of the square does not contain the midpoint, as read off from the recovered
indicator. -/
theorem unitSquare_midpoint_notMem_boundary :
    unitSquareMidpoint ∉ unitSquareBoundary.space := by
  intro h
  have := midpoint_indicator_eq mem_unitSquareBoundary_faces_iff
  rw [unitSquareBoundary_recoveredIndicator_midpoint, Set.indicator_of_mem h] at this
  exact one_ne_zero this

/-! ### Singular homology at a proper threshold -/

open AlgebraicTopology in
/-- At first-coordinate threshold zero, the closed lower star of the square boundary is the
left edge. Its geometric sublevel has singular Euler sum `1` over degrees `0, 1`, and the
whole boundary has Euler characteristic `0`. -/
example (k : Type) [DivisionRing k] :
    (∑ n ∈ Finset.range 2, (-1 : ℤ) ^ n *
        (finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
          ((geometricSublevelFiltration (K := unitSquareBoundary)
            (EuclideanSpace.single 0 1)).obj 0)) : ℤ)) = 1 ∧
      eulerChar unitSquareBoundary = 0 := by
  have hS (j : Fin 4) : j ∈ ({0, 3} : Finset (Fin 4)) ↔
      height (EuclideanSpace.single 0 1) (unitSquareVertex j) ≤ 0 := by
    rw [height, EuclideanSpace.inner_single_left]
    fin_cases j <;> norm_num [unitSquareVertex, unitSquareSite, castPoint_apply_zero]
  have hfin := unitSquareBoundary_vertices_finite
  refine ⟨?_, eulerChar_unitSquareBoundary⟩
  rw [sum_finrank_singularHomology_geometricSublevel k _ 0 1 (fun s hs =>
      ((mem_unitSquareBoundary_faces s).1 ((mem_complex_iff _ _ _ s).1 hs).1).2.1),
    eulerCurve_of_labels mem_unitSquareBoundary_faces_iff _ _ {0, 3} hS]
  decide

end TDA.Topology.DirectionalBettiInversionExamples
