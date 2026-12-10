import TDA.Topology.DirectionalBettiInversion
import TDA.Topology.DirectionalEulerInversionExamples

/-!
# Fixtures for support recovery from directional Betti numbers

* The Euler–Poincaré formula on the closed unit segment: its face complex is a cone, so its
  homology has dimension `1` in degree `0` and `0` above, and `eulerChar unitSegment = 1` follows
  from the homology alone.
* Tests of the inversion step on the two triangulations of the filled unit square across opposite
  diagonals, at the midpoint of the square. These evaluate Euler curves and sign-cell sums of the
  two given complexes; they are not a statement about persistent homology transforms. In the unit
  direction along the diagonal `AC`, at the height of the midpoint, the two closed lower-star
  subcomplexes differ. Nevertheless the Euler curves at the height of the midpoint agree in every
  direction (checked from the faces, without the inversion theorem), so with the common family of
  the corner displacements the sign-cell sums agree, and the recovered indicators agree and equal
  `1`; both supports contain the midpoint. The values of the sign-cell sum for `AC` and for the
  boundary below are taken from `unitSquareAC_signCellEulerSum` and
  `unitSquareBoundary_signCellEulerSum`, which are computed from the membership of the midpoint;
  reading that membership back for `AC` and for the boundary is a consistency check. The value
  for `BD` is obtained only from the equality of the Euler curves, so its membership is recovered
  independently.
* The recovered indicator of the boundary of the square at the midpoint is `0`, so the boundary
  does not contain this interior point.
-/

set_option autoImplicit false

open Module TDA.Simplicial
open TDA.Topology.SignCell TDA.Topology.DirectionalLowerStar
open TDA.Topology.DirectionalLowerStarExamples TDA.Topology.DirectionalEulerInversionExamples
open TDA.Filtration.RationalAlpha
open TDA.Filtration.RationalAlpha.SignedBoundaryExamples (bcd good)
open TDA.Filtration.RationalAlpha.TriangulationAssembly (faceFinset faces_eq_finset pointVertices)
open TDA.Filtration.RationalAlpha.TriangulationAssembly renaming labelComplex → labelFaces

namespace TDA.Topology.DirectionalBettiInversionExamples

/-! ### Euler–Poincaré on the unit segment -/

/-- The face complex of the unit segment is a cone with apex `0` for the order of `ℝ`. -/
private theorem unitSegment_isApexCone :
    IsApexCone unitSegment.toPreAbstractSimplicialComplex (0 : ℝ) := by
  have hf : ∀ s : Finset ℝ, s ∈ unitSegment.toPreAbstractSimplicialComplex ↔
      s = {0} ∨ s = {1} ∨ s = {0, 1} := fun s => Iff.rfl
  refine ⟨(hf _).2 (Or.inl rfl), fun s hs => ?_, fun s hs w hw => ?_⟩
  · rw [hf] at hs ⊢
    rcases hs with rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr (by simp))
  · rw [hf] at hs
    rcases hs with rfl | rfl | rfl <;> simp at hw <;> rcases hw with rfl | rfl <;> norm_num

/-- The face complex of the unit segment has homology of dimension `1` in degree `0` and `0` in
every positive degree, over any field. -/
theorem unitSegment_finrank_simplicialHomologyOrderFree (k : Type*) [Field k] :
    finrank k (simplicialHomologyOrderFree unitSegment.toPreAbstractSimplicialComplex k 0) = 1 ∧
      ∀ n : ℕ, finrank k
        (simplicialHomologyOrderFree unitSegment.toPreAbstractSimplicialComplex k (n + 1)) = 0 := by
  refine ⟨?_, fun n => ?_⟩
  · rw [finrank_simplicialHomologyOrderFree_eq]
    exact unitSegment_isApexCone.finrank_simplicialHomology_zero k
  · rw [finrank_simplicialHomologyOrderFree_eq]
    have := ModuleCat.subsingleton_of_isZero
      (unitSegment_isApexCone.isZero_simplicialHomology_succ k n)
    exact Module.finrank_zero_of_subsingleton

/-- **Client of the Euler–Poincaré formula.** The Euler characteristic of the unit segment is `1`,
obtained from the dimensions `1` and `0` of its homology over `ℚ` in degrees `0` and `1`. -/
theorem unitSegment_eulerChar_eq_one : eulerChar unitSegment = 1 := by
  have hfin : unitSegment.faces.Finite := by
    rw [unitSegment_faces]
    exact Set.toFinite _
  have hN : ∀ s ∈ unitSegment.faces, s.card ≤ 1 + 1 := by
    intro s hs
    rw [unitSegment_faces] at hs
    rcases hs with rfl | rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := unitSegment_finrank_simplicialHomologyOrderFree ℚ
  rw [eulerChar_eq_sum_finrank_simplicialHomologyOrderFree unitSegment hfin ℚ 1 hN,
    Finset.sum_range_succ, Finset.sum_range_one, h0, h1 0]
  norm_num

/-! ### The two diagonal triangulations of the filled unit square -/

/-- The corner labels of the two triangles of `unitSquareBDComplex`. -/
private def bdTriangles : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 3], bcd]

/-- The four corners of the unit square are distinct points of the plane. -/
private theorem unitSquareVertex_injective : Function.Injective unitSquareVertex := by
  have h : Function.Injective unitSquareSite := by
    change ∀ a b : Fin 4, unitSquareSite a = unitSquareSite b → a = b
    decide +kernel
  exact castPoint_injective.comp h

/-- The faces of `unitSquareACComplex` are the images of the nonempty subsets of the two
triangles `{0, 1, 2}` and `{0, 2, 3}` of corner labels. -/
private theorem mem_unitSquareAC_faces_iff (s : Finset Plane) :
    s ∈ unitSquareACComplex.faces ↔
      ∃ l ∈ faceFinset good, s = l.image unitSquareVertex := by
  have h : unitSquareACComplex.faces =
      (labelFaces good).faces.image (pointVertices unitSquareSite) := rfl
  rw [faces_eq_finset, ← Finset.coe_image] at h
  rw [h, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩

/-- The faces of `unitSquareBDComplex` are the images of the nonempty subsets of the two
triangles `{0, 1, 3}` and `{1, 2, 3}` of corner labels. -/
private theorem mem_unitSquareBD_faces_iff (s : Finset Plane) :
    s ∈ unitSquareBDComplex.faces ↔
      ∃ l ∈ faceFinset bdTriangles, s = l.image unitSquareVertex := by
  have h : unitSquareBDComplex.faces =
      (labelFaces bdTriangles).faces.image (pointVertices unitSquareSite) := rfl
  rw [faces_eq_finset, ← Finset.coe_image] at h
  rw [h, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩

/-- The corner labels of the faces of the boundary: the corners and the four sides. -/
private def boundaryLabels : Finset (Finset (Fin 4)) :=
  (faceFinset good).filter fun l => l.card ≤ 2 ∧ l ≠ {0, 2}

/-- The faces of the boundary of the square are the images of the boundary corner labels. -/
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
    (h : ∀ s, s ∈ K.faces ↔ ∃ l ∈ G, s = l.image unitSquareVertex) : Finite (Vertex K) := by
  have hfin : K.faces.Finite := by
    refine (Finset.finite_toSet (G.image fun l => l.image unitSquareVertex)).subset fun s hs => ?_
    obtain ⟨l, hl, rfl⟩ := (h s).mp hs
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl)
  exact (hfin.preimage Finset.singleton_injective.injOn).to_subtype

/-- The Euler characteristic of the triangulation `unitSquareACComplex` is `1`. -/
theorem eulerChar_unitSquareAC : eulerChar unitSquareACComplex = 1 := by
  rw [eulerChar_of_labels mem_unitSquareAC_faces_iff]
  decide

/-- The Euler characteristic of the triangulation `unitSquareBDComplex` is `1`. -/
private theorem eulerChar_unitSquareBD : eulerChar unitSquareBDComplex = 1 := by
  rw [eulerChar_of_labels mem_unitSquareBD_faces_iff]
  decide

/-- The Euler characteristic of the boundary of the square is `0`. -/
theorem eulerChar_unitSquareBoundary : eulerChar unitSquareBoundary = 0 := by
  rw [eulerChar_of_labels mem_unitSquareBoundary_faces_iff]
  decide

/-- The boundary of the square has finitely many vertices. -/
theorem unitSquareBoundary_vertices_finite : Finite (Vertex unitSquareBoundary) :=
  finite_vertex_of_labels mem_unitSquareBoundary_faces_iff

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
private theorem sum_good_eq_sum_bd : ∀ S : Finset (Fin 4), (0 ∈ S ∨ 2 ∈ S) → (1 ∈ S ∨ 3 ∈ S) →
    ∑ l ∈ (faceFinset good).filter (· ⊆ S), (-1 : ℤ) ^ (l.card - 1) =
      ∑ l ∈ (faceFinset bdTriangles).filter (· ⊆ S), (-1 : ℤ) ^ (l.card - 1) := by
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

end TDA.Topology.DirectionalBettiInversionExamples
