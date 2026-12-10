import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import TDA.Topology.DirectionalEulerInversion
import TDA.Topology.DirectionalLowerStarExamples

/-!
# Fixtures for the sign-cell Euler inversion

On the real line (`finrank ℝ ℝ = 1`) the inversion identity reads `J = χ(K) + 1_{|K|}(x)`. The
closed unit segment has `J = 2` at both endpoints and at an interior point and `J = 1` outside it;
at the endpoint `0` the sum is also evaluated directly from the sign cells, where the closed
threshold keeps the tied vertex. A single point evaluates the weight `2` of the all-zero sphere
directly, and a family with zero, repeated and proportional normals gives the same sum as the
minimal family. In the plane (`finrank = 2`) the filled unit square and its boundary are compared
at an interior point, an edge point, a corner and an exterior point.
-/

set_option autoImplicit false

open TDA.Topology.SignCell TDA.Topology.DirectionalLowerStar
open TDA.Topology.DirectionalLowerStarExamples
open TDA.Filtration.RationalAlpha
open TDA.Filtration.RationalAlpha.SignedBoundaryExamples (good)
open TDA.Filtration.RationalAlpha.TriangulationAssembly (faceFinset faces_eq_finset pointVertices)
open TDA.Filtration.RationalAlpha.TriangulationAssembly renaming labelComplex → labelFaces
open scoped RealInnerProductSpace

namespace TDA.Topology.DirectionalEulerInversionExamples

/-! ### The unit segment on the real line -/

/-- The faces of the unit segment: the two vertices and the edge. -/
private def segmentAbstract : PreAbstractSimplicialComplex ℝ where
  faces := {{0}, {1}, {0, 1}}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨?_, fun t hts ht => ?_⟩
    · rcases hs with rfl | rfl | rfl <;> simp
    · rcases hs with rfl | rfl | rfl
      · rw [Finset.subset_singleton_iff] at hts
        exact Or.inl (hts.resolve_left ht.ne_empty)
      · rw [Finset.subset_singleton_iff] at hts
        exact Or.inr (Or.inl (hts.resolve_left ht.ne_empty))
      · have hsub : ∀ x ∈ t, x = 0 ∨ x = 1 := fun x hx => by simpa using hts hx
        by_cases h0 : (0 : ℝ) ∈ t <;> by_cases h1 : (1 : ℝ) ∈ t
        · refine Or.inr (Or.inr (Finset.Subset.antisymm hts fun x hx => ?_))
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h0
          · exact (Finset.mem_singleton.mp hx) ▸ h1
        · refine Or.inl (Finset.Subset.antisymm (fun x hx => ?_) (by simpa using h0))
          rcases hsub x hx with rfl | rfl
          · exact Finset.mem_singleton_self _
          · exact absurd hx h1
        · refine Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx => ?_) (by simpa using h1)))
          rcases hsub x hx with rfl | rfl
          · exact absurd hx h0
          · exact Finset.mem_singleton_self _
        · obtain ⟨a, ha⟩ := ht
          rcases hsub a ha with rfl | rfl
          · exact absurd ha h0
          · exact absurd ha h1

private theorem segment_affineIndependent :
    AffineIndependent ℝ (Subtype.val : (⋃ s ∈ segmentAbstract.faces, (s : Set ℝ)) → ℝ) := by
  have h : AffineIndependent ℝ (![0, 1] : Fin 2 → ℝ) := affineIndependent_of_ne ℝ (by norm_num)
  refine h.range.mono ?_
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
  rcases hs with rfl | rfl | rfl
  · exact ⟨0, by simpa [eq_comm] using hxs⟩
  · exact ⟨1, by simpa [eq_comm] using hxs⟩
  · rcases Finset.mem_insert.mp hxs with rfl | hx'
    · exact ⟨0, rfl⟩
    · exact ⟨1, (Finset.mem_singleton.mp hx').symm⟩

/-- The closed unit segment `[0, 1] ⊆ ℝ`: the vertices `0`, `1` and the edge between them. -/
noncomputable def unitSegment : Geometry.SimplicialComplex ℝ ℝ :=
  Geometry.SimplicialComplex.ofAffineIndependent segmentAbstract segment_affineIndependent

theorem unitSegment_faces : unitSegment.faces = {{0}, {1}, {0, 1}} := rfl

private theorem convexHull_zero_one : convexHull ℝ (({0, 1} : Finset ℝ) : Set ℝ) = Set.Icc 0 1 := by
  rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc zero_le_one]

theorem unitSegment_space : unitSegment.space = Set.Icc 0 1 := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff, unitSegment_faces]
  constructor
  · rintro ⟨s, hs, hx⟩
    rcases hs with rfl | rfl | rfl
    · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx
      simp [hx]
    · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx
      simp [hx]
    · rwa [convexHull_zero_one] at hx
  · intro hx
    exact ⟨{0, 1}, Or.inr (Or.inr rfl), by rwa [convexHull_zero_one]⟩

private theorem mem_unitSegment_vertices {v : ℝ} :
    v ∈ unitSegment.vertices ↔ v = 0 ∨ v = 1 := by
  rw [Geometry.SimplicialComplex.mem_vertices, unitSegment_faces]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Finset.singleton_inj.mp h)
    · exact Or.inr (Finset.singleton_inj.mp h)
    · have h0 : (0 : ℝ) ∈ ({v} : Finset ℝ) := h ▸ by simp
      have h1 : (1 : ℝ) ∈ ({v} : Finset ℝ) := h ▸ by simp
      rw [Finset.mem_singleton] at h0 h1
      exact absurd (h0.trans h1.symm) zero_ne_one
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

instance unitSegment_finiteVertex : Finite (Vertex unitSegment) := by
  have h : unitSegment.vertices ⊆ {0, 1} := fun v hv => by
    simpa using mem_unitSegment_vertices.mp hv
  exact ((Set.toFinite ({0, 1} : Set ℝ)).subset h).to_subtype

/-- The minimal family of normals at the probe `x`: `v - x` for the vertices `0` and `1`. -/
noncomputable def segmentNormals (x : ℝ) : Fin 2 → ℝ := ![0 - x, 1 - x]

/-- The Euler characteristic of a complex with an explicitly listed face set. -/
private theorem eulerChar_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Geometry.SimplicialComplex ℝ E) (F : Finset (Finset E))
    (h : L.faces = (F : Set (Finset E))) :
    eulerChar L = ∑ s ∈ F, (-1 : ℤ) ^ (s.card - 1) := by
  rw [eulerChar, h, finsum_mem_coe_finset]

private theorem singleton_ne_pair (a : ℝ) : ({a} : Finset ℝ) ≠ {0, 1} := fun h => by
  have := congrArg Finset.card h
  rw [Finset.card_singleton, Finset.card_pair zero_ne_one] at this
  omega

private theorem eulerChar_unitSegment : eulerChar unitSegment = 1 := by
  rw [eulerChar_eq_sum unitSegment {{0}, {1}, {0, 1}}
    (by rw [unitSegment_faces]; simp only [Finset.coe_insert, Finset.coe_singleton])]
  have h01 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp [h01]
  · simpa only [Finset.mem_singleton] using singleton_ne_pair 1
  · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj]
    exact not_or.mpr ⟨zero_ne_one, singleton_ne_pair 0⟩

private theorem segmentNormals_vertex (x : ℝ) :
    ∀ v ∈ unitSegment.vertices, ∃ i, segmentNormals x i = v - x := by
  intro v hv
  rcases mem_unitSegment_vertices.mp hv with rfl | rfl
  · exact ⟨0, by simp [segmentNormals]⟩
  · exact ⟨1, by simp [segmentNormals]⟩

private theorem segment_inversion (x : ℝ) :
    signCellEulerSum unitSegment (segmentNormals x) x =
      1 + unitSegment.space.indicator 1 x := by
  rw [signCellEulerSum_eq unitSegment x (segmentNormals x) (segmentNormals_vertex x),
    eulerChar_unitSegment, Module.finrank_self]
  ring

/-- `J = 2` at the endpoint `0`. -/
theorem unitSegment_signCellEulerSum_zero :
    signCellEulerSum unitSegment (segmentNormals 0) 0 = 2 := by
  rw [segment_inversion, Set.indicator_of_mem (by simp [unitSegment_space])]
  rfl

/-- `J = 2` at the endpoint `1`. -/
theorem unitSegment_signCellEulerSum_one :
    signCellEulerSum unitSegment (segmentNormals 1) 1 = 2 := by
  rw [segment_inversion, Set.indicator_of_mem (by simp [unitSegment_space])]
  rfl

/-- `J = 2` at the interior point `1 / 2`. -/
theorem unitSegment_signCellEulerSum_half :
    signCellEulerSum unitSegment (segmentNormals (1 / 2)) (1 / 2) = 2 := by
  rw [segment_inversion, Set.indicator_of_mem (by norm_num [unitSegment_space])]
  rfl

/-- `J = 1` at the exterior point `2`. -/
theorem unitSegment_signCellEulerSum_two :
    signCellEulerSum unitSegment (segmentNormals 2) 2 = 1 := by
  rw [segment_inversion, Set.indicator_of_notMem (by norm_num [unitSegment_space])]
  rfl

/-- At the endpoint `0` the closed threshold keeps the tied vertex `0` in both directions: the
lower-star Euler characteristic is `1` for `u = 1` (the vertex `0` alone) and for `u = -1` (the
whole segment). -/
theorem unitSegment_eulerCurve_endpoint :
    eulerCurve unitSegment (1 : ℝ) (height (1 : ℝ) 0) = 1 ∧
      eulerCurve unitSegment (-1 : ℝ) (height (-1 : ℝ) 0) = 1 := by
  constructor
  · rw [eulerCurve, eulerChar_eq_sum _ {{0}}]
    · simp
    · ext s
      rw [mem_complex_iff, unitSegment_faces, Finset.mem_coe, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hv⟩
        · rfl
        · have := hv 1 (by simp)
          norm_num [height] at this
        · have := hv 1 (by simp)
          norm_num [height] at this
      · rintro rfl
        refine ⟨Or.inl rfl, fun v hv => ?_⟩
        rw [Finset.mem_singleton] at hv
        simp [hv, height]
  · have h : (complex unitSegment (-1 : ℝ) (height (-1 : ℝ) 0)).faces = unitSegment.faces := by
      ext s
      rw [mem_complex_iff]
      refine ⟨fun h => h.1, fun hs => ⟨hs, fun v hv => ?_⟩⟩
      have hv' : v ∈ unitSegment.space := Geometry.SimplicialComplex.subset_space hs hv
      rw [unitSegment_space] at hv'
      norm_num [height]
      exact hv'.1
    rw [eulerCurve, eulerChar, h]
    exact eulerChar_unitSegment

/-- At the probe `0` the sign cell of the direction `1` or `-1` has weight `1`: its equality
subspace is the whole line, because the only vanishing normal is the zero normal. -/
private theorem cellWeight_segment {u : ℝ} (hu : u = 1 ∨ u = -1) :
    cellWeight (segmentNormals 0) (signPattern (segmentNormals 0) u) = 1 := by
  have hne : signPattern (segmentNormals 0) u ≠ 0 := fun h => by
    have := congrFun h 1
    rcases hu with rfl | rfl <;> simp [signPattern, segmentNormals] at this
  have hW : equalitySubspace (segmentNormals 0) (signPattern (segmentNormals 0) u) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun w => ?_
    rw [mem_equalitySubspace]
    intro i hi
    fin_cases i
    · simp [segmentNormals]
    · have h1 : signPattern (segmentNormals 0) u 1 ≠ 0 := by
        rcases hu with rfl | rfl <;> simp [signPattern, segmentNormals]
      exact absurd hi h1
  rw [cellWeight, hW]
  simp only [hne, ↓reduceIte, finrank_top, Module.finrank_self]
  norm_num

/-- Direct evaluation at the endpoint `0`, without the inversion theorem: the realizable sign
patterns of `(0, 1)` are those of the directions `1` and `-1`, each of weight `1`. -/
theorem unitSegment_signCellEulerSum_zero_direct :
    signCellEulerSum unitSegment (segmentNormals 0) 0 =
      eulerCurve unitSegment (1 : ℝ) (height (1 : ℝ) 0) +
        eulerCurve unitSegment (-1 : ℝ) (height (-1 : ℝ) 0) := by
  have hcon := isCellConstant_eulerCurve unitSegment 0 (segmentNormals 0)
    (segmentNormals_vertex 0)
  have hreal : ∀ σ : Fin 2 → SignType,
      σ ∈ ({signPattern (segmentNormals 0) (1 : ℝ), signPattern (segmentNormals 0) (-1 : ℝ)} :
        Finset (Fin 2 → SignType)) ↔ IsRealizable (segmentNormals 0) σ := by
    intro σ
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨1, by simp, rfl⟩
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨-1, by simp, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [Real.norm_eq_abs, abs_eq zero_le_one] at hu
      rcases hu with rfl | rfl <;> simp
  have hne : signPattern (segmentNormals 0) (1 : ℝ) ≠ signPattern (segmentNormals 0) (-1 : ℝ) :=
    fun h => by
      have := congrFun h 1
      simp [signPattern, segmentNormals] at this
  rw [signCellEulerSum, cellSum_eq_finset_sum _ _ _ hreal, Finset.sum_pair hne,
    cellWeight_segment (Or.inl rfl), cellWeight_segment (Or.inr rfl),
    hcon.apply_cellPoint (u := 1) (by simp), hcon.apply_cellPoint (u := -1) (by simp)]
  simp

/-- A family with a zero normal, a repeated normal, a proportional normal and an opposite normal,
containing `v - 0` for both vertices. -/
noncomputable def redundantNormals : Fin 6 → ℝ := ![0, 1, 2, -1, 0, 1]

/-- The redundant family gives the same sign-cell sum as the minimal one at the probe `0`. -/
theorem unitSegment_signCellEulerSum_redundant :
    signCellEulerSum unitSegment redundantNormals 0 =
      signCellEulerSum unitSegment (segmentNormals 0) 0 ∧
    signCellEulerSum unitSegment redundantNormals 0 = 2 := by
  have hn : ∀ v ∈ unitSegment.vertices, ∃ i, redundantNormals i = v - 0 := by
    intro v hv
    rcases mem_unitSegment_vertices.mp hv with rfl | rfl
    · exact ⟨0, by simp [redundantNormals]⟩
    · exact ⟨1, by simp [redundantNormals]⟩
  have h : signCellEulerSum unitSegment redundantNormals 0 =
      signCellEulerSum unitSegment (segmentNormals 0) 0 :=
    cellSum_eq_of_isCellConstant (isCellConstant_eulerCurve unitSegment 0 _ hn)
      (isCellConstant_eulerCurve unitSegment 0 _ (segmentNormals_vertex 0))
  exact ⟨h, h.trans unitSegment_signCellEulerSum_zero⟩

/-- The only face of the origin point: the vertex `0`. -/
private def originAbstract : PreAbstractSimplicialComplex ℝ where
  faces := {{0}}
  isRelLowerSet_faces := by
    intro s hs
    rcases hs with rfl
    exact ⟨by simp, fun t hts ht =>
      (Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty⟩

private theorem origin_affineIndependent :
    AffineIndependent ℝ (Subtype.val : (⋃ s ∈ originAbstract.faces, (s : Set ℝ)) → ℝ) := by
  refine (affineIndependent_of_subsingleton ℝ (fun x : ({0} : Set ℝ) => (x : ℝ))).mono ?_
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
  rcases hs with rfl
  simpa using hxs

/-- The single point `0` of the real line. -/
noncomputable def originPoint : Geometry.SimplicialComplex ℝ ℝ :=
  Geometry.SimplicialComplex.ofAffineIndependent originAbstract origin_affineIndependent

theorem originPoint_faces : originPoint.faces = {{0}} := rfl

/-- Every lower-star subcomplex of the origin point at the height of the probe `0` is the
whole point. -/
private theorem eulerCurve_originPoint (u : ℝ) : eulerCurve originPoint u (height u 0) = 1 := by
  rw [eulerCurve, eulerChar_eq_sum _ {{0}}]
  · simp
  · ext s
    rw [mem_complex_iff, originPoint_faces, Finset.coe_singleton]
    refine ⟨fun h => h.1, fun hs => ⟨hs, fun v hv => ?_⟩⟩
    rcases hs with rfl
    rw [Finset.mem_singleton.mp hv]

/-- With the zero normal only, the single realizable cell is the all-zero sphere `{1, -1}` of
weight `1 - (-1) ^ 1 = 2`, so `J = 2` at the point itself, evaluated directly. -/
theorem originPoint_signCellEulerSum_direct :
    signCellEulerSum originPoint (![0] : Fin 1 → ℝ) 0 = 2 := by
  have hpat : ∀ u : ℝ, signPattern (![0] : Fin 1 → ℝ) u = 0 := fun u => by
    funext i
    simp [signPattern]
  have hW : equalitySubspace (![0] : Fin 1 → ℝ) 0 = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun w => ?_
    rw [mem_equalitySubspace]
    intro i _
    simp
  have hreal : ∀ σ : Fin 1 → SignType, σ ∈ ({0} : Finset (Fin 1 → SignType)) ↔
      IsRealizable (![0] : Fin 1 → ℝ) σ := by
    intro σ
    constructor
    · intro h
      rw [Finset.mem_singleton] at h
      exact ⟨1, by simp, (hpat 1).trans h.symm⟩
    · rintro ⟨u, -, rfl⟩
      exact Finset.mem_singleton.mpr (hpat u)
  rw [signCellEulerSum, cellSum_eq_finset_sum _ _ _ hreal, Finset.sum_singleton,
    eulerCurve_originPoint, cellWeight, hW]
  simp

/-! ### The filled unit square and its boundary in the plane -/

/-- The first coordinates of the corners. -/
private def xCoord : Fin 4 → ℕ := ![0, 1, 1, 0]

/-- The second coordinates of the corners. -/
private def yCoord : Fin 4 → ℕ := ![0, 0, 1, 1]

private theorem vertex_zero (j : Fin 4) : unitSquareVertex j 0 = (xCoord j : ℝ) := by
  fin_cases j <;> simp [unitSquareVertex, unitSquareSite, castPoint_apply_zero, xCoord]

private theorem vertex_one (j : Fin 4) : unitSquareVertex j 1 = (yCoord j : ℝ) := by
  fin_cases j <;> simp [unitSquareVertex, unitSquareSite, castPoint_apply_one, yCoord]

private theorem unitSquareVertex_injective : Function.Injective unitSquareVertex := by
  intro a b h
  have hx : xCoord a = xCoord b := by
    have := congrArg (fun p : Plane => p 0) h
    simpa only [vertex_zero, Nat.cast_inj] using this
  have hy : yCoord a = yCoord b := by
    have := congrArg (fun p : Plane => p 1) h
    simpa only [vertex_one, Nat.cast_inj] using this
  clear h
  revert a b
  decide +revert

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
  rw [eulerChar_eq_sum K _ hf, Finset.sum_image fun a _ b _ hab =>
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

/-- The normals `v - x` for the four corners of the unit square. -/
noncomputable def squareNormals (x : Plane) : Fin 4 → Plane := fun j => unitSquareVertex j - x

/-- The four probe points: interior `(1/2, 1/2)`, edge point `(1/2, 0)`, corner `(0, 0)` and
exterior point `(2, 1/2)`. -/
noncomputable def squareProbe : Fin 4 → Plane :=
  ![!₂[1 / 2, 1 / 2], !₂[1 / 2, 0], !₂[0, 0], !₂[2, 1 / 2]]

private theorem eulerChar_unitSquareAC : eulerChar unitSquareACComplex = 1 := by
  rw [eulerChar_of_labels mem_unitSquareAC_faces_iff]
  decide

private theorem eulerChar_unitSquareBoundary : eulerChar unitSquareBoundary = 0 := by
  rw [eulerChar_of_labels mem_unitSquareBoundary_faces_iff]
  decide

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

/-- On the filled unit square `J = 0` on the square and `J = 1` outside it. -/
theorem unitSquareAC_signCellEulerSum :
    (fun j => signCellEulerSum unitSquareACComplex (squareNormals (squareProbe j))
      (squareProbe j)) = ![0, 0, 0, 1] := by
  funext j
  fin_cases j
  exacts [unitSquareAC_value_of_mem probe0_mem_AC, unitSquareAC_value_of_mem probe1_mem_AC,
    unitSquareAC_value_of_mem probe2_mem_AC, unitSquareAC_value_of_notMem probe3_notMem_AC]

/-- On the boundary of the unit square `J = -1` on the boundary and `J = 0` elsewhere, in
particular at the interior point. -/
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
