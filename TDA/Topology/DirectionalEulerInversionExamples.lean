import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import TDA.Topology.DirectionalEulerInversion
import TDA.Topology.DirectionalSquareExamples

/-!
# Fixtures for the sign-cell Euler inversion

On the real line (`finrank ℝ ℝ = 1`) the inversion identity reads `J = χ(K) + 1_{|K|}(x)`. The
closed unit segment has `J = 2` at both endpoints and at an interior point and `J = 1` outside it;
at the endpoint `0` the sum is also evaluated directly from the sign cells, where the closed
threshold keeps the tied vertex. A single point evaluates the weight `2` of the all-zero sphere
directly, and a family with zero, repeated and proportional normals gives the same sum as the
minimal family.
-/

set_option autoImplicit false

open TDA.Topology.SignCell TDA.Topology.DirectionalLowerStar
open scoped RealInnerProductSpace

namespace TDA.Topology.DirectionalEulerInversionExamples

/-! ### The unit segment on the real line -/

/-- The faces of the unit segment: the two vertices and the edge. -/
private noncomputable def segmentAbstract : PreAbstractSimplicialComplex ℝ where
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

section
open scoped Classical

example : cellSum (fun _ : Unit => (1 : ℝ)) (openHemispheresIndicator {1}) = 1 := by
  have hpos : ∃ u : ℝ, ∀ a ∈ ({1} : Finset ℝ), 0 < ⟪a, u⟫ := by
    refine ⟨1, ?_⟩
    norm_num [real_inner_comm]
  rw [cellSum_openHemispheresIndicator _ {1} (by simp) (by simp), ite_eq_left hpos]
  simp

example (n : Unit → ℝ) :
    cellSum n (fun _ => 1) = cellSum n (fun u => if u = 0 then 0 else 1) ∧
      (fun _ : ℝ => (1 : ℤ)) 0 ≠ (fun u : ℝ => if u = 0 then (0 : ℤ) else 1) 0 := by
  refine ⟨cellSum_congr_of_norm_eq_one n ?_, by simp⟩
  intro u hu
  have hne : u ≠ 0 := by
    rintro rfl
    simp at hu
  simp [hne]

end

end TDA.Topology.DirectionalEulerInversionExamples
