import TDA.Topology.DirectionalBettiInversion
import TDA.Topology.DirectionalEulerInversionExamples

/-!
# Fixtures for support recovery from directional Betti numbers

* The Euler–Poincaré formula on the closed unit segment: its face complex is a cone, so its
  homology has dimension `1` in degree `0` and `0` above, and `eulerChar unitSegment = 1` follows
  from the homology alone.
-/

set_option autoImplicit false

open Module TDA.Simplicial
open TDA.Topology.DirectionalLowerStar TDA.Topology.DirectionalEulerInversionExamples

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

private noncomputable abbrev betti (K : Geometry.SimplicialComplex ℝ ℝ)
    (u t : ℝ) (n : ℕ) : ℕ :=
  finrank ℚ (simplicialHomologyOrderFree
    (complex K u t).toPreAbstractSimplicialComplex ℚ n)

example : ∃ u : ℝ, ‖u‖ = 1 ∧ ∃ (t : ℝ) (n : ℕ),
    betti unitSegment u t n ≠ betti originPoint u t n := by
  by_contra h
  push Not at h
  have hvertices : originPoint.vertices ⊆ {(0 : ℝ)} := by
    intro x hx
    rw [Geometry.SimplicialComplex.mem_vertices, originPoint_faces] at hx
    simpa using hx
  let _ : Finite (Vertex originPoint) := ((Set.finite_singleton 0).subset hvertices).to_subtype
  have hspace := space_eq_of_finrank_simplicialHomologyOrderFree_eq
    (by simp) unitSegment originPoint ℚ h
  have hmem : (1 : ℝ) ∈ unitSegment.space := by norm_num [unitSegment_space]
  rw [hspace, Geometry.SimplicialComplex.mem_space_iff, originPoint_faces] at hmem
  obtain ⟨face, hface, hx⟩ := hmem
  rw [Set.mem_singleton_iff.mp hface, Finset.coe_singleton, convexHull_singleton] at hx
  norm_num at hx

end TDA.Topology.DirectionalBettiInversionExamples
