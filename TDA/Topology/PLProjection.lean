import TDA.Topology.SubdivisionRealization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear projections of finite PL realizations

Affine interpolation of vertex positions commutes with continuous linear maps.
In the Euclidean plane, projection onto a unit direction is nonexpansive.
-/

open TDA.Simplicial
open scoped InnerProductSpace

namespace TDA.Topology.SubdivisionRealization

/-- Postcomposing affine interpolation at any subdivision depth with a continuous linear
map is affine interpolation of the postcomposed vertex placement. -/
theorem comp_realize {V E F : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (p : V → E) (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    L.toContinuousMap.comp (realize p K n) = realize (L ∘ p) K n := by
  have h : L.toContinuousMap.comp (realize p K 0) = realize (L ∘ p) K 0 := by
    ext x
    change L (∑ v, x.val.weights v • p v) = ∑ v, x.val.weights v • L (p v)
    simp [map_sum]
  rw [realize_eq_comp_projection K p n, realize_eq_comp_projection K (L ∘ p) n]
  ext1 x
  exact ContinuousMap.congr_fun h (barycentricProjection K n x)

end TDA.Topology.SubdivisionRealization

namespace TDA.Topology.PLProjection

/-- A continuous linear functional with operator norm at most one is nonexpansive
for the Euclidean distance in the plane. -/
theorem abs_sub_le_of_opNorm_le_one (ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hℓ : ‖ℓ‖ ≤ 1) (x y : EuclideanSpace ℝ (Fin 2)) :
    |ℓ x - ℓ y| ≤ ‖x - y‖ := by
  rw [← map_sub, ← Real.norm_eq_abs]
  calc
    ‖ℓ (x - y)‖ ≤ ‖ℓ‖ * ‖x - y‖ := ℓ.le_opNorm _
    _ ≤ ‖x - y‖ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hℓ (norm_nonneg (x - y))

/-- Taking inner products with a Euclidean unit direction is nonexpansive in the plane. -/
theorem abs_inner_sub_le_of_norm_eq_one (u : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (x y : EuclideanSpace ℝ (Fin 2)) :
    |⟪u, x⟫_ℝ - ⟪u, y⟫_ℝ| ≤ ‖x - y‖ := by
  simpa only [innerSL_apply_apply] using
    abs_sub_le_of_opNorm_le_one (innerSL ℝ u)
      (by rw [innerSL_apply_norm, hu]) x y

end TDA.Topology.PLProjection
