import TDA.Topology.PLProjection

/-! # Euclidean projection and vertex-height examples -/

open TDA.Simplicial
open scoped InnerProductSpace

namespace TDA.Topology.PLProjectionExamples

open PLProjection SubdivisionRealization

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def axis : Plane := !₂[1, 0]
private def c : ℝ := (Real.sqrt 2)⁻¹
private def diagonal : Plane := !₂[c, c]
private def mixed : Plane := !₂[c, -c]
private def doubleAxis : Plane := !₂[2, 0]

private theorem inner_plane (u x : Plane) :
    ⟪u, x⟫_ℝ = x 0 * u 0 + x 1 * u 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

private theorem norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem c_pos : 0 < c := by
  unfold c
  positivity

private theorem c_sq : c ^ 2 = 1 / 2 := by
  unfold c
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem axis_unit : ‖axis‖ = 1 := by
  have h := norm_sq_plane axis
  change ‖axis‖ ^ 2 = (1 : ℝ) ^ 2 + 0 ^ 2 at h
  nlinarith [norm_nonneg axis]

private theorem diagonal_unit : ‖diagonal‖ = 1 := by
  have h := norm_sq_plane diagonal
  change ‖diagonal‖ ^ 2 = c ^ 2 + c ^ 2 at h
  nlinarith [norm_nonneg diagonal, c_sq]

private theorem mixed_unit : ‖mixed‖ = 1 := by
  have h := norm_sq_plane mixed
  change ‖mixed‖ ^ 2 = c ^ 2 + (-c) ^ 2 at h
  nlinarith [norm_nonneg mixed, c_sq]

example (x y : Plane) :
    ⟪axis, x⟫_ℝ = x 0 ∧ |⟪axis, x⟫_ℝ - ⟪axis, y⟫_ℝ| ≤ ‖x - y‖ := by
  refine ⟨?_, abs_inner_sub_le_of_norm_eq_one axis axis_unit x y⟩
  rw [inner_plane]
  change x 0 * 1 + x 1 * 0 = x 0
  simp

example :
    (∀ x y : Plane, |⟪diagonal, x⟫_ℝ - ⟪diagonal, y⟫_ℝ| ≤ ‖x - y‖) ∧
      |⟪diagonal, !₂[1, 1]⟫_ℝ - ⟪diagonal, 0⟫_ℝ| = ‖(!₂[1, 1] : Plane)‖ := by
  refine ⟨abs_inner_sub_le_of_norm_eq_one diagonal diagonal_unit, ?_⟩
  rw [inner_zero_right, sub_zero, inner_plane]
  change |1 * c + 1 * c| = ‖(!₂[1, 1] : Plane)‖
  have hc : 0 ≤ c := c_pos.le
  rw [abs_of_nonneg (by positivity)]
  have h := norm_sq_plane (!₂[1, 1] : Plane)
  change ‖(!₂[1, 1] : Plane)‖ ^ 2 = (1 : ℝ) ^ 2 + 1 ^ 2 at h
  apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
  nlinarith [c_sq]

example :
    ‖doubleAxis‖ = 2 ∧
      ‖axis - 0‖ < |⟪doubleAxis, axis⟫_ℝ - ⟪doubleAxis, 0⟫_ℝ| := by
  constructor
  · have h := norm_sq_plane doubleAxis
    change ‖doubleAxis‖ ^ 2 = (2 : ℝ) ^ 2 + 0 ^ 2 at h
    nlinarith [norm_nonneg doubleAxis]
  · rw [sub_zero, axis_unit, inner_zero_right, sub_zero, inner_plane]
    change (1 : ℝ) < |1 * 2 + 0 * 0|
    norm_num

example (x y : Plane) :
    ⟪mixed, !₂[0, 1]⟫_ℝ = -c ∧ |⟪mixed, x⟫_ℝ - ⟪mixed, y⟫_ℝ| ≤ ‖x - y‖ := by
  refine ⟨?_, abs_inner_sub_le_of_norm_eq_one mixed mixed_unit x y⟩
  rw [inner_plane]
  change 0 * c + 1 * (-c) = -c
  simp

private abbrev edge : PreAbstractSimplicialComplex (Fin 2) := ⊤
private def placement : Fin 2 → Plane := ![!₂[0, 0], !₂[0, 1]]
private def vertex0 : Realization edge := vertexPoint edge 0 (Finset.singleton_nonempty _)
private def vertex1 : Realization edge := vertexPoint edge 1 (Finset.singleton_nonempty _)

private def projectedHeight (u : Plane) : C(Realization edge, ℝ) :=
  (innerSL ℝ u).toContinuousMap.comp (realize placement edge 0)

private theorem projectedHeight_vertex (u : Plane) (i : Fin 2)
    (hi : ({i} : Finset (Fin 2)) ∈ edge) :
    projectedHeight u (vertexPoint edge i hi) = ⟪u, placement i⟫_ℝ := by
  calc
    _ = realize (innerSL ℝ u ∘ placement) edge 0 (vertexPoint edge i hi) :=
      ContinuousMap.congr_fun (comp_realize (innerSL ℝ u) placement edge 0) _
    _ = _ := realize_vertexPoint edge (innerSL ℝ u ∘ placement) 0 i hi

example :
    projectedHeight axis vertex0 = projectedHeight axis vertex1 ∧
      projectedHeight diagonal vertex0 ≠ projectedHeight diagonal vertex1 := by
  simp only [vertex0, vertex1, projectedHeight_vertex]
  change ⟪axis, !₂[0, 0]⟫_ℝ = ⟪axis, !₂[0, 1]⟫_ℝ ∧
    ⟪diagonal, !₂[0, 0]⟫_ℝ ≠ ⟪diagonal, !₂[0, 1]⟫_ℝ
  simp only [inner_plane]
  change 0 * (1 : ℝ) + 0 * 0 = 0 * 1 + 1 * 0 ∧ 0 * c + 0 * c ≠ 0 * c + 1 * c
  simpa using (ne_of_gt c_pos).symm

end

end TDA.Topology.PLProjectionExamples
