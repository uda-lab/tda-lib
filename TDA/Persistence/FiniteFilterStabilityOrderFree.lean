import TDA.Persistence.SublevelDiagramOrderFreeTransport
import TDA.Persistence.FiniteFilterStability

set_option autoImplicit false

universe u v

namespace TDA.Persistence

open TDA.Simplicial TDA.Filtration

noncomputable section

variable {V : Type u} {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]

private local instance orderFreeStabilityDefaultOrder : LinearOrder V :=
  IsWellOrder.linearOrder WellOrderingRel

private theorem faceSupDifference_toSupport_le (f g : FilterFunction K ℝ) :
    faceSupDifference f.toSupport.{u, v, 0} g.toSupport.{u, v, 0} ≤
      faceSupDifference f g := by
  apply (faceSupDifference_le_iff f.toSupport.{u, v, 0} g.toSupport.{u, v, 0}
    (faceSupDifference f g)).2
  refine ⟨faceSupDifference_nonneg f g, fun t => ?_⟩
  let s : TotalFace K := (totalFaceRelabelEquiv.{u, v} K).symm t
  have he : totalFaceRelabelEquiv.{u, v} K s = t :=
    (totalFaceRelabelEquiv.{u, v} K).apply_symm_apply t
  have hf : f.toSupport.{u, v, 0}.value t = f.value s := by
    rw [← he]
    exact FilterFunction.toSupport_value.{u, v, 0} f s
  have hg : g.toSupport.{u, v, 0}.value t = g.value s := by
    rw [← he]
    exact FilterFunction.toSupport_value.{u, v, 0} g s
  rw [hf, hg]
  exact abs_face_difference_le f g s

/-- Bottleneck stability for finite-face filters with no vertex-order or field-universe
restriction. -/
theorem bottleneck_dgmOrderFree_le_faceSupDifference (k : Type v) [Field k]
    (f g : FilterFunction K ℝ) (n : ℕ) :
    bottleneck (dgmOrderFree k f n) (dgmOrderFree k g n) ≤
      ENNReal.ofReal (faceSupDifference f g) := by
  have h := bottleneck_dgm_le_faceSupDifference k
    f.toSupport.{u, v, 0} g.toSupport.{u, v, 0} n
  exact h.trans (ENNReal.ofReal_le_ofReal (faceSupDifference_toSupport_le f g))

/-- A uniform face-value error bounds the order-free bottleneck distance by the same error. -/
theorem bottleneck_dgmOrderFree_le_of_abs_sub_le (k : Type v) [Field k]
    (f g : FilterFunction K ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s : TotalFace K, |f.value s - g.value s| ≤ ε) (n : ℕ) :
    bottleneck (dgmOrderFree k f n) (dgmOrderFree k g n) ≤ ENNReal.ofReal ε :=
  (bottleneck_dgmOrderFree_le_faceSupDifference k f g n).trans
    (ENNReal.ofReal_le_ofReal ((faceSupDifference_le_iff f g ε).2 ⟨hε, h⟩))

end

end TDA.Persistence
