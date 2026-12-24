import Init.Core
import Init.Data.Zero
import Init.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.TypeTags
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import TDA.Filtration.CompatibleOrder
import TDA.Filtration.CompatibleOrderExistence
import TDA.Filtration.FilterFunction
import TDA.Filtration.OrderingEquivalent
import TDA.Persistence.Diagram
import TDA.Persistence.DiagramCalculus
import TDA.Persistence.SublevelDiagram
import TDA.Persistence.SublevelLossDerivative
import TDA.Persistence.TotalPersistence
import TDA.Persistence.TotalPersistenceRegularity
import TDA.Simplicial.Bridge

/-!
# Client statements for total persistence as a differentiable loss

Regression fixtures for #1270, family 8 of the downstream-use audit (#1207). Each statement is
written as a downstream client writes it: the file opens no scope and declares no instance.

* A `C¹` family of real filters on a finite complex whose face order is constant on an open
  set: degree-two total persistence of its degree-`p` diagram is `C¹` near every parameter
  of that set.
* Degree-two total persistence sums the squared lengths of the finite bars.
-/

namespace TDA.Persistence.TotalPersistenceLossClientExamples

/-- The degree-two total persistence of a `C¹` filter family with constant face order is `C¹`
near the base parameter. -/
theorem squaredTotalPersistence_c1_near {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)}
    [Fintype (TDA.Simplicial.TotalFace K)] (k : Type) [Field k]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → TDA.Filtration.FilterFunction K ℝ) {x₀ : E} (p : ℕ) {U : Set E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hF : ∀ s : TDA.Simplicial.TotalFace K, ContDiffOn ℝ 1 (fun x => (F x).value s) U)
    (hord : ∀ x ∈ U, TDA.Filtration.OrderingEquivalent (F x₀) (F x)) :
    ∃ N : Set E, IsOpen N ∧ x₀ ∈ N ∧ N ⊆ U ∧
      ContDiffOn ℝ 1 (fun x => (TDA.Persistence.dgm k (F x) p).totalPersistence 2) N := by
  obtain ⟨e⟩ := TDA.Filtration.exists_compatibleOrder (F x₀)
  exact TDA.Persistence.sublevelDiagramScalarLoss_c1_neighborhood k F e p hU hx₀ hF hord _
    (TDA.Persistence.totalPersistence_c1ThroughAllRepresentatives (by decide) (by decide) _)

/-- The degree-two total persistence of an ordered presentation is the sum of the squared
finite endpoint differences. -/
theorem squaredTotalPersistence_orderedQ (m n : ℕ)
    (z : TDA.Persistence.DiagramCoordinates m n) :
    (TDA.Persistence.orderedQ m n z).totalPersistence 2 =
      ∑ i : Fin m, ((z.1 i).2 - (z.1 i).1) ^ 2 := by
  rw [TDA.Persistence.totalPersistence_orderedQ (by decide)]
  exact Finset.sum_congr rfl fun i _ => sq_abs _

example (b : ℝ) :
    let D : Diagram ℝ := orderedQ 0 1 (Fin.elim0, fun _ => b)
    D.totalPersistence 3 ≤ Fintype.card D.finiteOccurrences * (-1 : ℝ) ^ 3 := by
  intro D
  apply totalPersistence_le_card_mul_pow D 3 (-1)
  intro x hx
  have h : finitePart D.points = 0 := by simp [D, finitePart_orderedQ]
  simpa [h] using hx

end TDA.Persistence.TotalPersistenceLossClientExamples
