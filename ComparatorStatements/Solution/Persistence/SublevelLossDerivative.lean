import TDA.Persistence.SublevelLossDerivative

universe u v

namespace ComparatorStatement.TDA.Persistence

theorem sublevelDiagramScalarLoss_hasFDerivAt :
  ∀ {V : Type u} [inst : LinearOrder.{u} V] (k : Type u) [inst_1 : Field.{u} k] {K :
  PreAbstractSimplicialComplex.{u} V} [inst_2 : Fintype.{u} (TDA.Simplicial.TotalFace.{u}
  K)] {E : Type v} [inst_3 : NormedAddCommGroup.{v} E] [inst_4 : NormedSpace.{0, v} ℝ E]
  (F : E → TDA.Filtration.FilterFunction.{u, 0} K ℝ) {x₀ : E} (e :
  TDA.Filtration.CompatibleOrder.{u, 0} (F x₀)) (p : ℕ) {U : Set.{v} E}, IsOpen.{v} U →
  Membership.mem.{v, v} U x₀ → (∀ (s : TDA.Simplicial.TotalFace.{u} K), ContDiffOn.{0, v,
  0} ℝ 1 (fun x => TDA.Filtration.FilterFunction.value.{u, 0} (F x) s) U) → (∀ (x : E),
  Membership.mem.{v, v} U x → TDA.Filtration.OrderingEquivalent.{u, 0, 0} (F x₀) (F x)) →
  ∀ (W : TDA.Persistence.Diagram.{0} ℝ → ℝ), TDA.Persistence.C1ThroughAllRepresentatives W
  (TDA.Persistence.dgm.{u, 0} k (F x₀) p) → HasFDerivAt.{0, v, 0} (fun x => W
  (TDA.Persistence.dgm.{u, 0} k (F x) p)) (∑ s, HSMul.hSMul.{0, v, v}
  (TDA.Persistence.faceLossCoefficient.{u, v} k F e p W s) (fderiv.{0, v, 0} ℝ (fun x =>
  TDA.Filtration.FilterFunction.value.{u, 0} (F x) s) x₀)) x₀ := by
  exact _root_.TDA.Persistence.sublevelDiagramScalarLoss_hasFDerivAt

end ComparatorStatement.TDA.Persistence
