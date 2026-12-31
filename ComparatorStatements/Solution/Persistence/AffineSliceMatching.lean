import TDA.Persistence.AffineSliceMatching

universe u

namespace ComparatorStatement.TDA.Persistence

theorem sliceMatchingDistance_le_coordinateInterleavingDistance :
  ∀ {n : ℕ} [inst : NeZero.{0} n] {k : Type u} [inst_1 : Field.{u} k] (M N :
  TDA.Persistence.PModule.{u, 0, u} k (Fin n → ℝ)) (hM :
  TDA.Persistence.GradedFree.FinitelyPresented.{u, 0, 0} M) (hN :
  TDA.Persistence.GradedFree.FinitelyPresented.{u, 0, 0} N), LE.le.{0}
  (TDA.Persistence.sliceMatchingDistance.{u} M N hM hN)
  (TDA.Persistence.coordinateInterleavingDistance.{u, u} M N) := by
  exact _root_.TDA.Persistence.sliceMatchingDistance_le_coordinateInterleavingDistance

end ComparatorStatement.TDA.Persistence
