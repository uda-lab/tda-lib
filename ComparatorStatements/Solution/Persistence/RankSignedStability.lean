import TDA.Persistence.RankSignedStability

universe u

namespace ComparatorStatement.TDA.Persistence

open _root_.TDA.Persistence
open CategoryTheory CategoryTheory.Limits _root_.TDA.Persistence.CoordinateShift
open scoped _root_.TDA.Persistence NNReal ENNReal ZeroObject

variable {k : Type u} [Field k] {n : ℕ}

theorem finitelyPresented_signedHookBottleneckDistance_le
    (hn : 1 ≤ n) (M N : PModule.{u,0,u} k (Fin n → ℝ))
    (hM : GradedFree.FinitelyPresented.{u,0,0} (R := k) (P := Fin n → ℝ) M)
    (hN : GradedFree.FinitelyPresented.{u,0,0} (R := k) (P := Fin n → ℝ) N)
    (R : MinimalFiniteRankProjectiveResolution (k := k) (M := M))
    (S : MinimalFiniteRankProjectiveResolution (k := k) (M := N)) :
    signedHookBottleneckDissimilarity (k := k)
        (R.signedHookBarcode (k := k) (n := n) M hM)
        (S.signedHookBarcode (k := k) (n := n) N hN) ≤
      (((2 * n - 1 : ℕ) : ℝ≥0∞) ^ 2) * coordinateInterleavingDistance M N := by
  exact _root_.TDA.Persistence.finitelyPresented_signedHookBottleneckDistance_le hn M N hM hN R S

end ComparatorStatement.TDA.Persistence
