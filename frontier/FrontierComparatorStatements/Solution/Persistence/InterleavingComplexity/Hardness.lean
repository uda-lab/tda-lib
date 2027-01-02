import TDAFrontier.Persistence.InterleavingComplexity.Hardness

open _root_.TDA.Persistence.InterleavingComplexity _root_.TDA.Persistence.RationalPresentationInput
open Cslib.Complexity Cslib.Complexity.PromiseProblem Turing.MultiTapeTM
open scoped ENNReal

namespace ComparatorStatement.TDA.Persistence.InterleavingComplexity

theorem one_npComplete : NPComplete encPair problem := by
  exact _root_.TDA.Persistence.InterleavingComplexity.one_npComplete

theorem distancePromise_npHard : PromiseProblem.NPHard encPair distancePromise := by
  exact _root_.TDA.Persistence.InterleavingComplexity.distancePromise_npHard

theorem estimator_implies_P_eq_NP (c : ℝ≥0∞) (e : PairCode → ℚ)
    (hc₁ : 1 ≤ c) (hc₃ : c < 3)
    (he : ComputableInPolyTime e encPair encRat)
    (hyes : ∀ z ∈ distancePromise.yes,
      1 ≤ ENNReal.ofReal (e z : ℝ) ∧
        ENNReal.ofReal (e z : ℝ) ≤ c * 1)
    (hno : ∀ z ∈ distancePromise.no,
      3 ≤ ENNReal.ofReal (e z : ℝ) ∧
        ENNReal.ofReal (e z : ℝ) ≤ c * 3)
    {α : Type*} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  exact _root_.TDA.Persistence.InterleavingComplexity.estimator_implies_P_eq_NP c e hc₁ hc₃ he hyes hno enc

end ComparatorStatement.TDA.Persistence.InterleavingComplexity
