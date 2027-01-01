import TDA.Persistence.RipsQTame

universe u v

namespace ComparatorStatement.TDA.Persistence.Rips

open CategoryTheory _root_.TDA.Filtration _root_.TDA.Simplicial Set Metric
open scoped NNReal

variable {X : Type u} [LinearOrder X] [MetricSpace X]

theorem qTame_of_totallyBounded (k : Type v) [Field k]
    (hX : TotallyBounded (univ : Set X)) (n : ℕ) :
    _root_.TDA.Persistence.PModule.QTame
      (_root_.TDA.Persistence.sublevelModule k
        (_root_.TDA.Filtration.Rips.filter (inferInstance : MetricSpace X)) n) := by
  exact _root_.TDA.Persistence.Rips.qTame_of_totallyBounded k hX n

end ComparatorStatement.TDA.Persistence.Rips
