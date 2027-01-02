import ComparatorChallenge.ReferenceReebComponents
import ComparatorChallenge.ReferenceReebInterval

open Set CategoryTheory
open scoped NNReal

universe u

namespace TDA.Reeb

open OpenInterval

section IntervalComponents

variable {X : Type u} [TopologicalSpace X]

def intervalComponents (f : C(X, ℝ)) : OpenInterval ⥤ Type u :=
  toOpensFunctor ⋙ componentFunctor f

end IntervalComponents

end TDA.Reeb
