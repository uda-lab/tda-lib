import ComparatorChallenge.ReferenceReebConstructibleQuotient
import ComparatorChallenge.ReferenceReebGeometricThickening

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb

theorem isConstructibleSpace_thickening_of_isConstructibleSpace {A : Over (TopCat.of ℝ)}
    (hA : IsConstructibleSpace A) (ε : ℝ≥0) :
    IsConstructibleSpace ((GeometricThickening.functor ε).obj A) := by
  sorry

end TDA.Reeb
