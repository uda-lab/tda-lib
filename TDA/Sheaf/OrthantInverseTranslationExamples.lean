import TDA.Sheaf.OrthantInverseTranslation
import TDA.Sheaf.OrthantLocalization

/-! Inverse-translation witnesses on the orthant basis in the plane. -/

open CategoryTheory TDA.Sheaf.OrthantSheaf TDA.Persistence
open scoped NNReal TDA.Persistence

namespace TDA.Sheaf.OrthantInverseTranslationExamples

variable {k : Type} [Field k] {r : ℝ≥0}

/-- An actual coordinate witness gives two source-shift arrows between the orthant images at
the same radius, with the double-restriction equations. -/
noncomputable example {M N : PModule.{0,0,0} k (Fin 2 → ℝ)} (w : CoordinateInterleaving r M N) :
    SourceInterleaving r (((orthantBasis 2).Q _).obj M) (((orthantBasis 2).Q _).obj N) :=
  (sourceInterleavingEquiv r _ _).symm (orthantOfCoordinateInterleaving w)

/-- Evaluating the two adjoints on the basic opens gives a coordinate interleaving. -/
noncomputable example {F G : (orthantSpace 2).Sheaf (ModuleCat.{0} k)}
    (w : SourceInterleaving r F G) :
    CoordinateInterleaving r (((orthantBasis 2).B _).obj F) (((orthantBasis 2).B _).obj G) :=
  orthantToCoordinateInterleaving (sourceInterleavingEquiv r F G w)

/-- At radius zero the adjoint source restriction is the shift transition. -/
example (F : (orthantSpace 2).Sheaf (ModuleCat.{0} k)) :
    (inverseTranslationAdjunction _ 0).homEquiv F F (sourceTransition 0 F) =
      ((orthantTranslation 2).transition _ 0).app F :=
  homEquiv_sourceTransition _ _

/-- The two sides of the diagonal cube have gauge one. -/
example : gauge (Set.Icc (-1 : Fin 2 → ℝ) 1) ![-1, 1] = 1 := by
  rw [gauge_diagonal_cube]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> norm_num
  · simpa using norm_le_pi_norm (![-1, 1] : Fin 2 → ℝ) 1

end TDA.Sheaf.OrthantInverseTranslationExamples
