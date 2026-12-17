import TDA.Persistence.FinitePresentation
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false

/-!
# Finite matrix presentations

A finite matrix presentation assigns grades to generator and relation occurrences.
Its support condition makes every matrix row homogeneous at its relation grade.
Regrading changes only those grades.
-/

universe u v x

namespace TDA.Persistence

/-- A finite graded presentation specified by its coefficient matrix. -/
structure MatrixPresentation (k : Type u) [Field k] (P : Type v) [Preorder P]
    (g r : ℕ) where
  /-- The grade of each generator occurrence. -/
  generatorGrade : Fin g → P
  /-- The grade of each relation occurrence. -/
  relationGrade : Fin r → P
  /-- The coefficient in row `i` and generator column `j`. -/
  coefficients : Matrix (Fin r) (Fin g) k
  /-- A nonzero coefficient can only involve a generator available at that relation. -/
  support : ∀ i j, coefficients i j ≠ 0 → generatorGrade j ≤ relationGrade i

namespace MatrixPresentation

variable {k : Type u} [Field k] {P : Type v} [Preorder P]
variable {g r : ℕ}

/-- The graded free family on the generator occurrences. -/
def generators (X : MatrixPresentation k P g r) : GradedFree.GradedGenerators.{v,0} P where
  Carrier := Fin g
  grade := X.generatorGrade

/-- The graded free family on the relation occurrences. -/
def relations (X : MatrixPresentation k P g r) : GradedFree.GradedGenerators.{v,0} P where
  Carrier := Fin r
  grade := X.relationGrade

/-- The homogeneous vector represented by a relation row. -/
noncomputable def relationVector (X : MatrixPresentation k P g r) (i : Fin r) :
    (GradedFree.module (R := k) X.generators).obj (X.relationGrade i) := by
  classical
  let vector : Fin g →₀ k := Finsupp.equivFunOnFinite.symm (X.coefficients i)
  have hvector : vector ∈
      Finsupp.supported k k {j | X.generatorGrade j ≤ X.relationGrade i} := by
    rw [Finsupp.mem_supported']
    intro j hj
    have hz : X.coefficients i j = 0 := by
      by_contra hne
      exact hj (X.support i j hne)
    simpa [vector] using hz
  exact ⟨vector, hvector⟩

/-- Each coordinate of a relation vector is its matrix coefficient. -/
@[simp] theorem relationVector_apply (X : MatrixPresentation k P g r)
    (i : Fin r) (j : Fin g) : (X.relationVector i).val j = X.coefficients i j := by
  change (Finsupp.equivFunOnFinite.symm (X.coefficients i)) j = _
  exact congrFun (Finsupp.coe_equivFunOnFinite_symm (X.coefficients i)) j

/-- The actual graded-free presentation whose relation map is induced by the matrix rows. -/
noncomputable def toPresentation (X : MatrixPresentation k P g r) :
    GradedFree.Presentation.{u,v,0} (R := k) (P := P) :=
  GradedFree.Presentation.ofRelations X.generators X.relations (relationVector X)

/-- The matrix presentation retains its declared generator family. -/
@[simp] theorem toPresentation_generators (X : MatrixPresentation k P g r) :
    X.toPresentation.generators = X.generators := rfl

/-- The matrix presentation retains its declared relation family. -/
@[simp] theorem toPresentation_relations (X : MatrixPresentation k P g r) :
    X.toPresentation.relations = X.relations := rfl

/-- The relation map of the matrix presentation sends each relation generator
to its declared matrix row at the row's grade. -/
@[simp] theorem toPresentation_relation_at_birth (X : MatrixPresentation k P g r)
    (i : Fin r) :
    (X.toPresentation.relationMap.app (X.relationGrade i))
        (GradedFree.birth X.relations i) = X.relationVector i := by
  exact GradedFree.Presentation.ofRelations_at_birth
    X.generators X.relations (X.relationVector) i

/-- Both occurrence carriers are finite. -/
theorem toPresentation_finite (X : MatrixPresentation k P g r) :
    X.toPresentation.IsFinite := by
  exact ⟨inferInstanceAs (Finite (Fin g)), inferInstanceAs (Finite (Fin r))⟩

/-- The module presented by a finite coefficient matrix is finitely presented. -/
theorem finitelyPresented (X : MatrixPresentation k P g r) :
    GradedFree.FinitelyPresented.{u,v,0} X.toPresentation.presented :=
  X.toPresentation.finitelyPresented X.toPresentation_finite

/-- Regrade both occurrence families by a monotone map, retaining the matrix. -/
def regrade {Q : Type x} [Preorder Q] (X : MatrixPresentation k P g r)
    (l : P → Q) (hl : Monotone l) : MatrixPresentation k Q g r where
  generatorGrade := l ∘ X.generatorGrade
  relationGrade := l ∘ X.relationGrade
  coefficients := X.coefficients
  support i j hij := hl (X.support i j hij)

/-- Regrading changes only the occurrence grades, not the matrix entries. -/
@[simp] theorem regrade_coefficients {Q : Type x} [Preorder Q]
    (X : MatrixPresentation k P g r) (l : P → Q) (hl : Monotone l) :
    (X.regrade l hl).coefficients = X.coefficients := rfl

end MatrixPresentation

end TDA.Persistence
