import TDA.Persistence.MatrixPresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false

universe u v

namespace TDA.Persistence

variable {k : Type u} [Field k] {P : Type v} [Preorder P] {g r : ℕ}

namespace MatrixPresentation

/-- The linear map whose image is spanned by all relation rows of the matrix. -/
def coefficientMap (X : MatrixPresentation k P g r) :
    (Fin r → k) →ₗ[k] (Fin g → k) :=
  Matrix.toLin' X.coefficients.transpose

/-- The cokernel of the full coefficient matrix, with one coordinate per generator. -/
abbrev coefficientCokernel (X : MatrixPresentation k P g r) : Type u :=
  (Fin g → k) ⧸ LinearMap.range X.coefficientMap

/-- Equal coefficient matrices have coefficient cokernels of the same dimension, independent
of the generator and relation grades. -/
theorem coefficientCokernel_finrank_eq_of_coefficients_eq
    (X Y : MatrixPresentation k P g r)
    (h : X.coefficients = Y.coefficients) :
    Module.finrank k X.coefficientCokernel = Module.finrank k Y.coefficientCokernel := by
  have hMap : X.coefficientMap = Y.coefficientMap := by
    simp [coefficientMap, h]
  change Module.finrank k ((Fin g → k) ⧸ LinearMap.range X.coefficientMap) =
    Module.finrank k ((Fin g → k) ⧸ LinearMap.range Y.coefficientMap)
  rw [hMap]

end MatrixPresentation

end TDA.Persistence
