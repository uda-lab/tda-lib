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

end MatrixPresentation

end TDA.Persistence
