import TDA.Persistence.MatrixPresentation
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

universe u v

namespace TDA.Persistence

variable {k : Type u} [Field k] {P : Type v} [Preorder P] {g r : ℕ}

namespace MatrixPresentation

/-- Reassign the generator and relation heights directly on their occurrence labels. -/
def regradeLabels (X : MatrixPresentation k P g r)
    (generatorHeight : Fin g → ℝ) (relationHeight : Fin r → ℝ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight j ≤ relationHeight i) : MatrixPresentation k ℝ g r where
  generatorGrade := generatorHeight
  relationGrade := relationHeight
  coefficients := X.coefficients
  support := hsupport

/-- Label regradings with equal generator and relation heights are equal, whatever the
support proofs. -/
theorem regradeLabels_congr (X : MatrixPresentation k P g r)
    {generatorHeight₁ generatorHeight₂ : Fin g → ℝ}
    {relationHeight₁ relationHeight₂ : Fin r → ℝ}
    (hgen : generatorHeight₁ = generatorHeight₂)
    (hrel : relationHeight₁ = relationHeight₂)
    (hsupport₁ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₁ j ≤ relationHeight₁ i)
    (hsupport₂ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₂ j ≤ relationHeight₂ i) :
    X.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁ =
      X.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂ := by
  cases hgen
  cases hrel
  rfl

/-- Pair two support-compatible height assignments on the same coefficient matrix. -/
def pairedLabelRegrade (X : MatrixPresentation k P g r)
    (generatorHeight₁ generatorHeight₂ : Fin g → ℝ)
    (relationHeight₁ relationHeight₂ : Fin r → ℝ)
    (hsupport₁ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₁ j ≤ relationHeight₁ i)
    (hsupport₂ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₂ j ≤ relationHeight₂ i) :
    MatrixPresentation k (ℝ × ℝ) g r where
  generatorGrade j := (generatorHeight₁ j, generatorHeight₂ j)
  relationGrade i := (relationHeight₁ i, relationHeight₂ i)
  coefficients := X.coefficients
  support i j hij := ⟨hsupport₁ i j hij, hsupport₂ i j hij⟩

/-- First-coordinate projection as an order homomorphism. -/
def firstRealProjection : (ℝ × ℝ) →o ℝ where
  toFun := Prod.fst
  monotone' := by
    intro a b hab
    exact hab.1

/-- Second-coordinate projection as an order homomorphism. -/
def secondRealProjection : (ℝ × ℝ) →o ℝ where
  toFun := Prod.snd
  monotone' := by
    intro a b hab
    exact hab.2

/-- Projecting the paired grades gives the first labelwise regrading. -/
theorem pairedLabelRegrade_first (X : MatrixPresentation k P g r)
    (generatorHeight₁ generatorHeight₂ : Fin g → ℝ)
    (relationHeight₁ relationHeight₂ : Fin r → ℝ)
    (hsupport₁ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₁ j ≤ relationHeight₁ i)
    (hsupport₂ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₂ j ≤ relationHeight₂ i) :
    (X.pairedLabelRegrade generatorHeight₁ generatorHeight₂
      relationHeight₁ relationHeight₂ hsupport₁ hsupport₂).regrade
        firstRealProjection firstRealProjection.monotone =
      X.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁ := by
  cases X
  rfl

/-- Projecting the paired grades gives the second labelwise regrading. -/
theorem pairedLabelRegrade_second (X : MatrixPresentation k P g r)
    (generatorHeight₁ generatorHeight₂ : Fin g → ℝ)
    (relationHeight₁ relationHeight₂ : Fin r → ℝ)
    (hsupport₁ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₁ j ≤ relationHeight₁ i)
    (hsupport₂ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₂ j ≤ relationHeight₂ i) :
    (X.pairedLabelRegrade generatorHeight₁ generatorHeight₂
      relationHeight₁ relationHeight₂ hsupport₁ hsupport₂).regrade
        secondRealProjection secondRealProjection.monotone =
      X.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂ := by
  cases X
  rfl

/-- A monotone grade map is the labelwise regrading by its values on occurrences. -/
theorem regradeLabels_eq_regrade (X : MatrixPresentation k P g r)
    (h : P →o ℝ) :
    X.regradeLabels (fun j => h (X.generatorGrade j))
        (fun i => h (X.relationGrade i))
        (fun i j hij => h.monotone (X.support i j hij)) =
      X.regrade h h.monotone := by
  cases X
  rfl

end MatrixPresentation

end TDA.Persistence
