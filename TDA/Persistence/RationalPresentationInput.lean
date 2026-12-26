import TDA.Persistence.MatrixPresentation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false

/-!
# Validated rationally graded matrix-presentation input

Rows are relation occurrences and columns are generator occurrences. Their `Fin` indices
remain distinct when grades or coefficient rows and columns are repeated.
-/

namespace TDA.Persistence.RationalPresentationInput

/-- One finite rectangular matrix with rational grades in two coordinates. -/
structure RawPresentation where
  generatorCount : ℕ
  relationCount : ℕ
  generatorGrade : Fin generatorCount → Fin 2 → ℚ
  relationGrade : Fin relationCount → Fin 2 → ℚ
  coefficients : Matrix (Fin relationCount) (Fin generatorCount) (ZMod 2)

/-- The two raw presentations used as input to the matching-distance evaluator. -/
structure RawInput where
  left : RawPresentation
  right : RawPresentation

/-- The graded-support validation error. -/
inductive ValidationError where
  | gradedSupportViolation
  deriving DecidableEq, Repr

/-- A matrix together with its graded-support proof. -/
structure ValidatedPresentation where
  raw : RawPresentation
  support : ∀ i j, raw.coefficients i j ≠ 0 →
    ∀ c, raw.generatorGrade j c ≤ raw.relationGrade i c

/-- Two raw presentations after both support checks succeed. -/
structure ValidatedInput where
  left : ValidatedPresentation
  right : ValidatedPresentation

private def supportAt (X : RawPresentation) (i : Fin X.relationCount)
    (j : Fin X.generatorCount) : Bool :=
  (List.finRange 2).all fun c =>
    decide (X.coefficients i j = 0 ∨ X.generatorGrade j c ≤ X.relationGrade i c)

/-- Check every nonzero raw coefficient against both coordinates of its row grade. -/
def supportCheck (X : RawPresentation) : Bool :=
  (List.finRange X.relationCount).all fun i =>
    (List.finRange X.generatorCount).all fun j => supportAt X i j

/-- The executable support check is equivalent to the raw matrix support condition. -/
theorem supportCheck_eq_true_iff (X : RawPresentation) :
    supportCheck X = true ↔
      ∀ i j, X.coefficients i j ≠ 0 →
        ∀ c, X.generatorGrade j c ≤ X.relationGrade i c := by
  constructor
  · intro h i j hne c
    have hrows := (List.all_eq_true.mp h) i (List.mem_finRange i)
    have hcols := (List.all_eq_true.mp hrows) j (List.mem_finRange j)
    have hcoords := (List.all_eq_true.mp hcols) c (List.mem_finRange c)
    exact (of_decide_eq_true hcoords).resolve_left hne
  · intro h
    unfold supportCheck
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    unfold supportAt
    apply List.all_eq_true.mpr
    intro c hc
    by_cases hzero : X.coefficients i j = 0
    · simp [hzero]
    · simp [hzero, h i j hzero c]

/-- Reject a raw presentation whose nonzero coefficient violates graded support. -/
def validate (X : RawPresentation) : Except ValidationError ValidatedPresentation :=
  if h : supportCheck X = true then
    .ok ⟨X, (supportCheck_eq_true_iff X).mp h⟩
  else
    .error .gradedSupportViolation

/-- Reject either invalid raw matrix before constructing any presentation semantics. -/
def validateInput (X : RawInput) : Except ValidationError ValidatedInput := do
  let left ← validate X.left
  let right ← validate X.right
  pure ⟨left, right⟩

/-- Two raw presentations with graded support pass validation with the supplied support proofs. -/
theorem validateInput_eq_ok_of_support (X : RawInput)
    (hleft : ∀ i j, X.left.coefficients i j ≠ 0 →
      ∀ c, X.left.generatorGrade j c ≤ X.left.relationGrade i c)
    (hright : ∀ i j, X.right.coefficients i j ≠ 0 →
      ∀ c, X.right.generatorGrade j c ≤ X.right.relationGrade i c) :
    validateInput X = .ok ⟨⟨X.left, hleft⟩, ⟨X.right, hright⟩⟩ := by
  have hleftCheck : supportCheck X.left = true :=
    (supportCheck_eq_true_iff X.left).mpr hleft
  have hrightCheck : supportCheck X.right = true :=
    (supportCheck_eq_true_iff X.right).mpr hright
  have hleftValid : validate X.left = .ok ⟨X.left, hleft⟩ := by
    simp [validate, hleftCheck]
  have hrightValid : validate X.right = .ok ⟨X.right, hright⟩ := by
    simp [validate, hrightCheck]
  unfold validateInput
  rw [hleftValid, hrightValid]
  rfl

/-- Interpret a validated matrix as a two-coordinate real matrix presentation. -/
def ValidatedPresentation.toMatrixPresentation (X : ValidatedPresentation) :
    MatrixPresentation (ZMod 2) (Fin 2 → ℝ)
      X.raw.generatorCount X.raw.relationCount where
  generatorGrade j c := X.raw.generatorGrade j c
  relationGrade i c := X.raw.relationGrade i c
  coefficients := X.raw.coefficients
  support i j hij c := by
    change (X.raw.generatorGrade j c : ℝ) ≤ (X.raw.relationGrade i c : ℝ)
    exact_mod_cast X.support i j hij c

/-- The actual finitely presented coordinate module specified by the validated matrix. -/
noncomputable def ValidatedPresentation.presentedModule (X : ValidatedPresentation) :=
  X.toMatrixPresentation.toPresentation.presented

/-- The matrix semantics supplies a finite presentation of its coordinate module. -/
theorem ValidatedPresentation.presentedModule_finitelyPresented
    (X : ValidatedPresentation) :
    GradedFree.FinitelyPresented X.presentedModule :=
  X.toMatrixPresentation.finitelyPresented

end TDA.Persistence.RationalPresentationInput
