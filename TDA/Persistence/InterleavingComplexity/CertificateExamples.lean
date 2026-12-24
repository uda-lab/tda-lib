import TDA.Persistence.InterleavingComplexity.Certificate
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Fixtures for finite interleaving certificates

A two-generator, one-relation presentation against a one-generator presentation without
relations checks every product of a non-square certificate, including empty relation blocks.
Moving the relation birth from `(2,2)` to `(3,3)` makes the same matrices fail the doubled-shift
mask. Two empty presentations exercise the `0 × 0` identity, and a one-occurrence
self-certificate exercises both relation-lift masks with nonzero entries.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

/-- Two generators at `(0,0)` and one relation `[0,1]` born at `(b,b)`. -/
def asymRaw (b : ℚ) : RawPresentation where
  generatorCount := 2
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => b
  coefficients := !![0, 1]

/-- The validated presentation `asymRaw b` for a nonnegative birth `b`. -/
def asym (b : ℚ) (hb : 0 ≤ b := by norm_num) : ValidatedPresentation where
  raw := asymRaw b
  support := fun _ _ _ _ => hb

/-- One generator at `(0,0)` and no relations. -/
def oneGen : ValidatedPresentation where
  raw := {
    generatorCount := 1
    relationCount := 0
    generatorGrade := fun _ _ => 0
    relationGrade := fun i => i.elim0
    coefficients := 0 }
  support := fun i => i.elim0

/-- `A = [1,0]`, `B = Aᵀ`, `H = [0,1]` and empty `U`, `V`, `K`. -/
def asymCert (b : ℚ) (hb : 0 ≤ b := by norm_num) : Cert (asym b hb) oneGen where
  A := !![1, 0]
  B := !![1; 0]
  U := 0
  V := 0
  H := !![0, 1]
  K := 0

theorem asymCert_equations (b : ℚ) (hb : 0 ≤ b) :
    (asymCert b hb).A * D (asym b hb) = D oneGen * (asymCert b hb).U ∧
      (asymCert b hb).B * D oneGen = D (asym b hb) * (asymCert b hb).V ∧
      (asymCert b hb).B * (asymCert b hb).A + 1 = D (asym b hb) * (asymCert b hb).H ∧
      (asymCert b hb).A * (asymCert b hb).B + 1 = D oneGen * (asymCert b hb).K := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show D oneGen * (asymCert b hb).U = 0 from Matrix.mul_zero _]
    exact (by decide : (!![1, 0] : Matrix (Fin 1) (Fin 2) F) *
      (!![0, 1] : Matrix (Fin 1) (Fin 2) F)ᵀ = 0)
  · ext i j
    exact j.elim0
  · exact (by decide : (!![1; 0] : Matrix (Fin 2) (Fin 1) F) *
      (!![1, 0] : Matrix (Fin 1) (Fin 2) F) + 1 =
      (!![0, 1] : Matrix (Fin 1) (Fin 2) F)ᵀ * (!![0, 1] : Matrix (Fin 1) (Fin 2) F))
  · rw [show D oneGen * (asymCert b hb).K = 0 from Matrix.mul_zero _]
    exact (by decide : (!![1, 0] : Matrix (Fin 1) (Fin 2) F) *
      (!![1; 0] : Matrix (Fin 2) (Fin 1) F) + 1 = 0)

/-- The relation born at `(2,2)` witnesses `H` at shift `1` for the generator at `(0,0)`. -/
theorem asym_two_validAt : ValidAt 1 (asym 2) oneGen (asymCert 2) := by
  obtain ⟨hAD, hBD, hBA, hAB⟩ := asymCert_equations 2 (by norm_num)
  refine ValidAt.intro ?_ ?_ ?_ ?_ ?_ ?_ hAD hBD hBA hAB
  · intro i j _ c
    show ((0 : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) + ((1 : ℝ≥0) : ℝ)
    norm_num
  · intro i j _ c
    show ((0 : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) + ((1 : ℝ≥0) : ℝ)
    norm_num
  · intro i
    exact i.elim0
  · intro i j
    exact j.elim0
  · intro i j _ c
    show ((2 : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) + ((1 + 1 : ℝ≥0) : ℝ)
    norm_num
  · intro i
    exact i.elim0

/-- Moving the relation birth to `(3,3)` makes the same matrices fail at shift `1`. -/
theorem asym_three_not_validAt : ¬ ValidAt 1 (asym 3) oneGen (asymCert 3) := by
  intro h
  have hH : ((3 : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) + ((1 + 1 : ℝ≥0) : ℝ) :=
    h.fits_H (0 : Fin 1) (1 : Fin 2) (show (1 : F) ≠ 0 by decide) 0
  norm_num at hH

/-- The graded-support validator rejects the relation `[0,1]` born at `(-1,-1)`. -/
theorem asymRaw_negative_rejected :
    validate (asymRaw (-1)) = .error .gradedSupportViolation := by
  unfold validate
  split
  · rename_i h
    have h01 : (0 : ℚ) ≤ -1 := (supportCheck_eq_true_iff _).mp h (0 : Fin 1) (1 : Fin 2)
      (show (1 : F) ≠ 0 by decide) 0
    norm_num at h01
  · rfl

/-- The graded-support validator returns exactly the fixture `asym 2` for the relation `[0,1]`
born at `(2,2)`. -/
theorem asymRaw_two_accepted : validate (asymRaw 2) = .ok (asym 2) := by
  have h : supportCheck (asymRaw 2) = true :=
    (supportCheck_eq_true_iff _).mpr fun _ _ _ _ => show (0 : ℚ) ≤ 2 by norm_num
  unfold validate
  split
  · rfl
  · contradiction

/-- No generators and no relations. -/
def empty : ValidatedPresentation where
  raw := {
    generatorCount := 0
    relationCount := 0
    generatorGrade := fun i => i.elim0
    relationGrade := fun i => i.elim0
    coefficients := 0 }
  support := fun i => i.elim0

/-- The empty certificate between empty presentations is valid at every shift; its two
`0 × 0` identities equal the empty products. -/
theorem empty_validAt (ε : ℝ≥0) : ValidAt ε empty empty ⟨0, 0, 0, 0, 0, 0⟩ :=
  ValidAt.intro (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (Matrix.ext fun i => i.elim0)
    (Matrix.ext fun i => i.elim0) (Matrix.ext fun i => i.elim0) (Matrix.ext fun i => i.elim0)

/-- One generator and one relation `[1]`, all grades `(0,0)`. -/
def single : ValidatedPresentation where
  raw := {
    generatorCount := 1
    relationCount := 1
    generatorGrade := fun _ _ => 0
    relationGrade := fun _ _ => 0
    coefficients := 1 }
  support := fun _ _ _ _ => le_rfl

/-- The self-certificate `A = B = U = V = 1`, `H = K = [0]` passes both relation-lift masks
with nonzero entries at shift `0`. -/
theorem single_validAt : ValidAt 0 single single ⟨1, 1, 1, 1, 0, 0⟩ := by
  have hfit : ∀ {s t : Fin 1 → Grade}, (∀ i j, t i ≤ s j) →
      ∀ (M : Matrix (Fin 1) (Fin 1) F), fits 0 s t M := by
    intro s t hst M i j _ c
    simpa using hst i j c
  have hgen : ∀ i j, gen single i ≤ gen single j := fun _ _ => le_rfl
  have hrel : ∀ i j, rel single i ≤ rel single j := fun _ _ => le_rfl
  have hmat : (1 : Matrix (G single) (G single) F) * D single =
      D single * (1 : Matrix (R single) (R single) F) := by
    rw [Matrix.one_mul, Matrix.mul_one]
  have hone : (1 : Matrix (G single) (G single) F) * 1 + 1 =
      D single * (0 : Matrix (R single) (G single) F) := by
    rw [Matrix.mul_zero, Matrix.one_mul]
    ext i j
    fin_cases i; fin_cases j
    simp
    decide
  refine ValidAt.intro (hfit hgen _) (hfit hgen _) (hfit hrel _) (hfit hrel _) ?_ ?_
    hmat hmat hone hone
  · intro i j h
    exact (h rfl).elim
  · intro i j h
    exact (h rfl).elim

end TDA.Persistence.InterleavingComplexity.Examples
