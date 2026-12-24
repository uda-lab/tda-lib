import TDA.Persistence.InterleavingComplexity.Equivalence
import TDA.Persistence.InterleavingComplexity.CertificateExamples
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Fixtures for certificates versus coordinate interleavings

Two empty presentations are interleaved at every shift. At shift `0`, the free modules of ranks
`1` and `2` born at `(0,0)`, with the inclusion and the projection, satisfy the first composite
equation but not the second, and admit no certificate at all. At shift `1`, one generator born
at `(0,0)` with two identical unit rows born at `(2,2)` is interleaved with the empty
presentation, and moving both row births to `(2,3)` destroys every certificate.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

/-- The empty presentations are interleaved at every shift. -/
theorem empty_interleaved (ε : ℝ≥0) :
    Nonempty (CoordinateInterleaving ε empty.presentedModule empty.presentedModule) :=
  (cert_iff ε empty empty).mp ⟨_, empty_validAt ε⟩

/-- `n` free generators born at `(0,0)`. -/
abbrev freeRank (n : ℕ) : ValidatedPresentation where
  raw := {
    generatorCount := n
    relationCount := 0
    generatorGrade := fun _ _ => 0
    relationGrade := fun i => i.elim0
    coefficients := 0 }
  support := fun i => i.elim0

/-- The inclusion of rank `1` into rank `2`. -/
def inclusion : Matrix (Fin 2) (Fin 1) F := !![1; 0]

/-- The projection of rank `2` onto rank `1`. -/
def projection : Matrix (Fin 1) (Fin 2) F := !![1, 0]

/-- The first composite equation holds for the inclusion followed by the projection. -/
theorem first_equation_passes :
    ∃ H : Matrix (R (freeRank 1)) (G (freeRank 1)) F,
      fits (0 + 0) (gen (freeRank 1)) (rel (freeRank 1)) H ∧
        projection * inclusion + 1 = D (freeRank 1) * H :=
  ⟨0, fun i => i.elim0, by
    rw [Matrix.mul_zero]
    decide⟩

/-- The second composite equation fails for the projection followed by the inclusion. -/
theorem second_equation_fails :
    ¬ ∃ K : Matrix (R (freeRank 2)) (G (freeRank 2)) F,
      inclusion * projection + 1 = D (freeRank 2) * K := by
  rintro ⟨K, hK⟩
  have h := congrFun (congrFun hK 1) 1
  have hD : (D (freeRank 2) * K) 1 1 = 0 := by
    show ∑ k, D (freeRank 2) 1 k * K k 1 = 0
    exact Finset.sum_eq_zero fun k _ => Fin.elim0 k
  rw [hD] at h
  revert h
  decide

/-- The free modules of ranks `1` and `2` admit no certificate at shift `0`. -/
theorem free_ranks_no_certificate (w : Cert (freeRank 1) (freeRank 2)) :
    ¬ ValidAt 0 (freeRank 1) (freeRank 2) w := by
  intro h
  have hAB := h.A_mul_B_add_one
  have hD : D (freeRank 2) * w.K = 0 := by
    ext i j
    show ∑ k, D (freeRank 2) i k * w.K k j = 0
    exact Finset.sum_eq_zero fun k _ => Fin.elim0 k
  rw [hD] at hAB
  have hentry : ∀ i j : Fin 2, w.A i 0 * w.B 0 j + (if i = j then 1 else 0) = 0 := by
    intro i j
    have := congrFun (congrFun hAB i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have h00 := hentry 0 0
  have h11 := hentry 1 1
  have h01 := hentry 0 1
  simp only [↓reduceIte] at h00 h11
  simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero] at h01
  have hA0 : w.A 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at h00
    exact one_ne_zero h00
  have hB1 : w.B 0 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at h11
    exact one_ne_zero h11
  exact mul_ne_zero hA0 hB1 h01

/-- Hence the free modules of ranks `1` and `2` are not `0`-interleaved. -/
theorem free_ranks_not_interleaved :
    ¬ Nonempty (CoordinateInterleaving 0 (freeRank 1).presentedModule
      (freeRank 2).presentedModule) := by
  rw [← cert_iff]
  rintro ⟨w, hw⟩
  exact free_ranks_no_certificate w hw

/-- One generator born at `(0,0)` with two identical unit rows born at `(2,b)`, for `2 ≤ b`. -/
abbrev twoRows (b : ℚ) (hb : 2 ≤ b := by norm_num) : ValidatedPresentation where
  raw := {
    generatorCount := 1
    relationCount := 2
    generatorGrade := fun _ _ => 0
    relationGrade := fun _ c => if c.val = 0 then 2 else b
    coefficients := fun _ _ => 1 }
  support := by
    intro i j _ c
    change (0 : ℚ) ≤ if c.val = 0 then 2 else b
    split_ifs <;> linarith

theorem twoRows_D_mul (b : ℚ) (hb : 2 ≤ b) (H : Matrix (Fin 2) (Fin 1) F) :
    (D (twoRows b hb) * H) 0 0 = H 0 0 + H 1 0 := by
  change ∑ i : Fin 2, (1 : F) * H i 0 = H 0 0 + H 1 0
  rw [Fin.sum_univ_two]
  simp

/-- With both rows born at `(2,2)`, the generator dies by the doubled shift `2`: a certificate
against the empty presentation is valid at shift `1`. -/
theorem twoRows_validAt :
    ValidAt 1 (twoRows 2) empty ⟨0, 0, 0, 0, !![1; 0], 0⟩ := by
  refine ValidAt.intro (fun i => i.elim0) (fun _ j => j.elim0) (fun i => i.elim0)
    (fun _ j => j.elim0) (fun i j hij c => ?_) (fun i => i.elim0) (Matrix.ext fun i => i.elim0)
    (Matrix.ext fun _ j => j.elim0) ?_ (Matrix.ext fun i => i.elim0)
  · fin_cases i <;> fin_cases j
    · fin_cases c
      · change ((if (0 : Fin 2).val = 0 then 2 else 2 : ℚ) : ℝ) ≤
          ((0 : ℚ) : ℝ) + ((1 + 1 : ℝ≥0) : ℝ)
        norm_num
      · change ((if (1 : Fin 2).val = 0 then 2 else 2 : ℚ) : ℝ) ≤
          ((0 : ℚ) : ℝ) + ((1 + 1 : ℝ≥0) : ℝ)
        norm_num
    · exact (hij (by simp)).elim
  · show (0 : Matrix (G (twoRows 2 le_rfl)) (G empty) F) *
        (0 : Matrix (G empty) (G (twoRows 2 le_rfl)) F) + 1 =
      D (twoRows 2 le_rfl) * (!![1; 0] : Matrix (Fin 2) (Fin 1) F)
    rw [Matrix.zero_mul, zero_add]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, twoRows_D_mul]
    simp

/-- Hence one generator with the two rows born at `(2,2)` is `1`-interleaved with the empty
presentation. -/
theorem twoRows_interleaved :
    Nonempty (CoordinateInterleaving 1 (twoRows 2).presentedModule empty.presentedModule) :=
  (cert_iff 1 (twoRows 2) empty).mp ⟨_, twoRows_validAt⟩

/-- With both rows born at `(2,3)`, no certificate against the empty presentation is valid at
shift `1`. -/
theorem twoRows_late_no_certificate (w : Cert (twoRows 3) empty) :
    ¬ ValidAt 1 (twoRows 3) empty w := by
  intro h
  have hBA := congrFun (congrFun h.B_mul_A_add_one 0) 0
  have hBA0 : (w.B * w.A) 0 0 = 0 := by
    show ∑ k, w.B 0 k * w.A k 0 = 0
    exact Finset.sum_eq_zero fun k _ => Fin.elim0 k
  rw [Matrix.add_apply, hBA0, zero_add, Matrix.one_apply_eq, twoRows_D_mul] at hBA
  have hrow : ∃ i : Fin 2, w.H i 0 ≠ 0 := by
    by_contra hall
    simp only [ne_eq, not_exists, not_not] at hall
    rw [hall 0, hall 1, add_zero] at hBA
    exact one_ne_zero hBA
  obtain ⟨i, hi⟩ := hrow
  have hle := h.fits_H i 0 hi 1
  change ((if (1 : Fin 2).val = 0 then 2 else 3 : ℚ) : ℝ) ≤
    ((0 : ℚ) : ℝ) + ((1 + 1 : ℝ≥0) : ℝ) at hle
  norm_num at hle

end TDA.Persistence.InterleavingComplexity.Examples
