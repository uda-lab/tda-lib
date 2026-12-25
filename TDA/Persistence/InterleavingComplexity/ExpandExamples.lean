import TDA.Persistence.InterleavingComplexity.Expand
import TDA.Persistence.InterleavingComplexity.Equivalence
import TDA.Persistence.CoordinateInterleaving
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

private def birthP : Fin 2 → ℚ := fun d => if d = 0 then 0 else 3

private def birthQ : Fin 2 → ℚ := fun d => if d = 0 then 3 else 0

private def repeatedBirths : Family 2 3 := fun _ t => if t = 1 then birthQ else birthP

private def shiftedBirths : Family 2 3 := fun i t d => repeatedBirths i t d + 1

private def binaryShear : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1]

private theorem zeroShiftShearPair : MatrixPair 0 repeatedBirths repeatedBirths := by
  refine ⟨binaryShear, binaryShear, ?_, ?_, ?_, ?_⟩
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp [repeatedBirths, realBirth, CoordinateShift.translation]
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp [repeatedBirths, realBirth, CoordinateShift.translation]
  · decide
  · decide

private theorem positiveShiftShearPair : MatrixPair 1 repeatedBirths shiftedBirths := by
  refine ⟨binaryShear, binaryShear, ?_, ?_, ?_, ?_⟩
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp [shiftedBirths, repeatedBirths, realBirth, CoordinateShift.translation]
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp only [realBirth, CoordinateShift.translation_apply, shiftedBirths]
    rw [show repeatedBirths j t d = repeatedBirths i t d from rfl]
    push_cast
    linarith
  · decide
  · decide

example : binaryShear 0 1 = 1 ∧ binaryShear 1 0 = 0 := by decide

example : idx (n := 2) (s := 3) 0 0 ≠ idx 0 2 := by decide

example : ∃ u₀ u₁ : Fin 3,
    u₀ ≠ u₁ ∧
      realBirth repeatedBirths 0 u₀ ≤ translation 0 (realBirth repeatedBirths 1 0) ∧
      realBirth repeatedBirths 0 u₁ ≤ translation 0 (realBirth repeatedBirths 1 1) := by
  refine ⟨0, 1, by decide, ?_, ?_⟩
  · intro d
    fin_cases d <;> norm_num [repeatedBirths, birthP, birthQ, realBirth,
      CoordinateShift.translation]
  · intro d
    fin_cases d <;> norm_num [repeatedBirths, birthP, birthQ, realBirth,
      CoordinateShift.translation]

example (u : Fin 3) :
    ¬ (realBirth repeatedBirths 0 u ≤ translation 0 (realBirth repeatedBirths 1 0) ∧
      realBirth repeatedBirths 0 u ≤ translation 0 (realBirth repeatedBirths 1 1)) := by
  fin_cases u
  · intro h
    have hbad := h.2 1
    norm_num [repeatedBirths, birthP, birthQ, realBirth, CoordinateShift.translation] at hbad
  · intro h
    have hbad := h.1 0
    norm_num [repeatedBirths, birthP, birthQ, realBirth, CoordinateShift.translation] at hbad
  · intro h
    have hbad := h.2 1
    norm_num [repeatedBirths, birthP, birthQ, realBirth, CoordinateShift.translation] at hbad

example : ∃ w : Cert (presentation repeatedBirths) (presentation repeatedBirths),
    ValidAt 0 (presentation repeatedBirths) (presentation repeatedBirths) w ∧
      w.A * D (presentation repeatedBirths) = D (presentation repeatedBirths) * w.U ∧
      w.B * D (presentation repeatedBirths) = D (presentation repeatedBirths) * w.V ∧
      w.B * w.A + 1 = D (presentation repeatedBirths) * w.H ∧
      w.A * w.B + 1 = D (presentation repeatedBirths) * w.K := by
  have hinterleaving :
      Nonempty (CoordinateInterleaving 0 (presentation repeatedBirths).presentedModule
        (presentation repeatedBirths).presentedModule) :=
    expand 0 (by norm_num) zeroShiftShearPair
  obtain ⟨w, hw⟩ :=
    (cert_iff 0 (presentation repeatedBirths) (presentation repeatedBirths)).mpr hinterleaving
  exact ⟨w, hw, hw.A_mul_D, hw.B_mul_D, hw.B_mul_A_add_one, hw.A_mul_B_add_one⟩

private def oneSlot : Family 1 1 := fun _ _ _ => 0

private def noSummands : Family 0 1 := fun i _ _ => Fin.elim0 i

private theorem oneSlotPair : MatrixPair 0 oneSlot oneSlot := by
  refine ⟨1, 1, ?_, ?_, by simp, by simp⟩
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp [oneSlot, realBirth, CoordinateShift.translation]
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp [oneSlot, realBirth, CoordinateShift.translation]

private theorem emptyPair (ε : ℝ≥0) : MatrixPair ε noSummands noSummands := by
  refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
  · intro j i hij t
    exact Fin.elim0 j
  · intro j i hij t
    exact Fin.elim0 j
  · ext i j
    exact Fin.elim0 i
  · ext i j
    exact Fin.elim0 i

example : Nonempty (CoordinateInterleaving 0 (presentation oneSlot).presentedModule
    (presentation oneSlot).presentedModule) :=
  (family_iff (L := oneSlot) (N := oneSlot) 0 (by norm_num)).2 oneSlotPair

example (ε : ℝ≥0) :
    Nonempty (CoordinateInterleaving ε (presentation noSummands).presentedModule
      (presentation noSummands).presentedModule) :=
  (family_iff (n := 0) (s := 1) (L := noSummands) (N := noSummands)
    ε (by norm_num)).2 (emptyPair ε)

example : MatrixPair 1 repeatedBirths shiftedBirths := positiveShiftShearPair

end TDA.Persistence.InterleavingComplexity.Examples
