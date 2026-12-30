import TDA.Persistence.InterleavingComplexity.Compress
import TDA.Persistence.InterleavingComplexity.Equivalence
import TDA.Persistence.InterleavingComplexity.Staircase
import TDA.Persistence.CoordinateInterleaving
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

private def commonBirth : Family 2 2 := fun _ _ _ => 0

private theorem commonBirth_gen_zero (i : G (presentation commonBirth)) :
    gen (presentation commonBirth) i = 0 := by
  let q := (idxEquiv 2 2).symm i
  have hi : idx q.1 q.2 = i := (idxEquiv 2 2).apply_symm_apply i
  rw [← hi, gen_presentation_idx]
  funext c
  simp [realBirth, commonBirth]

private theorem commonBirth_rel_zero (i : R (presentation commonBirth)) :
    rel (presentation commonBirth) i = 0 := by
  let q := (ridxEquiv 2 2).symm i
  have hi : ridx q.1 q.2.1 q.2.2 = i := (ridxEquiv 2 2).apply_symm_apply i
  rw [← hi, rel_presentation_ridx]
  funext c
  simp [realBirth, commonBirth]

private def binaryShear : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1]

private def blockShearLift :
    Matrix (G (presentation commonBirth)) (G (presentation commonBirth)) F := fun r c =>
  let target := (idxEquiv 2 2).symm r
  let source := (idxEquiv 2 2).symm c
  if target.2 = source.2 ∧ target.1 ≤ source.1 then 1 else 0

private def blockShearRelationLift :
    Matrix (R (presentation commonBirth)) (R (presentation commonBirth)) F := fun r c =>
  let target := (ridxEquiv 2 2).symm r
  let source := (ridxEquiv 2 2).symm c
  if target.2.1 = source.2.1 ∧ target.2.2 = source.2.2 ∧ target.1 ≤ source.1 then 1 else 0

private def blockShearCertificate : Cert (presentation commonBirth) (presentation commonBirth) where
  A := blockShearLift
  B := blockShearLift
  U := blockShearRelationLift
  V := blockShearRelationLift
  H := 0
  K := 0

private theorem blockShearCertificate_valid :
    ValidAt 0 (presentation commonBirth) (presentation commonBirth) blockShearCertificate := by
  refine ValidAt.intro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij d
    rw [commonBirth_gen_zero i, commonBirth_gen_zero j]
    simp [CoordinateShift.translation]
  · intro i j hij d
    rw [commonBirth_gen_zero i, commonBirth_gen_zero j]
    simp [CoordinateShift.translation]
  · intro i j hij d
    rw [commonBirth_rel_zero i, commonBirth_rel_zero j]
    simp [CoordinateShift.translation]
  · intro i j hij d
    rw [commonBirth_rel_zero i, commonBirth_rel_zero j]
    simp [CoordinateShift.translation]
  · intro i j hij d
    rw [commonBirth_rel_zero i, commonBirth_gen_zero j]
    simp [CoordinateShift.translation]
  · intro i j hij d
    rw [commonBirth_rel_zero i, commonBirth_gen_zero j]
    simp [CoordinateShift.translation]
  · decide
  · decide
  · decide
  · decide

example : blockShearLift * blockShearLift = 1 := by decide

example : sumSlots commonBirth * blockShearLift = binaryShear * sumSlots commonBirth := by
  decide

example : binaryShear * binaryShear = 1 := by decide

example :
    ∃ a b : Matrix (Fin 2) (Fin 2) F,
      allowed 0 commonBirth commonBirth a ∧ allowed 0 commonBirth commonBirth b ∧
        b * a = 1 ∧ a * b = 1 ∧ a 0 1 = 1 := by
  refine ⟨binaryShear, binaryShear, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i hai t
    refine ⟨0, ?_⟩
    intro c
    simp [commonBirth, realBirth, CoordinateShift.translation]
  · intro j i hai t
    refine ⟨0, ?_⟩
    intro c
    simp [commonBirth, realBirth, CoordinateShift.translation]
  · decide
  · decide
  · decide

private theorem blockShearInterleaving :
    Nonempty (CoordinateInterleaving 0 (presentation commonBirth).presentedModule
      (presentation commonBirth).presentedModule) :=
  (cert_iff 0 (presentation commonBirth) (presentation commonBirth)).mp
    ⟨blockShearCertificate, blockShearCertificate_valid⟩

example : MatrixPair 0 commonBirth commonBirth :=
  compress 0 (by norm_num) blockShearInterleaving

example :
    ∃ C : Cert (presentation commonBirth) (presentation commonBirth),
      ValidAt 0 (presentation commonBirth) (presentation commonBirth) C ∧
        ∃ a b : Matrix (Fin 2) (Fin 2) F,
          allowed 0 commonBirth commonBirth a ∧ allowed 0 commonBirth commonBirth b ∧
            b * a = 1 ∧ a * b = 1 ∧
              sumSlots commonBirth * C.A = a * sumSlots commonBirth := by
  refine ⟨blockShearCertificate, blockShearCertificate_valid,
    binaryShear, binaryShear, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i hai t
    refine ⟨0, ?_⟩
    intro c
    simp [commonBirth, realBirth, CoordinateShift.translation]
  · intro j i hai t
    refine ⟨0, ?_⟩
    intro c
    simp [commonBirth, realBirth, CoordinateShift.translation]
  · decide
  · decide
  · change sumSlots commonBirth * blockShearLift =
      binaryShear * sumSlots commonBirth
    decide

example (i t : Fin 2) : D (presentation commonBirth) (idx i t) (ridx i t t) = 0 := by
  simp [D_presentation_apply, CharTwo.add_self_eq_zero]

private def mixedBirth : Family 2 2 := fun i t d =>
  if i = 0 then (if d = 0 then 0 else 1) else
    if t = 0 then (if d = 0 then 0 else 1) else (if d = 0 then 1 else 0)

private theorem mixed_mask_forbids_entry (a : Matrix (Fin 2) (Fin 2) F)
    (ha : allowed 0 mixedBirth mixedBirth a) : a 0 1 = 0 := by
  by_contra hne
  obtain ⟨u, hu⟩ := ha 0 1 hne 1
  have hc := hu (1 : Fin 2)
  fin_cases u <;> norm_num [mixedBirth, realBirth, CoordinateShift.translation] at hc

example :
    ∃ a b : Matrix (Fin 2) (Fin 2) F,
      allowed 0 mixedBirth mixedBirth a ∧ allowed 0 mixedBirth mixedBirth b ∧
        b * a = 1 ∧ a * b = 1 ∧ a 0 1 = 0 := by
  have hinterleaving :
      Nonempty (CoordinateInterleaving 0 (presentation mixedBirth).presentedModule
        (presentation mixedBirth).presentedModule) :=
    ⟨CoordinateInterleaving.refl 0 _⟩
  obtain ⟨a, b, ha, hb, hba, hab⟩ := compress 0 (by norm_num) hinterleaving
  exact ⟨a, b, ha, hb, hba, hab, mixed_mask_forbids_entry a ha⟩

private def oneSlot : Family 1 1 := fun _ _ _ => 0

example : MatrixPair 0 oneSlot oneSlot := by
  exact compress 0 (by norm_num) ⟨CoordinateInterleaving.refl 0 _⟩

private def noSummands : Family 0 1 := fun i _ _ => Fin.elim0 i

example : MatrixPair 0 noSummands noSummands := by
  exact compress 0 (by norm_num) ⟨CoordinateInterleaving.refl 0 _⟩

example : idx (n := 2) (s := 2) 0 0 ≠ idx 0 1 := by decide

end TDA.Persistence.InterleavingComplexity.Examples
