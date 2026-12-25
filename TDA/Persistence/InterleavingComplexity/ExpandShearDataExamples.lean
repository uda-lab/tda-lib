import TDA.Persistence.InterleavingComplexity.Expand
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput
open scoped Matrix

def shearExampleBirthP : Fin 2 → ℚ := fun d => if d = 0 then 0 else 3

def shearExampleBirthQ : Fin 2 → ℚ := fun d => if d = 0 then 3 else 0

def shearExampleFamily : Family 2 3 := fun _ t =>
  if t = 1 then shearExampleBirthQ else shearExampleBirthP

def shearExampleBinary : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1]

def shearExampleSlot (t : Fin 3) : Fin 3 := if t = 2 then 0 else t

def shearExampleGeneratorSummand (x : G (presentation shearExampleFamily)) : Fin 2 :=
  ⟨x.val / 3, by have hx := x.isLt; simp [presentation] at hx; omega⟩

def shearExampleGeneratorSlot (x : G (presentation shearExampleFamily)) : Fin 3 :=
  ⟨x.val % 3, Nat.mod_lt _ (by norm_num)⟩

def shearExampleRelationSummand (r : R (presentation shearExampleFamily)) : Fin 2 :=
  ⟨r.val / 9, by have hr := r.isLt; simp [presentation] at hr; omega⟩

def shearExampleRelationFirstSlot (r : R (presentation shearExampleFamily)) : Fin 3 := by
  refine ⟨(r.val % 9) / 3, ?_⟩
  have hr : r.val % 9 < 9 := Nat.mod_lt _ (by norm_num)
  omega

def shearExampleRelationSecondSlot (r : R (presentation shearExampleFamily)) : Fin 3 :=
  ⟨r.val % 3, Nat.mod_lt _ (by norm_num)⟩

def shearExampleGeneratorLift :
    Matrix (G (presentation shearExampleFamily)) (G (presentation shearExampleFamily)) F :=
  fun y x => shearExampleBinary (shearExampleGeneratorSummand y)
    (shearExampleGeneratorSummand x) *
      if shearExampleGeneratorSlot y = shearExampleSlot (shearExampleGeneratorSlot x)
      then 1 else 0

def shearExampleRelationLift :
    Matrix (R (presentation shearExampleFamily)) (R (presentation shearExampleFamily)) F :=
  fun y x => shearExampleBinary (shearExampleRelationSummand y)
    (shearExampleRelationSummand x) *
      if shearExampleRelationFirstSlot y = shearExampleSlot (shearExampleRelationFirstSlot x) ∧
          shearExampleRelationSecondSlot y = shearExampleSlot (shearExampleRelationSecondSlot x)
      then 1 else 0

def shearExampleCompositeWitness :
    Matrix (R (presentation shearExampleFamily)) (G (presentation shearExampleFamily)) F :=
  fun r x =>
    if shearExampleRelationSummand r = shearExampleGeneratorSummand x ∧
        shearExampleRelationFirstSlot r = 0 ∧ shearExampleRelationSecondSlot r = 2 ∧
        shearExampleGeneratorSlot x = 2 then 1 else 0

def shearExampleCertificate :
    Cert (presentation shearExampleFamily) (presentation shearExampleFamily) where
  A := shearExampleGeneratorLift
  B := shearExampleGeneratorLift
  U := shearExampleRelationLift
  V := shearExampleRelationLift
  H := shearExampleCompositeWitness
  K := shearExampleCompositeWitness

end TDA.Persistence.InterleavingComplexity.Examples
