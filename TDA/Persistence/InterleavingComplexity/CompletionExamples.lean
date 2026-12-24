import TDA.Persistence.InterleavingComplexity.Completion
import Mathlib.Data.Fin.VecNotation

/-!
# Fixtures for rectangular inverse completion

The cases cover both empty dimensions, a square right inverse and a row with repeated entries.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open scoped Matrix

example :
    ∃ A B : Matrix (Fin 1) (Fin 1) F,
      B * A = 1 ∧ A * B = 1 ∧
      (∀ (i : Fin 0) j, A (Fin.castAdd 1 i) j = 0) ∧
      (∀ i (j : Fin 0), B i (Fin.castAdd 1 j) = 0) :=
  complete_corner (t := 0) (u := 1) 0 0 (by decide)

example :
    ∃ A B : Matrix (Fin 1) (Fin 1) F,
      B * A = 1 ∧ A * B = 1 ∧
      (∀ (i : Fin 1) j, A (Fin.castAdd 0 i) j = (1 : Matrix (Fin 1) (Fin 1) F) i j) ∧
      (∀ i (j : Fin 1), B i (Fin.castAdd 0 j) = (1 : Matrix (Fin 1) (Fin 1) F) i j) :=
  complete_corner (t := 1) (u := 0) 1 1 (by rw [one_mul])

example :
    ∃ A B : Matrix (Fin 0) (Fin 0) F,
      B * A = 1 ∧ A * B = 1 ∧
      (∀ (i : Fin 0) j, A (Fin.castAdd 0 i) j = 0) ∧
      (∀ i (j : Fin 0), B i (Fin.castAdd 0 j) = 0) :=
  complete_corner (t := 0) (u := 0) 0 0 (by decide)

example :
    ∃ A B : Matrix (Fin 2) (Fin 2) F,
      B * A = 1 ∧ A * B = 1 ∧
      (∀ (i : Fin 1) j, A (Fin.castAdd 1 i) j = (![![1, 1]] : Matrix (Fin 1) (Fin 2) F) i j) ∧
      (∀ i (j : Fin 1), B i (Fin.castAdd 1 j) = (![![1], ![0]] : Matrix (Fin 2) (Fin 1) F) i j) :=
  complete_corner (t := 1) (u := 1) ![![1, 1]] ![![1], ![0]] (by decide)

end TDA.Persistence.InterleavingComplexity.Examples
