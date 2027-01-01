import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

namespace TDA.Persistence.Reduction.F2Matrix

variable {m n : ℕ}

def imageFinset (M : Matrix (Fin m) (Fin n) (ZMod 2)) : Finset (Fin m → ZMod 2) :=
  Finset.univ.image M.mulVec

def rank (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  Nat.log 2 (imageFinset M).card

end TDA.Persistence.Reduction.F2Matrix
