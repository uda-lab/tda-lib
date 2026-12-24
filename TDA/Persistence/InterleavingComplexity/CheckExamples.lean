import TDA.Persistence.InterleavingComplexity.Check
import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput TDA.Persistence.RationalSliceMatching

example : checkOne noGradeAgainstItself [] = true := by decide +kernel
example : checkOne noGradeAgainstItself [true] = false := by decide +kernel

private def essentialSelf : RawInput :=
  compareRaw oneEssentialRawPresentation oneEssentialRawPresentation

private theorem essentialSelf_accepts : checkOne essentialSelf [true, true] = true :=
  by decide +kernel
example : checkOne essentialSelf [false, true] = false := by decide +kernel
example : checkOne essentialSelf [true] = false := by decide +kernel
example : checkOne unequalEssentialInput [] = false := by decide +kernel

private def essentialAt (b : ℚ) : RawPresentation :=
  { oneEssentialRawPresentation with generatorGrade := fun _ c => if c = 0 then b else 0 }

example : checkOne (compareRaw oneEssentialRawPresentation (essentialAt 1))
    [true, true] = true := by decide +kernel
example : checkOne (compareRaw oneEssentialRawPresentation (essentialAt (5 / 4)))
    [true, true] = false := by decide +kernel
example : checkOne (compareRaw (essentialAt (5 / 4)) oneEssentialRawPresentation)
    [true, true] = false := by decide +kernel

example : oneYes essentialSelf :=
  (checkOne_iff _).mp ⟨[true, true], essentialSelf_accepts⟩

example : checkOne invalidSupportInput [true] = false := by decide +kernel
example : checkOne (compareRaw emptyRawPresentation invalidSupportRawPresentation)
    [true] = false := by decide +kernel

private def zeroRow : RawPresentation :=
  { boundaryDeletionRawPresentation false with coefficients := 0 }

example : checkOne (compareRaw zeroRow zeroRow)
    [true, true, false, false, false, false] = true := by decide +kernel

example : checkOne (compareRaw repeatedFiniteRawPresentation repeatedFiniteRawPresentation)
    ([true, false, false, true] ++ [true, false, false, true] ++
      [true, false, false, true] ++ [true, false, false, true] ++
      List.replicate 8 false) = true := by decide +kernel

private theorem boundary_accepts : checkOne boundaryAgainstEmpty [true] = true :=
  by decide +kernel

private def lateBoundary : RawPresentation :=
  { boundaryDeletionRawPresentation false with
    relationGrade := fun _ c => if c = 0 then 0 else 5 / 2 }

example : checkOne (compareRaw lateBoundary emptyRawPresentation) [true] = false :=
  by decide +kernel

example : [true].length = bits boundaryAgainstEmptyValidated.left
    boundaryAgainstEmptyValidated.right :=
  checkOne_length (I := boundaryAgainstEmpty) (by rfl) boundary_accepts

private abbrev zeroPresentation (m p : ℕ) : ValidatedPresentation where
  raw := ⟨m, p, fun _ _ => 0, fun _ _ => 0, 0⟩
  support := by
    intro i j hij
    exact (hij rfl).elim

private def rectangular : Cert (zeroPresentation 2 1) (zeroPresentation 3 2) where
  A := !![0, 1; 0, 0; 1, 0]
  B := !![1, 0, 0; 0, 0, 1]
  U := !![0; 1]
  V := !![1, 0]
  H := !![1, 1]
  K := !![1, 0, 1; 0, 1, 0]

example : encode _ _ rectangular =
    ([false, true, false, false, true, false] ++
      [true, false, false, false, false, true] ++ [false, true] ++ [true, false] ++
      [true, true] ++ [true, false, true, false, true, false]) := by decide +kernel

example : decode _ _ (encode _ _ rectangular) (encode_length _ _ rectangular) = rectangular :=
  decode_encode _ _ _

example : bits (zeroPresentation 2 1) (zeroPresentation 3 2) ≤ 2 * 8^2 :=
  bits_le _ _

end TDA.Persistence.InterleavingComplexity
