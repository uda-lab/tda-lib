import TDA.Persistence.RationalPresentationInput
import TDA.Persistence.RationalPresentationPermutation

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput

private def grade (a b : ℚ) : Fin 2 → ℚ := fun c => if c = 0 then a else b

/-- The empty rational presentation. -/
def emptyRawPresentation : RawPresentation where
  generatorCount := 0
  relationCount := 0
  generatorGrade := Fin.elim0
  relationGrade := Fin.elim0
  coefficients := Fin.elim0

/-- One generator with no relations, giving one essential occurrence. -/
def oneEssentialRawPresentation : RawPresentation where
  generatorCount := 1
  relationCount := 0
  generatorGrade _ := grade 0 0
  relationGrade := Fin.elim0
  coefficients := Fin.elim0

/-- One generator and two nontrivial relation rows tied at the chart centre. -/
def sharedRelationRawPresentation : RawPresentation where
  generatorCount := 1
  relationCount := 2
  generatorGrade _ _ := 0
  relationGrade i c :=
    if i = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 1)
  coefficients _ _ := 1

/-- A one-generator deletion at the lower chart boundary. -/
def boundaryDeletionRawPresentation (swap : Bool) : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade _ _ := 0
  relationGrade _ c := if swap then (if c = 0 then 2 else 0) else (if c = 0 then 0 else 2)
  coefficients _ _ := 1

/-- Two identical finite occurrences from a diagonal two by two relation matrix. -/
def repeatedFiniteRawPresentation : RawPresentation where
  generatorCount := 2
  relationCount := 2
  generatorGrade _ := grade 0 0
  relationGrade _ := grade 1 1
  coefficients i j := if i = j then 1 else 0

/-- Two identical essential occurrences. -/
def repeatedEssentialRawPresentation : RawPresentation where
  generatorCount := 2
  relationCount := 0
  generatorGrade _ := grade 0 0
  relationGrade := Fin.elim0
  coefficients := Fin.elim0

/-- A supported one by one matrix whose finite bar collapses at every chart point. -/
def collapsedGradeRawPresentation : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade _ := grade 0 0
  relationGrade _ := grade 0 0
  coefficients _ _ := 1

/-- A two by two presentation used to exercise row and column occurrence permutations. -/
def permutationRawPresentation : RawPresentation where
  generatorCount := 2
  relationCount := 2
  generatorGrade _ := grade 0 0
  relationGrade _ := grade 1 1
  coefficients i j := if i = j then 1 else 0

def permutationValidatedPresentation : ValidatedPresentation where
  raw := permutationRawPresentation
  support := by
    intro i j hij c
    fin_cases i <;> fin_cases j <;> fin_cases c <;>
      simp [permutationRawPresentation, grade] at hij ⊢

def permutationRowsSwapped : ValidatedPresentation :=
  permutationValidatedPresentation.permuteRowsColumns
    (Equiv.swap (0 : Fin 2) (1 : Fin 2)) (Equiv.refl _)

def permutationColumnsSwapped : ValidatedPresentation :=
  permutationValidatedPresentation.permuteRowsColumns
    (Equiv.refl _) (Equiv.swap (0 : Fin 2) (1 : Fin 2))

/-- A support-invalid raw presentation, rejected before any barcode computation. -/
def invalidSupportRawPresentation : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade _ := grade 1 0
  relationGrade _ := grade 0 0
  coefficients _ _ := 1

def compareRaw (left right : RawPresentation) : RawInput := ⟨left, right⟩

def sharedAgainstEmpty : RawInput :=
  compareRaw sharedRelationRawPresentation emptyRawPresentation

def boundaryAgainstEmpty : RawInput :=
  compareRaw (boundaryDeletionRawPresentation false) emptyRawPresentation

def swappedBoundaryAgainstEmpty : RawInput :=
  compareRaw (boundaryDeletionRawPresentation true) emptyRawPresentation

def noGradeAgainstItself : RawInput := compareRaw emptyRawPresentation emptyRawPresentation

def unequalEssentialInput : RawInput :=
  compareRaw emptyRawPresentation oneEssentialRawPresentation

def invalidSupportInput : RawInput :=
  compareRaw invalidSupportRawPresentation emptyRawPresentation

def emptyValidatedPresentation : ValidatedPresentation where
  raw := emptyRawPresentation
  support := by
    intro i
    exact Fin.elim0 i

def sharedRelationValidatedPresentation : ValidatedPresentation where
  raw := sharedRelationRawPresentation
  support := by
    intro i j _ c
    fin_cases i <;> fin_cases j <;> fin_cases c <;>
      simp [sharedRelationRawPresentation, grade]

def boundaryDeletionValidatedPresentation (swap : Bool) : ValidatedPresentation where
  raw := boundaryDeletionRawPresentation swap
  support := by
    intro i j _ c
    cases swap <;>
    fin_cases i <;> fin_cases j <;> fin_cases c <;>
      simp [boundaryDeletionRawPresentation, grade]

def sharedAgainstEmptyValidated : ValidatedInput :=
  ⟨sharedRelationValidatedPresentation, emptyValidatedPresentation⟩

def boundaryAgainstEmptyValidated : ValidatedInput :=
  ⟨boundaryDeletionValidatedPresentation false, emptyValidatedPresentation⟩

def swappedBoundaryAgainstEmptyValidated : ValidatedInput :=
  ⟨boundaryDeletionValidatedPresentation true, emptyValidatedPresentation⟩

end TDA.Persistence.RationalSliceMatching
