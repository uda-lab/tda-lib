import TDA.Persistence.InterleavingComplexity.ExpandShearPositiveDataExamples
import TDA.Persistence.InterleavingComplexity.ExpandShearGeneratorFitsExamples
import TDA.Persistence.InterleavingComplexity.ExpandShearRelationFitsExamples
import TDA.Persistence.InterleavingComplexity.ExpandShearCompositeFitsExamples

set_option autoImplicit false
set_option linter.defProp false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

private theorem shearExamplePositiveGeneratorIndex (x : G (presentation shearExampleFamily)) :
    x = idx (shearExampleGeneratorSummand x) (shearExampleGeneratorSlot x) := by
  apply Fin.ext
  simp only [idx_value, shearExampleGeneratorSummand, shearExampleGeneratorSlot]
  omega

private theorem shearExamplePositiveRelationIndex (r : R (presentation shearExampleFamily)) :
    r = ridx (shearExampleRelationSummand r) (shearExampleRelationFirstSlot r)
      (shearExampleRelationSecondSlot r) := by
  apply Fin.ext
  simp only [ridx_value, shearExampleRelationSummand, shearExampleRelationFirstSlot,
    shearExampleRelationSecondSlot]
  omega

private theorem shearExamplePositiveGenShiftAt (i : Fin 2) (t : Fin 3) :
    gen (presentation shearExamplePositiveShiftFamily) (idx i t) =
      translation 1 (gen (presentation shearExampleFamily) (idx i t)) := by
  funext d
  simp only [gen_presentation_idx, CoordinateShift.translation_apply]
  fin_cases i <;> fin_cases t <;> fin_cases d <;>
    norm_num [shearExamplePositiveShiftFamily, shearExampleFamily,
      shearExampleBirthP, shearExampleBirthQ, realBirth]

private theorem shearExamplePositiveGenShift (x : G (presentation shearExampleFamily)) :
    gen (presentation shearExamplePositiveShiftFamily) x =
      translation 1 (gen (presentation shearExampleFamily) x) := by
  have hx := shearExamplePositiveGeneratorIndex x
  calc
    gen (presentation shearExamplePositiveShiftFamily) x =
        gen (presentation shearExamplePositiveShiftFamily)
          (idx (shearExampleGeneratorSummand x) (shearExampleGeneratorSlot x)) :=
      congrArg _ hx
    _ = translation 1 (gen (presentation shearExampleFamily)
          (idx (shearExampleGeneratorSummand x) (shearExampleGeneratorSlot x))) :=
      shearExamplePositiveGenShiftAt _ _
    _ = translation 1 (gen (presentation shearExampleFamily) x) :=
      congrArg (translation 1) ((congrArg (gen (presentation shearExampleFamily)) hx).symm)

private theorem shearExamplePositiveRelShiftAt (i : Fin 2) (t u : Fin 3) :
    rel (presentation shearExamplePositiveShiftFamily) (ridx i t u) =
      translation 1 (rel (presentation shearExampleFamily) (ridx i t u)) := by
  funext d
  simp only [rel_presentation_ridx, CoordinateShift.translation_apply]
  fin_cases i <;> fin_cases t <;> fin_cases u <;> fin_cases d <;>
    norm_num [shearExamplePositiveShiftFamily, shearExampleFamily,
      shearExampleBirthP, shearExampleBirthQ, realBirth]

private theorem shearExamplePositiveRelShift (r : R (presentation shearExampleFamily)) :
    rel (presentation shearExamplePositiveShiftFamily) r =
      translation 1 (rel (presentation shearExampleFamily) r) := by
  have hr := shearExamplePositiveRelationIndex r
  calc
    rel (presentation shearExamplePositiveShiftFamily) r =
        rel (presentation shearExamplePositiveShiftFamily)
          (ridx (shearExampleRelationSummand r) (shearExampleRelationFirstSlot r)
            (shearExampleRelationSecondSlot r)) := congrArg _ hr
    _ = translation 1 (rel (presentation shearExampleFamily)
          (ridx (shearExampleRelationSummand r) (shearExampleRelationFirstSlot r)
            (shearExampleRelationSecondSlot r))) := shearExamplePositiveRelShiftAt _ _ _
    _ = translation 1 (rel (presentation shearExampleFamily) r) :=
      congrArg (translation 1) ((congrArg (rel (presentation shearExampleFamily)) hr).symm)

private theorem fits_target_shift {α β : Type} {source : α → Grade}
    {target : β → Grade} {A : Matrix β α F} (h : fits 0 source target A) :
    fits 1 source (fun i => translation 1 (target i)) A := by
  intro i j hij d
  have hbase : target i d ≤ source j d := by
    simpa [CoordinateShift.translation] using h i j hij d
  simp only [CoordinateShift.translation_apply]
  linarith

private theorem fits_source_shift {α β : Type} {source : α → Grade}
    {target : β → Grade} {A : Matrix β α F} (h : fits 0 source target A) :
    fits 1 (fun j => translation 1 (source j)) target A := by
  intro i j hij d
  have hbase : target i d ≤ source j d := by
    simpa [CoordinateShift.translation] using h i j hij d
  simp only [CoordinateShift.translation_apply]
  norm_num
  linarith

private theorem fits_both_shift_double {α β : Type} {source : α → Grade}
    {target : β → Grade} {A : Matrix β α F} (h : fits 0 source target A) :
    fits (1 + 1) (fun j => translation 1 (source j))
      (fun i => translation 1 (target i)) A := by
  intro i j hij d
  have hbase : target i d ≤ source j d := by
    simpa [CoordinateShift.translation] using h i j hij d
  simp only [CoordinateShift.translation_apply]
  norm_num
  linarith

private theorem fits_double {α β : Type} {source : α → Grade}
    {target : β → Grade} {A : Matrix β α F} (h : fits 0 source target A) :
    fits (1 + 1) source target A := by
  intro i j hij d
  have hbase : target i d ≤ source j d := by
    simpa [CoordinateShift.translation] using h i j hij d
  simp only [CoordinateShift.translation_apply]
  norm_num
  linarith

def shearExamplePositiveGeneratorLiftAFits :
    fits 1 (gen (presentation shearExampleFamily))
      (gen (presentation shearExamplePositiveShiftFamily)) shearExampleGeneratorLift := by
  rw [show gen (presentation shearExamplePositiveShiftFamily) =
      fun i => translation 1 (gen (presentation shearExampleFamily) i) by
    funext i
    exact shearExamplePositiveGenShift i]
  exact fits_target_shift shearExampleGeneratorLiftFits

def shearExamplePositiveGeneratorLiftBFits :
    fits 1 (gen (presentation shearExamplePositiveShiftFamily))
      (gen (presentation shearExampleFamily)) shearExampleGeneratorLift := by
  rw [show gen (presentation shearExamplePositiveShiftFamily) =
      fun j => translation 1 (gen (presentation shearExampleFamily) j) by
    funext j
    exact shearExamplePositiveGenShift j]
  exact fits_source_shift shearExampleGeneratorLiftFits

def shearExamplePositiveRelationLiftUFits :
    fits 1 (rel (presentation shearExampleFamily))
      (rel (presentation shearExamplePositiveShiftFamily)) shearExampleRelationLift := by
  rw [show rel (presentation shearExamplePositiveShiftFamily) =
      fun i => translation 1 (rel (presentation shearExampleFamily) i) by
    funext i
    exact shearExamplePositiveRelShift i]
  exact fits_target_shift shearExampleRelationLiftFits

def shearExamplePositiveRelationLiftVFits :
    fits 1 (rel (presentation shearExamplePositiveShiftFamily))
      (rel (presentation shearExampleFamily)) shearExampleRelationLift := by
  rw [show rel (presentation shearExamplePositiveShiftFamily) =
      fun j => translation 1 (rel (presentation shearExampleFamily) j) by
    funext j
    exact shearExamplePositiveRelShift j]
  exact fits_source_shift shearExampleRelationLiftFits

def shearExamplePositiveCompositeWitnessHFits :
    fits (1 + 1) (gen (presentation shearExampleFamily))
      (rel (presentation shearExampleFamily)) shearExampleCompositeWitness :=
  fits_double (by simpa using shearExampleCompositeWitnessFits)

def shearExamplePositiveCompositeWitnessKFits :
    fits (1 + 1) (gen (presentation shearExamplePositiveShiftFamily))
      (rel (presentation shearExamplePositiveShiftFamily)) shearExampleCompositeWitness := by
  rw [show gen (presentation shearExamplePositiveShiftFamily) =
      fun j => translation 1 (gen (presentation shearExampleFamily) j) by
    funext j
    exact shearExamplePositiveGenShift j]
  rw [show rel (presentation shearExamplePositiveShiftFamily) =
      fun i => translation 1 (rel (presentation shearExampleFamily) i) by
    funext i
    exact shearExamplePositiveRelShift i]
  change fits (1 + 1)
    (fun j : G (presentation shearExampleFamily) =>
      translation 1 (gen (presentation shearExampleFamily) j))
    (fun i : R (presentation shearExampleFamily) =>
      translation 1 (rel (presentation shearExampleFamily) i))
    shearExampleCompositeWitness
  exact fits_both_shift_double (by simpa using shearExampleCompositeWitnessFits)

end TDA.Persistence.InterleavingComplexity.Examples
