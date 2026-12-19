import TDA.Persistence.RationalPresentationPermutation

namespace TDA.Persistence.RationalPresentationInput.Examples

open TDA.Persistence

/-- A one-row relation supported by its generator in both coordinates. -/
def supported : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 1
  coefficients := fun _ _ => 1

/-- The first coordinate violates the support constraint on a nonzero entry. -/
def invalidSupport : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ c => if c = 0 then -1 else 1
  coefficients := fun _ _ => 1

def invalidPair : RawInput := ⟨supported, invalidSupport⟩

/-- The executable support checker accepts a valid raw matrix. -/
theorem support_check_valid : supportCheck supported = true := by
  decide +kernel

/-- Invalid raw support is returned as an error value. -/
theorem invalid_support_rejected :
    (match validate invalidSupport with
      | .error .gradedSupportViolation => true
      | .ok _ => false) = true := by
  decide +kernel

/-- The two-matrix validator rejects an invalid member of the raw input pair. -/
theorem invalid_pair_rejected :
    (match validateInput invalidPair with
      | .error .gradedSupportViolation => true
      | .ok _ => false) = true := by
  decide +kernel

/-- Valid raw support reaches the successful branch of validation. -/
theorem valid_support_accepted :
    (match validate supported with
      | .ok _ => true
      | .error _ => false) = true := by
  decide +kernel

def twoByTwo : ValidatedPresentation where
  raw := {
    generatorCount := 2
    relationCount := 2
    generatorGrade := fun j _ => (j.val : ℚ)
    relationGrade := fun i _ => (i.val + 2 : ℚ)
    coefficients := fun _ _ => 1
  }
  support := by
    intro i j _ c
    change (j.val : ℚ) ≤ (i.val : ℚ) + 2
    have hj : j.val < 2 := j.isLt
    have hi : 0 ≤ i.val := Nat.zero_le _
    exact_mod_cast (show j.val ≤ i.val + 2 by omega)

def reindexProbe : ValidatedPresentation where
  raw := { twoByTwo.raw with
    coefficients := fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0 }
  support := by
    intro i j _ c
    change (j.val : ℚ) ≤ (i.val : ℚ) + 2
    have hj : j.val < 2 := j.isLt
    have hi : 0 ≤ i.val := Nat.zero_le _
    exact_mod_cast (show j.val ≤ i.val + 2 by omega)

def swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

def positiveLine : PositiveAffineLine 2 where
  offset _ := 0
  slope _ := 1
  slope_pos _ := by norm_num

/-- The kernel evaluates both row and column reindexing on the raw matrix. -/
theorem row_column_permutation_kernel :
    (twoByTwo.permuteRowsColumns swapTwo swapTwo).raw.coefficients
        ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 ∧
    (twoByTwo.permuteRowsColumns swapTwo swapTwo).raw.generatorGrade
        ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    (twoByTwo.permuteRowsColumns swapTwo swapTwo).raw.relationGrade
        ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 := by
  decide +kernel

/-- Different row and column permutations act on their own indexed occurrences. -/
theorem different_row_column_permutations_kernel :
    (twoByTwo.permuteRowsColumns swapTwo (Equiv.refl _)).raw.relationGrade
        ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 ∧
    (twoByTwo.permuteRowsColumns (Equiv.refl _) swapTwo).raw.generatorGrade
        ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
  decide +kernel

/-- Unequal matrix entries visibly move under the two independent permutations. -/
theorem different_row_column_permutations_reindex_coefficients :
    (reindexProbe.permuteRowsColumns swapTwo (Equiv.refl _)).raw.coefficients
        ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    (reindexProbe.permuteRowsColumns (Equiv.refl _) swapTwo).raw.coefficients
        ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
  decide +kernel

noncomputable def row_column_permutation_presented_iso :
    (twoByTwo.permuteRowsColumns swapTwo swapTwo).presentedModule ≅
      twoByTwo.presentedModule :=
  twoByTwo.permuteRowsColumns_presentedIso swapTwo swapTwo

theorem row_column_permutation_slice_barcode :
    positiveLine.ordinarySliceBarcode
        (twoByTwo.permuteRowsColumns swapTwo swapTwo).presentedModule
        (twoByTwo.permuteRowsColumns swapTwo swapTwo).presentedModule_finitelyPresented =
      positiveLine.ordinarySliceBarcode twoByTwo.presentedModule
        twoByTwo.presentedModule_finitelyPresented :=
  twoByTwo.permuteRowsColumns_ordinarySliceBarcode swapTwo swapTwo positiveLine

theorem different_row_column_permutations_matching_distance :
    sliceMatchingDistance twoByTwo.presentedModule twoByTwo.presentedModule
        twoByTwo.presentedModule_finitelyPresented twoByTwo.presentedModule_finitelyPresented =
      sliceMatchingDistance
        (twoByTwo.permuteRowsColumns swapTwo (Equiv.refl _)).presentedModule
        (twoByTwo.permuteRowsColumns (Equiv.refl _) swapTwo).presentedModule
        (twoByTwo.permuteRowsColumns swapTwo (Equiv.refl _)).presentedModule_finitelyPresented
        (twoByTwo.permuteRowsColumns (Equiv.refl _) swapTwo).presentedModule_finitelyPresented :=
  RationalPresentationInput.sliceMatchingDistance_permuteRowsColumns
    twoByTwo twoByTwo swapTwo (Equiv.refl _) (Equiv.refl _) swapTwo

end TDA.Persistence.RationalPresentationInput.Examples
