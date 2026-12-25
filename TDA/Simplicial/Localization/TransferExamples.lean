import TDA.Simplicial.Localization.Transfer.Threshold
import TDA.Simplicial.Localization.Transfer.Gap
import TDA.Simplicial.Localization.Transfer.FaceBound
import TDA.Simplicial.Patch.Ports
import TDA.Simplicial.Patch.Strip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open TDA.Simplicial TDA.Simplicial.Localization
open scoped Matrix

namespace TDA.Simplicial.InternalTransferExamples

private def unsupported : Patch.Ports 1 0 := ⟨fun j => Fin.elim0 j⟩

private def singleZeroOccurrence : Patch.Ports 1 1 := ⟨fun _ => [0]⟩

private def repeatedZeroOccurrences : Patch.Ports 1 1 := ⟨fun _ => [0, 0]⟩

private def emptySystem : Patch.Ports 0 0 := ⟨fun j => Fin.elim0 j⟩

private def threeUnsupported : Patch.Ports 3 0 := ⟨fun j => Fin.elim0 j⟩

private def bOne : Fin 1 → F := fun _ => 1

private def bZero : Fin 0 → F := fun i => Fin.elim0 i

private def bThree : Fin 3 → F := fun _ => 1

private theorem wt_one : wt bOne = 1 := by
  norm_num [wt, hammingNorm, bOne]

private theorem wt_three : wt bThree = 3 := by
  norm_num [wt, hammingNorm, bThree]

private theorem unsupported_matrix_zero : Patch.mat unsupported = 0 := by
  ext i j
  exact Fin.elim0 j

private theorem three_unsupported_matrix_zero : Patch.mat threeUnsupported = 0 := by
  ext i j
  exact Fin.elim0 j

private theorem repeated_matrix_zero : Patch.mat repeatedZeroOccurrences = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Patch.mat, repeatedZeroOccurrences]
  decide

private theorem single_occurrence_residual :
    bOne + Patch.mat singleZeroOccurrence *ᵥ bOne = 0 := by
  funext i
  change bOne i + (Patch.mat singleZeroOccurrence *ᵥ bOne) i = 0
  fin_cases i
  rw [Patch.mat_mulVec_eq_sum_occurrences]
  decide +kernel

/-- The cyclic successor of the last position in `Fin 3` wraps to position zero. -/
theorem cyclic_successor_wraps : Patch.cycNext (2 : Fin 3) = 0 := by
  decide

/-- The empty system, including its pad, has unit optimum zero. -/
theorem empty_system_unit_zero : unitLE emptySystem bZero 0 := by
  apply (threshold_iff emptySystem bZero 0).2
  refine ⟨bZero, ?_⟩
  have hzero : bZero + Patch.mat emptySystem *ᵥ bZero = bZero := by
    ext i
    exact Fin.elim0 i
  rw [hzero]
  simp [wt, hammingNorm, bZero]

/-- One occurrence in one column can cancel the row bit, so both optima are zero. -/
theorem one_occurrence_zero_class :
    unitLE singleZeroOccurrence bOne 0 ∧
      residualLE singleZeroOccurrence bOne 0 := by
  have hres : residualLE singleZeroOccurrence bOne 0 := by
    refine ⟨bOne, ?_⟩
    rw [single_occurrence_residual]
    simp [wt, hammingNorm]
  exact ⟨(threshold_iff singleZeroOccurrence bOne 0).2 hres, hres⟩

/-- One unsupported row has unit optimum exactly three. -/
theorem unsupported_row_unit_minimum :
    ¬ unitLE unsupported bOne 2 ∧ unitLE unsupported bOne 3 := by
  have hnot : ¬ unitLE unsupported bOne 2 := by
    intro h
    obtain ⟨x, hx⟩ := (unit_iff unsupported bOne 2).mp h
    rw [unsupported_matrix_zero, Matrix.zero_mulVec, add_zero, wt_one] at hx
    omega
  have hyes : unitLE unsupported bOne 3 := by
    apply (unit_iff unsupported bOne 3).mpr
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    simp [unsupported_matrix_zero, wt_one]
  exact ⟨hnot, hyes⟩

/-- Repeated occurrences cancel modulo two and leave unit optimum exactly three. -/
theorem repeated_occurrences_unit_minimum :
    ¬ unitLE repeatedZeroOccurrences bOne 2 ∧
      unitLE repeatedZeroOccurrences bOne 3 := by
  have hnot : ¬ unitLE repeatedZeroOccurrences bOne 2 := by
    intro h
    obtain ⟨x, hx⟩ := (unit_iff repeatedZeroOccurrences bOne 2).mp h
    rw [repeated_matrix_zero, Matrix.zero_mulVec, add_zero, wt_one] at hx
    omega
  have hyes : unitLE repeatedZeroOccurrences bOne 3 := by
    apply (unit_iff repeatedZeroOccurrences bOne 3).mpr
    refine ⟨fun _ => 0, ?_⟩
    simp [repeated_matrix_zero, wt_one]
  exact ⟨hnot, hyes⟩

/-- At equal factor `a=d=1`, the unsupported row succeeds at `k=1` and fails at `k=0`. -/
theorem equal_factor_endpoints :
    (∃ t : ℕ, unitLE unsupported bOne t ∧ 1 * t ≤ 1 * (3 * 1)) ∧
      ¬ (∃ t : ℕ, unitLE unsupported bOne t ∧ 1 * t ≤ 1 * (3 * 0)) := by
  constructor
  · apply (gap_iff unsupported bOne 1 1 1 (by norm_num)).2
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    simp [unsupported_matrix_zero, wt_one]
  · rintro ⟨t, ht, hbound⟩
    have hunit := (unit_iff unsupported bOne t).mp ht
    obtain ⟨_, hx⟩ := hunit
    rw [unsupported_matrix_zero, Matrix.zero_mulVec, add_zero, wt_one] at hx
    omega

/-- Three unsupported bits attain `t=9` at `a=3`, `d=2`, `k=2`; equality makes strict NO
false. -/
theorem three_to_two_equality :
    unitLE threeUnsupported bThree 9 ∧
      2 * 9 = 3 * (3 * 2) ∧
      ¬ (∀ x : Fin 0 → F,
        3 * 2 < 2 * wt (bThree + Patch.mat threeUnsupported *ᵥ x)) := by
  have hres : ∃ x : Fin 0 → F,
      2 * wt (bThree + Patch.mat threeUnsupported *ᵥ x) ≤ 3 * 2 := by
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    norm_num [three_unsupported_matrix_zero, wt_three]
  have hgap :
      ∃ t : ℕ, unitLE threeUnsupported bThree t ∧ 2 * t ≤ 3 * (3 * 2) :=
    (gap_iff threeUnsupported bThree 3 2 2 (by norm_num)).2 hres
  obtain ⟨t, ht, hbound⟩ := hgap
  have hcost := (unit_iff threeUnsupported bThree t).mp ht
  obtain ⟨_, hx⟩ := hcost
  rw [three_unsupported_matrix_zero, Matrix.zero_mulVec, add_zero, wt_three] at hx
  have ht_eq : t = 9 := by omega
  have h9 : unitLE threeUnsupported bThree 9 := by
    rw [← ht_eq]
    exact ht
  have hnot :
      ¬ (∀ x : Fin 0 → F,
        3 * 2 < 2 * wt (bThree + Patch.mat threeUnsupported *ᵥ x)) := by
    intro h
    have hx := h (fun j => Fin.elim0 j)
    rw [three_unsupported_matrix_zero, Matrix.zero_mulVec, add_zero, wt_three] at hx
    omega
  exact ⟨h9, by norm_num, hnot⟩

/-- The support-size bound includes the pad in this one-row instance. -/
theorem unsupported_mesh_faces_bound :
    (mesh (plan unsupported)).faces.card ≤
      2500 * (1 + 0 + Patch.mass unsupported + 1) ^ 3 :=
  mesh_faces_card_le unsupported

end TDA.Simplicial.InternalTransferExamples
