import TDA.Simplicial.Patch.Rank
import TDA.Simplicial.Patch.Ports
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open TDA.Simplicial.Patch

namespace TDA.Simplicial.Patch.RankExamples

private theorem rank_eq_one_of_columns_eq {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] (A : Matrix m n F) (u : m → F) (hu : u ≠ 0)
    (hcol : ∀ j, A.col j = u) : A.rank = 1 := by
  rw [← Matrix.finrank_span_range_col A]
  have hrange : Set.range A.col = {u} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      exact hcol j
    · intro hx
      subst x
      obtain ⟨j⟩ := ‹Nonempty n›
      exact ⟨j, hcol j⟩
  rw [hrange]
  have hspan : Submodule.span F ({u} : Set (m → F)) = F ∙ u := by
    rw [← LinearMap.range_toSpanSingleton (R := F) (M := m → F) u]
  rw [hspan]
  exact finrank_span_singleton hu

private theorem beta2_eq_zero_of_no_columns (r : ℕ) (P : Ports r 0) :
    beta2 P = 0 := by
  have h := rank_add_beta2 P
  omega

private def emptyInput : Ports 0 0 := ⟨fun j => nomatch j⟩

private theorem emptyInput_pair :
    ((mat emptyInput).rank, beta2 emptyInput) = (0, 0) := by
  have h := rank_add_beta2 emptyInput
  have hr : (mat emptyInput).rank = 0 := by omega
  have hb : beta2 emptyInput = 0 := by omega
  simp [hr, hb]

private def identityTwo : Ports 2 2 :=
  ⟨fun j => if j.val = 0 then [0] else [1]⟩

private theorem identityTwo_mat :
    mat identityTwo = (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, identityTwo]

private theorem identityTwo_rank : (mat identityTwo).rank = 2 := by
  rw [identityTwo_mat]
  simp

private theorem identityTwo_pair :
    ((mat identityTwo).rank, beta2 identityTwo) = (2, 0) := by
  have h := rank_add_beta2 identityTwo
  rw [identityTwo_rank] at h
  have hb : beta2 identityTwo = 0 := by omega
  simp [identityTwo_rank, hb]

private def twoEmptyColumns : Ports 0 2 := ⟨fun _ => []⟩

private theorem twoEmptyColumns_mat : mat twoEmptyColumns = 0 := by
  ext i j
  exact Fin.elim0 i

private theorem twoEmptyColumns_pair :
    ((mat twoEmptyColumns).rank, beta2 twoEmptyColumns) = (0, 2) := by
  have hr : (mat twoEmptyColumns).rank = 0 := by
    rw [twoEmptyColumns_mat]
    simp
  have h := rank_add_beta2 twoEmptyColumns
  rw [hr] at h
  have hb : beta2 twoEmptyColumns = 2 := by omega
  simp [hr, hb]

/-- `kernelHomology` sends a nonzero kernel vector for two empty columns to a nonzero
patch-filling class. -/
example :
    kernelHomology twoEmptyColumns
      ⟨(fun _ : Fin 2 => (1 : F)), by
        simp [twoEmptyColumns_mat]⟩ ≠ 0 := by
  let v : Fin 2 → F := fun _ => 1
  have hker : Matrix.toLin' (mat twoEmptyColumns) v = 0 := by
    simp [twoEmptyColumns_mat]
  let x : LinearMap.ker (Matrix.toLin' (mat twoEmptyColumns)) := ⟨v, hker⟩
  change kernelHomology twoEmptyColumns x ≠ 0
  have hv : v ≠ 0 := by
    intro hz
    have hzero : (1 : F) = 0 := by simpa [v] using congrFun hz 0
    exact one_ne_zero hzero
  have hx : x ≠ 0 := by
    intro hz
    apply hv
    exact congrArg Subtype.val hz
  intro hzero
  apply hx
  apply (kernelHomology twoEmptyColumns).injective
  rw [map_zero]
  exact hzero

private def equalNonzeroColumns : Ports 1 2 := ⟨fun _ => [0]⟩

private theorem equalNonzeroColumns_rank : (mat equalNonzeroColumns).rank = 1 := by
  apply rank_eq_one_of_columns_eq (A := mat equalNonzeroColumns)
    (u := fun _ => (1 : F))
  · intro h
    have h0 : (1 : F) = 0 := by simpa using congrFun h 0
    exact one_ne_zero h0
  · intro j
    ext i
    change mat equalNonzeroColumns i j = (1 : F)
    fin_cases i
    fin_cases j <;> simp [mat, equalNonzeroColumns]

private theorem equalNonzeroColumns_pair :
    ((mat equalNonzeroColumns).rank, beta2 equalNonzeroColumns) = (1, 1) := by
  have h := rank_add_beta2 equalNonzeroColumns
  rw [equalNonzeroColumns_rank] at h
  have hb : beta2 equalNonzeroColumns = 1 := by omega
  simp [equalNonzeroColumns_rank, hb]

private def repeatedRowInOneColumn : Ports 1 1 := ⟨fun _ => [0, 0]⟩

private theorem repeatedRowInOneColumn_mat : mat repeatedRowInOneColumn = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [mat, repeatedRowInOneColumn]
  exact ZMod.natCast_self 2

private theorem repeatedRowInOneColumn_pair :
    ((mat repeatedRowInOneColumn).rank, beta2 repeatedRowInOneColumn) = (0, 1) := by
  have hr : (mat repeatedRowInOneColumn).rank = 0 := by
    rw [repeatedRowInOneColumn_mat]
    simp
  have h := rank_add_beta2 repeatedRowInOneColumn
  rw [hr] at h
  have hb : beta2 repeatedRowInOneColumn = 1 := by omega
  simp [hr, hb]

private def threePortCycle : Ports 3 1 := ⟨fun _ => [0, 1, 2]⟩

private theorem threePortCycle_rank : (mat threePortCycle).rank = 1 := by
  apply rank_eq_one_of_columns_eq (A := mat threePortCycle) (u := fun _ => (1 : F))
  · intro h
    have h0 : (1 : F) = 0 := by simpa using congrFun h 0
    exact one_ne_zero h0
  · intro j
    ext i
    change mat threePortCycle i j = (1 : F)
    fin_cases i <;> fin_cases j <;> simp [mat, threePortCycle]

private theorem threePortCycle_pair :
    ((mat threePortCycle).rank, beta2 threePortCycle) = (1, 0) := by
  have h := rank_add_beta2 threePortCycle
  rw [threePortCycle_rank] at h
  have hb : beta2 threePortCycle = 0 := by omega
  simp [threePortCycle_rank, hb]

private theorem recover_rank_applies_to_repeated_input :
    1 - beta2 repeatedRowInOneColumn = (mat repeatedRowInOneColumn).rank :=
  recover_rank repeatedRowInOneColumn

end TDA.Simplicial.Patch.RankExamples
