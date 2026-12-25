import TDA.Simplicial.Localization.Weighted
import TDA.Simplicial.Patch.Boundary
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open TDA.Simplicial TDA.Simplicial.Localization
open scoped BigOperators Matrix

namespace TDA.Simplicial.InternalWeightedLocalizationFixtures

private def noColumns : Patch.Ports 1 0 := ⟨fun j => Fin.elim0 j⟩

private def oneIncidence : Patch.Ports 1 1 := ⟨fun _ => [0]⟩

private def repeatedIncidence : Patch.Ports 1 1 := ⟨fun _ => [0, 0]⟩

private def emptyColumn : Patch.Ports 1 1 := ⟨fun _ => []⟩

private def zeroPorts : Patch.Ports 0 0 := ⟨fun j => Fin.elim0 j⟩

private def b : Fin 1 → F := fun _ => 1

private def zeroB : Fin 0 → F := fun i => Fin.elim0 i

private theorem wt_b : wt b = 1 := by
  norm_num [wt, hammingNorm, b]

private theorem noColumns_matrix_zero : Patch.mat noColumns = 0 := by
  ext i j
  exact Fin.elim0 j

private theorem repeatedIncidence_matrix_zero : Patch.mat repeatedIncidence = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Patch.mat, repeatedIncidence]
  decide

private theorem emptyColumn_matrix_zero : Patch.mat emptyColumn = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Patch.mat, emptyColumn]

private theorem zeroMatrix_residual {c : ℕ} (P : Patch.Ports 1 c)
    (hmat : Patch.mat P = 0) (x : Fin c → F) : b + Patch.mat P *ᵥ x = b := by
  rw [hmat]
  simp

private theorem not_attainable_b_below_three {c : ℕ} (P : Patch.Ports 1 c)
    (hmat : Patch.mat P = 0) :
    ¬ attainable (Patch.complex P) (weights P) (reference P b) 2 := by
  intro hatt
  obtain ⟨x, hx⟩ := (weighted_iff P b 2).mp hatt
  rw [zeroMatrix_residual P hmat x, wt_b] at hx
  omega

private theorem attainable_b_at {c : ℕ} (P : Patch.Ports 1 c)
    (hmat : Patch.mat P = 0) (x : Fin c → F) (k : ℕ) (hk : 3 * wt b ≤ k) :
    attainable (Patch.complex P) (weights P) (reference P b) k := by
  apply (weighted_iff P b k).2
  refine ⟨x, ?_⟩
  simpa [zeroMatrix_residual P hmat x] using hk

private theorem oneIncidence_residual : b + Patch.mat oneIncidence *ᵥ b = 0 := by
  ext i
  fin_cases i
  change (1 : F) + (Patch.mat oneIncidence *ᵥ b) 0 = 0
  rw [Patch.mat_mulVec_eq_sum_occurrences]
  decide +kernel

/-- With no columns the minimum is `3`, including both adjacent thresholds. -/
theorem noColumns_thresholds :
    ¬ attainable (Patch.complex noColumns) (weights noColumns)
        (reference noColumns b) 2 ∧
      attainable (Patch.complex noColumns) (weights noColumns)
        (reference noColumns b) 3 ∧
      attainable (Patch.complex noColumns) (weights noColumns)
        (reference noColumns b) 4 := by
  have h3 : attainable (Patch.complex noColumns) (weights noColumns)
      (reference noColumns b) 3 :=
    attainable_b_at noColumns noColumns_matrix_zero (fun j => Fin.elim0 j) 3 (by rw [wt_b])
  exact ⟨not_attainable_b_below_three noColumns noColumns_matrix_zero, h3,
    attainable_mono (Patch.complex noColumns) (weights noColumns) (by omega) h3⟩

/-- A single incidence cancels the one-bit residual at cost `0`. -/
theorem oneIncidence_thresholds :
    attainable (Patch.complex oneIncidence) (weights oneIncidence)
        (reference oneIncidence b) 0 ∧
      attainable (Patch.complex oneIncidence) (weights oneIncidence)
        (reference oneIncidence b) 3 ∧
      attainable (Patch.complex oneIncidence) (weights oneIncidence)
        (reference oneIncidence b) 4 := by
  have h0 : attainable (Patch.complex oneIncidence) (weights oneIncidence)
      (reference oneIncidence b) 0 := by
    apply (weighted_iff oneIncidence b 0).2
    refine ⟨b, ?_⟩
    rw [oneIncidence_residual]
    simp [wt, hammingNorm]
  have h3 := attainable_mono (Patch.complex oneIncidence) (weights oneIncidence)
    (show 0 ≤ 3 by omega) h0
  have h4 := attainable_mono (Patch.complex oneIncidence) (weights oneIncidence)
    (show 3 ≤ 4 by omega) h3
  exact ⟨h0, h3, h4⟩

/-- Two repeated occurrences cancel modulo two, leaving minimum `3`. -/
theorem repeatedIncidence_thresholds :
    ¬ attainable (Patch.complex repeatedIncidence) (weights repeatedIncidence)
        (reference repeatedIncidence b) 2 ∧
      attainable (Patch.complex repeatedIncidence) (weights repeatedIncidence)
        (reference repeatedIncidence b) 3 ∧
      attainable (Patch.complex repeatedIncidence) (weights repeatedIncidence)
        (reference repeatedIncidence b) 4 := by
  have h3 : attainable (Patch.complex repeatedIncidence) (weights repeatedIncidence)
      (reference repeatedIncidence b) 3 :=
    attainable_b_at repeatedIncidence repeatedIncidence_matrix_zero (fun _ => 0) 3
      (by rw [wt_b])
  exact ⟨not_attainable_b_below_three repeatedIncidence repeatedIncidence_matrix_zero, h3,
    attainable_mono (Patch.complex repeatedIncidence) (weights repeatedIncidence) (by omega) h3⟩

/-- An empty column cannot change the residual, so its minimum is `3`. -/
theorem emptyColumn_thresholds :
    ¬ attainable (Patch.complex emptyColumn) (weights emptyColumn)
        (reference emptyColumn b) 2 ∧
      attainable (Patch.complex emptyColumn) (weights emptyColumn)
        (reference emptyColumn b) 3 ∧
      attainable (Patch.complex emptyColumn) (weights emptyColumn)
        (reference emptyColumn b) 4 := by
  have h3 : attainable (Patch.complex emptyColumn) (weights emptyColumn)
      (reference emptyColumn b) 3 :=
    attainable_b_at emptyColumn emptyColumn_matrix_zero (fun _ => 0) 3 (by rw [wt_b])
  exact ⟨not_attainable_b_below_three emptyColumn emptyColumn_matrix_zero, h3,
    attainable_mono (Patch.complex emptyColumn) (weights emptyColumn) (by omega) h3⟩

/-- The zero-dimensional instance has the unique residual assignment at threshold `0`. -/
theorem zeroDimension_residual :
    attainable (Patch.complex zeroPorts) (weights zeroPorts)
      (reference zeroPorts zeroB) 0 := by
  apply (weighted_iff zeroPorts zeroB 0).2
  refine ⟨zeroB, ?_⟩
  have hres : zeroB + Patch.mat zeroPorts *ᵥ zeroB = zeroB := by
    funext i
    exact Fin.elim0 i
  rw [hres]
  simp [wt, hammingNorm, zeroB]

private def padFilling (P : Patch.Ports 0 0) : Patch.Tri P → F
  | Sum.inl ⟨j, _⟩ => Fin.elim0 j
  | Sum.inr () => 1

/-- The pad-only triangle has three boundary edges, each with integral weight `1`. -/
theorem zeroDimension_pad_filling_cost :
    cost (Patch.complex zeroPorts) (weights zeroPorts)
      (boundaryMatrix (Patch.K zeroPorts) F 1 *ᵥ
        (padFilling zeroPorts ∘ (Patch.triEquiv zeroPorts).symm)) = 3 := by
  classical
  unfold cost
  rw [← (Patch.edgeEquiv zeroPorts).sum_comp]
  simp_rw [Patch.boundaryMatrix_mulVec_eq_delta]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [weights, Patch.δ, padFilling, Patch.pad_incident_iff, Fin.sum_univ_three]

end TDA.Simplicial.InternalWeightedLocalizationFixtures
