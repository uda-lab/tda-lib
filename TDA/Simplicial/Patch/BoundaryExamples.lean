import TDA.Simplicial.Patch.Boundary
import TDA.Simplicial.FiniteCoordinates
import TDA.Simplicial.FiniteCycles
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped Matrix

namespace TDA.Simplicial.Patch.Examples

open TDA.Simplicial TDA.Simplicial.Patch

private def p12 : Ports 1 2 :=
  ⟨fun j => if j = 0 then [0, 0] else [0]⟩

private def p01 : Ports 0 1 := ⟨fun _ => []⟩

private def p00 : Ports 0 0 := ⟨fun j => Fin.elim0 j⟩

private def p12Unit0 : Fin 2 → F := fun j => if j = 0 then 1 else 0

private def p12Unit1 : Fin 2 → F := fun j => if j = 1 then 1 else 0

private def p01Unit : Fin 1 → F := fun _ => 1

private def p12Pad : Tri p12 → F := fun t => if t = .inr () then 1 else 0

private theorem p12_first_matrix : mat p12 *ᵥ p12Unit0 = fun _ => 0 := by
  funext i
  fin_cases i
  rw [mat_mulVec_eq_sum_occurrences]
  decide +kernel

private theorem p12_second_matrix : mat p12 *ᵥ p12Unit1 = fun _ => 1 := by
  funext i
  fin_cases i
  rw [mat_mulVec_eq_sum_occurrences]
  decide +kernel

private theorem p12_first_unit_boundary : δ p12 (fill p12 p12Unit0) = 0 := by
  rw [boundary_fill, p12_first_matrix]
  funext e
  cases e with
  | inl _ => rfl
  | inr rest =>
    cases rest with
    | inl _ => rfl
    | inr _ => rfl

private theorem p12_second_unit_boundary :
    δ p12 (fill p12 p12Unit1) = loop p12 (fun _ => 1) := by
  rw [boundary_fill, p12_second_matrix]

/-- The client uses `triEquiv` for input coordinates and `edgeEquiv` for output coordinates;
the third row-edge position checks cyclic wraparound at index `2`. -/
private theorem p12_second_unit_boundary_matrix_wrap :
    (boundaryMatrix (K p12) F 1 *ᵥ
      ((fill p12 p12Unit1) ∘ (triEquiv p12).symm))
      (edgeEquiv p12 (.inl (0, 2))) = 1 := by
  letI := faceFintypeOfTotalFinite (K p12) 2
  classical
  rw [boundaryMatrix_mulVec_eq_delta, boundary_fill, p12_second_matrix]
  rfl

private theorem p12_second_unit_coordinate_boundary :
    (coordinateBoundaryToCycles (K p12) F 1
      ((fill p12 p12Unit1) ∘ (triEquiv p12).symm) : Face (K p12) 1 → F)
      (edgeEquiv p12 (.inl (0, 2))) = 1 := by
  letI := faceFintypeOfTotalFinite (K p12) 2
  classical
  rw [coordinateBoundaryToCycles_coe, boundaryMatrix_mulVec_eq_delta,
    boundary_fill, p12_second_matrix]
  rfl

private theorem p12_pad_edge_value : δ p12 p12Pad (.inr (.inr 0)) = 1 := by
  classical
  simp [δ, p12Pad, pad_incident_iff]

private theorem p12_unit_pad_not_row_supported :
    ∀ b : Fin 1 → F, δ p12 p12Pad ≠ loop p12 b := by
  intro b h
  have hp := congrFun h (.inr (.inr 0))
  rw [p12_pad_edge_value] at hp
  exact one_ne_zero hp

private theorem p01_empty_column_unit_nonzero : fill p01 p01Unit ≠ 0 := by
  intro h
  have hv := congrFun h (.inl ⟨0, .inl 0⟩)
  simp [fill, p01Unit] at hv

private theorem p01_empty_column_unit_boundary : δ p01 (fill p01 p01Unit) = 0 := by
  rw [boundary_fill]
  funext e
  cases e with
  | inl row => exact Fin.elim0 row.1
  | inr rest =>
    cases rest with
    | inl _ => rfl
    | inr _ => rfl

private theorem p00_face_counts :
    Nat.card (Face (K p00) 1) = 3 ∧ Nat.card (Face (K p00) 2) = 1 := by
  constructor
  · rw [card_face_one]
    simp [mass, p00]
  · rw [card_face_two]
    simp [mass, p00]

private theorem p00_pad_boundary_entries (h : Fin 3) :
    boundaryMatrix (K p00) F 1
      (edgeEquiv p00 (.inr (.inr h))) (triEquiv p00 (.inr ())) = 1 := by
  letI := faceFintypeOfTotalFinite (K p00) 2
  classical
  rw [boundaryMatrix_entry_eq_incident]
  simp [pad_incident_iff]

private theorem p12_face_counts :
    Nat.card (Face (K p12) 1) = 78 ∧ Nat.card (Face (K p12) 2) = 52 := by
  constructor
  · rw [card_face_one]
    norm_num [mass, p12]
  · rw [card_face_two]
    norm_num [mass, p12]

end TDA.Simplicial.Patch.Examples
