import TDA.Simplicial.Patch.Ports
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped Matrix

namespace TDA.Simplicial.Patch.Examples

open TDA.Simplicial.Patch

private def zeroByZero : Ports 0 0 := ⟨fun j => Fin.elim0 j⟩

private def emptyColumn : Ports 0 1 := ⟨fun _ => []⟩

private def repeatedOne : Ports 1 1 := ⟨fun _ => [0, 0]⟩

private def twoColumns : Ports 1 2 :=
  ⟨fun j => if j = 0 then [0, 0] else [0]⟩

private def unusedRow : Ports 1 0 := ⟨fun j => Fin.elim0 j⟩

private def emptyRim0 : Rim emptyColumn 0 := ⟨0, by simp [emptyColumn]⟩
private def emptyRim1 : Rim emptyColumn 0 := ⟨1, by simp [emptyColumn]⟩
private def emptyRim2 : Rim emptyColumn 0 := ⟨2, by simp [emptyColumn]⟩

private def repeatedRim0 : Rim repeatedOne 0 := ⟨0, by simp [repeatedOne]⟩
private def repeatedRim4 : Rim repeatedOne 0 := ⟨4, by simp [repeatedOne]⟩
private def repeatedOcc0 : Occ repeatedOne 0 := ⟨0, by simp [repeatedOne]⟩
private def repeatedOcc1 : Occ repeatedOne 0 := ⟨1, by simp [repeatedOne]⟩

private def firstColumnOcc1 : Occ twoColumns 0 := ⟨1, by simp [twoColumns]⟩
private def secondColumnOcc0 : Occ twoColumns 1 := ⟨0, by simp [twoColumns]⟩

example : size zeroByZero = 3 := by
  norm_num [size, mass, zeroByZero]

example : (code zeroByZero (Sum.inr (Sum.inr (0 : Fin 3)))).val = 0 := by
  rw [code_pad]
  norm_num [size, mass, zeroByZero]

example : (code zeroByZero (Sum.inr (Sum.inr (1 : Fin 3)))).val = 1 := by
  rw [code_pad]
  norm_num [size, mass, zeroByZero]

example : (code zeroByZero (Sum.inr (Sum.inr (2 : Fin 3)))).val = 2 := by
  rw [code_pad]
  norm_num [size, mass, zeroByZero]

example : size emptyColumn = 8 := by
  norm_num [size, mass, emptyColumn]

example : (code emptyColumn (Sum.inr (Sum.inl ⟨0, Sum.inl (0 : Fin 2)⟩))).val = 0 := by
  rw [code_pole]
  norm_num [columnStart, emptyColumn, Fin.castLE]

example : (code emptyColumn (Sum.inr (Sum.inl ⟨0, Sum.inl (1 : Fin 2)⟩))).val = 1 := by
  rw [code_pole]
  norm_num [columnStart, emptyColumn, Fin.castLE]

example :
    (code emptyColumn (Sum.inr (Sum.inl ⟨0, Sum.inr (Sum.inl emptyRim0)⟩))).val = 2 := by
  rw [code_rim]
  norm_num [columnStart, emptyColumn, emptyRim0]

example :
    (code emptyColumn (Sum.inr (Sum.inl ⟨0, Sum.inr (Sum.inl emptyRim1)⟩))).val = 3 := by
  rw [code_rim]
  norm_num [columnStart, emptyColumn, emptyRim1]

example :
    (code emptyColumn (Sum.inr (Sum.inl ⟨0, Sum.inr (Sum.inl emptyRim2)⟩))).val = 4 := by
  rw [code_rim]
  norm_num [columnStart, emptyColumn, emptyRim2]

example : (code emptyColumn (Sum.inr (Sum.inr (0 : Fin 3)))).val = 5 := by
  rw [code_pad]
  norm_num [size, mass, emptyColumn]

example : (code emptyColumn (Sum.inr (Sum.inr (1 : Fin 3)))).val = 6 := by
  rw [code_pad]
  norm_num [size, mass, emptyColumn]

example : (code emptyColumn (Sum.inr (Sum.inr (2 : Fin 3)))).val = 7 := by
  rw [code_pad]
  norm_num [size, mass, emptyColumn]

example : mass repeatedOne = 2 := by
  norm_num [mass, repeatedOne]

example : size repeatedOne = 19 := by
  norm_num [size, mass, repeatedOne]

example : (code repeatedOne (Sum.inr (Sum.inl ⟨0, Sum.inl (0 : Fin 2)⟩))).val = 3 := by
  rw [code_pole]
  norm_num [columnStart, repeatedOne, Fin.castLE]

example : (code repeatedOne (Sum.inr (Sum.inl ⟨0, Sum.inl (1 : Fin 2)⟩))).val = 4 := by
  rw [code_pole]
  norm_num [columnStart, repeatedOne, Fin.castLE]

example :
    (code repeatedOne (Sum.inr (Sum.inl ⟨0, Sum.inr (Sum.inl repeatedRim0)⟩))).val = 5 := by
  rw [code_rim]
  norm_num [columnStart, repeatedOne, repeatedRim0]

example :
    (code repeatedOne (Sum.inr (Sum.inl ⟨0, Sum.inr (Sum.inl repeatedRim4)⟩))).val = 9 := by
  rw [code_rim]
  norm_num [columnStart, repeatedOne, repeatedRim4]

example : (code repeatedOne
    (Sum.inr (Sum.inl ⟨0, Sum.inr (Sum.inr (repeatedOcc0, (0 : Fin 3)))⟩))).val = 10 := by
  rw [code_collar]
  norm_num [columnStart, repeatedOne, repeatedOcc0]

example : (code repeatedOne
    (Sum.inr (Sum.inl ⟨0, Sum.inr (Sum.inr (repeatedOcc1, (2 : Fin 3)))⟩))).val = 15 := by
  rw [code_collar]
  norm_num [columnStart, repeatedOne, repeatedOcc1]

example : (code repeatedOne
    (Sum.inr (Sum.inl ⟨0, Sum.inr (Sum.inr (repeatedOcc1, (0 : Fin 3)))⟩))).val = 13 := by
  rw [code_collar]
  norm_num [columnStart, repeatedOne, repeatedOcc1]

example : (code repeatedOne (Sum.inr (Sum.inr (0 : Fin 3)))).val = 16 := by
  rw [code_pad]
  norm_num [size, mass, repeatedOne]

example : (code repeatedOne (Sum.inr (Sum.inr (2 : Fin 3)))).val = 18 := by
  rw [code_pad]
  norm_num [size, mass, repeatedOne]

example : mat repeatedOne 0 0 = 0 := by
  decide

example : Function.Injective (code repeatedOne) := code_injective repeatedOne

example : columnStart twoColumns 0 = 3 := by
  decide

example : columnStart twoColumns 1 = 16 := by
  decide

example : (code twoColumns (Sum.inr (Sum.inl ⟨0, Sum.inl (0 : Fin 2)⟩))).val = 3 := by
  rw [code_pole]
  decide

example : (code twoColumns (Sum.inr (Sum.inl ⟨1, Sum.inl (0 : Fin 2)⟩))).val = 16 := by
  rw [code_pole]
  decide

example :
    (code twoColumns
      (Sum.inr (Sum.inl ⟨0, Sum.inr (Sum.inr (firstColumnOcc1, (2 : Fin 3)))⟩))).val = 15 := by
  rw [code_collar]
  decide

example :
    (code twoColumns
      (Sum.inr (Sum.inl ⟨1, Sum.inr (Sum.inr (secondColumnOcc0, (2 : Fin 3)))⟩))).val = 24 := by
  rw [code_collar]
  decide

example : (code twoColumns (Sum.inr (Sum.inr (0 : Fin 3)))).val = 25 := by
  rw [code_pad]
  norm_num [size, mass, twoColumns]

example : (code twoColumns (Sum.inr (Sum.inr (1 : Fin 3)))).val = 26 := by
  rw [code_pad]
  norm_num [size, mass, twoColumns]

example : (code twoColumns (Sum.inr (Sum.inr (2 : Fin 3)))).val = 27 := by
  rw [code_pad]
  norm_num [size, mass, twoColumns]

example : mat twoColumns 0 1 = 1 := by
  have h : (twoColumns.rows 1).Nodup := by simp [twoColumns]
  rw [mat_apply_eq_ite_of_nodup twoColumns 0 1 h]
  simp [twoColumns]

example : (mat twoColumns *ᵥ (fun _ : Fin 2 => (1 : ZMod 2))) 0 = 1 := by
  rw [mat_mulVec_eq_sum_occurrences]
  decide

example : (code unusedRow (Sum.inl (0, (0 : Fin 3)))).val = 0 := by
  rw [code_row]
  norm_num

example : (code unusedRow (Sum.inl (0, (2 : Fin 3)))).val = 2 := by
  rw [code_row]
  norm_num

example : (code unusedRow (Sum.inl (0, (1 : Fin 3)))).val = 1 := by
  rw [code_row]
  norm_num

example : (code unusedRow (Sum.inr (Sum.inr (0 : Fin 3)))).val = 3 := by
  rw [code_pad]
  norm_num [size, mass, unusedRow]

example : (code unusedRow (Sum.inr (Sum.inr (2 : Fin 3)))).val = 5 := by
  rw [code_pad]
  norm_num [size, mass, unusedRow]

example : (code unusedRow (Sum.inr (Sum.inr (1 : Fin 3)))).val = 4 := by
  rw [code_pad]
  norm_num [size, mass, unusedRow]

end TDA.Simplicial.Patch.Examples
