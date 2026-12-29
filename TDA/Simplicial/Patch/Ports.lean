import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

open scoped Matrix

namespace TDA.Simplicial.Patch

/-- A finite list of row positions for each column of a sparse matrix. -/
structure Ports (r c : ℕ) where
  rows : Fin c → List (Fin r)

/-- The list positions of the ports in one column. -/
abbrev Occ {r c : ℕ} (P : Ports r c) (j : Fin c) := Fin (P.rows j).length

/-- The rim indices of column `j`, with three more positions than its list of ports. -/
abbrev Rim {r c : ℕ} (P : Ports r c) (j : Fin c) := Fin ((P.rows j).length + 3)

/-- The total number of row occurrences across all columns. -/
def mass {r c : ℕ} (P : Ports r c) : ℕ := ∑ j, (P.rows j).length

/-- The number of vertices assigned to the rows, columns, and padding triangle. -/
def size {r c : ℕ} (P : Ports r c) : ℕ := 3 * r + 4 * mass P + 5 * c + 3

/-- The labelled row, column, and padding vertices before encoding by `Fin`. -/
abbrev Vertex {r c : ℕ} (P : Ports r c) :=
  (Fin r × Fin 3) ⊕
    ((Σ j : Fin c, Fin 2 ⊕ Rim P j ⊕ (Occ P j × Fin 3)) ⊕ Fin 3)

/-- The first natural-number label reserved for a column. -/
def columnStart {r c : ℕ} (P : Ports r c) (j : Fin c) : ℕ :=
  3 * r + ∑ h : Fin j.val,
    (4 * (P.rows (Fin.castLE j.isLt.le h)).length + 5)

private theorem columnsTotal_eq {r c : ℕ} (P : Ports r c) :
    (∑ j : Fin c, (4 * (P.rows j).length + 5)) = 4 * mass P + 5 * c := by
  simp [mass, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
  all_goals omega

private def columnCode {r c : ℕ} (P : Ports r c) (j : Fin c) :
    (Fin 2 ⊕ Rim P j ⊕ (Occ P j × Fin 3)) ≃
      Fin (4 * (P.rows j).length + 5) :=
  ((Equiv.sumAssoc (Fin 2) (Rim P j) (Occ P j × Fin 3)).symm.trans
      ((Equiv.sumCongr finSumFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
    (finCongr (by omega))

private def columnsCode {r c : ℕ} (P : Ports r c) :
    (Σ j : Fin c, Fin 2 ⊕ Rim P j ⊕ (Occ P j × Fin 3)) ≃
      Fin (∑ j : Fin c, (4 * (P.rows j).length + 5)) :=
  (Equiv.sigmaCongrRight (fun j => columnCode P j)).trans finSigmaFinEquiv

private theorem columnsCode_val {r c : ℕ} (P : Ports r c) (j : Fin c)
    (v : Fin 2 ⊕ Rim P j ⊕ (Occ P j × Fin 3)) :
    (columnsCode P ⟨j, v⟩).val =
      (∑ h : Fin j.val, (4 * (P.rows (Fin.castLE j.isLt.le h)).length + 5)) +
        (columnCode P j v).val := by
  simp [columnsCode, finSigmaFinEquiv_apply]

private theorem columnCode_pole {r c : ℕ} (P : Ports r c) (j : Fin c) (p : Fin 2) :
    (columnCode P j (Sum.inl p)).val = p.val := by
  simp [columnCode, Fin.val_cast]

private theorem columnCode_rim {r c : ℕ} (P : Ports r c) (j : Fin c) (t : Rim P j) :
    (columnCode P j (Sum.inr (Sum.inl t))).val = 2 + t.val := by
  simp [columnCode, Fin.val_cast]

private theorem columnCode_collar {r c : ℕ} (P : Ports r c) (j : Fin c)
    (s : Occ P j) (t : Fin 3) :
    (columnCode P j (Sum.inr (Sum.inr (s, t)))).val =
      (P.rows j).length + 5 + 3 * s.val + t.val := by
  simp [columnCode, Fin.val_cast, Nat.mul_comm]
  omega

private def partsCode {r c : ℕ} (P : Ports r c) :
    Vertex P ≃ Fin (3 * r + (∑ j : Fin c, (4 * (P.rows j).length + 5)) + 3) := by
  let rowCode : Fin r × Fin 3 ≃ Fin (3 * r) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm r 3))
  exact ((Equiv.sumAssoc (Fin r × Fin 3)
      (Σ j : Fin c, Fin 2 ⊕ Rim P j ⊕ (Occ P j × Fin 3)) (Fin 3)).symm).trans
    ((Equiv.sumCongr (Equiv.sumCongr rowCode (columnsCode P)) (Equiv.refl _)).trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv))

private theorem partsCode_pad {r c : ℕ} (P : Ports r c) (t : Fin 3) :
    (partsCode P (Sum.inr (Sum.inr t))).val =
      3 * r + (∑ j : Fin c, (4 * (P.rows j).length + 5)) + t.val := by
  simp [partsCode, Nat.add_assoc]

/-- A computable encoding of every row, column, and padding vertex by `Fin (size P)`. -/
def code {r c : ℕ} (P : Ports r c) : Vertex P ≃ Fin (size P) :=
  (partsCode P).trans (finCongr (by rw [columnsTotal_eq]; simp [size, Nat.add_assoc]))

private theorem code_column_val {r c : ℕ} (P : Ports r c) (j : Fin c)
    (v : Fin 2 ⊕ Rim P j ⊕ (Occ P j × Fin 3)) :
    (code P (Sum.inr (Sum.inl ⟨j, v⟩))).val = 3 * r + (columnsCode P ⟨j, v⟩).val := by
  simp [code, partsCode, Equiv.sumCongr_apply]

/-- The row-column matrix whose entries are occurrence counts modulo two. -/
def mat {r c : ℕ} (P : Ports r c) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  Matrix.of fun i j => ((P.rows j).count i : ZMod 2)

/-- A matrix entry counts the occurrences of the row in the column, modulo two. -/
theorem mat_apply {r c : ℕ} (P : Ports r c) (i : Fin r) (j : Fin c) :
    mat P i j = ((P.rows j).count i : ZMod 2) :=
  rfl

/-- The vertex encoding is injective. -/
theorem code_injective {r c : ℕ} (P : Ports r c) :
    Function.Injective (code P) :=
  (code P).injective

/-- Row vertices occupy consecutive labels in row-major order. -/
theorem code_row {r c : ℕ} (P : Ports r c) (i : Fin r) (t : Fin 3) :
    (code P (Sum.inl (i, t))).val = 3 * i.val + t.val := by
  simp [code, partsCode, Fin.val_cast, Nat.mul_comm]
  all_goals omega

/-- Each column starts immediately after the rows and preceding columns. -/
theorem code_pole {r c : ℕ} (P : Ports r c) (j : Fin c) (p : Fin 2) :
    (code P (Sum.inr (Sum.inl ⟨j, Sum.inl p⟩))).val = columnStart P j + p.val := by
  rw [code_column_val, columnsCode_val, columnCode_pole]
  unfold columnStart
  omega

/-- Rim vertices follow the two poles in their column. -/
theorem code_rim {r c : ℕ} (P : Ports r c) (j : Fin c) (t : Rim P j) :
    (code P (Sum.inr (Sum.inl ⟨j, Sum.inr (Sum.inl t)⟩))).val =
      columnStart P j + 2 + t.val := by
  rw [code_column_val, columnsCode_val, columnCode_rim]
  simp [columnStart, Nat.add_assoc]

/-- The private collar follows the rim, in occurrence-major order. -/
theorem code_collar {r c : ℕ} (P : Ports r c) (j : Fin c)
    (s : Occ P j) (t : Fin 3) :
    (code P (Sum.inr (Sum.inl ⟨j, Sum.inr (Sum.inr (s, t))⟩))).val =
      columnStart P j + (P.rows j).length + 5 + 3 * s.val + t.val := by
  rw [code_column_val, columnsCode_val, columnCode_collar]
  simp [columnStart, Nat.add_assoc]

/-- The final three labels are reserved for the padding triangle. -/
theorem code_pad {r c : ℕ} (P : Ports r c) (t : Fin 3) :
    (code P (Sum.inr (Sum.inr t))).val = size P - 3 + t.val := by
  simp only [code, Equiv.trans_apply, finCongr_apply_coe, partsCode_pad]
  have hsize : size P =
      3 * r + (∑ j : Fin c, (4 * (P.rows j).length + 5)) + 3 := by
    rw [columnsTotal_eq]
    simp [size, Nat.add_assoc]
  omega

/-- On a duplicate-free column, the matrix entry is its membership indicator. -/
theorem mat_apply_eq_ite_of_nodup {r c : ℕ} (P : Ports r c) (i : Fin r)
    (j : Fin c) (h : (P.rows j).Nodup) :
    mat P i j = if i ∈ P.rows j then 1 else 0 := by
  have hcount := (List.nodup_iff_count_eq_ite.mp h) i
  simp [mat, Matrix.of_apply, hcount]

private theorem count_eq_sum_occurrences {r : ℕ} (l : List (Fin r)) (i : Fin r) :
    l.count i = ∑ t : Fin l.length, if l.get t = i then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.count_cons, List.length_cons, Nat.add_one,
        Fin.sum_univ_succ, List.get_cons_zero, List.get_cons_succ']
      rw [ih]
      by_cases h : a = i <;> simp [h, beq_iff_eq, Nat.add_comm]

/-- Matrix-vector multiplication sums the value once at every matching list position. -/
theorem mat_mulVec_eq_sum_occurrences {r c : ℕ} (P : Ports r c)
    (x : Fin c → ZMod 2) (i : Fin r) :
    (mat P *ᵥ x) i =
      ∑ j : Fin c, ∑ t : Occ P j,
        if (P.rows j).get t = i then x j else 0 := by
  classical
  rw [Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    mat P i j * x j = ((P.rows j).count i : ZMod 2) * x j := by
      rfl
    _ = (∑ t : Occ P j, if (P.rows j).get t = i then (1 : ZMod 2) else 0) * x j := by
      rw [count_eq_sum_occurrences]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ t : Occ P j, if (P.rows j).get t = i then x j else 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      split_ifs <;> simp

end TDA.Simplicial.Patch
