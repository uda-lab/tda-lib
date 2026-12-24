import TDA.Persistence.InterleavingComplexity.OneTestData
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Prescribed binary dot products for three-literal clauses

An independent construction. Each variable has two coordinates. In the assignment row, a
one at a coordinate marks its literal. A selector leaves at most one mark per variable, and
each clause column tests that one of its literal coordinates is marked.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

private abbrev Row (n : ℕ) := Option (Option (Fin n))
private abbrev Coord (n : ℕ) := Option (Fin n × Bool)
private abbrev Col (n m : ℕ) := Option (Fin n × Option Bool) ⊕ Fin m

private abbrev variableRow {n : ℕ} (i : Fin n) : Row n := some (some i)
private abbrev assignmentRow {n : ℕ} : Row n := some none
private abbrev guardRow {n : ℕ} : Row n := none

private def rowIndex (n : ℕ) : Row n ≃ Fin (n + 2) :=
  (Equiv.optionCongr finSuccEquivLast.symm).trans finSuccEquivLast.symm

private def coordIndex (n : ℕ) : Coord n ≃ Fin (2 * n + 1) :=
  (Equiv.optionCongr
    (((Equiv.refl (Fin n)).prodCongr finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))))).trans finSuccEquivLast.symm

private def colIndex (n m : ℕ) : Col n m ≃ Fin (1 + 3 * n + m) :=
  let slot : Option Bool ≃ Fin 3 :=
    (Equiv.optionCongr finTwoEquiv.symm).trans finSuccEquivLast.symm
  let variableSlots : Fin n × Option Bool ≃ Fin (3 * n) :=
    ((Equiv.refl (Fin n)).prodCongr slot).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 3)))
  let testSlots : Option (Fin n × Option Bool) ≃ Fin (1 + 3 * n) :=
    ((Equiv.optionCongr variableSlots).trans (finSuccEquiv (3 * n)).symm).trans
      (finCongr (Nat.add_comm (3 * n) 1))
  (testSlots.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv

private def leftMask {n : ℕ} : Row n → Coord n → Bool
  | some (some i), some (j, _) => decide (j = i)
  | some (some _), none => false
  | some none, _ => true
  | none, k => decide (k = none)

private def rightMask {n m : ℕ} (φ : Formula n m) (k : Coord n) : Col n m → Bool
  | .inl none => decide (k = none)
  | .inl (some (i, some s)) => decide (k = some (i, s))
  | .inl (some (i, none)) => decide (k = none ∨ k = some (i, false) ∨ k = some (i, true))
  | .inr c => decide (k = some (φ c 0)) ||
      (decide (k = some (φ c 1)) || decide (k = some (φ c 2)))

private theorem rightMask_clause {n m : ℕ} (φ : Formula n m) (k : Coord n) (c : Fin m) :
    rightMask φ k (.inr c) = true ↔ ∃ j : Fin 3, k = some (φ c j) := by
  simp [rightMask, Fin.exists_fin_succ]

private def required {n m : ℕ} (r : Row n) : Col n m → Bool
  | .inl none => decide (r = assignmentRow ∨ r = guardRow)
  | .inl (some (i, some _)) => decide (r = variableRow i)
  | .inl (some (i, none)) => decide (r = variableRow i ∨ r = guardRow ∨ r = assignmentRow)
  | .inr _ => decide (r = assignmentRow)

/-- The masks for a formula of any finite size, using variable rows followed by the assignment
and guard rows, and paired literal coordinates followed by the guard coordinate. -/
def tests {n m : ℕ} (φ : Formula n m) : OneTest (n + 2) (2 * n + 1) (1 + 3 * n + m) where
  allowA i k := leftMask ((rowIndex n).symm i) ((coordIndex n).symm k)
  allowB k j := rightMask φ ((coordIndex n).symm k) ((colIndex n m).symm j)
  must i j := required ((rowIndex n).symm i) ((colIndex n m).symm j)

private def Realizes {n m : ℕ} (φ : Formula n m) (A : Matrix (Row n) (Coord n) F)
    (B : Matrix (Coord n) (Col n m) F) : Prop :=
  (∀ r k, leftMask r k = false → A r k = 0) ∧
  (∀ k c, rightMask φ k c = false → B k c = 0) ∧
  (∀ r c, required r c = true → (A * B) r c = 1)

private theorem feasible_iff_realizes {n m : ℕ} (φ : Formula n m) :
    Feasible (tests φ) ↔ ∃ A B, Realizes φ A B := by
  constructor
  · rintro ⟨A, B, hA, hB, hP⟩
    refine ⟨A.submatrix (rowIndex n) (coordIndex n), B.submatrix (coordIndex n) (colIndex n m),
      ?_, ?_, ?_⟩
    · intro r k h
      apply hA
      simpa [tests] using h
    · intro k c h
      apply hB
      simpa [tests] using h
    · intro r c h
      rw [Matrix.submatrix_mul_equiv A B (rowIndex n) (coordIndex n) (colIndex n m)]
      apply hP
      simpa [tests] using h
  · rintro ⟨A, B, hA, hB, hP⟩
    refine ⟨A.submatrix (rowIndex n).symm (coordIndex n).symm,
      B.submatrix (coordIndex n).symm (colIndex n m).symm,
      fun i k hi => hA _ _ hi, fun k j hj => hB _ _ hj, ?_⟩
    intro r c h
    rw [Matrix.submatrix_mul_equiv A B (rowIndex n).symm (coordIndex n).symm (colIndex n m).symm]
    exact hP _ _ h

private theorem sum_single {ι : Type} [Fintype ι] (f : ι → F) (x : ι)
    (h : ∀ z, z ≠ x → f z = 0) :
    ∑ z, f z = f x :=
  Finset.sum_eq_single x (fun z _ hz => h z hz) (by simp)

private theorem sum_pair {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → F)
    {x y : ι} (hxy : x ≠ y) (h : ∀ z, z ≠ x → z ≠ y → f z = 0) :
    ∑ z, f z = f x + f y := by
  rw [← Finset.sum_pair hxy]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact h z hz.1 hz.2

private theorem binary (x : F) : x = 0 ∨ x = 1 := by
  have h : ∀ y : F, y = 0 ∨ y = 1 := by decide
  exact h x

private theorem eq_one_of_mul_eq_one {x y : F} (h : x * y = 1) : x = 1 ∧ y = 1 := by
  rcases binary x with hx | hx
  · simp [hx] at h
  · exact ⟨hx, by simpa [hx] using h⟩

private theorem guardEntries {n m : ℕ} {φ : Formula n m}
    {A : Matrix (Row n) (Coord n) F} {B : Matrix (Coord n) (Col n m) F}
    (h : Realizes φ A B) : A assignmentRow none = 1 ∧ A guardRow none = 1 := by
  have singleton (r : Row n) (hr : r = assignmentRow ∨ r = guardRow) :
      A r none * B none (.inl none) = 1 := by
    have hp := h.2.2 r (.inl none) (by simp [required, hr])
    rw [Matrix.mul_apply, sum_single _ none] at hp
    · exact hp
    · intro k hk
      rw [h.2.1 k (.inl none) (by simp [rightMask, hk]), mul_zero]
  exact ⟨(eq_one_of_mul_eq_one (singleton _ (Or.inl rfl))).1,
    (eq_one_of_mul_eq_one (singleton _ (Or.inr rfl))).1⟩

private theorem selectorZero {n m : ℕ} {φ : Formula n m}
    {A : Matrix (Row n) (Coord n) F} {B : Matrix (Coord n) (Col n m) F}
    (h : Realizes φ A B) (i : Fin n) :
    A assignmentRow (some (i, false)) = 0 ∨ A assignmentRow (some (i, true)) = 0 := by
  let col : Col n m := .inl (some (i, none))
  have hbits (s : Bool) : A (variableRow i) (some (i, s)) = 1 := by
    let single : Col n m := .inl (some (i, some s))
    have hp := h.2.2 (variableRow i) single (by simp [single, required])
    rw [Matrix.mul_apply, sum_single _ (some (i, s))] at hp
    · exact (eq_one_of_mul_eq_one hp).1
    · intro k hk
      rw [h.2.1 k single (by simp [single, rightMask, hk]), mul_zero]
  obtain ⟨hU, hW⟩ := guardEntries h
  have hg : B none col = 1 := by
    have hp := h.2.2 guardRow col (by simp [col, required])
    rw [Matrix.mul_apply, sum_single _ none] at hp
    · simpa [hW] using hp
    · intro k hk
      rw [h.1 guardRow k (by simp [leftMask, hk]), zero_mul]
  have hsum : B (some (i, false)) col + B (some (i, true)) col = 1 := by
    have hp := h.2.2 (variableRow i) col (by simp [col, required])
    rw [Matrix.mul_apply, sum_pair _ (x := some (i, false)) (y := some (i, true))
      (by simp)] at hp
    · simpa [hbits] using hp
    · intro k hf ht
      rw [h.1 (variableRow i) k ?_, zero_mul]
      rcases k with _ | ⟨j, s⟩
      · rfl
      · cases s <;> simp_all [leftMask]
  have zeroOfSelected (s : Bool)
      (hs : B (some (i, s)) col = 1) (ho : B (some (i, !s)) col = 0) :
      A assignmentRow (some (i, s)) = 0 := by
    have hp := h.2.2 assignmentRow col (by simp [col, required])
    rw [Matrix.mul_apply, sum_pair _ (x := some (i, s)) (y := none) (by simp)] at hp
    · exact add_right_cancel (by simpa [hs, hU, hg] using hp : _ + (1 : F) = 0 + 1)
    · intro k hk hnone
      have hzero : B k col = 0 := by
        by_cases he : k = some (i, !s)
        · simpa [he] using ho
        · apply h.2.1
          cases s <;> simp_all [col, rightMask]
      rw [hzero, mul_zero]
  rcases binary (B (some (i, false)) col) with hf | hf
  · exact Or.inr (zeroOfSelected true (by simpa [hf] using hsum) hf)
  · exact Or.inl (zeroOfSelected false hf (by simpa [hf] using hsum))

private theorem sat_of_realizes {n m : ℕ} {φ : Formula n m}
    {A : Matrix (Row n) (Coord n) F} {B : Matrix (Coord n) (Col n m) F}
    (h : Realizes φ A B) : Sat φ := by
  refine ⟨fun i => decide (A assignmentRow (some (i, true)) ≠ 0), ?_⟩
  intro c
  have hp := h.2.2 assignmentRow (.inr c) (by simp [required])
  rw [Matrix.mul_apply] at hp
  have hterm : ∃ k, A assignmentRow k * B k (.inr c) ≠ 0 := by
    by_contra! hz
    simp [hz] at hp
  obtain ⟨k, hk⟩ := hterm
  have ha : A assignmentRow k ≠ 0 := fun hz => hk (by simp [hz])
  have hb : B k (.inr c) ≠ 0 := fun hz => hk (by simp [hz])
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, k = some (φ c j) := by
    by_contra hn
    exact hb (h.2.1 k (.inr c) (Bool.eq_false_iff.mpr (fun hm =>
      hn ((rightMask_clause φ k c).mp hm))))
  refine ⟨j, ?_⟩
  generalize φ c j = literal at ha ⊢
  obtain ⟨i, s⟩ := literal
  cases s
  · exact decide_eq_false (not_not_intro ((selectorZero h i).resolve_left ha))
  · exact decide_eq_true ha

private def assignmentLeft {n : ℕ} (σ : Fin n → Bool) : Matrix (Row n) (Coord n) F
  | some (some i), some (j, _) => if j = i then 1 else 0
  | some (some _), none => 0
  | some none, some (i, s) => if σ i = s then 1 else 0
  | some none, none => 1
  | none, k => if k = none then 1 else 0

private def assignmentRight {n m : ℕ} (σ : Fin n → Bool) (φ : Formula n m)
    (occurrence : Fin m → Fin 3) : Matrix (Coord n) (Col n m) F
  | k, .inl none => if k = none then 1 else 0
  | k, .inl (some (i, some s)) => if k = some (i, s) then 1 else 0
  | k, .inl (some (i, none)) => if k = none ∨ k = some (i, !σ i) then 1 else 0
  | k, .inr c => if k = some (φ c (occurrence c)) then 1 else 0

private theorem realizes_of_sat {n m : ℕ} {φ : Formula n m} (h : Sat φ) :
    ∃ A B, Realizes φ A B := by
  obtain ⟨σ, hσ⟩ := h
  choose occurrence hocc using hσ
  refine ⟨assignmentLeft σ, assignmentRight σ φ occurrence, ?_, ?_, ?_⟩
  · intro r k hr
    rcases r with _ | (_ | i) <;> rcases k with _ | ⟨j, s⟩ <;>
      simp_all [leftMask, assignmentLeft]
  · intro k c hk
    rcases c with (_ | ⟨i, _ | s⟩) | c
    · simpa [rightMask, assignmentRight] using hk
    · simp only [rightMask, decide_eq_false_iff_not, not_or] at hk
      cases hi : σ i <;> simp [assignmentRight, hi, hk]
    · simpa [rightMask, assignmentRight] using hk
    · exact ite_eq_right (fun he =>
        (Bool.eq_false_iff.mp hk) ((rightMask_clause φ k c).mpr ⟨occurrence c, he⟩))
  · intro r c hr
    rw [Matrix.mul_apply]
    rcases c with (_ | ⟨i, _ | s⟩) | c
    · simp only [required, decide_eq_true_eq] at hr
      rw [sum_single _ none (fun k hk => by simp [assignmentRight, hk])]
      rcases hr with rfl | rfl <;> simp [assignmentLeft, assignmentRight]
    · simp only [required, decide_eq_true_eq] at hr
      rw [sum_pair _ (x := some (i, !σ i)) (y := none) (by simp)
        (fun k hk hg => by simp [assignmentRight, hk, hg])]
      rcases hr with rfl | rfl | rfl <;> simp [assignmentLeft, assignmentRight]
    · simp only [required, decide_eq_true_eq] at hr
      subst r
      rw [sum_single _ (some (i, s)) (fun k hk => by simp [assignmentRight, hk])]
      simp [assignmentLeft, assignmentRight]
    · simp only [required, decide_eq_true_eq] at hr
      subst r
      rw [sum_single _ (some (φ c (occurrence c))) (fun k hk => by simp [assignmentRight, hk])]
      simp only [assignmentRight]
      have hs := hocc c
      generalize φ c (occurrence c) = literal at hs ⊢
      obtain ⟨i, s⟩ := literal
      simp [assignmentLeft, hs]

/-- The prescribed binary dot products are feasible exactly when the formula is satisfiable. -/
theorem tests_iff {n m : ℕ} (φ : Formula n m) : Feasible (tests φ) ↔ Sat φ :=
  (feasible_iff_realizes φ).trans
    ⟨fun ⟨_, _, h⟩ => sat_of_realizes h, realizes_of_sat⟩

end TDA.Persistence.InterleavingComplexity
