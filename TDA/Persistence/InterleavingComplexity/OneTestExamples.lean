import TDA.Persistence.InterleavingComplexity.OneTest
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

private def emptyFormula (n : ℕ) : Formula n 0 := fun c => c.elim0

example : Feasible (tests (emptyFormula 0)) := by
  exact (tests_iff _).mpr ⟨Fin.elim0, fun c => c.elim0⟩

private def positiveRepeat : Formula 1 1 := fun _ _ => (0, true)

example : Feasible (tests positiveRepeat) := by
  exact (tests_iff _).mpr ⟨fun _ => true, fun _ => ⟨0, rfl⟩⟩

private def oppositeRepeats : Formula 1 2 := fun c _ => (0, c == 0)

example : ¬ Feasible (tests oppositeRepeats) := by
  intro h
  obtain ⟨σ, hσ⟩ := (tests_iff _).mp h
  obtain ⟨_, hp⟩ := hσ 0
  obtain ⟨_, hn⟩ := hσ 1
  change σ 0 = true at hp
  change σ 0 = false at hn
  rw [hp] at hn
  contradiction

private def tautology : Formula 1 1 := fun _ j => (0, j != 1)

example : Feasible (tests tautology) := by
  exact (tests_iff _).mpr ⟨fun _ => false, fun _ => ⟨1, rfl⟩⟩

private def withUnusedVariable : Formula 2 1 := fun _ _ => (1, true)

example : Feasible (tests withUnusedVariable) := by
  exact (tests_iff _).mpr ⟨fun i => i == 1, fun _ => ⟨0, rfl⟩⟩

example {m : ℕ} (φ : Formula 0 (m + 1)) : False :=
  (φ 0 0).1.elim0

private abbrev variableTests := tests (emptyFormula 1)

private def selectorLeft (f t : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, 1, 0; f, t, 1; 0, 0, 1]

private def selectorRight (f t : F) : Matrix (Fin 3) (Fin 4) F :=
  !![0, 1, 0, f; 0, 0, 1, t; 1, 0, 0, 1]

private def SelectorWitness (f t : F) : Prop :=
  ∃ (A : Matrix (Fin 3) (Fin 3) F) (B : Matrix (Fin 3) (Fin 4) F),
    (∀ i k, variableTests.allowA i k = false → A i k = 0) ∧
    (∀ k j, variableTests.allowB k j = false → B k j = 0) ∧
    (∀ i j, variableTests.must i j = true → (A * B) i j = 1) ∧
    A 1 0 = f ∧ A 1 1 = t

example : SelectorWitness 0 0 := by
  refine ⟨selectorLeft 0 0, selectorRight 1 0, ?_, ?_, ?_, rfl, rfl⟩ <;>
    intro i j <;> fin_cases i <;> fin_cases j <;> decide +kernel
example : SelectorWitness 0 1 := by
  refine ⟨selectorLeft 0 1, selectorRight 1 0, ?_, ?_, ?_, rfl, rfl⟩ <;>
    intro i j <;> fin_cases i <;> fin_cases j <;> decide +kernel
example : SelectorWitness 1 0 := by
  refine ⟨selectorLeft 1 0, selectorRight 0 1, ?_, ?_, ?_, rfl, rfl⟩ <;>
    intro i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

example : ¬ SelectorWitness 1 1 := by
  rintro ⟨A, B, hA, hB, hP, hf, ht⟩
  have h0 : A 0 0 = 1 := by
    have h := hP 0 1 (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_three, hB 1 1 (by decide), hB 2 1 (by decide)] at h
    exact h.1
  have h1 : A 0 1 = 1 := by
    have h := hP 0 2 (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_three, hB 0 2 (by decide), hB 2 2 (by decide)] at h
    exact h.1
  have h2 : A 1 2 = 1 := by
    have h := hP 1 0 (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_three, hB 0 0 (by decide), hB 1 0 (by decide)] at h
    exact h.1
  have hguard : B 2 3 = 1 := by
    have h := hP 2 3 (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_three, hA 2 0 (by decide), hA 2 1 (by decide)] at h
    exact h.2
  have hsel : B 0 3 + B 1 3 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, hA 0 2 (by decide)] using hP 0 3
      (by decide)
  have hone : (1 : F) + 1 ≠ 1 := by decide
  apply hone
  simpa [Matrix.mul_apply, Fin.sum_univ_three, hf, ht, h2, hguard, hsel] using hP 1 3 (by decide)

example {d b : ℕ} (T : OneTest 0 d b) : Feasible T :=
  ⟨0, 0, fun i => i.elim0, fun _ _ _ => rfl, fun i => i.elim0⟩

example {a d : ℕ} (T : OneTest a d 0) : Feasible T :=
  ⟨0, 0, fun _ _ _ => rfl, fun _ j => j.elim0, fun _ j => j.elim0⟩

example {a b : ℕ} (T : OneTest a 0 b) : Feasible T ↔ ∀ i j, T.must i j = false := by
  constructor
  · rintro ⟨A, B, _, _, h⟩ i j
    cases hij : T.must i j
    · rfl
    · have hp := h i j hij
      simp [Matrix.mul_apply] at hp
  · intro h
    exact ⟨0, 0, fun _ k => k.elim0, fun k => k.elim0, fun i j hij => by simp [h] at hij⟩

end TDA.Persistence.InterleavingComplexity.Examples
