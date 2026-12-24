import Mathlib.Basic.ENNReal.Basic
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false

open scoped ENNReal

namespace TDA.Persistence

namespace FiniteCostSelection

variable {P ι κ : Type*} {C : Set P}

/-- The maximum of an empty finite family is zero in `ℝ≥0∞`. -/
@[deprecated Finset.sup_empty (since := "2026-12-23")]
theorem sup_empty_eq_zero (c : ι → P → ℝ≥0∞) (p : P) :
    (∅ : Finset ι).sup (fun i => c i p) = 0 := by
  simp

/-- The minimum of an empty finite family is `⊤` in `ℝ≥0∞`. -/
@[deprecated Finset.inf_empty (since := "2026-12-23")]
theorem inf_empty_eq_top (c : ι → P → ℝ≥0∞) (p : P) :
    (∅ : Finset ι).inf (fun i => c i p) = ⊤ := by
  simp

/-- A finite nonempty maximum is one fixed entry when comparisons between family members are
constant on the parameter set. The witness lies in the family; ties are allowed. -/
theorem exists_sup_eq_of_constant_le (s : Finset ι) (c : ι → P → ℝ≥0∞)
    (hcmp : ∀ i ∈ s, ∀ j ∈ s, ∀ p q, p ∈ C → q ∈ C →
      (c i p ≤ c j p ↔ c i q ≤ c j q)) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ p ∈ C, s.sup (fun j => c j p) = c i p := by
  classical
  by_cases hC : C.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hC
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup s hs (fun j => c j p₀)
    refine ⟨i, hi, ?_⟩
    intro p hp
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      have hji : c j p₀ ≤ c i p₀ := by
        rw [← hmax]
        exact Finset.le_sup (s := s) (f := fun j => c j p₀) hj
      exact (hcmp j hj i hi p₀ p hp₀ hp).mp hji
    · exact Finset.le_sup (s := s) (f := fun j => c j p) hi
  · obtain ⟨i, hi⟩ := hs
    refine ⟨i, hi, ?_⟩
    intro p hp
    exact (hC ⟨p, hp⟩).elim

/-- A finite nonempty minimum is one fixed entry when comparisons between family members are
constant on the parameter set. The witness lies in the family; ties are allowed. -/
theorem exists_inf_eq_of_constant_le (s : Finset ι) (c : ι → P → ℝ≥0∞)
    (hcmp : ∀ i ∈ s, ∀ j ∈ s, ∀ p q, p ∈ C → q ∈ C →
      (c i p ≤ c j p ↔ c i q ≤ c j q)) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ p ∈ C, s.inf (fun j => c j p) = c i p := by
  classical
  by_cases hC : C.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hC
    obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf s hs (fun j => c j p₀)
    refine ⟨i, hi, ?_⟩
    intro p hp
    apply le_antisymm
    · exact Finset.inf_le (s := s) (f := fun j => c j p) hi
    · apply Finset.le_inf (s := s) (f := fun j => c j p)
      intro j hj
      have hij : c i p₀ ≤ c j p₀ := by
        rw [← hmin]
        exact Finset.inf_le (s := s) (f := fun j => c j p₀) hj
      exact (hcmp i hi j hj p₀ p hp₀ hp).mp hij
  · obtain ⟨i, hi⟩ := hs
    refine ⟨i, hi, ?_⟩
    intro p hp
    exact (hC ⟨p, hp⟩).elim

/-- A finite min--max is one fixed entry when comparisons between entries in the two finite
index sets are constant on the parameter set. Both selected indices lie in their families. -/
theorem exists_inf_sup_eq_of_constant_le (s : Finset ι) (t : Finset κ)
    (c : ι → κ → P → ℝ≥0∞)
    (hcmp : ∀ i ∈ s, ∀ i' ∈ s, ∀ j ∈ t, ∀ j' ∈ t, ∀ p q,
      p ∈ C → q ∈ C →
      (c i j p ≤ c i' j' p ↔ c i j q ≤ c i' j' q))
    (hs : s.Nonempty) (ht : t.Nonempty) :
    ∃ i ∈ s, ∃ j ∈ t,
      (∀ p ∈ C, t.sup (fun j => c i j p) = c i j p) ∧
      ∀ p ∈ C, s.inf (fun i => t.sup (fun j => c i j p)) = c i j p := by
  classical
  let rowSup : ι → P → ℝ≥0∞ := fun i p => t.sup (fun j => c i j p)
  let rowChoice : (i : ι) → i ∈ s → κ := fun i hi => Classical.choose
    (exists_sup_eq_of_constant_le (C := C) t (fun j p => c i j p)
      (fun j hj j' hj' p q hp hq => hcmp i hi i hi j hj j' hj' p q hp hq) ht)
  have rowChoice_mem (i : ι) (hi : i ∈ s) : rowChoice i hi ∈ t :=
    (Classical.choose_spec
      (exists_sup_eq_of_constant_le (C := C) t (fun j p => c i j p)
        (fun j hj j' hj' p q hp hq => hcmp i hi i hi j hj j' hj' p q hp hq) ht)).1
  have rowSup_eq (i : ι) (hi : i ∈ s) (p : P) (hp : p ∈ C) :
      rowSup i p = c i (rowChoice i hi) p :=
    (Classical.choose_spec
      (exists_sup_eq_of_constant_le (C := C) t (fun j p => c i j p)
        (fun j hj j' hj' p q hp hq => hcmp i hi i hi j hj j' hj' p q hp hq) ht)).2 p hp
  have hrows : ∀ i ∈ s, ∀ i' ∈ s, ∀ p q, p ∈ C → q ∈ C →
      (rowSup i p ≤ rowSup i' p ↔ rowSup i q ≤ rowSup i' q) := by
    intro i hi i' hi' p q hp hq
    rw [rowSup_eq i hi p hp, rowSup_eq i' hi' p hp,
      rowSup_eq i hi q hq, rowSup_eq i' hi' q hq]
    exact hcmp i hi i' hi' (rowChoice i hi) (rowChoice_mem i hi)
      (rowChoice i' hi') (rowChoice_mem i' hi') p q hp hq
  obtain ⟨i, hi, hmin⟩ :=
    exists_inf_eq_of_constant_le (C := C) s rowSup hrows hs
  refine ⟨i, hi, rowChoice i hi, rowChoice_mem i hi, ?_, ?_⟩
  · intro p hp
    exact rowSup_eq i hi p hp
  · intro p hp
    calc
      s.inf (fun i' => t.sup (fun j => c i' j p)) = s.inf (fun i' => rowSup i' p) := by
        rfl
      _ = rowSup i p := hmin p hp
      _ = c i (rowChoice i hi) p := rowSup_eq i hi p hp

end FiniteCostSelection

end TDA.Persistence
