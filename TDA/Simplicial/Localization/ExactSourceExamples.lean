import TDA.Simplicial.Localization.ExactSource

set_option autoImplicit false

open TDA.Simplicial.Localization
open scoped Matrix

namespace TDA.Simplicial.InternalExactSourceExamples

private def emptyZero : List (Fin 0 × Fin 0 × Fin 0) := []

private def emptyOne : List (Fin 1 × Fin 1 × Fin 1) := []

private def oneTriple : Fin 1 × Fin 1 × Fin 1 := ⟨0, (0, 0)⟩

private def oneOccurrence : List (Fin 1 × Fin 1 × Fin 1) := [oneTriple]

private def twoOccurrences : List (Fin 1 × Fin 1 × Fin 1) := [oneTriple, oneTriple]

private def noncoveringTwo : List (Fin 2 × Fin 2 × Fin 2) :=
  [⟨0, (0, 0)⟩, ⟨0, (1, 1)⟩]

/-- The empty coordinate set has an empty perfect matching. -/
private theorem zero_empty_yes : unitLE (system 0 emptyZero) (rhs 0 0) 0 := by
  apply (perfect_iff 0 emptyZero).mp
  refine ⟨∅, ?_, ?_, ?_⟩ <;> simp

/-- With one possible value and no triple, the exact no threshold is rejected. -/
private theorem one_empty_no : ¬ unitLE (system 1 emptyOne) (rhs 1 0) 5 := by
  apply strict_no 1 emptyOne
  intro h
  rcases h with ⟨S, h₁, h₂, h₃⟩
  have hS : S = ∅ := by
    ext j
    exact Fin.elim0 j
  subst S
  have hc := h₁ ⟨0, by decide⟩
  simp at hc

/-- One occurrence covers all three values when `q = 1`. -/
private theorem one_occurrence_yes :
    unitLE (system 1 oneOccurrence) (rhs 1 oneOccurrence.length) 3 := by
  apply (perfect_iff 1 oneOccurrence).mp
  refine ⟨{⟨0, by simp [oneOccurrence]⟩}, ?_, ?_, ?_⟩ <;>
    intro a <;> fin_cases a <;>
      simp [oneOccurrence, oneTriple] <;> exact Finset.card_singleton _

/-- Two identical triples remain distinct selectable occurrences and still have a perfect
matching. -/
private theorem repeated_occurrences_yes :
    unitLE (system 1 twoOccurrences) (rhs 1 twoOccurrences.length) 3 := by
  apply (perfect_iff 1 twoOccurrences).mp
  refine ⟨{⟨0, by simp [twoOccurrences]⟩}, ?_, ?_, ?_⟩ <;>
    intro a <;> fin_cases a <;>
      rw [Finset.filter_singleton] <;>
      simp [twoOccurrences, oneTriple] <;> exact Finset.card_singleton _

/-- The repeated triples retain distinct selector rows at labels six and seven. -/
private theorem repeated_selector_rows_distinct :
    let P := system 1 twoOccurrences
    let s₀ : Fin (rows 1 twoOccurrences.length) := ⟨6, by decide⟩
    let s₁ : Fin (rows 1 twoOccurrences.length) := ⟨7, by decide⟩
    s₀ ≠ s₁ ∧ s₀ ∈ P.rows ⟨0, by decide⟩ ∧ s₁ ∈ P.rows ⟨1, by decide⟩ := by
  decide

/-- Selecting both repeated occurrences leaves six even-coverage rows and both selector rows,
for residual weight eight. -/
private theorem repeated_both_weight_eight :
    wt (rhs 1 twoOccurrences.length +
      Patch.mat (system 1 twoOccurrences) *ᵥ (fun _ => 1)) = 8 := by
  decide

/-- The assignment selecting both repeated occurrences reaches unit threshold twenty-four. -/
private theorem repeated_both_unit_threshold :
    unitLE (system 1 twoOccurrences) (rhs 1 twoOccurrences.length) 24 := by
  rw [unit_iff]
  refine ⟨fun _ => 1, ?_⟩
  norm_num [repeated_both_weight_eight]

/-- The two-column `q = 2` instance misses the value zero in its second coordinate. -/
private theorem noncovering_two_no :
    ¬ unitLE (system 2 noncoveringTwo) (rhs 2 noncoveringTwo.length) 8 := by
  apply strict_no 2 noncoveringTwo
  intro h
  rcases h with ⟨S, h₁, h₂, h₃⟩
  have hmiddle0 := h₂ ⟨0, by decide⟩
  have hmiddle1 := h₂ ⟨1, by decide⟩
  have hleft := h₁ ⟨0, by decide⟩
  have h0 : (⟨0, by simp [noncoveringTwo]⟩ : Fin noncoveringTwo.length) ∈ S := by
    have hpos : 0 < {j ∈ S | (noncoveringTwo.get j).2.1 =
        (⟨0, by decide⟩ : Fin 2)}.card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hjS := (Finset.mem_filter.mp hj).1
    have hjval := (Finset.mem_filter.mp hj).2
    fin_cases j
    · exact hjS
    · norm_num [noncoveringTwo] at hjval
  have h1 : (⟨1, by simp [noncoveringTwo]⟩ : Fin noncoveringTwo.length) ∈ S := by
    have hpos : 0 < {j ∈ S | (noncoveringTwo.get j).2.1 =
        (⟨1, by decide⟩ : Fin 2)}.card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hjS := (Finset.mem_filter.mp hj).1
    have hjval := (Finset.mem_filter.mp hj).2
    fin_cases j
    · norm_num [noncoveringTwo] at hjval
    · exact hjS
  have hleft_eq : {j ∈ S | (noncoveringTwo.get j).1 =
      (⟨0, by decide⟩ : Fin 2)} = S := by
    ext j
    constructor
    · intro hj
      exact (Finset.mem_filter.mp hj).1
    · intro hj
      refine Finset.mem_filter.mpr ⟨hj, ?_⟩
      fin_cases j <;> simp [noncoveringTwo]
  rw [hleft_eq] at hleft
  have hsubset : ({⟨0, by simp [noncoveringTwo]⟩, ⟨1, by simp [noncoveringTwo]⟩} :
      Finset (Fin noncoveringTwo.length)) ⊆ S := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj
    · simpa [hj] using h0
    · simpa [hj] using h1
  have hcard : 2 ≤ S.card := by
    calc
      2 = ({⟨0, by simp [noncoveringTwo]⟩, ⟨1, by simp [noncoveringTwo]⟩} :
          Finset (Fin noncoveringTwo.length)).card := by norm_num
      _ ≤ S.card := Finset.card_le_card hsubset
  omega

end TDA.Simplicial.InternalExactSourceExamples
