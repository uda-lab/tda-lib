import Mathlib.Data.List.Nodup
import TDA.Reeb.Complexity.CellView

namespace TDA.Reeb.Complexity

private def validPair {n : ℕ} (p : Fin (n + 3) × Fin (n + 3)) : Option (Cell n) :=
  if h : p.1 < p.2 then some (some ⟨p, h⟩) else none

/-- All cell codes, starting with bottom and followed by valid pairs in lexicographic order. -/
def cells (n : ℕ) : List (Cell n) :=
  let positions := List.finRange (n + 3)
  none :: (positions ×ˢ positions).filterMap validPair

variable {n : ℕ}

/-- The enumeration contains every code. -/
@[simp] theorem mem_cells (c : Cell n) : c ∈ cells n := by
  cases c with
  | none => exact List.mem_cons_self
  | some p =>
    refine List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨p.1, ?_, ?_⟩)
    · exact List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩
    · simp [validPair, p.2]

/-- Each code occurs only once in the enumeration. -/
theorem cells_nodup (n : ℕ) : (cells n).Nodup := by
  have hnodup := (List.nodup_finRange (n + 3)).product (List.nodup_finRange (n + 3))
  rw [cells, List.nodup_cons]
  refine ⟨?_, hnodup.filterMap ?_⟩
  · simp only [List.mem_filterMap, not_exists]
    intro p
    by_cases h : p.1 < p.2 <;> simp [validPair, h]
  · intro p q c hp hq
    by_cases hp' : p.1 < p.2 <;> by_cases hq' : q.1 < q.2 <;>
      simp_all [validPair, Option.mem_def]
    exact congrArg Subtype.val (Option.some.inj (hp.trans hq.symm))

/-- The enumeration has at most one entry per endpoint pair, plus bottom. -/
theorem cells_length_le (n : ℕ) : (cells n).length ≤ 1 + (n + 3)^2 := by
  simpa [cells, List.length_product, pow_two, Nat.add_comm] using
    Nat.succ_le_succ
      (List.length_filterMap_le (f := validPair)
        (List.finRange (n + 3) ×ˢ List.finRange (n + 3)))

end TDA.Reeb.Complexity
