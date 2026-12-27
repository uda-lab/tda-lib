import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace TDAFrontier.Basic

/-- Count a mapped value in a nodup list by filtering its finite set of elements. -/
theorem countP_eq_card_filter_toFinset
    {α β : Type} [DecidableEq α] [BEq β] [LawfulBEq β] [DecidableEq β]
    {l : List α} (hl : l.Nodup) (f : α → β) (u : β) :
    l.countP (fun t => f t == u) = (l.toFinset.filter fun t => f t = u).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hl.filter fun t => f t == u), List.toFinset_filter]
  simp

/-- Count a mapped value in a nodup list by filtering its finite set of elements. -/
theorem count_map_eq_card_filter_toFinset
    {α β : Type} [DecidableEq α] [BEq β] [LawfulBEq β] [DecidableEq β]
    {l : List α} (hl : l.Nodup) (f : α → β) (u : β) :
    (l.map f).count u = (l.toFinset.filter fun t => f t = u).card := by
  rw [List.count_eq_countP, List.countP_map]
  exact countP_eq_card_filter_toFinset hl f u

/-- Counting a `Fin` value agrees with counting its natural value after mapping. -/
theorem count_fin_val {q : ℕ} (l : List (Fin q)) (a : Fin q) :
    l.count a = (l.map Fin.val).count a.val := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.map_cons, ih]
    simp [Fin.ext_iff]

/-- A list member occurs at some finite index. -/
theorem exists_fin_get {α : Type} {l : List α} {a : α} (ha : a ∈ l) :
    ∃ i : Fin l.length, l.get i = a := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ha
  exact ⟨⟨i, hi⟩, hget⟩

end TDAFrontier.Basic
