import Std.Data.TreeSet

set_option autoImplicit false

namespace TDA.Persistence

private def uniqueStableAux {α : Type} [Ord α] :
    List α → Std.TreeSet α → List α → List α
  | [], _, out => out.reverse
  | x :: xs, seen, out =>
      if x ∈ seen then uniqueStableAux xs seen out
      else uniqueStableAux xs (seen.insert x) (x :: out)

/-- Remove repeated entries from an executable list while preserving the first occurrence order.
The balanced tree keeps membership checks logarithmic in the number of distinct entries. -/
def uniqueStable {α : Type} [Ord α] (xs : List α) : List α :=
  uniqueStableAux xs ∅ []

private theorem mem_uniqueStableAux {α : Type} [Ord α]
    [Std.LawfulEqOrd α] [Std.TransOrd α] (x : α) :
    ∀ (xs : List α) (seen : Std.TreeSet α) (out : List α),
      (∀ y, y ∈ seen → y ∈ out) →
      (x ∈ uniqueStableAux xs seen out ↔ x ∈ xs ∨ x ∈ out) := by
  intro xs
  induction xs with
  | nil => intro seen out hsub; simp [uniqueStableAux]
  | cons a xs ih =>
      intro seen out hsub
      simp only [uniqueStableAux, List.mem_cons]
      by_cases h : a ∈ seen
      · have haout : a ∈ out := hsub a h
        rw [if_pos h]
        rw [ih seen out hsub]
        constructor
        · intro hx
          rcases hx with hx | hx
          · exact Or.inl (Or.inr hx)
          · exact Or.inr hx
        · intro hx
          rcases hx with hx | hx
          · rcases hx with hxa | hx
            · subst x
              exact Or.inr haout
            · exact Or.inl hx
          · exact Or.inr hx
      · have hsub' : ∀ y, y ∈ seen.insert a → y ∈ a :: out := by
          intro y hy
          have hy' : compare a y = .eq ∨ y ∈ seen :=
            Std.TreeSet.mem_insert.mp hy
          rcases hy' with heq | hy'
          · have hya : a = y := Std.LawfulEqOrd.compare_eq_iff_eq.mp heq
            subst y
            simp
          · exact List.mem_cons_of_mem _ (hsub y hy')
        rw [if_neg h]
        rw [ih (seen.insert a) (a :: out) hsub']
        simp [List.mem_cons, or_assoc, or_left_comm, or_comm]

/-- Membership in `uniqueStable` agrees with membership in the original list. -/
theorem mem_uniqueStable {α : Type} [Ord α]
    [Std.LawfulEqOrd α] [Std.TransOrd α] (x : α) (xs : List α) :
    x ∈ uniqueStable xs ↔ x ∈ xs := by
  have hempty : ∀ y, y ∈ (∅ : Std.TreeSet α) → y ∈ ([] : List α) := by simp
  simpa [uniqueStable] using mem_uniqueStableAux x xs (∅ : Std.TreeSet α) [] hempty

end TDA.Persistence
