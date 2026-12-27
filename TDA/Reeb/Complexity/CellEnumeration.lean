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

private theorem map_filterMap_code {α β γ : Type} (l : List α)
    (f : α → Option β) (g : β → γ) :
    (l.filterMap f).map g = l.filterMap (fun a => (f a).map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

private theorem filterMap_map_code {α β γ : Type} (l : List α)
    (f : α → β) (g : β → Option γ) :
    (l.map f).filterMap g = l.filterMap (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : g (f a) <;> simp [h, ih]

private theorem filterMap_flatMap_code {α β γ : Type} (l : List α)
    (f : α → List β) (g : β → Option γ) :
    (l.flatMap f).filterMap g = l.flatMap (fun a => (f a).filterMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons, List.filterMap_append]
      rw [ih]

private theorem pairRow_code (i : ℕ) (js : List ℕ) :
    ((js.map (Prod.mk i)).filterMap fun p =>
      if p.1 < p.2 then some (some p) else none) =
      (js.filter fun j => decide (i < j)).map (fun j => some (i, j)) := by
  induction js with
  | nil => rfl
  | cons j js ih => by_cases h : i < j <;> simp [h, ih]

private theorem rangeProduct_filterMap_code (m : ℕ) :
    ((List.range m ×ˢ List.range m).filterMap fun p =>
      if p.1 < p.2 then some (some p) else none) =
      (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i < j)).map (fun j => some (i, j)) := by
  change ((List.range m).flatMap fun i => (List.range m).map (Prod.mk i)).filterMap
      (fun p => if p.1 < p.2 then some (some p) else none) = _
  rw [filterMap_flatMap_code]
  exact List.flatMap_congr fun i _ => pairRow_code i (List.range m)

private theorem finRangeProduct_map_code (m : ℕ) :
    ((List.finRange m ×ˢ List.finRange m).map
      (fun p => (p.1.val, p.2.val))) = List.range m ×ˢ List.range m := by
  change (((List.finRange m).flatMap fun i => (List.finRange m).map (Prod.mk i)).map
      (fun p => (p.1.val, p.2.val))) =
    (List.range m).flatMap fun i => (List.range m).map (Prod.mk i)
  rw [List.map_flatMap]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.flatMap_map, List.map_map, Function.comp_def]

/-- Forgetting finite bounds in `cells` gives the natural endpoint-pair scan. -/
theorem cells_map_code (n : ℕ) :
    (cells n).map (fun c => c.map (fun p => (p.val.1.val, p.val.2.val))) =
      none :: (List.range (n + 3)).flatMap fun i =>
        ((List.range (n + 3)).filter (fun j => decide (i < j))).map
          (fun j => some (i, j)) := by
  change none ::
      ((List.finRange (n + 3) ×ˢ List.finRange (n + 3)).filterMap validPair).map
        (fun c => c.map (fun p => (p.val.1.val, p.val.2.val))) = _
  rw [map_filterMap_code]
  have hvalid : ∀ p : Fin (n + 3) × Fin (n + 3),
      (validPair p).map (fun c => c.map (fun q => (q.val.1.val, q.val.2.val))) =
        (if p.1.val < p.2.val then some (some (p.1.val, p.2.val)) else none) := by
    intro p
    by_cases hp : p.1 < p.2 <;> simp [validPair, hp]
  let valPair : Fin (n + 3) × Fin (n + 3) → ℕ × ℕ :=
    fun p => (p.1.val, p.2.val)
  let codePair : ℕ × ℕ → Option (Option (ℕ × ℕ)) :=
    fun p => if p.1 < p.2 then some (some p) else none
  have hfun : (fun p : Fin (n + 3) × Fin (n + 3) =>
      (validPair p).map (fun c => c.map (fun q => (q.val.1.val, q.val.2.val)))) =
      codePair ∘ valPair := by
    funext p
    simp only [Function.comp_apply, codePair, valPair]
    exact hvalid p
  rw [hfun]
  change none :: (List.finRange (n + 3) ×ˢ List.finRange (n + 3)).filterMap
      (fun p => codePair (valPair p)) = _
  rw [← filterMap_map_code (l := List.finRange (n + 3) ×ˢ List.finRange (n + 3))
    (f := valPair) (g := codePair)]
  rw [finRangeProduct_map_code, rangeProduct_filterMap_code]

end TDA.Reeb.Complexity
