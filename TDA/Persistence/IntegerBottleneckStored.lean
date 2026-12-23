import TDA.Persistence.IntegerBottleneck

set_option autoImplicit false

namespace TDA.Persistence.IntegerBottleneck

private def peak {α : Type} (xs : List α) (f : α → ℕ) : ℕ :=
  (xs.map f).foldr max 0

private theorem peak_eq {α : Type} [Fintype α] (xs : List α) (h : ∀ x, x ∈ xs) (f : α → ℕ) :
    peak xs f = Finset.univ.sup f := by
  have he : (xs.map f).toFinset = Finset.univ.image f := by
    ext
    simp [h]
  change (xs.map f).foldr (· ⊔ ·) ⊥ = _
  rw [List.foldr_sup_eq_sup_toFinset, he, Finset.sup_image]
  rfl

/-- Doubled cost over the lists of finite and essential occurrences, including deletions. -/
def twiceCostStored {D E : Presentation} (a : Candidate D E) : ℕ :=
  let left := finiteIndices D
  max (peak left fun i =>
      match a.1.1 i with
      | none => diagonalTwice (D.finite.get i.1)
      | some j => finiteTwice (D.finite.get i.1) (E.finite.get j.1))
    (max (peak (finiteIndices E) fun j =>
      if left.any (fun i => a.1.1 i == some j) then 0 else diagonalTwice (E.finite.get j.1))
      (peak (List.finRange D.essential.length) fun i =>
        essentialTwice (D.essential.get i) (E.essential.get (a.1.2 i))))

/-- For presentations `D` and `E` and candidate `a`, the stored doubled cost equals `twiceCost`. -/
theorem twiceCostStored_eq {D E : Presentation} (a : Candidate D E) :
    twiceCostStored a = twiceCost a := by
  simp only [twiceCostStored, twiceCost, peak_eq _ (mem_finiteIndices D),
    peak_eq _ (mem_finiteIndices E), peak_eq _ (fun i => List.mem_finRange i),
    List.any_eq_true, beq_iff_eq, mem_finiteIndices, true_and]
  rfl

private theorem argmin_scores {α : Type} (f : α → ℕ) (xs : List α) :
    ((xs.map (fun x => (f x, x))).argmin Prod.fst) =
      (xs.argmin f).map (fun x => (f x, x)) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.map_append, List.map_singleton, List.argmin_concat, List.argmin_concat, ih]
    cases xs.argmin f with
    | none => rfl
    | some a =>
      simp only [Option.map_some]
      split <;> rfl

/-- Select a minimum from stored costs and assignments with the original search tie order. -/
def runStored (D E : Presentation) : Result D E :=
  if D.essential.length = E.essential.length then
    match ((candidates D E).map (fun a => (twiceCostStored a, a))).argmin Prod.fst with
    | none => ⟨⊤, none⟩
    | some (n, a) => ⟨n, some a⟩
  else ⟨⊤, none⟩

/-- The stored integer search returns the same result as the reference search. -/
theorem runStored_eq (D E : Presentation) : runStored D E = run D E := by
  simp only [runStored, twiceCostStored_eq, run, solve]
  split
  · rw [argmin_scores]
    cases (candidates D E).argmin twiceCost <;> rfl
  · rfl

end TDA.Persistence.IntegerBottleneck
