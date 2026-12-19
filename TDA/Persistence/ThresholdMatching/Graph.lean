import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false

/-! Threshold graphs for finite occurrence matchings. -/

namespace TDA.Persistence.ThresholdMatching

universe u

/-- Pair and occurrence-specific deletion costs for two finite occurrence sets. -/
structure CostTable (p q : ℕ) (κ : Type u) [LinearOrder κ] where
  pairCost : Fin p → Fin q → κ
  leftDeletionCost : Fin p → κ
  rightDeletionCost : Fin q → κ

namespace CostTable

/-- Threshold graph with one private dummy for each opposite-side occurrence. -/
def edgeAt {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (t : κ) :
    (Fin p ⊕ Fin q) → (Fin q ⊕ Fin p) → Prop
  | .inl i, .inl j => C.pairCost i j ≤ t
  | .inl i, .inr i' => i = i' ∧ C.leftDeletionCost i ≤ t
  | .inr j, .inl j' => j = j' ∧ C.rightDeletionCost j ≤ t
  | .inr _, .inr _ => True

/-- The unsorted finite cost candidates, with zero. -/
private def thresholdValues {p q : ℕ} {κ : Type u} [LinearOrder κ] [Zero κ]
    (C : CostTable p q κ) : List κ :=
  [0] ++
    ((List.finRange p).flatMap fun i =>
      (List.finRange q).map fun j => C.pairCost i j) ++
    (List.finRange p).map C.leftDeletionCost ++
    (List.finRange q).map C.rightDeletionCost

/-- The finite cost candidates, with zero, in nondecreasing order. -/
def thresholdList {p q : ℕ} {κ : Type u} [LinearOrder κ] [Zero κ]
    (C : CostTable p q κ) : List κ :=
  (thresholdValues C).insertionSort (· ≤ ·)

theorem zero_mem_thresholdList {p q : ℕ} {κ : Type u} [LinearOrder κ] [Zero κ]
    (C : CostTable p q κ) : 0 ∈ C.thresholdList := by
  change 0 ∈ (thresholdValues C).insertionSort (· ≤ ·)
  rw [List.mem_insertionSort]
  simp [thresholdValues]

theorem pairCost_mem_thresholdList {p q : ℕ} {κ : Type u} [LinearOrder κ] [Zero κ]
    (C : CostTable p q κ) (i : Fin p) (j : Fin q) :
    C.pairCost i j ∈ C.thresholdList := by
  change C.pairCost i j ∈ (thresholdValues C).insertionSort (· ≤ ·)
  rw [List.mem_insertionSort]
  unfold thresholdValues
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, by simp⟩

theorem leftDeletionCost_mem_thresholdList {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) (i : Fin p) :
    C.leftDeletionCost i ∈ C.thresholdList := by
  change C.leftDeletionCost i ∈ (thresholdValues C).insertionSort (· ≤ ·)
  rw [List.mem_insertionSort]
  unfold thresholdValues
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr ⟨i, by simp, rfl⟩

theorem rightDeletionCost_mem_thresholdList {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) (j : Fin q) :
    C.rightDeletionCost j ∈ C.thresholdList := by
  change C.rightDeletionCost j ∈ (thresholdValues C).insertionSort (· ≤ ·)
  rw [List.mem_insertionSort]
  unfold thresholdValues
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, by simp, rfl⟩))

theorem thresholdList_sorted {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) :
    List.Pairwise (· ≤ ·) C.thresholdList := by
  change List.Pairwise (fun a b : κ => a ≤ b)
    ((thresholdValues C).insertionSort (fun a b : κ => a ≤ b))
  exact List.pairwise_insertionSort (fun a b : κ => a ≤ b) _

end CostTable

/-- A partial injection whose used pair and deletion costs are at most `t`. -/
structure PartialMatching {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (t : κ) where
  pair : Fin p → Option (Fin q)
  injective : ∀ i i' j, pair i = some j → pair i' = some j → i = i'
  pair_le : ∀ i j, pair i = some j → C.pairCost i j ≤ t
  leftDeletion_le : ∀ i, pair i = none → C.leftDeletionCost i ≤ t
  rightDeletion_le : ∀ j, (∀ i, pair i ≠ some j) → C.rightDeletionCost j ≤ t

/-- A perfect matching of the threshold dummy graph, represented by its bijection. -/
structure PerfectMatching {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (t : κ) where
  partner : (Fin p ⊕ Fin q) ≃ (Fin q ⊕ Fin p)
  edge : ∀ x, C.edgeAt t x (partner x)

/-- The Boolean edge test for a linearly ordered cost type with decidable comparison. -/
def edgeAtBool {p q : ℕ} {κ : Type u} [LinearOrder κ] [DecidableLE κ]
    (C : CostTable p q κ) (t : κ)
    (x : Fin p ⊕ Fin q) (y : Fin q ⊕ Fin p) : Bool :=
  match x, y with
  | .inl i, .inl j => decide (C.pairCost i j ≤ t)
  | .inl i, .inr i' => decide (i = i' ∧ C.leftDeletionCost i ≤ t)
  | .inr j, .inl j' => decide (j = j' ∧ C.rightDeletionCost j ≤ t)
  | .inr _, .inr _ => true

theorem edgeAtBool_eq_true_iff {p q : ℕ} {κ : Type u} [LinearOrder κ] [DecidableLE κ]
    (C : CostTable p q κ) (t : κ) (x : Fin p ⊕ Fin q) (y : Fin q ⊕ Fin p) :
    edgeAtBool C t x y = true ↔ C.edgeAt t x y := by
  cases x <;> cases y <;> simp [edgeAtBool, CostTable.edgeAt]

/-- Check a supplied optional assignment for a perfect matching of the threshold graph. -/
def perfectMatchingCheck {p q : ℕ} {κ : Type u} [LinearOrder κ]
    [DecidableLE κ]
    (C : CostTable p q κ) (t : κ)
    (candidate : (Fin p ⊕ Fin q) → Option (Fin q ⊕ Fin p)) : Bool :=
  decide ((∀ x, ∃ y, candidate x = some y ∧ edgeAtBool C t x y = true) ∧
    (∀ x x' y, candidate x = some y → candidate x' = some y → x = x') ∧
    ∀ y, ∃ x, candidate x = some y)

/-- The checker accepts exactly the optional assignments induced by perfect matchings. -/
theorem perfectMatchingCheck_eq_true_iff {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] (C : CostTable p q κ) (t : κ)
    (candidate : (Fin p ⊕ Fin q) → Option (Fin q ⊕ Fin p)) :
    perfectMatchingCheck C t candidate = true ↔
      ∃ P : PerfectMatching C t, ∀ x, candidate x = some (P.partner x) := by
  classical
  unfold perfectMatchingCheck
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hassigned, hinjective, hsurjective⟩
    let partner : (Fin p ⊕ Fin q) → (Fin q ⊕ Fin p) := fun x =>
      Classical.choose (hassigned x)
    have hpartner (x) : candidate x = some (partner x) ∧
        C.edgeAt t x (partner x) := by
      obtain ⟨hvalue, hbool⟩ := Classical.choose_spec (hassigned x)
      exact ⟨hvalue, (edgeAtBool_eq_true_iff C t x (partner x)).mp hbool⟩
    have hpartner_injective : Function.Injective partner := by
      intro x x' hxx'
      exact hinjective x x' (partner x) (hpartner x).1
        (by rw [hxx']; exact (hpartner x').1)
    have hpartner_surjective : Function.Surjective partner := by
      intro y
      obtain ⟨x, hxy⟩ := hsurjective y
      exact ⟨x, Option.some.inj ((hpartner x).1.symm.trans hxy)⟩
    let e : (Fin p ⊕ Fin q) ≃ (Fin q ⊕ Fin p) :=
      Equiv.ofBijective partner ⟨hpartner_injective, hpartner_surjective⟩
    refine ⟨⟨e, ?_⟩, ?_⟩
    · intro x
      exact (hpartner x).2
    · intro x
      exact (hpartner x).1
  · rintro ⟨P, hcandidate⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨P.partner x, hcandidate x,
        (edgeAtBool_eq_true_iff C t x (P.partner x)).2 (P.edge x)⟩
    · intro x x' y hx hx'
      have hxy : P.partner x = y := Option.some.inj ((hcandidate x).symm.trans hx)
      have hx'y : P.partner x' = y := Option.some.inj ((hcandidate x').symm.trans hx')
      exact P.partner.injective (hxy.trans hx'y.symm)
    · intro y
      obtain ⟨x, hx⟩ := P.partner.surjective y
      exact ⟨x, by simpa [hx] using hcandidate x⟩

namespace PerfectMatching

/-- Read the finite occurrence pairs from a perfect matching of the dummy graph. -/
def toPartial {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {t : κ} (P : PerfectMatching C t) :
    PartialMatching C t := by
  refine
    { pair := fun i =>
        match P.partner (.inl i) with
        | .inl j => some j
        | .inr _ => none
      injective := ?_
      pair_le := ?_
      leftDeletion_le := ?_
      rightDeletion_le := ?_ }
  · intro i i' j hi hi'
    change (match P.partner (.inl i) with
      | .inl k => some k
      | .inr _ => none) = some j at hi
    change (match P.partner (.inl i') with
      | .inl k => some k
      | .inr _ => none) = some j at hi'
    have h₁ : P.partner (.inl i) = .inl j := by
      cases h : P.partner (.inl i) with
      | inl k =>
          have hkj : k = j := by simpa [h] using hi
          exact congrArg Sum.inl hkj
      | inr k => simp [h] at hi
    have h₂ : P.partner (.inl i') = .inl j := by
      cases h : P.partner (.inl i') with
      | inl k =>
          have hkj : k = j := by simpa [h] using hi'
          exact congrArg Sum.inl hkj
      | inr k => simp [h] at hi'
    exact Sum.inl.inj (P.partner.injective (h₁.trans h₂.symm))
  · intro i j hij
    change (match P.partner (.inl i) with
      | .inl k => some k
      | .inr _ => none) = some j at hij
    have hpartner : P.partner (.inl i) = .inl j := by
      cases h : P.partner (.inl i) with
      | inl k =>
          have hkj : k = j := by simpa [h] using hij
          exact congrArg Sum.inl hkj
      | inr k => simp [h] at hij
    have he := P.edge (.inl i)
    rw [hpartner] at he
    exact he
  · intro i hi
    change (match P.partner (.inl i) with
      | .inl _ => some _
      | .inr _ => none) = none at hi
    cases h : P.partner (.inl i) with
    | inl j => simp [h] at hi
    | inr i' =>
        have he := P.edge (.inl i)
        rw [h] at he
        simp only [CostTable.edgeAt] at he
        rcases he with ⟨rfl, hcost⟩
        exact hcost
  · intro j hmiss
    cases hx' : P.partner.symm (.inl j) with
    | inl i =>
        have hx := P.partner.apply_symm_apply (.inl j)
        have hp : P.partner (.inl i) = .inl j := by simpa [hx'] using hx
        have hpair : (match P.partner (.inl i) with
            | .inl k => some k
            | .inr _ => none) = some j := by
          simp [hp]
        exact (hmiss i hpair).elim
    | inr j' =>
        have hx := P.partner.apply_symm_apply (.inl j)
        have hp : P.partner (.inr j') = .inl j := by simpa [hx'] using hx
        have he := P.edge (.inr j')
        rw [hp] at he
        simp only [CostTable.edgeAt] at he
        rcases he with ⟨rfl, hcost⟩
        exact hcost

end PerfectMatching

namespace PartialMatching

/-- Extend a partial injection by its own deletion dummies and dummy–dummy edges. -/
noncomputable def toPerfect {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {t : κ} (M : PartialMatching C t) :
    PerfectMatching C t := by
  classical
  let partner : (Fin p ⊕ Fin q) → (Fin q ⊕ Fin p) := fun x =>
    match x with
    | .inl i =>
        match M.pair i with
        | some j => .inl j
        | none => .inr i
    | .inr j =>
        if h : ∃ i, M.pair i = some j then .inr (Classical.choose h) else .inl j
  let inverse : (Fin q ⊕ Fin p) → (Fin p ⊕ Fin q) := fun y =>
    match y with
    | .inl j =>
        if h : ∃ i, M.pair i = some j then .inl (Classical.choose h) else .inr j
    | .inr i =>
        match M.pair i with
        | none => .inl i
        | some j => .inr j
  have hleft : ∀ x, inverse (partner x) = x := by
    intro x
    cases x with
    | inl i =>
        cases hp : M.pair i with
        | none => simp [partner, inverse, hp]
        | some j =>
            let h : ∃ i', M.pair i' = some j := ⟨i, hp⟩
            have hc : Classical.choose h = i :=
              M.injective (Classical.choose h) i j (Classical.choose_spec h) hp
            simp [partner, inverse, hp, h, hc]
    | inr j =>
        by_cases h : ∃ i, M.pair i = some j
        · have hp := Classical.choose_spec h
          simp [partner, inverse, h, hp]
        · simp [partner, inverse, h]
  have hright : ∀ y, partner (inverse y) = y := by
    intro y
    cases y with
    | inl j =>
        by_cases h : ∃ i, M.pair i = some j
        · have hp := Classical.choose_spec h
          simp [partner, inverse, h, hp]
        · simp [partner, inverse, h]
    | inr i =>
        cases hp : M.pair i with
        | none => simp [partner, inverse, hp]
        | some j =>
            let h : ∃ i', M.pair i' = some j := ⟨i, hp⟩
            have hc : Classical.choose h = i :=
              M.injective (Classical.choose h) i j (Classical.choose_spec h) hp
            simp [partner, inverse, hp, h, hc]
  let e : (Fin p ⊕ Fin q) ≃ (Fin q ⊕ Fin p) :=
    Equiv.ofBijective partner ⟨
      (fun x y hxy => by
        have := congrArg inverse hxy
        simpa only [hleft x, hleft y] using this),
      (fun y => ⟨inverse y, hright y⟩)⟩
  refine ⟨e, ?_⟩
  intro x
  change C.edgeAt t x (partner x)
  cases x with
  | inl i =>
      cases hp : M.pair i with
      | none =>
          simpa [partner, CostTable.edgeAt, hp] using M.leftDeletion_le i hp
      | some j =>
          simpa [partner, CostTable.edgeAt, hp] using M.pair_le i j hp
  | inr j =>
      by_cases h : ∃ i, M.pair i = some j
      · simp [partner, CostTable.edgeAt, h]
      · have hmiss : ∀ i, M.pair i ≠ some j := fun i hi => h ⟨i, hi⟩
        simpa [partner, CostTable.edgeAt, h] using M.rightDeletion_le j hmiss

end PartialMatching

theorem nonempty_perfect_iff_partial {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (t : κ) :
    Nonempty (PerfectMatching C t) ↔ Nonempty (PartialMatching C t) := by
  constructor
  · rintro ⟨P⟩
    exact ⟨P.toPartial⟩
  · rintro ⟨M⟩
    exact ⟨M.toPerfect⟩

theorem partial_recovered_by_dummy_extension {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {t : κ}
    (M : PartialMatching C t) : M.toPerfect.toPartial.pair = M.pair := by
  funext i
  cases h : M.pair i <;>
    simp [PartialMatching.toPerfect, PerfectMatching.toPartial, Equiv.ofBijective, h]

theorem edgeAt_mono {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {t t' : κ} (h : t ≤ t') {x y}
    (he : C.edgeAt t x y) : C.edgeAt t' x y := by
  cases x <;> cases y <;> simp only [CostTable.edgeAt] at he ⊢
  · exact he.trans h
  · exact ⟨he.1, he.2.trans h⟩
  · exact ⟨he.1, he.2.trans h⟩

def PartialMatching.mono {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {t t' : κ} (h : t ≤ t')
    (M : PartialMatching C t) : PartialMatching C t' := by
  refine
    { pair := M.pair
      injective := M.injective
      pair_le := fun i j hp => (M.pair_le i j hp).trans h
      leftDeletion_le := fun i hp => (M.leftDeletion_le i hp).trans h
      rightDeletion_le := fun j hp => (M.rightDeletion_le j hp).trans h }

def PerfectMatching.mono {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {t t' : κ} (h : t ≤ t')
    (P : PerfectMatching C t) : PerfectMatching C t' := by
  exact ⟨P.partner, fun x => edgeAt_mono h (P.edge x)⟩

namespace CostTable

private theorem mem_thresholdValues_of_mem_thresholdList {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) {a : κ}
    (h : a ∈ C.thresholdList) : a ∈ thresholdValues C := by
  change a ∈ (thresholdValues C).insertionSort (· ≤ ·) at h
  rw [List.mem_insertionSort] at h
  exact h

private theorem mem_thresholdList_of_mem_thresholdValues {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) {a : κ}
    (h : a ∈ thresholdValues C) : a ∈ C.thresholdList := by
  change a ∈ (thresholdValues C).insertionSort (· ≤ ·)
  rw [List.mem_insertionSort]
  exact h

theorem exists_largest_threshold_perfect {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) :
    ∃ t ∈ C.thresholdList,
      (∀ u ∈ C.thresholdList, u ≤ t) ∧ Nonempty (PerfectMatching C t) := by
  classical
  cases hmax : (thresholdValues C).maximum with
  | bot =>
      have hnil : thresholdValues C = [] := (List.maximum_eq_bot).mp hmax
      simp [thresholdValues] at hnil
  | coe t =>
      have htRaw : t ∈ thresholdValues C := List.maximum_mem hmax
      have ht : t ∈ C.thresholdList := mem_thresholdList_of_mem_thresholdValues C htRaw
      have hallRaw : ∀ u ∈ thresholdValues C, u ≤ t := fun u hu =>
        List.le_maximum_of_mem hu hmax
      have hall : ∀ u ∈ C.thresholdList, u ≤ t := by
        intro u hu
        exact hallRaw u (mem_thresholdValues_of_mem_thresholdList C hu)
      have hleft : ∀ i, C.leftDeletionCost i ≤ t := by
        intro i
        exact hall _ (leftDeletionCost_mem_thresholdList C i)
      have hright : ∀ j, C.rightDeletionCost j ≤ t := by
        intro j
        exact hall _ (rightDeletionCost_mem_thresholdList C j)
      let M : PartialMatching C t := {
        pair := fun _ => none
        injective := by intro i i' j hi; cases hi
        pair_le := by intro i j hi; cases hi
        leftDeletion_le := fun i _ => hleft i
        rightDeletion_le := fun j _ => hright j }
      exact ⟨t, ht, hall, ⟨M.toPerfect⟩⟩

private noncomputable def feasibleValues {p q : ℕ} {κ : Type u} [LinearOrder κ]
    [Zero κ] (C : CostTable p q κ) : List κ := by
  classical
  exact C.thresholdList.filter fun t => decide (Nonempty (PerfectMatching C t))

/-- The least feasible candidate threshold, selected from the finite sorted candidate list. -/
noncomputable def leastFeasibleThreshold {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) : Option κ :=
  (feasibleValues C).argmin id

theorem leastFeasibleThreshold_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) {t : κ}
    (h : C.leastFeasibleThreshold = some t) :
    t ∈ C.thresholdList ∧ Nonempty (PerfectMatching C t) ∧
      ∀ u ∈ C.thresholdList, Nonempty (PerfectMatching C u) → t ≤ u := by
  classical
  have harg := (List.argmin_eq_some_iff).mp h
  rcases List.mem_filter.mp harg.1 with ⟨ht, hfeasible⟩
  have hfeasible : Nonempty (PerfectMatching C t) := of_decide_eq_true hfeasible
  refine ⟨ht, hfeasible, ?_⟩
  intro u hu huf
  have hmem : u ∈ feasibleValues C := by
    unfold feasibleValues
    exact List.mem_filter.mpr ⟨hu, decide_eq_true huf⟩
  exact harg.2.1 u hmem

theorem leastFeasibleThreshold_exists {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) :
    ∃ t, C.leastFeasibleThreshold = some t := by
  classical
  obtain ⟨t, ht, _, hfeasible⟩ := exists_largest_threshold_perfect C
  have hmem : t ∈ feasibleValues C := by
    unfold feasibleValues
    exact List.mem_filter.mpr ⟨ht, decide_eq_true hfeasible⟩
  have hnonempty : feasibleValues C ≠ [] := List.ne_nil_of_mem hmem
  have harg : (feasibleValues C).argmin id ≠ none := by
    intro hnone
    have hnil : feasibleValues C = [] := by
      simpa only [List.argmin_eq_none] using hnone
    exact hnonempty hnil
  cases hmin : (feasibleValues C).argmin id with
  | none => exact (harg hmin).elim
  | some u => exact ⟨u, hmin⟩

end CostTable

namespace PartialMatching

private def requiredCosts {p q : ℕ} {κ : Type u} [LinearOrder κ]
    [Zero κ] {C : CostTable p q κ} {t : κ} (M : PartialMatching C t) : List κ :=
  ((List.finRange p).map fun i =>
      match M.pair i with
      | some j => C.pairCost i j
      | none => C.leftDeletionCost i) ++
    ((List.finRange q).map fun j =>
      if ∃ i, M.pair i = some j then 0 else C.rightDeletionCost j)

private theorem pairCost_mem_requiredCosts {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {t : κ}
    (M : PartialMatching C t) {i : Fin p} {j : Fin q}
    (h : M.pair i = some j) : C.pairCost i j ∈ M.requiredCosts := by
  unfold requiredCosts
  apply List.mem_append.mpr
  left
  apply List.mem_map.mpr
  refine ⟨i, by simp, ?_⟩
  simp [h]

private theorem leftDeletionCost_mem_requiredCosts {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {t : κ}
    (M : PartialMatching C t) {i : Fin p}
    (h : M.pair i = none) : C.leftDeletionCost i ∈ M.requiredCosts := by
  unfold requiredCosts
  apply List.mem_append.mpr
  left
  apply List.mem_map.mpr
  refine ⟨i, by simp, ?_⟩
  simp [h]

private theorem rightDeletionCost_mem_requiredCosts {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {t : κ}
    (M : PartialMatching C t) {j : Fin q}
    (h : ∀ i, M.pair i ≠ some j) : C.rightDeletionCost j ∈ M.requiredCosts := by
  unfold requiredCosts
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  refine ⟨j, by simp, ?_⟩
  simp [not_exists.mpr h]

private theorem requiredCost_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {t : κ}
    (M : PartialMatching C t) (ht : 0 ≤ t) : ∀ a ∈ M.requiredCosts, a ≤ t := by
  intro a ha
  unfold requiredCosts at ha
  rcases List.mem_append.mp ha with hleft | hright
  · rcases List.mem_map.mp hleft with ⟨i, hi, hval⟩
    subst a
    cases hp : M.pair i with
    | none => simpa [hp] using M.leftDeletion_le i hp
    | some j => simpa [hp] using M.pair_le i j hp
  · rcases List.mem_map.mp hright with ⟨j, hj, hval⟩
    subst a
    by_cases hmatch : ∃ i, M.pair i = some j
    · simpa [hmatch] using ht
    · simpa [hmatch] using
        M.rightDeletion_le j (fun i hi => hmatch ⟨i, hi⟩)

private theorem requiredCost_mem_thresholdList {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {t : κ}
    (M : PartialMatching C t) {a : κ} (ha : a ∈ M.requiredCosts) :
    a ∈ C.thresholdList := by
  unfold requiredCosts at ha
  rcases List.mem_append.mp ha with hleft | hright
  · rcases List.mem_map.mp hleft with ⟨i, _, hval⟩
    subst a
    cases hp : M.pair i with
    | none => simpa [hp] using CostTable.leftDeletionCost_mem_thresholdList C i
    | some j => simpa [hp] using CostTable.pairCost_mem_thresholdList C i j
  · rcases List.mem_map.mp hright with ⟨j, _, hval⟩
    subst a
    by_cases hmatch : ∃ i, M.pair i = some j
    · simpa [hmatch] using CostTable.zero_mem_thresholdList C
    · simpa [hmatch] using CostTable.rightDeletionCost_mem_thresholdList C j

theorem exists_threshold_below_partial_matching {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {t : κ}
    (ht : 0 ≤ t) (M : PartialMatching C t) :
    ∃ u ∈ C.thresholdList, u ≤ t ∧ Nonempty (PartialMatching C u) := by
  classical
  let candidates := 0 :: M.requiredCosts
  have hmaxne : candidates.argmax id ≠ none := by
    intro h
    have hnil : candidates = [] := by
      simpa only [List.argmax_eq_none] using h
    simp [candidates] at hnil
  cases hmax : candidates.argmax id with
  | none => exact (hmaxne hmax).elim
  | some u =>
      have hu := (List.argmax_eq_some_iff).mp hmax
      have huMem : u ∈ candidates := hu.1
      have huMax : ∀ a ∈ candidates, a ≤ u := hu.2.1
      have huLe : u ≤ t := by
        rcases List.mem_cons.mp (by simpa [candidates] using huMem) with hzero | hcosts
        · simpa [hzero] using ht
        · exact requiredCost_le M ht _ hcosts
      have huThreshold : u ∈ C.thresholdList := by
        rcases List.mem_cons.mp (by simpa [candidates] using huMem) with hzero | hcosts
        · simpa [hzero] using CostTable.zero_mem_thresholdList C
        · exact requiredCost_mem_thresholdList M hcosts
      have hpair : ∀ i j, M.pair i = some j → C.pairCost i j ≤ u := by
        intro i j hp
        apply huMax
        exact List.mem_cons_of_mem _ (pairCost_mem_requiredCosts M hp)
      have hleft : ∀ i, M.pair i = none → C.leftDeletionCost i ≤ u := by
        intro i hp
        apply huMax
        exact List.mem_cons_of_mem _ (leftDeletionCost_mem_requiredCosts M hp)
      have hright : ∀ j, (∀ i, M.pair i ≠ some j) → C.rightDeletionCost j ≤ u := by
        intro j hp
        apply huMax
        exact List.mem_cons_of_mem _ (rightDeletionCost_mem_requiredCosts M hp)
      let M' : PartialMatching C u := {
        pair := M.pair
        injective := M.injective
        pair_le := hpair
        leftDeletion_le := hleft
        rightDeletion_le := hright }
      exact ⟨u, huThreshold, huLe, ⟨M'⟩⟩

end PartialMatching

end TDA.Persistence.ThresholdMatching
