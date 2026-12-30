import TDA.Simplicial.Localization.Transfer

set_option autoImplicit false

open scoped Matrix

namespace TDA.Simplicial.Localization

/-- The number of replicated coordinate equations and occurrence selector equations. -/
def rows (q m : ℕ) : ℕ := 3 * q * (q + 1) + m

/-- Index replicated coordinate rows by their coordinate, value, and replica. -/
def coordinateEquiv (q : ℕ) :
    (Fin 3 × Fin q) × Fin (q + 1) ≃ Fin (3 * q * (q + 1)) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- Index coordinate rows followed by the occurrence selector rows. -/
def rowEquiv (q m : ℕ) :
    ((Fin 3 × Fin q) × Fin (q + 1)) ⊕ Fin m ≃ Fin (rows q m) :=
  (Equiv.sumCongr (coordinateEquiv q) (Equiv.refl _)).trans finSumFinEquiv

private def coordinateRow (q m : ℕ) (p : Fin 3) (a : Fin q) (t : Fin (q + 1)) :
    Fin (rows q m) :=
  rowEquiv q m (Sum.inl ((p, a), t))

private def selectorRow (q m : ℕ) (j : Fin m) : Fin (rows q m) :=
  rowEquiv q m (Sum.inr j)

private def coordinateCopies (q m : ℕ) (p : Fin 3) (a : Fin q) :
    List (Fin (rows q m)) :=
  (List.finRange (q + 1)).map (coordinateRow q m p a)

/-- The three coordinate projections of a triple, indexed by `Fin 3`. -/
private def coordinate (q : ℕ) (p : Fin 3) (u : Fin q × Fin q × Fin q) : Fin q :=
  if p.val = 0 then u.1 else if p.val = 1 then u.2.1 else u.2.2

/-- One column contains one copy of each of its three coordinates in every replica, and its
own selector row. -/
def system (q : ℕ) (T : List (Fin q × Fin q × Fin q)) :
    Patch.Ports (rows q T.length) T.length :=
  ⟨fun j =>
    coordinateCopies q T.length 0 (T.get j).1 ++
      coordinateCopies q T.length 1 (T.get j).2.1 ++
        coordinateCopies q T.length 2 (T.get j).2.2 ++
          [selectorRow q T.length j]⟩

/-- Coordinate equations have target one, and occurrence selector equations have target zero. -/
def rhs (q m : ℕ) : Fin (rows q m) → F := fun i =>
  match (rowEquiv q m).symm i with
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- A perfect three-dimensional matching selects occurrence indices that cover every value in
each of the three coordinates exactly once. -/
def Perfect (q : ℕ) (T : List (Fin q × Fin q × Fin q)) : Prop :=
  ∃ S : Finset (Fin T.length),
    (∀ a : Fin q, (S.filter fun j => (T.get j).1 = a).card = 1) ∧
    (∀ a : Fin q, (S.filter fun j => (T.get j).2.1 = a).card = 1) ∧
    (∀ a : Fin q, (S.filter fun j => (T.get j).2.2 = a).card = 1)

private def selected {m : ℕ} (x : Fin m → F) : Finset (Fin m) :=
  Finset.univ.filter fun j => x j ≠ 0

private def coverage (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (p : Fin 3) (a : Fin q) (x : Fin T.length → F) : ℕ :=
  ((selected x).filter fun j => coordinate q p (T.get j) = a).card

private def badCount (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (x : Fin T.length → F) : ℕ :=
  ∑ z : Fin 3 × Fin q, if Even (coverage q T z.1 z.2 x) then q + 1 else 0

/-- Every coefficient in the binary field `F` is zero or one. -/
theorem binary_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  have hv := a.val_lt
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with hval | hval
  · exact Or.inl ((ZMod.val_eq_zero a).mp hval)
  · exact Or.inr ((ZMod.val_eq_one (by norm_num) a).mp hval)

private theorem binary_eq_if_ne_zero (a : F) : a = if a ≠ 0 then 1 else 0 := by
  by_cases h : a = 0
  · simp [h]
  · have h1 := (binary_eq_zero_or_one a).resolve_left h
    simp [h1]

private theorem coordinateRow_injective (q m : ℕ) :
    Function.Injective (fun z : (Fin 3 × Fin q) × Fin (q + 1) =>
      coordinateRow q m z.1.1 z.1.2 z.2) := by
  rintro ⟨⟨p, a⟩, t⟩ ⟨⟨p', a'⟩, t'⟩ h
  have hz := (rowEquiv q m).injective h
  have hprod := Sum.inl.inj hz
  cases hprod
  rfl

private theorem coordinateRow_ne_selector (q m : ℕ) (p : Fin 3) (a : Fin q)
    (t : Fin (q + 1)) (j : Fin m) :
    coordinateRow q m p a t ≠ selectorRow q m j := by
  intro h
  have hz := (rowEquiv q m).injective h
  cases hz

private theorem coordinateCopies_count (q m : ℕ) (p p' : Fin 3)
    (a a' : Fin q) (t : Fin (q + 1)) :
    (coordinateCopies q m p' a').count (coordinateRow q m p a t) =
      if p = p' ∧ a = a' then 1 else 0 := by
  classical
  by_cases h : p = p' ∧ a = a'
  · rcases h with ⟨rfl, rfl⟩
    have hf : Function.Injective (coordinateRow q m p a) := by
      intro t₁ t₂ ht
      have hprod := Sum.inl.inj ((rowEquiv q m).injective ht)
      exact congrArg Prod.snd hprod
    have hc := List.count_map_of_injective (List.finRange (q + 1))
      (coordinateRow q m p a) hf t
    simpa [coordinateCopies] using hc
  · have hnot : coordinateRow q m p a t ∉ coordinateCopies q m p' a' := by
      simp only [coordinateCopies, List.mem_map]
      rintro ⟨t', ht', heq⟩
      have hz := (rowEquiv q m).injective heq
      have hprod := Sum.inl.inj hz
      cases hprod
      exact h ⟨rfl, rfl⟩
    simp [List.count_eq_zero.mpr hnot, h]

private theorem selector_not_coordinateCopies (q m : ℕ) (j : Fin m)
    (p : Fin 3) (a : Fin q) :
    selectorRow q m j ∉ coordinateCopies q m p a := by
  simp only [coordinateCopies, List.mem_map]
  rintro ⟨t, ht, heq⟩
  have hz := (rowEquiv q m).injective heq
  cases hz

private theorem selector_count_coordinateCopies (q m : ℕ) (j : Fin m)
    (p : Fin 3) (a : Fin q) :
    (coordinateCopies q m p a).count (selectorRow q m j) = 0 := by
  exact List.count_eq_zero.mpr (selector_not_coordinateCopies q m j p a)

private theorem selectorRow_injective (q m : ℕ) :
    Function.Injective (selectorRow q m) := by
  intro j k h
  have hz := (rowEquiv q m).injective h
  injection hz

private theorem system_count_coordinate (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) (j : Fin T.length)
    (p : Fin 3) (a : Fin q) (t : Fin (q + 1)) :
    ((system q T).rows j).count (coordinateRow q T.length p a t) =
      if coordinate q p (T.get j) = a then 1 else 0 := by
  classical
  have hp : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 := by omega
  rcases hp with hp | hp | hp
  · have hp : p = (0 : Fin 3) := Fin.ext hp
    subst p
    simp [system, List.count_append, coordinateCopies_count, coordinate,
      coordinateRow_ne_selector, eq_comm]
  · have hp : p = (1 : Fin 3) := Fin.ext hp
    subst p
    simp [system, List.count_append, coordinateCopies_count, coordinate,
      coordinateRow_ne_selector, eq_comm]
  · have hp : p = (2 : Fin 3) := Fin.ext hp
    subst p
    simp [system, List.count_append, coordinateCopies_count, coordinate,
      coordinateRow_ne_selector, eq_comm]

private theorem system_count_selector (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) (j k : Fin T.length) :
    ((system q T).rows j).count (selectorRow q T.length k) = if j = k then 1 else 0 := by
  classical
  simp only [system, List.count_append]
  rw [selector_count_coordinateCopies, selector_count_coordinateCopies,
    selector_count_coordinateCopies]
  have hsel : selectorRow q T.length j = selectorRow q T.length k ↔ j = k := by
    constructor
    · intro h
      exact selectorRow_injective q T.length h
    · rintro rfl
      rfl
  simp only [Nat.zero_add, List.count_cons, List.count_nil, beq_iff_eq, hsel]

private theorem system_mat_coordinate (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) (i : Fin 3) (a : Fin q)
    (t : Fin (q + 1)) (j : Fin T.length) :
    Patch.mat (system q T) (coordinateRow q T.length i a t) j =
      if coordinate q i (T.get j) = a then 1 else 0 := by
  simp [Patch.mat, system_count_coordinate]

private theorem system_mat_selector (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) (j k : Fin T.length) :
    Patch.mat (system q T) (selectorRow q T.length j) k = if j = k then 1 else 0 := by
  change (((system q T).rows k).count (selectorRow q T.length j) : ZMod 2) = _
  rw [system_count_selector]
  simp [eq_comm]

private theorem rhs_coordinate (q m : ℕ) (p : Fin 3) (a : Fin q) (t : Fin (q + 1)) :
    rhs q m (coordinateRow q m p a t) = 1 := by
  simp [rhs, coordinateRow]

private theorem rhs_selector (q m : ℕ) (j : Fin m) : rhs q m (selectorRow q m j) = 0 := by
  simp [rhs, selectorRow]

private theorem coordinate_matVec (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (p : Fin 3) (a : Fin q) (t : Fin (q + 1)) (x : Fin T.length → F) :
    (Patch.mat (system q T) *ᵥ x) (coordinateRow q T.length p a t) =
      (coverage q T p a x : F) := by
  classical
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [system_mat_coordinate, ite_mul, one_mul, zero_mul]
  calc
    (∑ j : Fin T.length, if coordinate q p (T.get j) = a then x j else 0) =
        ∑ j : Fin T.length,
          if coordinate q p (T.get j) = a ∧ x j ≠ 0 then (1 : F) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [binary_eq_if_ne_zero (x j)]
      by_cases hcoord : coordinate q p T[↑j] = a <;>
        by_cases hx : x j ≠ 0 <;> simp_all
    _ = ((Finset.univ.filter fun j : Fin T.length =>
          coordinate q p (T.get j) = a ∧ x j ≠ 0).card : F) := by
      exact (Finset.natCast_card_filter
        (fun j : Fin T.length => coordinate q p (T.get j) = a ∧ x j ≠ 0)
        Finset.univ).symm
    _ = (coverage q T p a x : F) := by
      simp [coverage, selected, Finset.filter_filter, and_comm]

private theorem selector_matVec (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (j : Fin T.length) (x : Fin T.length → F) :
    (Patch.mat (system q T) *ᵥ x) (selectorRow q T.length j) = x j := by
  classical
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [system_mat_selector, ite_mul, one_mul, zero_mul]
  calc
    (∑ k : Fin T.length, if j = k then x k else 0) =
        if j ∈ Finset.univ then x j else 0 :=
      Finset.sum_ite_eq (Finset.univ : Finset (Fin T.length)) j x
    _ = x j := by simp

private theorem coordinate_residual_ne_zero (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) (p : Fin 3) (a : Fin q)
    (t : Fin (q + 1)) (x : Fin T.length → F) :
    (rhs q T.length + Patch.mat (system q T) *ᵥ x)
        (coordinateRow q T.length p a t) ≠ 0 ↔
      Even (coverage q T p a x) := by
  rw [Pi.add_apply, rhs_coordinate, coordinate_matVec]
  by_cases h : Even (coverage q T p a x)
  · have hz := ZMod.natCast_eq_zero_iff_even.mpr h
    simp [h, hz]
  · have ho : Odd (coverage q T p a x) := Nat.not_even_iff_odd.mp h
    have hz := ZMod.natCast_eq_one_iff_odd.mpr ho
    rw [hz]
    have h11 : (1 : F) + 1 = 0 := by
      rw [show (1 : F) + 1 = (2 : F) by norm_num]
      exact ZMod.natCast_eq_zero_iff_even.mpr ⟨1, by norm_num⟩
    constructor
    · intro hne
      exact False.elim (hne h11)
    · intro he
      exact (h he).elim

private theorem selector_residual_ne_zero (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) (j : Fin T.length) (x : Fin T.length → F) :
    (rhs q T.length + Patch.mat (system q T) *ᵥ x)
        (selectorRow q T.length j) ≠ 0 ↔ x j ≠ 0 := by
  rw [Pi.add_apply, rhs_selector, selector_matVec]
  simp

private theorem wt_eq_sum {n : ℕ} (z : Fin n → F) :
    wt z = ∑ i : Fin n, if z i ≠ 0 then 1 else 0 := by
  simp [wt, hammingNorm, Finset.card_filter]

private theorem residual_weight (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (x : Fin T.length → F) :
    wt (rhs q T.length + Patch.mat (system q T) *ᵥ x) =
      badCount q T x + (selected x).card := by
  classical
  let z := rhs q T.length + Patch.mat (system q T) *ᵥ x
  calc
    wt z = ∑ i : Fin (rows q T.length), if z i ≠ 0 then 1 else 0 := wt_eq_sum z
    _ = ∑ u : ((Fin 3 × Fin q) × Fin (q + 1)) ⊕ Fin T.length,
          if z (rowEquiv q T.length u) ≠ 0 then 1 else 0 := by
      exact Fintype.sum_equiv (rowEquiv q T.length).symm _ _ (by intro i; simp)
    _ = badCount q T x + (selected x).card := by
      rw [Fintype.sum_sum_type]
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      change
        (∑ p : Fin 3, ∑ a : Fin q, ∑ t : Fin (q + 1),
          if (rhs q T.length + Patch.mat (system q T) *ᵥ x)
              (coordinateRow q T.length p a t) ≠ 0 then 1 else 0) +
          (∑ j : Fin T.length,
            if (rhs q T.length + Patch.mat (system q T) *ᵥ x)
                (selectorRow q T.length j) ≠ 0 then 1 else 0) = _
      simp_rw [coordinate_residual_ne_zero, selector_residual_ne_zero]
      have hrep (p : Fin 3) (a : Fin q) :
          (∑ t : Fin (q + 1), if Even (coverage q T p a x) then 1 else 0) =
            (q + 1) * (if Even (coverage q T p a x) then 1 else 0) := by
        by_cases h : Even (coverage q T p a x) <;> simp [h, Fintype.card_fin]
      simp_rw [hrep]
      have hbad :
          (∑ p : Fin 3, ∑ a : Fin q,
            (q + 1) * (if Even (coverage q T p a x) then 1 else 0)) = badCount q T x := by
        calc
          _ = ∑ p : Fin 3, ∑ a : Fin q,
                if Even (coverage q T p a x) then q + 1 else 0 := by
              simp [mul_ite]
          _ = badCount q T x := by
              unfold badCount
              exact (Fintype.sum_prod_type
                (fun z : Fin 3 × Fin q =>
                  if Even (coverage q T z.1 z.2 x) then q + 1 else 0)).symm
      have hselected :
          (∑ j : Fin T.length, if x j ≠ 0 then 1 else 0) = (selected x).card := by
        exact Finset.sum_boole (fun j : Fin T.length => x j ≠ 0) Finset.univ
      rw [hbad, hselected]

private theorem coverage_sum (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (p : Fin 3) (x : Fin T.length → F) :
    (∑ a : Fin q, coverage q T p a x) = (selected x).card := by
  classical
  simpa [coverage] using
    (Finset.sum_card_fiberwise_eq_card_filter (selected x) Finset.univ
      (fun j => coordinate q p (T.get j)))

private theorem all_one_of_odd_sum_le {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (hodd : ∀ a, Odd (f a))
    (hsum : (∑ a, f a) ≤ Fintype.card α) : ∀ a, f a = 1 := by
  have hpositive : ∀ a, 1 ≤ f a := by
    intro a
    rcases hodd a with ⟨k, hk⟩
    omega
  have hsum_lower : Fintype.card α ≤ ∑ a, f a := by
    calc
      Fintype.card α = ∑ a : α, 1 := by simp
      _ ≤ ∑ a, f a := by
        apply Finset.sum_le_sum
        intro a ha
        exact hpositive a
  have hsum_eq : (∑ a, f a) = Fintype.card α := Nat.le_antisymm hsum hsum_lower
  intro a
  have hrest_lower : Fintype.card α - 1 ≤ ∑ b ∈ Finset.univ.erase a, f b := by
    calc
      Fintype.card α - 1 = (Finset.univ.erase a).card := by
        simp [Finset.card_erase_of_mem, Finset.mem_univ]
      _ = ∑ b ∈ Finset.univ.erase a, 1 := by simp
      _ ≤ ∑ b ∈ Finset.univ.erase a, f b := by
        apply Finset.sum_le_sum
        intro b hb
        exact hpositive b
  have hsplit : f a + ∑ b ∈ Finset.univ.erase a, f b = Fintype.card α := by
    calc
      f a + ∑ b ∈ Finset.univ.erase a, f b = ∑ b, f b :=
        Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
      _ = Fintype.card α := hsum_eq
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hfa : f a ≤ 1 := by omega
  exact Nat.le_antisymm hfa (hpositive a)

private theorem badCount_ge_of_even (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (x : Fin T.length → F) (p : Fin 3) (a : Fin q)
    (he : Even (coverage q T p a x)) : q + 1 ≤ badCount q T x := by
  classical
  have h := Finset.single_le_sum
    (f := fun z : Fin 3 × Fin q =>
      if Even (coverage q T z.1 z.2 x) then q + 1 else 0)
    (fun z hz => Nat.zero_le _) (Finset.mem_univ (p, a))
  have hterm :
      (if Even (coverage q T p a x) then q + 1 else 0) = q + 1 := by simp [he]
  rw [hterm] at h
  change q + 1 ≤ badCount q T x at h
  exact h

private theorem perfect_of_small_weight (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (x : Fin T.length → F)
    (hweight : wt (rhs q T.length + Patch.mat (system q T) *ᵥ x) ≤ q) :
    Perfect q T := by
  have hsum_bound : badCount q T x + (selected x).card ≤ q := by
    rw [← residual_weight]
    exact hweight
  have hselected_bound : (selected x).card ≤ q := by omega
  have hodd : ∀ p : Fin 3, ∀ a : Fin q, Odd (coverage q T p a x) := by
    intro p a
    by_contra hnot
    have he : Even (coverage q T p a x) := Nat.not_odd_iff_even.mp hnot
    have hbad := badCount_ge_of_even q T x p a he
    omega
  have hone (p : Fin 3) : ∀ a : Fin q, coverage q T p a x = 1 := by
    apply all_one_of_odd_sum_le (fun a => coverage q T p a x) (hodd p)
    rw [coverage_sum q T p x]
    simpa [Fintype.card_fin] using hselected_bound
  refine ⟨selected x, ?_, ?_, ?_⟩
  · intro a
    simpa [coverage, coordinate] using hone 0 a
  · intro a
    simpa [coverage, coordinate] using hone 1 a
  · intro a
    simpa [coverage, coordinate] using hone 2 a

private theorem small_weight_of_perfect (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) (hperfect : Perfect q T) :
    ∃ x : Fin T.length → F,
      wt (rhs q T.length + Patch.mat (system q T) *ᵥ x) ≤ q := by
  classical
  obtain ⟨S, hfirst, hsecond, hthird⟩ := hperfect
  let x : Fin T.length → F := fun j => if j ∈ S then 1 else 0
  have hselected : selected x = S := by
    ext j
    simp [selected, x]
  have hone (p : Fin 3) : ∀ a : Fin q, coverage q T p a x = 1 := by
    intro a
    have hp : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 := by omega
    rcases hp with hp | hp | hp
    · have hp : p = (0 : Fin 3) := Fin.ext hp
      subst p
      simpa [coverage, coordinate, hselected] using hfirst a
    · have hp : p = (1 : Fin 3) := Fin.ext hp
      subst p
      simpa [coverage, coordinate, hselected] using hsecond a
    · have hp : p = (2 : Fin 3) := Fin.ext hp
      subst p
      simpa [coverage, coordinate, hselected] using hthird a
  have hcard : (selected x).card = q := by
    have hsum := coverage_sum q T 0 x
    calc
      (selected x).card = ∑ a : Fin q, coverage q T 0 a x := hsum.symm
      _ = q := by simp_rw [hone 0]; simp
  have hbad : badCount q T x = 0 := by
    unfold badCount
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro p hp
    apply Finset.sum_eq_zero
    intro a ha
    simp [hone p a]
  refine ⟨x, ?_⟩
  rw [residual_weight, hbad, hcard]
  omega

/-- A perfect three-dimensional matching gives unit support threshold `3*q` in the replicated
coordinate and selector system. -/
theorem perfect_iff (q : ℕ) (T : List (Fin q × Fin q × Fin q)) :
    Perfect q T ↔ unitLE (system q T) (rhs q T.length) (3 * q) := by
  rw [unit_iff]
  constructor
  · intro hperfect
    obtain ⟨x, hx⟩ := small_weight_of_perfect q T hperfect
    exact ⟨x, by omega⟩
  · rintro ⟨x, hx⟩
    exact perfect_of_small_weight q T x (by omega)

/-- If no perfect matching exists, the replicated system has no unit support at threshold
`3*q+2`. -/
theorem strict_no (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (h : ¬ Perfect q T) :
    ¬ unitLE (system q T) (rhs q T.length) (3 * q + 2) := by
  intro hunit
  obtain ⟨x, hx⟩ :=
    (unit_iff (system q T) (rhs q T.length) (3 * q + 2)).mp hunit
  have hweight : wt (rhs q T.length + Patch.mat (system q T) *ᵥ x) ≤ q := by omega
  exact h (perfect_of_small_weight q T x hweight)

end TDA.Simplicial.Localization
