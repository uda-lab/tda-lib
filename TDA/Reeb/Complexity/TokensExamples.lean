import TDA.Reeb.Complexity.Tokens

open TDA.Reeb OpenInterval

namespace TDA.Reeb.Complexity

/-! Two parallel arcs between the single vertices at heights `0` and `2`. -/

private noncomputable def heights : CriticalValues 1 where
  value i := 2 * (i.val : ℝ)
  strictMono := fun i j h => by
    have : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.1 h
    linarith

private abbrev twoArcs : Layers 1 where
  verts _ := 1
  arcs _ := 2
  left _ _ := 0
  right _ _ := 0

private def v0 : Token twoArcs := .inl ⟨0, 0⟩
private def v1 : Token twoArcs := .inl ⟨1, 0⟩
private def arc (z : Fin 2) : Token twoArcs := .inr ⟨0, z⟩

private theorem vert_active {I : OpenInterval} (i : Fin 2) (v : Fin 1) :
    support heights twoArcs (.inl ⟨i, v⟩) ≤ heights.envelope I ↔ 2 * (i.val : ℝ) ∈ I :=
  support_inl_le_envelope_iff heights twoArcs i v

private theorem arc_active {I : OpenInterval} (e : Fin 1) (z : Fin 2) :
    support heights twoArcs (.inr ⟨e, z⟩) ≤ heights.envelope I ↔
      ∃ t ∈ I, 0 < t ∧ t < 2 := by
  rw [support_inr_le_envelope_iff]
  obtain rfl : e = 0 := Subsingleton.elim e 0
  simp [heights, CriticalValues.mem_K]

private theorem card_of_cover {α : Type*} {k : ℕ} (f : Fin k → α)
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) : Nat.card α = k := by
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_fin]

/-- In a window with no active vertex, linked tokens do not exist. -/
private theorem no_link {I : OpenInterval} (hv : ∀ i : Fin 2, 2 * (i.val : ℝ) ∉ I)
    (x y : Active heights twoArcs I) : ¬ link x y := by
  obtain ⟨⟨i, v⟩ | ⟨e, z⟩, hx⟩ := x
  · exact absurd ((vert_active i v).1 hx) (hv i)
  obtain ⟨⟨j, w⟩ | ⟨d, u⟩, hy⟩ := y
  · exact absurd ((vert_active j w).1 hy) (hv j)
  · simp [link_iff, incident]

/-- In a window with no active vertex, a path of links is trivial. -/
private theorem eq_of_path {I : OpenInterval} (hv : ∀ i : Fin 2, 2 * (i.val : ℝ) ∉ I)
    {x y : Active heights twoArcs I} (hp : Relation.ReflTransGen link x y) : x = y := by
  induction hp with
  | refl => rfl
  | tail _ hab _ => exact absurd hab (no_link hv _ _)

/-- The arc classes of the gap window `(0, 2)`. -/
private noncomputable def gapClass (z : Fin 2) : Parts heights twoArcs (ioo 0 2) :=
  Quot.mk link ⟨arc z, (arc_active 0 z).2 ⟨1, by norm_num [mem_ioo], by norm_num⟩⟩

-- An open gap with two parallel arcs has two classes; the repeated endpoint pair keeps the two
-- arc tags apart.
example : Nat.card (Parts heights twoArcs (ioo 0 2)) = 2 := by
  have hv : ∀ i : Fin 2, 2 * (i.val : ℝ) ∉ ioo 0 2 := by
    intro i hi
    fin_cases i <;> norm_num [mem_ioo] at hi
  refine card_of_cover gapClass (fun z w h => ?_) (fun c => ?_)
  · have := eq_of_path hv ((mk_eq_mk_iff _ _).1 h)
    simpa [arc] using congrArg Subtype.val this
  · induction c using Quot.ind with
    | mk x =>
      obtain ⟨⟨i, v⟩ | ⟨e, z⟩, hx⟩ := x
      · exact absurd ((vert_active i v).1 hx) (hv i)
      · obtain rfl : e = 0 := Subsingleton.elim e 0
        exact ⟨z, rfl⟩

private theorem hI01 : ioo 0 2 ≤ ioo (-1) 2 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
private theorem hI12 : ioo (-1) 2 ≤ ioo (-1) 3 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩

/-- In a window containing `0`, every arc is linked to the vertex at `0`. -/
private theorem arc_to_v0 {I : OpenInterval} (h0 : (0 : ℝ) ∈ I) (z : Fin 2)
    (hz : support heights twoArcs (arc z) ≤ heights.envelope I) :
    Quot.mk link (⟨arc z, hz⟩ : Active heights twoArcs I) =
      Quot.mk link ⟨v0, (vert_active 0 0).2 (by simpa using h0)⟩ :=
  (mk_eq_mk_iff _ _).2 (.single (by simp [link_iff, incident, arc, v0]))

-- Including the shared endpoint `0` connects the two arcs: one class in `(-1, 2)`.
example : Nat.card (Parts heights twoArcs (ioo (-1) 2)) = 1 := by
  have h0 : (0 : ℝ) ∈ ioo (-1) 2 := by norm_num [mem_ioo]
  let c : Fin 1 → Parts heights twoArcs (ioo (-1) 2) := fun _ =>
    Quot.mk link ⟨v0, (vert_active 0 0).2 (by simpa using h0)⟩
  refine card_of_cover c (fun _ _ _ => Subsingleton.elim _ _) (fun p => ⟨0, ?_⟩)
  induction p using Quot.ind with
  | mk x =>
    obtain ⟨⟨i, v⟩ | ⟨e, z⟩, hx⟩ := x
    · have hi := (vert_active i v).1 hx
      fin_cases i
      · obtain rfl : v = 0 := Subsingleton.elim v 0
        rfl
      · norm_num [mem_ioo] at hi
    · obtain rfl : e = 0 := Subsingleton.elim e 0
      exact (arc_to_v0 h0 z hx).symm

-- The vertex at `2` joins the same class in `(-1, 3)`: one class.
example : Nat.card (Parts heights twoArcs (ioo (-1) 3)) = 1 := by
  have h0 : (0 : ℝ) ∈ ioo (-1) 3 := by norm_num [mem_ioo]
  let c : Fin 1 → Parts heights twoArcs (ioo (-1) 3) := fun _ =>
    Quot.mk link ⟨v0, (vert_active 0 0).2 (by simpa using h0)⟩
  refine card_of_cover c (fun _ _ _ => Subsingleton.elim _ _) (fun p => ⟨0, ?_⟩)
  induction p using Quot.ind with
  | mk x =>
    obtain ⟨⟨i, v⟩ | ⟨e, z⟩, hx⟩ := x
    · obtain rfl : v = 0 := Subsingleton.elim v 0
      fin_cases i
      · rfl
      · have ha : support heights twoArcs (arc 0) ≤ heights.envelope (ioo (-1) 3) :=
          (arc_active 0 0).2 ⟨1, by norm_num [mem_ioo], by norm_num⟩
        refine ((mk_eq_mk_iff _ _).2 ?_).symm
        refine Relation.ReflTransGen.head (b := ⟨arc 0, ha⟩) ?_ (.single ?_)
        · simp [link_iff, incident, arc]
        · simp [link_iff, incident, arc, v0]
    · obtain rfl : e = 0 := Subsingleton.elim e 0
      exact (arc_to_v0 h0 z hx).symm

-- In `(-1, 2)` the two classes of `(0, 2)` have merged.
example : push heights twoArcs hI01 (gapClass 0) = push heights twoArcs hI01 (gapClass 1) := by
  have h0 : (0 : ℝ) ∈ ioo (-1) 2 := by norm_num [mem_ioo]
  rw [gapClass, gapClass, push_mk, push_mk, arc_to_v0 h0, arc_to_v0 h0]

-- Pushing directly along `(0, 2) ⊆ (-1, 3)` agrees with pushing through `(-1, 2)`, on both
-- initial classes, and both reach the same final class.
example (z : Fin 2) : push heights twoArcs (hI01.trans hI12) (gapClass z) =
    push heights twoArcs hI12 (push heights twoArcs hI01 (gapClass z)) :=
  (push_comp heights twoArcs hI01 hI12 (gapClass z)).symm

example : push heights twoArcs (hI01.trans hI12) (gapClass 0) =
    push heights twoArcs (hI01.trans hI12) (gapClass 1) := by
  have h0 : (0 : ℝ) ∈ ioo (-1) 3 := by norm_num [mem_ioo]
  rw [gapClass, gapClass, push_mk, push_mk, arc_to_v0 h0, arc_to_v0 h0]

/-- No token is active in an interval meeting neither level nor the gap. -/
private theorem isEmpty_of_avoid {I : OpenInterval} (hv : ∀ i : Fin 2, 2 * (i.val : ℝ) ∉ I)
    (ha : ∀ t ∈ I, ¬ (0 < t ∧ t < 2)) : IsEmpty (Parts heights twoArcs I) := by
  refine ⟨fun p => ?_⟩
  induction p using Quot.ind with
  | mk x =>
    obtain ⟨⟨i, v⟩ | ⟨e, z⟩, hx⟩ := x
    · exact hv i ((vert_active i v).1 hx)
    · obtain ⟨t, ht, hK⟩ := (arc_active e z).1 hx
      exact ha t ht hK

-- Both exterior tails and the empty interval have no classes.
example : Nat.card (Parts heights twoArcs (iio 0)) = 0 := by
  have := isEmpty_of_avoid (I := iio 0)
    (fun i hi => by fin_cases i <;> norm_num [mem_iio] at hi)
    (fun t ht hK => by rw [mem_iio] at ht; linarith [hK.1])
  exact Nat.card_of_isEmpty

example : Nat.card (Parts heights twoArcs (ioi 2)) = 0 := by
  have := isEmpty_of_avoid (I := ioi 2)
    (fun i hi => by fin_cases i <;> norm_num [mem_ioi] at hi)
    (fun t ht hK => by rw [mem_ioi] at ht; linarith [hK.2])
  exact Nat.card_of_isEmpty

example : Nat.card (Parts heights twoArcs ⊥) = 0 := by
  have := isEmpty_parts heights twoArcs (I := ⊥) (fun ⟨_, h⟩ => h)
  exact Nat.card_of_isEmpty

/-! A strict subinterval of the gap has the gap as envelope, so `moveEq` applies. -/

private theorem gap_eq : ioo 0 2 = heights.K 0 := by
  ext x
  simp [heights, CriticalValues.mem_K, mem_ioo]

private theorem hsub : ioo (1 / 2) (3 / 2) ≤ ioo 0 2 :=
  fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem hE : heights.envelope (ioo (1 / 2) (3 / 2)) = heights.envelope (ioo 0 2) := by
  rw [heights.envelope_eq_K (hsub.trans gap_eq.le) ⟨1, by norm_num [mem_ioo]⟩,
    heights.envelope_eq_K gap_eq.le ⟨1, by norm_num [mem_ioo]⟩]

example : Nat.card (Parts heights twoArcs (ioo (1 / 2) (3 / 2))) = 2 := by
  rw [Nat.card_congr (moveEq heights twoArcs hE)]
  have hv : ∀ i : Fin 2, 2 * (i.val : ℝ) ∉ ioo 0 2 := by
    intro i hi
    fin_cases i <;> norm_num [mem_ioo] at hi
  refine card_of_cover gapClass (fun z w h => ?_) (fun c => ?_)
  · have := eq_of_path hv ((mk_eq_mk_iff _ _).1 h)
    simpa [arc] using congrArg Subtype.val this
  · induction c using Quot.ind with
    | mk x =>
      obtain ⟨⟨i, v⟩ | ⟨e, z⟩, hx⟩ := x
      · exact absurd ((vert_active i v).1 hx) (hv i)
      · obtain rfl : e = 0 := Subsingleton.elim e 0
        exact ⟨z, rfl⟩

example (x : Parts heights twoArcs (ioo (1 / 2) (3 / 2))) :
    moveEq heights twoArcs hE x = push heights twoArcs hsub x :=
  moveEq_eq_push heights twoArcs hE hsub x

example (z : Fin 2)
    (hz : support heights twoArcs (arc z) ≤ heights.envelope (ioo (1 / 2) (3 / 2))) :
    (moveEq heights twoArcs hE).symm (gapClass z) = Quot.mk link ⟨arc z, hz⟩ :=
  moveEq_symm_mk heights twoArcs hE _

/-! A single level at height `0`: no tokens, or one isolated vertex. -/

private noncomputable def single : CriticalValues 0 where
  value _ := 0
  strictMono := fun i j h => absurd h (by
    rw [show i = j from Fin.ext (by have := i.isLt; have := j.isLt; omega)]
    exact lt_irrefl j)

private def noTokens : Layers 0 where
  verts _ := 0
  arcs e := Fin.elim0 e
  left e := Fin.elim0 e
  right e := Fin.elim0 e

private abbrev isolated : Layers 0 where
  verts _ := 1
  arcs e := Fin.elim0 e
  left e := Fin.elim0 e
  right e := Fin.elim0 e

-- With zero tokens, even the whole line has no class.
example : Nat.card (Parts single noTokens ⊤) = 0 := by
  have : IsEmpty (Parts single noTokens ⊤) := ⟨fun p => by
    induction p using Quot.ind with
    | mk x =>
      obtain ⟨⟨_, v⟩ | ⟨e, _⟩, _⟩ := x
      · exact Fin.elim0 v
      · exact Fin.elim0 e⟩
  exact Nat.card_of_isEmpty

-- An isolated vertex contributes one class exactly on the open intervals containing its height.
open Classical in
private theorem isolated_card (I : OpenInterval) :
    Nat.card (Parts single isolated I) = if (0 : ℝ) ∈ I then 1 else 0 := by
  split_ifs with h0
  · have ha : support single isolated (.inl ⟨0, 0⟩) ≤ single.envelope I :=
      (support_inl_le_envelope_iff single isolated 0 0).2 h0
    refine card_of_cover (fun _ => Quot.mk link ⟨.inl ⟨0, 0⟩, ha⟩)
      (fun _ _ _ => Subsingleton.elim _ _) (fun p => ⟨0, ?_⟩)
    induction p using Quot.ind with
    | mk x =>
      obtain ⟨⟨i, v⟩ | ⟨e, _⟩, hx⟩ := x
      · obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
        obtain rfl : v = 0 := Subsingleton.elim v 0
        rfl
      · exact Fin.elim0 e
  · have : IsEmpty (Parts single isolated I) := ⟨fun p => by
      induction p using Quot.ind with
      | mk x =>
        obtain ⟨⟨i, v⟩ | ⟨e, _⟩, hx⟩ := x
        · exact h0 ((support_inl_le_envelope_iff single isolated i v).1 hx)
        · exact Fin.elim0 e⟩
    exact Nat.card_of_isEmpty

example : Nat.card (Parts single isolated ⊤) = 1 := by
  rw [isolated_card]
  split_ifs with h
  · rfl
  · exact absurd trivial h

example : Nat.card (Parts single isolated (iio 0)) = 0 := by
  rw [isolated_card]
  split_ifs with h
  · exact (lt_irrefl (0 : ℝ) h).elim
  · rfl

example : Nat.card (Parts single isolated (ioi 0)) = 0 := by
  rw [isolated_card]
  split_ifs with h
  · exact (lt_irrefl (0 : ℝ) h).elim
  · rfl

end TDA.Reeb.Complexity
