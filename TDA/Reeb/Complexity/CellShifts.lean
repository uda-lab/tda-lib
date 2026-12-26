import Mathlib.Data.List.Dedup
import TDA.Reeb.Complexity.Layers
import TDA.Reeb.CriticalValuesShift

open TDA.Reeb OpenInterval
open scoped NNReal

namespace TDA.Reeb.Complexity

/-- A nonnegative rational thickening radius. -/
abbrev Radius := {q : ℚ // 0 ≤ q}

/-- The real radius represented by a rational radius. -/
noncomputable def eps (r : Radius) : ℝ≥0 :=
  ⟨(r.val : ℝ), by exact_mod_cast r.property⟩

/-- The rational radius obtained by adding a radius to itself. -/
def doubleRadius (r : Radius) : Radius :=
  ⟨r.val + r.val, add_nonneg r.property r.property⟩

/-- The real value of the represented radius is the rational radius. -/
@[simp] theorem coe_eps (r : Radius) : (eps r : ℝ) = (r.val : ℝ) := rfl

/-- Doubling the radius commutes with casting to a nonnegative real. -/
theorem eps_doubleRadius (r : Radius) : eps (doubleRadius r) = eps r + eps r := by
  apply NNReal.eq
  exact Rat.cast_add _ _

/-- The zero rational radius is represented by the zero nonnegative real radius. -/
theorem eps_zero : eps ⟨0, le_rfl⟩ = 0 := by
  apply NNReal.eq
  change ((0 : ℚ) : ℝ) = 0
  norm_num

variable {n m k : ℕ}

private def levels (g : Grid n) : Finset ℚ := Finset.univ.image g.q

private def translate (d : ℚ) (s : Finset ℚ) : Finset ℚ := s.image (· + d)

private def expanded (g : Grid n) (r : Radius) : Finset ℚ :=
  levels g ∪ translate (-r.val) (levels g) ∪ translate r.val (levels g)

private theorem expanded_nonempty (g : Grid n) (r : Radius) : (expanded g r).Nonempty :=
  ⟨g.q 0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
    (Finset.mem_univ 0)))⟩

private def levelCandidates (g : Grid n) (r : Radius) : List ℚ :=
  let qs := (List.finRange (n + 1)).map g.q
  qs ++ qs.map (· + -r.val) ++ qs.map (· + r.val)

private def sortedLevels (g : Grid n) (r : Radius) : List ℚ :=
  (levelCandidates g r).dedup.insertionSort (· ≤ ·)

private theorem sortedLevels_sorted (g : Grid n) (r : Radius) :
    (sortedLevels g r).SortedLT := by
  unfold sortedLevels
  exact List.sortedLE_insertionSort.sortedLT_of_nodup
    ((List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _))

private theorem sortedLevels_toFinset (g : Grid n) (r : Radius) :
    (sortedLevels g r).toFinset = expanded g r := by
  ext q
  simp only [sortedLevels, levelCandidates, List.mem_toFinset, List.mem_insertionSort, List.mem_dedup,
    List.mem_append, List.mem_map, List.mem_finRange, true_and, expanded, levels, translate,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ]

private theorem sortedLevels_length (g : Grid n) (r : Radius) :
    (sortedLevels g r).length = (expanded g r).card := by
  rw [← sortedLevels_toFinset, List.toFinset_card_of_nodup (sortedLevels_sorted g r).nodup]

private theorem sortedLevels_length_sub_add (g : Grid n) (r : Radius) :
    (sortedLevels g r).length - 1 + 1 = (sortedLevels g r).length := by
  have h := (expanded_nonempty g r).card_pos
  rw [sortedLevels_length]
  omega

/-- Sort the distinct rational levels of the input and its positive and negative translates. -/
def around (g : Grid n) (r : Radius) : Σ k : ℕ, Grid k :=
  ⟨(sortedLevels g r).length - 1,
    ⟨fun i => (sortedLevels g r).get (i.cast (sortedLevels_length_sub_add g r)),
      fun _ _ h => (sortedLevels_sorted g r).strictMono_get h⟩⟩

private theorem card_expanded (g : Grid n) (r : Radius) :
    (expanded g r).card = (around g r).1 + 1 :=
  (sortedLevels_length g r).symm.trans (sortedLevels_length_sub_add g r).symm

private theorem levels_around (g : Grid n) (r : Radius) :
    levels (around g r).2 = expanded g r := by
  ext q
  rw [← sortedLevels_toFinset]
  simp only [levels, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_iff_get]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.cast (sortedLevels_length_sub_add g r), rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.cast (sortedLevels_length_sub_add g r).symm, hi⟩

private theorem mem_expanded (g : Grid n) (r : Radius) (q : ℚ) :
    q ∈ expanded g r ↔ ∃ i, q = g.q i ∨ q = g.q i - r.val ∨ q = g.q i + r.val := by
  simp only [expanded, levels, translate, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩) | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr (Or.inl (by rw [sub_eq_add_neg]))⟩
    · exact ⟨i, Or.inr (Or.inr rfl)⟩
  · rintro ⟨i, rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨g.q i, ⟨i, rfl⟩, by rw [sub_eq_add_neg]⟩)
    · exact Or.inr ⟨g.q i, ⟨i, rfl⟩, rfl⟩

/-- The real levels of the expanded grid are the original levels and the shifted values. -/
theorem around_range (g : Grid n) (r : Radius) :
    Set.range (around g r).2.real.value =
      Set.range g.real.value ∪ Set.range (g.real.shifted (eps r)).value := by
  ext x
  rw [Set.mem_union, g.real.mem_range_shifted_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : (around g r).2.q i ∈ expanded g r := by
      rw [← levels_around]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j, hj | hj | hj⟩ := (mem_expanded g r _).1 hi
    · exact Or.inl ⟨j, congrArg (fun p : ℚ => (p : ℝ)) hj.symm⟩
    · refine Or.inr ⟨j, Or.inl ?_⟩
      change ((around g r).2.q i : ℝ) = (g.q j : ℝ) - (r.val : ℝ)
      exact_mod_cast hj
    · refine Or.inr ⟨j, Or.inr ?_⟩
      change ((around g r).2.q i : ℝ) = (g.q j : ℝ) + (r.val : ℝ)
      exact_mod_cast hj
  · have lift (q : ℚ) (hq : q ∈ expanded g r) :
        (q : ℝ) ∈ Set.range (around g r).2.real.value := by
      rw [← levels_around] at hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, rfl⟩
    rintro (⟨i, rfl⟩ | ⟨i, hi | hi⟩)
    · exact lift _ ((mem_expanded g r _).2 ⟨i, Or.inl rfl⟩)
    · rw [hi]
      change ((g.q i : ℝ) - (r.val : ℝ)) ∈ Set.range (around g r).2.real.value
      rw [← Rat.cast_sub]
      exact lift _ ((mem_expanded g r _).2 ⟨i, Or.inr (Or.inl rfl)⟩)
    · rw [hi]
      change ((g.q i : ℝ) + (r.val : ℝ)) ∈ Set.range (around g r).2.real.value
      rw [← Rat.cast_add]
      exact lift _ ((mem_expanded g r _).2 ⟨i, Or.inr (Or.inr rfl)⟩)

private theorem card_levels_le (g : Grid n) : (levels g).card ≤ n + 1 := by
  simpa [levels] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin (n + 1)))) (f := g.q))

private theorem card_translate_le (d : ℚ) (s : Finset ℚ) :
    (translate d s).card ≤ s.card := Finset.card_image_le

/-- One expansion has at most three levels for every original level. -/
theorem around_count_le (g : Grid n) (r : Radius) : (around g r).1 + 1 ≤ 3 * (n + 1) := by
  rw [← card_expanded g r]
  have h₁ := Finset.card_union_le (levels g ∪ translate (-r.val) (levels g))
    (translate r.val (levels g))
  have h₂ := Finset.card_union_le (levels g) (translate (-r.val) (levels g))
  have hg := card_levels_le g
  have hneg := card_translate_le (-r.val) (levels g)
  have hpos := card_translate_le r.val (levels g)
  unfold expanded
  omega

private theorem translate_union (d : ℚ) (s t : Finset ℚ) :
    translate d (s ∪ t) = translate d s ∪ translate d t := Finset.image_union s t

private theorem translate_translate (d e : ℚ) (s : Finset ℚ) :
    translate e (translate d s) = translate (d + e) s := by
  simp only [translate, Finset.image_image, Function.comp_def, add_assoc]

private theorem translate_zero (s : Finset ℚ) : translate 0 s = s := by
  simp [translate]

/-- At the same radius two expansions have at most five levels per original level. -/
theorem around_around_count_le (g : Grid n) (r : Radius) :
    (around (around g r).2 r).1 + 1 ≤ 5 * (n + 1) := by
  let s := levels g
  let a := translate (-r.val) s
  let b := translate r.val s
  let c := translate (-r.val + -r.val) s
  let d := translate (r.val + r.val) s
  have hs : expanded (around g r).2 r ⊆ s ∪ a ∪ b ∪ c ∪ d := by
    unfold expanded
    rw [levels_around]
    simp only [expanded, translate_union, translate_translate, add_neg_cancel,
      neg_add_cancel, translate_zero, Finset.subset_iff, Finset.mem_union]
    dsimp only [s, a, b, c, d]
    intro q
    tauto
  rw [← card_expanded (around g r).2 r]
  have h₁ := Finset.card_union_le s a
  have h₂ := Finset.card_union_le (s ∪ a) b
  have h₃ := Finset.card_union_le (s ∪ a ∪ b) c
  have h₄ := Finset.card_union_le (s ∪ a ∪ b ∪ c) d
  have hg : s.card ≤ n + 1 := card_levels_le g
  have ha : a.card ≤ s.card := card_translate_le _ _
  have hb : b.card ≤ s.card := card_translate_le _ _
  have hc : c.card ≤ s.card := card_translate_le _ _
  have hd : d.card ≤ s.card := card_translate_le _ _
  exact (Finset.card_mono hs).trans (by omega)

variable {S : CriticalValues n} {T : CriticalValues m} {U : CriticalValues k} {ε : ℝ≥0}

/-- Taking the envelope on a finer grid does not affect a subsequent coarser envelope. -/
theorem envelope_refine (h : Set.range S.value ⊆ Set.range T.value)
    (I : OpenInterval) : S.envelope (T.envelope I) = S.envelope I := by
  refine le_antisymm ?_ (S.envelope_mono (T.le_envelope I))
  simpa only [S.envelope_envelope] using S.envelope_mono (S.envelope_le_of_refines h I)

/-- Taking the inner envelope before thickening leaves the final outer envelope unchanged
when the inner grid contains both shifts of each outer level. -/
theorem envelope_shift (h : Set.range (S.shifted ε).value ⊆ Set.range T.value)
    (I : OpenInterval) :
    S.envelope (thicken ε (T.envelope I)) = S.envelope (thicken ε I) := by
  by_cases hI : (I : Set ℝ).Nonempty
  · have hsub := thicken_mono (ε := ε) (T.le_envelope I)
    have hIT : ((thicken ε I : OpenInterval) : Set ℝ).Nonempty :=
      hI.mono (le_thicken ε I)
    have hhit := S.value_mem_thicken_iff_of_shifted ε (T.le_envelope I) hI (fun j => by
      obtain ⟨i, hi⟩ := h ⟨j, rfl⟩
      rw [← hi, T.value_mem_envelope_iff hI])
    refine le_antisymm ?_ (S.envelope_mono hsub)
    simpa only [S.envelope_envelope] using S.envelope_mono (S.le_envelope_of_le hsub hIT hhit)
  · have hbot : I = ⊥ := le_antisymm (fun x hx => (hI ⟨x, hx⟩).elim) bot_le
    simp [hbot]

/-- Two consecutive shifted-range inclusions let the outer envelope absorb the inner
envelope across two thickenings at the same radius. -/
theorem envelope_shift_twice
    (hST : Set.range (S.shifted ε).value ⊆ Set.range T.value)
    (hTU : Set.range (T.shifted ε).value ⊆ Set.range U.value)
    (I : OpenInterval) :
    S.envelope (thicken (ε + ε) (U.envelope I)) =
      S.envelope (thicken (ε + ε) I) := by
  rw [← thicken_thicken, ← envelope_shift hST, envelope_shift hTU, envelope_shift hST,
    thicken_thicken]

end TDA.Reeb.Complexity
