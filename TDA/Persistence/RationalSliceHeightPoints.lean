import TDA.Persistence.RationalSliceHeightCuts
import TDA.Persistence.RationalSliceHeightIntersection

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence

private theorem branches_subset {s t : List Stored.Point}
    (hst : ∀ p ∈ s, p ∈ t) {f : Stored.Cut} (hf : f ∈ Stored.branches s) :
    f ∈ Stored.branches t := by
  have hraw : f ∈ s.flatMap fun p => Stored.flags.map (Stored.branch p) := by
    simpa [Stored.branches] using hf
  rcases List.mem_flatMap.mp hraw with ⟨p, hp, hmap⟩
  have hraw' : f ∈ t.flatMap fun p => Stored.flags.map (Stored.branch p) :=
    List.mem_flatMap.mpr ⟨p, hst p hp, hmap⟩
  simpa [Stored.branches] using hraw'

private theorem differences_subset {s t : List Stored.Point}
    (hst : ∀ p ∈ s, p ∈ t) {f : Stored.Cut}
    (hf : f ∈ Stored.differences (Stored.branches s)) :
    f ∈ Stored.differences (Stored.branches t) := by
  have hraw : f ∈
      (Stored.branches s).flatMap fun a =>
        (Stored.branches s).flatMap fun b => Stored.flags.map (Stored.part a b) := by
    change f ∈ Stored.distinctForms _ at hf
    exact ((Stored.distinctForms_spec _).2 f).mp hf
  rcases List.mem_flatMap.mp hraw with ⟨a, ha, hrest⟩
  rcases List.mem_flatMap.mp hrest with ⟨b, hb, hmap⟩
  have hraw' : f ∈
      (Stored.branches t).flatMap fun a =>
        (Stored.branches t).flatMap fun b => Stored.flags.map (Stored.part a b) := by
    apply List.mem_flatMap.mpr
    refine ⟨a, branches_subset hst ha, ?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨b, branches_subset hst hb, hmap⟩
  change f ∈ Stored.distinctForms _
  exact ((Stored.distinctForms_spec _).2 f).mpr hraw'

private theorem cuts_subset {s t : List Stored.Cut}
    (hst : ∀ f ∈ s, f ∈ t) {f : Stored.Cut}
    (hf : f ∈ Stored.cuts s) :
    f ∈ Stored.cuts t := by
  rcases List.mem_flatMap.mp hf with ⟨a, ha, hmap⟩
  rcases List.mem_map.mp hmap with ⟨b, hb, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, hst a ha, ?_⟩
  exact List.mem_map.mpr ⟨b, hst b hb, rfl⟩

private theorem formsAt_subset (B : ℚ) {s t : List Stored.Point}
    (hst : ∀ p ∈ s, p ∈ t) {f : Stored.Cut} (hf : f ∈ Stored.formsAt B s) :
    f ∈ Stored.formsAt B t := by
  change f ∈ Stored.distinctForms _ at hf
  have hraw := ((Stored.distinctForms_spec _).2 f).mp hf
  rcases List.mem_append.mp hraw with hbase | hcuts
  · rcases List.mem_append.mp hbase with hextra | hgrades
    · apply ((Stored.distinctForms_spec _).2 f).mpr
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hextra)))
    · rcases List.mem_map.mp hgrades with ⟨p, hp, rfl⟩
      apply ((Stored.distinctForms_spec _).2 _).mpr
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨p, hst p hp, rfl⟩
  · apply ((Stored.distinctForms_spec _).2 f).mpr
    apply List.mem_append.mpr
    right
    apply cuts_subset
    · intro g hg
      exact differences_subset hst hg
    · exact hcuts

private theorem pointKey_injective : Function.Injective Stored.pointKey := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ h
  have hpair : StoredRational.key p = StoredRational.key p' ∧
      StoredRational.key q = StoredRational.key q' := by
    exact Nat.pair_eq_pair.mp h
  have hp : p = p' := StoredRational.key_injective hpair.1
  have hq : q = q' := StoredRational.key_injective hpair.2
  cases hp
  cases hq
  rfl

private theorem intersections_height_le
    (B : ℚ) (H : ℕ) (hH : 2 ≤ H) (xs : List Stored.Cut)
    (hxs : ∀ f ∈ xs, rationalCutHeightBound f H 38)
    {z : Stored.Point} (hz : z ∈ Stored.intersections B xs) :
    rationalPointHeightBound z H 306 := by
  induction xs with
  | nil => simp [Stored.intersections] at hz
  | cons a xs ih =>
      change z ∈ (xs.filterMap (Stored.meet B a)) ++ Stored.intersections B xs at hz
      rcases List.mem_append.mp hz with hhead | htail
      · rcases List.mem_filterMap.mp hhead with ⟨b, hb, hmeet⟩
        exact storedMeet_height_le H hH B a b (hxs a (by simp))
          (hxs b (by simp [hb])) hmeet
      · exact ih (fun f hf => hxs f (by simp [hf])) htail

private theorem prioritize_mem {p z : Stored.Point} {xs : List Stored.Point}
    (hz : z ∈ Stored.prioritize p xs) : z = p ∨ z ∈ xs := by
  unfold Stored.prioritize at hz
  split_ifs at hz with hp
  · rcases List.mem_cons.mp hz with h | h
    · exact Or.inl h
    · right
      exact List.mem_of_mem_erase h
  · exact Or.inr hz

private theorem axisPoint_height_le (H : ℕ) (hH : 2 ≤ H) (p : Stored.Point)
    (hp : p = (0, 0) ∨ p = (1, 0)) : rationalPointHeightBound p H 306 := by
  rcases hp with rfl | rfl
  · constructor <;> rw [rationalHeight_zero] <;> exact Nat.one_le_pow 306 H (by omega)
  · constructor
    · rw [rationalHeight_one]
      exact Nat.one_le_pow 306 H (by omega)
    · rw [rationalHeight_zero]
      exact Nat.one_le_pow 306 H (by omega)

/-- Every point in the public stored candidate list has both coordinates bounded by
the stated power, whether it comes from a cut intersection or an existing axis point. -/
theorem storedPoints_height_le
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) :
    ∀ z ∈ Stored.points I, rationalPointHeightBound z H 306 := by
  let B := 1 + max (Stored.radius I.1) (Stored.radius I.2)
  let s := Stored.grades I.1 ++ Stored.grades I.2
  let lines := Stored.distinctForms ((Stored.formsAt B (s.dedup)).map Stored.normalizeCut)
  let xs := Stored.intersections B lines
  have hforms : ∀ f ∈ Stored.formsAt B (s.dedup),
      rationalCutHeightBound (Stored.normalizeCut f) H 38 := by
    intro f hf
    have hsub : ∀ p ∈ s.dedup, p ∈ s := by
      intro p hp
      simpa using hp
    have hf' : f ∈ Stored.formsAt B s := formsAt_subset B hsub hf
    dsimp [B, s] at hf'
    exact storedNormalizeCut_height_le I H hH hI f hf'
  have hlines : ∀ f ∈ lines, rationalCutHeightBound f H 38 := by
    intro f hf
    have hraw : f ∈ (Stored.formsAt B (s.dedup)).map Stored.normalizeCut := by
      change f ∈ Stored.distinctForms _ at hf
      exact ((Stored.distinctForms_spec _).2 f).mp hf
    rcases List.mem_map.mp hraw with ⟨g, hg, rfl⟩
    exact hforms g hg
  intro z hz
  change z ∈ Stored.pointsAt B s at hz
  change z ∈ Stored.prioritize (0, 0)
      (Stored.prioritize (1, 0) (StoredRational.distinct Stored.pointKey xs)) at hz
  rcases prioritize_mem hz with hzero | hz
  · rw [hzero]
    exact axisPoint_height_le H hH (0, 0) (Or.inl rfl)
  · rcases prioritize_mem hz with hone | hz
    · rw [hone]
      exact axisPoint_height_le H hH (1, 0) (Or.inr rfl)
    · have hdist : z ∈ StoredRational.distinct Stored.pointKey xs := hz
      have hmem : z ∈ xs :=
        ((StoredRational.distinct_spec Stored.pointKey pointKey_injective xs).2 z).mp hdist
      exact intersections_height_le B H hH lines hlines hmem

end TDA.Persistence.RationalSliceMatching
