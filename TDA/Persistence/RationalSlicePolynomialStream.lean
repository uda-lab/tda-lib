import TDA.Persistence.RationalSlicePolynomial
import TDA.Persistence.RationalSliceStoredObservation
import TDA.Persistence.RationalSliceStoredPoints

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput Stored StoredRational

def polynomialStreamMember (I : RawInput) (z : ℚ × ℚ) : Prop :=
  ∃ f ∈ (polynomialFormsCounted (encode I)).1.2,
    ∃ g ∈ (polynomialFormsCounted (encode I)).1.2,
      Stored.meet (polynomialFormsCounted (encode I)).1.1 f g = some z

private theorem encodedGrades_eq (I : RawInput) :
    Stored.grades (encode I).1 ++ Stored.grades (encode I).2 = rawGradePoints I := by
  dsimp [Stored.grades, encode, encodePresentation, rawGradePoints]
  rfl

theorem polynomialEncodedBound_eq (I : RawInput) :
    1 + max (Stored.radius (encode I).1) (Stored.radius (encode I).2) =
      rationalShearBound I := by
  rw [rationalShearBound_eq_foldr]
  simp [Stored.radius, encode, encodePresentation]

theorem polynomialRawForms_encode_mem_formsAt (I : RawInput) (f : Stored.Cut) :
    f ∈ polynomialRawForms (encode I) ↔
      f ∈ Stored.formsAt (rationalShearBound I) (rawGradePoints I) := by
  have h := polynomialRawForms_mem_formsAt (encode I) f
  rw [polynomialEncodedBound_eq I, encodedGrades_eq I] at h
  exact h

private def formsAtList (B : ℚ) (s : List Stored.Point) : List Stored.Cut :=
  [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
    ⟨0, 1, B⟩, ⟨0, -1, B⟩] ++ s.map (fun p => ⟨p.1 - -p.2, 1, -p.2⟩) ++
      Stored.cuts (Stored.differences (Stored.branches s))

private theorem storedDifferences_mem_iff (l₁ l₂ : List Stored.Cut)
    (hl : ∀ f, f ∈ l₁ ↔ f ∈ l₂) (f : Stored.Cut) :
    f ∈ Stored.differences l₁ ↔ f ∈ Stored.differences l₂ := by
  unfold Stored.differences
  rw [(Stored.distinctForms_spec _).2 f, (Stored.distinctForms_spec _).2 f]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, d, hd, rfl⟩
    exact ⟨a, (hl a).mp ha, b, (hl b).mp hb, d, hd, rfl⟩
  · rintro ⟨a, ha, b, hb, d, hd, rfl⟩
    exact ⟨a, (hl a).mpr ha, b, (hl b).mpr hb, d, hd, rfl⟩

private theorem storedCuts_mem_iff (l₁ l₂ : List Stored.Cut)
    (hl : ∀ f, f ∈ l₁ ↔ f ∈ l₂) (f : Stored.Cut) :
    f ∈ Stored.cuts l₁ ↔ f ∈ Stored.cuts l₂ := by
  simp [Stored.cuts, List.mem_flatMap, List.mem_map, hl]

theorem storedFormsAt_dedup_member (B : ℚ) (s : List Stored.Point) (f : Stored.Cut) :
    f ∈ Stored.formsAt B s ↔ f ∈ Stored.formsAt B s.dedup := by
  have hgrade : ∀ a, a ∈ s.map (fun p => (⟨p.1 - -p.2, 1, -p.2⟩ : Stored.Cut)) ↔
      a ∈ s.dedup.map (fun p => (⟨p.1 - -p.2, 1, -p.2⟩ : Stored.Cut)) := by
    intro a
    simp only [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, (List.mem_dedup.mpr hp), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, (List.mem_dedup.mp hp), rfl⟩
  have hbranches : ∀ a, a ∈ Stored.branches s ↔ a ∈ Stored.branches s.dedup := by
    intro a
    simp [Stored.branches, List.mem_dedup]
  have hdifferences := storedDifferences_mem_iff _ _ hbranches
  have hcuts := storedCuts_mem_iff _ _ hdifferences
  change f ∈ Stored.distinctForms (formsAtList B s) ↔
    f ∈ Stored.distinctForms (formsAtList B s.dedup)
  rw [(Stored.distinctForms_spec _).2 f, (Stored.distinctForms_spec _).2 f]
  simp only [formsAtList, List.mem_append]
  rw [hgrade, hcuts]

theorem polynomialFormsCounted_mem_candidateFormsStored (I : RawInput) (f : Stored.Cut) :
    f ∈ (polynomialFormsCounted (encode I)).1.2 ↔
      f ∈ Stored.distinctForms
        ((Stored.formsAt (rationalShearBound I) (rawGradePoints I).dedup).map
          Stored.normalizeCut) := by
  rw [polynomialFormsCounted_forms_eq]
  have hdistinct : f ∈ Stored.distinctForms
      ((Stored.formsAt (rationalShearBound I) (rawGradePoints I).dedup).map
        Stored.normalizeCut) ↔
      f ∈ (Stored.formsAt (rationalShearBound I) (rawGradePoints I).dedup).map
        Stored.normalizeCut := (Stored.distinctForms_spec _).2 f
  constructor
  · intro hf
    obtain ⟨a, ha, haf⟩ := List.mem_map.mp hf
    apply hdistinct.mpr
    apply List.mem_map.mpr
    exact ⟨a,
      (storedFormsAt_dedup_member (rationalShearBound I) (rawGradePoints I) a).mp
        ((polynomialRawForms_encode_mem_formsAt I a).mp ha), haf⟩
  · intro hf
    have hf' := hdistinct.mp hf
    obtain ⟨a, ha, haf⟩ := List.mem_map.mp hf'
    apply List.mem_map.mpr
    exact ⟨a,
      (polynomialRawForms_encode_mem_formsAt I a).mpr
        ((storedFormsAt_dedup_member (rationalShearBound I) (rawGradePoints I) a).mpr ha), haf⟩

private theorem meet_iff (B : ℚ) (f g : Stored.Cut) (z : Stored.Point) :
    Stored.meet B f g = some z ↔
      (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ -B ≤ z.2 ∧ z.2 ≤ B) ∧
        rationalDeterminant f.toForm g.toForm ≠ 0 ∧
        candidateIntersection f.toForm g.toForm = z := by
  let p := (candidateIntersection f.toForm g.toForm).1
  let q := (candidateIntersection f.toForm g.toForm).2
  have h : Stored.meet B f g =
      if rationalDeterminant f.toForm g.toForm = 0 then none else
      if 0 ≤ p ∧ p ≤ 1 then
        if -B ≤ q ∧ q ≤ B then some (p, q) else none
      else none := by
    cases f
    cases g
    simp only [Stored.meet, StoredRational.withRat_eq]
    rfl
  rw [h]
  constructor
  · split_ifs <;> intro he <;> try contradiction
    cases he
    simp only [p, q] at *
    exact ⟨⟨by tauto, by tauto, by tauto⟩, by assumption, trivial⟩
  · rintro ⟨⟨hp, hp', hq, hq'⟩, hne, rfl⟩
    rw [ite_eq_right hne, ite_eq_left (And.intro hp hp'),
      ite_eq_left (And.intro hq hq')]

theorem polynomialStoredMeet_swap (B : ℚ) (f g : Stored.Cut) (z : Stored.Point) :
    Stored.meet B f g = some z ↔ Stored.meet B g f = some z := by
  have hd : rationalDeterminant g.toForm f.toForm =
      -rationalDeterminant f.toForm g.toForm := by
    simp only [rationalDeterminant, Stored.Cut.toForm]
    ring
  have hi : candidateIntersection g.toForm f.toForm = candidateIntersection f.toForm g.toForm := by
    change ((g.qCoeff * f.const - f.qCoeff * g.const) /
        rationalDeterminant g.toForm f.toForm,
        (f.pCoeff * g.const - g.pCoeff * f.const) /
        rationalDeterminant g.toForm f.toForm) =
      ((f.qCoeff * g.const - g.qCoeff * f.const) /
        rationalDeterminant f.toForm g.toForm,
        (g.pCoeff * f.const - f.pCoeff * g.const) /
        rationalDeterminant f.toForm g.toForm)
    rw [hd, ← neg_sub, ← neg_sub (g.pCoeff * f.const), neg_div_neg_eq, neg_div_neg_eq]
  rw [meet_iff, meet_iff, hd, hi, neg_ne_zero]

private theorem mem_intersections (B : ℚ) (l : List Stored.Cut) (z : Stored.Point) :
    z ∈ Stored.intersections B l ↔
      ∃ f ∈ l, ∃ g ∈ l, Stored.meet B f g = some z := by
  induction l with
  | nil => simp [Stored.intersections]
  | cons a l ih =>
    rw [Stored.intersections, List.mem_append, List.mem_filterMap, ih]
    constructor
    · rintro (⟨g, hg, h⟩ | ⟨f, hf, g, hg, h⟩)
      · exact ⟨a, List.mem_cons_self, g, List.mem_cons_of_mem _ hg, h⟩
      · exact ⟨f, List.mem_cons_of_mem _ hf, g, List.mem_cons_of_mem _ hg, h⟩
    · rintro ⟨f, hf0, g, hg0, h⟩
      rcases List.mem_cons.mp hf0 with rfl | hf <;>
        rcases List.mem_cons.mp hg0 with rfl | hg
      · exact ((meet_iff _ _ _ _).mp h).2.1.elim (by
          simp only [rationalDeterminant]
          ring)
      · exact .inl ⟨_, hg, h⟩
      · exact .inl ⟨_, hf, (polynomialStoredMeet_swap _ _ _ _).mp h⟩
      · exact .inr ⟨_, hf, _, hg, h⟩

private theorem pointKey_injective : Function.Injective Stored.pointKey := by
  rintro ⟨p, q⟩ ⟨a, b⟩ h
  simpa only [Stored.pointKey, Nat.pair_eq_pair, key_injective.eq_iff,
    Prod.mk.injEq] using h

private theorem prioritize_perm (p : Stored.Point) (l : List Stored.Point) :
    (Stored.prioritize p l).Perm l := by
  unfold Stored.prioritize
  split
  · exact (List.perm_cons_erase ‹_›).symm
  · exact List.Perm.refl _

private theorem mem_pointsAt (B : ℚ) (s : List Stored.Point) (z : Stored.Point) :
    z ∈ Stored.pointsAt B s ↔
      z ∈ Stored.intersections B
        (Stored.distinctForms ((Stored.formsAt B s.dedup).map Stored.normalizeCut)) := by
  let lines := Stored.distinctForms ((Stored.formsAt B s.dedup).map Stored.normalizeCut)
  let xs := Stored.intersections B lines
  change z ∈ Stored.prioritize (0, 0) (Stored.prioritize (1, 0)
    (StoredRational.distinct Stored.pointKey xs)) ↔ z ∈ Stored.intersections B lines
  have hdist : z ∈ StoredRational.distinct Stored.pointKey xs ↔ z ∈ xs :=
    (StoredRational.distinct_spec Stored.pointKey pointKey_injective xs).2 z
  exact (prioritize_perm _ _).mem_iff.trans
    ((prioritize_perm _ _).mem_iff.trans hdist)

theorem polynomialStream_member_iff_candidatePointsStored (I : RawInput)
    (z : ℚ × ℚ) :
    polynomialStreamMember I z ↔ z ∈ candidatePointsStored I := by
  have hforms := polynomialFormsCounted_mem_candidateFormsStored I
  have hbound : (polynomialFormsCounted (encode I)).1.1 = rationalShearBound I := by
    calc
      (polynomialFormsCounted (encode I)).1.1 =
          1 + max (Stored.radius (encode I).1) (Stored.radius (encode I).2) :=
        polynomialFormsCounted_bound_eq (encode I)
      _ = rationalShearBound I := polynomialEncodedBound_eq I
  unfold polynomialStreamMember candidatePointsStored
  rw [mem_pointsAt, mem_intersections, hbound]
  constructor
  · rintro ⟨f, hf, g, hg, hfg⟩
    exact ⟨f, (hforms f).mp hf, g, (hforms g).mp hg, hfg⟩
  · rintro ⟨f, hf, g, hg, hfg⟩
    exact ⟨f, (hforms f).mpr hf, g, (hforms g).mpr hg, hfg⟩

theorem polynomialStream_member_iff_candidatePoints (I : RawInput)
    (z : ℚ × ℚ) :
    polynomialStreamMember I z ↔ z ∈ candidatePoints I := by
  rw [polynomialStream_member_iff_candidatePointsStored]
  exact (candidatePointsStored_perm I).mem_iff

/-- The size parameter of an encoded raw input is its total number of generators and
relations. -/
@[simp] theorem polynomialInputSize_encode (I : RawInput) :
    polynomialInputSize (encode I) =
      I.left.generatorCount + I.left.relationCount + I.right.generatorCount +
        I.right.relationCount := rfl

end TDA.Persistence.RationalSliceMatching
