import TDA.Persistence.RationalSliceStoredGeometry

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput StoredRational

private abbrev Cut := RationalAffineForm
private abbrev Point := ℚ × ℚ

private def factor (a b : ℚ) : ℚ :=
  if b = 0 then (if a = 0 then 1 else a) else b

private theorem factor_ne (a b : ℚ) : factor a b ≠ 0 := by
  unfold factor
  split_ifs <;> simp_all

private def normalizeCut : Cut → Cut
  | ⟨a, b, c⟩ =>
    let k := factor a b
    ⟨a / k, b / k, c / k⟩

private def meet (bound : ℚ) : Cut → Cut → Option Point
  | ⟨a, b, c⟩, ⟨d, e, f⟩ =>
    let det := a * e - b * d
    if det = 0 then none else
    withRat (b * f - e * c) fun u => withRat det fun t =>
    withRat (u / t) fun p =>
    if 0 ≤ p ∧ p ≤ 1 then
      withRat (d * c - a * f) fun v => withRat (v / t) fun q =>
      if -bound ≤ q ∧ q ≤ bound then some (p, q) else none
    else none

private theorem meet_iff (B : ℚ) (f g : Cut) (z : Point) :
    meet B f g = some z ↔
      (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ -B ≤ z.2 ∧ z.2 ≤ B) ∧
        rationalDeterminant f g ≠ 0 ∧ candidateIntersection f g = z := by
  let p := (candidateIntersection f g).1
  let q := (candidateIntersection f g).2
  have h : meet B f g =
      if rationalDeterminant f g = 0 then none else
      if 0 ≤ p ∧ p ≤ 1 then
        if -B ≤ q ∧ q ≤ B then some (p, q) else none
      else none := by
    cases f; cases g
    simp only [meet, withRat_eq]
    rfl
  rw [h]
  constructor
  · split_ifs <;> intro he <;> try contradiction
    cases he
    simp only [p, q] at *
    exact ⟨⟨by tauto, by tauto, by tauto⟩, by assumption, trivial⟩
  · rintro ⟨⟨hp, hp', hq, hq'⟩, hne, rfl⟩
    rw [ite_eq_right hne, ite_eq_left (And.intro hp hp'), ite_eq_left (And.intro hq hq')]

private theorem meet_swap (B : ℚ) (f g : Cut) (z : Point) :
    meet B f g = some z ↔ meet B g f = some z := by
  have hd : rationalDeterminant g f = -rationalDeterminant f g := by
    unfold rationalDeterminant
    ring
  have hi : candidateIntersection g f = candidateIntersection f g := by
    change ((g.qCoeff * f.const - f.qCoeff * g.const) / rationalDeterminant g f,
        (f.pCoeff * g.const - g.pCoeff * f.const) / rationalDeterminant g f) =
      ((f.qCoeff * g.const - g.qCoeff * f.const) / rationalDeterminant f g,
        (g.pCoeff * f.const - f.pCoeff * g.const) / rationalDeterminant f g)
    rw [hd, ← neg_sub, ← neg_sub (g.pCoeff * f.const), neg_div_neg_eq, neg_div_neg_eq]
  rw [meet_iff, meet_iff, hd, hi, neg_ne_zero]

private theorem meet_normalize (B : ℚ) (f g : Cut) (z : Point) :
    meet B (normalizeCut f) (normalizeCut g) = some z ↔ meet B f g = some z := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨d, e, f⟩ := g
  let k := factor a b
  let l := factor d e
  have hkl : k * l ≠ 0 := mul_ne_zero (factor_ne _ _) (factor_ne _ _)
  have hd : a / k * (e / l) - b / k * (d / l) = (a * e - b * d) / (k * l) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_sub_div_same]
  have hp : b / k * (f / l) - e / l * (c / k) = (b * f - e * c) / (k * l) := by
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm l k, div_sub_div_same]
  have hq : d / l * (c / k) - a / k * (f / l) = (d * c - a * f) / (k * l) := by
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm l k, div_sub_div_same]
  rw [meet_iff, meet_iff]
  apply and_congr_right
  intro _
  change (_ - _ ≠ (0 : ℚ) ∧
      ((_ - _) / (_ - _), (_ - _) / (_ - _)) = z) ↔
    (a * e - b * d ≠ 0 ∧ ((b * f - e * c) / (a * e - b * d),
      (d * c - a * f) / (a * e - b * d)) = z)
  simp only [normalizeCut, k, l] at *
  rw [hd, hp, hq, div_div_div_cancel_right₀ hkl, div_div_div_cancel_right₀ hkl,
    div_ne_zero_iff, and_iff_left hkl]

private def intersections (B : ℚ) : List Cut → List Point
  | [] => []
  | x :: xs => xs.filterMap (meet B x) ++ intersections B xs

private theorem mem_intersections (B : ℚ) (l : List Cut) (z : Point) :
    z ∈ intersections B l ↔ ∃ f ∈ l, ∃ g ∈ l, meet B f g = some z := by
  induction l with
  | nil => simp [intersections]
  | cons a l ih =>
    rw [intersections, List.mem_append, List.mem_filterMap, ih]
    constructor
    · rintro (⟨g, hg, h⟩ | ⟨f, hf, g, hg, h⟩)
      · exact ⟨a, List.mem_cons_self, g, List.mem_cons_of_mem _ hg, h⟩
      · exact ⟨f, List.mem_cons_of_mem _ hf, g, List.mem_cons_of_mem _ hg, h⟩
    · rintro ⟨f, hf0, g, hg0, h⟩
      rcases List.mem_cons.mp hf0 with rfl | hf <;> rcases List.mem_cons.mp hg0 with rfl | hg
      · exact ((meet_iff _ _ _ _).mp h).2.1.elim (by unfold rationalDeterminant; ring)
      · exact .inl ⟨_, hg, h⟩
      · exact .inl ⟨_, hf, (meet_swap _ _ _ _).mp h⟩
      · exact .inr ⟨_, hf, _, hg, h⟩

private def pointKey : Point → ℕ
  | (p, q) => Nat.pair (key p) (key q)

private theorem pointKey_injective : Function.Injective pointKey := by
  rintro ⟨p, q⟩ ⟨a, b⟩ h
  simpa only [pointKey, Nat.pair_eq_pair, key_injective.eq_iff, Prod.mk.injEq] using h

private def prioritize (p : Point) (l : List Point) : List Point :=
  if p ∈ l then p :: l.erase p else l

private theorem prioritize_perm (p : Point) (l : List Point) : (prioritize p l).Perm l := by
  unfold prioritize
  split
  · exact (List.perm_cons_erase ‹_›).symm
  · exact List.Perm.refl _

/-- Distinct in-box intersections, giving the zero-shear axis points priority when present. -/
def candidatePointsStored (I : RawInput) : List (ℚ × ℚ) :=
  let lines := distinctForms ((candidateFormsStored I).map normalizeCut)
  let xs := intersections (rationalShearBound I) lines
  prioritize (0, 0) (prioritize (1, 0) (distinct pointKey xs))

theorem candidatePointsStored_perm (I : RawInput) :
    (candidatePointsStored I).Perm (candidatePoints I) := by
  refine (prioritize_perm _ _).trans ((prioritize_perm _ _).trans ?_)
  refine (List.perm_ext_iff_of_nodup (distinct_spec _ pointKey_injective _).1
    (candidatePoints_nodup I)).mpr ?_
  intro z
  rw [(distinct_spec _ pointKey_injective _).2, mem_intersections, mem_candidatePoints_iff]
  have hm := (distinctForms_spec ((candidateFormsStored I).map normalizeCut)).2
  simp only [hm, List.mem_map, (candidateFormsStored_perm I).mem_iff]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, h⟩
    obtain ⟨hb, hi⟩ := (meet_iff _ _ _ _).mp ((meet_normalize _ _ _ _).mp h)
    exact ⟨hb, f, hf, g, hg, hi⟩
  · rintro ⟨hb, f, hf, g, hg, hi⟩
    exact ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩,
      (meet_normalize _ _ _ _).mpr ((meet_iff _ _ _ _).mpr ⟨hb, hi⟩)⟩

end TDA.Persistence.RationalSliceMatching
