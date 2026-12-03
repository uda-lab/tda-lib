import TDA.Sheaf.BandIntervalEndpointExt

/-!
# Individual band composites between real interval sheaves

The normalized endpoint type and effective degree determine which intermediate
labels can contribute to the original composites with both outer labels in
the same block.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open TDA.Persistence TDA.Sheaf.AlternatingDiagram TDA.Sheaf.RealConstructible
open TDA.Sheaf.RealStratification
open scoped ZeroObject

namespace TDA.Sheaf.BandConvolution

private def endpointClass : IntervalEndpoints → ℕ
  | .ioo .. => 0
  | .icc .. => 2
  | _ => 1

private theorem endpointClass_le (E : IntervalEndpoints) : endpointClass E ≤ 2 := by
  cases E <;> norm_num [endpointClass]

private theorem endpointClass_mono {E F : IntervalEndpoints} (h : E.homAllowed F) :
    endpointClass E ≤ endpointClass F := by
  cases E <;> cases F <;>
    first
    | exact False.elim (show False from h.2.1)
    | exact False.elim (show False from h.2.2)
    | norm_num [endpointClass]

private theorem endpointClass_eq_of_sameType {E F : IntervalEndpoints}
    (h : E.sameType F = true) : endpointClass E = endpointClass F := by
  cases E <;> cases F <;> first | rfl | cases h

private theorem sameType_of_closedClass {E F : IntervalEndpoints}
    (hE : endpointClass E = 2) (hF : endpointClass F = 2) : E.sameType F = true := by
  cases E <;> cases F <;> first | rfl | simp [endpointClass] at hE hF

private theorem stable_of_nonzero_class {E : IntervalEndpoints} (h : endpointClass E ≠ 0) :
    E.hasDegreeOneOutput = false := by
  cases E <;> first | rfl | exact (h rfl).elim

private def normalizedClass (e : ℕ) : ℕ := if e = 0 then 2 else e
private def effectiveShift (e : ℕ) : ℤ := if e = 0 then 1 else 0

private theorem endpointClass_normalized (E : IntervalEndpoints) {s : ℝ} (hs : 0 ≤ s)
    (h : E.normalizationThreshold < 2 * s) :
    endpointClass (E.normalized hs h) = normalizedClass (endpointClass E) := by
  cases E <;> rfl

private theorem effectiveDegree_eq (E : IntervalEndpoints) (d : ℤ) :
    E.effectiveDegree d = d + effectiveShift (endpointClass E) := by
  cases E <;> simp [IntervalEndpoints.effectiveDegree, IntervalEndpoints.hasDegreeOneOutput,
    effectiveShift, endpointClass]

private def degreeJump (E : IntervalEndpoints) (r : ℝ) : ℤ :=
  match E with
  | .ioo a b _ => if 2 * r < b - a then 0 else 1
  | _ => 0

private def rawOutput (E : IntervalEndpoints) (r : ℝ) (hr : 0 ≤ r) : IntervalEndpoints :=
  match E with
  | .ioo a b _ =>
    if h : 2 * r < b - a then .ioo (a + r) (b - r) (by linarith)
    else .icc (b - r) (a + r) (by linarith)
  | _ => E.convolved r hr

private theorem degreeJump_cases (E : IntervalEndpoints) (r : ℝ) :
    degreeJump E r = 0 ∨ (degreeJump E r = 1 ∧ endpointClass E = 0) := by
  cases E <;> try exact Or.inl rfl
  simp only [degreeJump]
  split_ifs <;> simp [endpointClass]

private theorem endpointClass_rawOutput (E : IntervalEndpoints) (r : ℝ) (hr : 0 ≤ r) :
    endpointClass (rawOutput E r hr) =
      if degreeJump E r = 1 then 2 else endpointClass E := by
  cases E <;> try rfl
  rename_i a b hab
  by_cases h : 2 * r < b - a <;> simp [rawOutput, degreeJump, h, endpointClass]

private theorem class_and_degree_of_two_factors
    (a b c : ℕ) (ha : a ≤ 2) (hb : b ≤ 2)
    (x y z j l : ℤ)
    (hj : j = 0 ∨ j = 1 ∧ a = 0) (hl : l = 0 ∨ l = 1 ∧ b = 0)
    (hout : normalizedClass a = normalizedClass c)
    (houter : x + effectiveShift a = z + effectiveShift c)
    (hf : 0 ≤ x + j - y ∧ x + j - y ≤ 1)
    (hg : 0 ≤ y + l - z ∧ y + l - z ≤ 1)
    (hfClass : x + j = y → (if j = 1 then 2 else a) ≤ b)
    (hgClass : y + l = z → (if l = 1 then 2 else b) ≤ c) :
    normalizedClass a = normalizedClass b ∧ x + effectiveShift a = y + effectiveShift b := by
  unfold normalizedClass effectiveShift at *
  split_ifs at * <;> omega

private theorem homAllowed_icc_iff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (IntervalEndpoints.icc a b hab).homAllowed (.icc c d hcd) ↔ a ≤ c ∧ d ≤ b := by
  constructor
  · intro h
    exact ⟨h.2.1, (neg_le_neg_iff).mp h.2.2⟩
  · rintro ⟨hl, hr⟩
    exact ⟨⟨c, ⟨⟨hl, hcd.trans hr⟩, ⟨le_rfl, hcd⟩⟩⟩, hl, neg_le_neg hr⟩

private theorem homAllowed_ioo_iff {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (IntervalEndpoints.ioo a b hab).homAllowed (.ioo c d hcd) ↔ c ≤ a ∧ b ≤ d := by
  constructor
  · intro h
    exact ⟨h.2.1, (neg_le_neg_iff).mp h.2.2⟩
  · rintro ⟨hl, hr⟩
    obtain ⟨x, hx⟩ := exists_between hab
    exact ⟨⟨x, ⟨hx, ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩⟩⟩, hl, neg_le_neg hr⟩

private theorem homAllowed_ico_iff {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (IntervalEndpoints.ico a b hab).homAllowed (.ico c d hcd) ↔
      a ≤ c ∧ b ≤ d ∧ c < b := by
  constructor
  · intro h
    rcases h.1 with ⟨x, hxE, hxG⟩
    exact ⟨h.2.1, (neg_le_neg_iff).mp h.2.2, lt_of_le_of_lt hxG.1 hxE.2⟩
  · rintro ⟨hl, hr, hcb⟩
    exact ⟨⟨c, ⟨⟨hl, hcb⟩, ⟨le_rfl, hcd⟩⟩⟩, hl, neg_le_neg hr⟩

private theorem homAllowed_ioc_iff {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (IntervalEndpoints.ioc a b hab).homAllowed (.ioc c d hcd) ↔
      c ≤ a ∧ d ≤ b ∧ a < d := by
  constructor
  · intro h
    rcases h.1 with ⟨x, hxE, hxG⟩
    exact ⟨h.2.1, (neg_le_neg_iff).mp h.2.2, lt_of_lt_of_le hxE.1 hxG.2⟩
  · rintro ⟨hl, hr, had⟩
    exact ⟨⟨d, ⟨⟨had, hr⟩, ⟨hcd, le_rfl⟩⟩⟩, hl, neg_le_neg hr⟩

private theorem homAllowed_ici_iff {a c : ℝ} :
    (IntervalEndpoints.ici a).homAllowed (.ici c) ↔ a ≤ c := by
  constructor
  · intro h
    exact h.2.1
  · intro h
    refine ⟨⟨c, ?_⟩, h, trivial⟩
    simp only [IntervalEndpoints.support, Set.mem_inter_iff, Set.mem_Ici]
    exact ⟨h, le_refl c⟩

private theorem homAllowed_iic_iff {b d : ℝ} :
    (IntervalEndpoints.iic b).homAllowed (.iic d) ↔ d ≤ b := by
  constructor
  · intro h
    exact (neg_le_neg_iff).mp h.2.2
  · intro h
    refine ⟨⟨d, ?_⟩, trivial, neg_le_neg h⟩
    simp only [IntervalEndpoints.support, Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨h, le_refl d⟩

private theorem homAllowed_ioi_iff {a c : ℝ} :
    (IntervalEndpoints.ioi a).homAllowed (.ioi c) ↔ c ≤ a := by
  constructor
  · intro h
    exact h.2.1
  · intro h
    exact ⟨⟨a + 1, ⟨lt_add_one a, h.trans_lt (lt_add_one a)⟩⟩, h, trivial⟩

private theorem homAllowed_iio_iff {b d : ℝ} :
    (IntervalEndpoints.iio b).homAllowed (.iio d) ↔ b ≤ d := by
  constructor
  · intro h
    exact (neg_le_neg_iff).mp h.2.2
  · intro h
    refine ⟨⟨b - 1, ?_⟩, trivial, neg_le_neg h⟩
    simp only [IntervalEndpoints.support, Set.mem_inter_iff, Set.mem_Iio]
    constructor <;> linarith

private theorem homAllowed_univ_univ :
    IntervalEndpoints.univ.homAllowed .univ :=
  ⟨⟨0, ⟨trivial, trivial⟩⟩, trivial, trivial⟩

private theorem or_left_iff {P R Q : Prop} {a b : ℤ}
    (ha : a = b) (hb : ¬ a = b + 1) (hPQ : P ↔ Q) :
    (P ∧ a = b) ∨ (R ∧ a = b + 1) ↔ Q := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hPQ.mp h
    · exact absurd h hb
  · intro h
    exact Or.inl ⟨hPQ.mpr h, ha⟩

private theorem or_right_iff {P R Q : Prop} {a b : ℤ}
    (ha : ¬ a = b) (hb : a = b + 1) (hRQ : R ↔ Q) :
    (P ∧ a = b) ∨ (R ∧ a = b + 1) ↔ Q := by
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h ha
    · exact hRQ.mp h
  · intro h
    exact Or.inr ⟨hRQ.mpr h, hb⟩

private theorem or_false_iff {P R Q : Prop} {a b : ℤ}
    (ha : ¬ a = b) (hb : ¬ a = b + 1) (hQ : ¬ Q) :
    (P ∧ a = b) ∨ (R ∧ a = b + 1) ↔ Q := by
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact absurd h ha
    · exact absurd h hb
  · intro h
    exact absurd h hQ

/-- Above both normalization thresholds, raw degree-zero or degree-one allowance
matches normalized degree-zero allowance at the summed radius. -/
private theorem raw_allowed_iff_normalized_homAllowed
    (E G : IntervalEndpoints) (d e : ℤ) {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hE : E.normalizationThreshold < 2 * s)
    (hG : G.normalizationThreshold < 2 * s)
    (hType : (E.normalized hs hE).sameType (G.normalized hs hG) = true)
    (hDeg : E.effectiveDegree d = G.effectiveDegree e) :
    ((rawOutput E (ε + ε) (add_nonneg hε hε)).homAllowed G ∧
        d + degreeJump E (ε + ε) = e) ∨
      ((rawOutput E (ε + ε) (add_nonneg hε hε)).extOneAllowed G ∧
        d + degreeJump E (ε + ε) = e + 1) ↔
    (E.normalized (add_nonneg hs (add_nonneg hε hε)) (by nlinarith)).homAllowed
      (G.normalized hs hG) := by
  cases E with
  | icc a b hab =>
    cases G with
    | icc c g hcg =>
      have hde : d = e := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
        IntervalEndpoints.convolved, add_zero]
      apply or_left_iff hde (by omega)
      rw [homAllowed_icc_iff, homAllowed_icc_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    | ioo c g hcg =>
      have hde : d = e + 1 := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
        IntervalEndpoints.convolved, add_zero]
      apply or_right_iff (by omega) hde
      rw [extOneAllowed_icc_iff_closures_meet, homAllowed_icc_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    | _ => cases hType
  | ioo a b hab =>
    cases G with
    | icc c g hcg =>
      have hde : d + 1 = e := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      by_cases hjump : 2 * (ε + ε) < b - a
      · simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
          IntervalEndpoints.convolved, dite_eq_left hjump, ite_eq_left hjump,
          add_zero]
        apply or_false_iff (by omega) (by omega)
        rw [homAllowed_icc_iff]
        rintro ⟨h1, h2⟩
        linarith [hcg, hjump]
      · simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
          IntervalEndpoints.convolved, dite_eq_right hjump, ite_eq_right hjump]
        apply or_left_iff hde (by omega)
        rw [homAllowed_icc_iff, homAllowed_icc_iff]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    | ioo c g hcg =>
      have hde : d = e := by
        have h := by
          simpa [IntervalEndpoints.effectiveDegree,
            IntervalEndpoints.hasDegreeOneOutput] using hDeg
        omega
      by_cases hjump : 2 * (ε + ε) < b - a
      · simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
          IntervalEndpoints.convolved, dite_eq_left hjump, ite_eq_left hjump,
          add_zero]
        apply or_left_iff hde (by omega)
        rw [homAllowed_ioo_iff, homAllowed_icc_iff]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      · simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
          IntervalEndpoints.convolved, dite_eq_right hjump, ite_eq_right hjump]
        apply or_right_iff (by omega) (by omega)
        rw [extOneAllowed_icc_iff_closures_meet, homAllowed_icc_iff]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    | _ => cases hType
  | ico a b hab =>
    cases G with
    | ico c g hcg =>
      have hde : d = e := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
        IntervalEndpoints.convolved, add_zero]
      apply or_left_iff hde (by omega)
      rw [homAllowed_ico_iff, homAllowed_ico_iff]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    | _ => cases hType
  | ioc a b hab =>
    cases G with
    | ioc c g hcg =>
      have hde : d = e := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
        IntervalEndpoints.convolved, add_zero]
      apply or_left_iff hde (by omega)
      rw [homAllowed_ioc_iff, homAllowed_ioc_iff]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    | _ => cases hType
  | ici a =>
    cases G with
    | ici c =>
      have hde : d = e := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
        IntervalEndpoints.convolved, add_zero]
      apply or_left_iff hde (by omega)
      rw [homAllowed_ici_iff, homAllowed_ici_iff]
      constructor <;> intro h <;> linarith
    | _ => cases hType
  | iic b =>
    cases G with
    | iic g =>
      have hde : d = e := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
        IntervalEndpoints.convolved, add_zero]
      apply or_left_iff hde (by omega)
      rw [homAllowed_iic_iff, homAllowed_iic_iff]
      constructor <;> intro h <;> linarith
    | _ => cases hType
  | ioi a =>
    cases G with
    | ioi c =>
      have hde : d = e := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
        IntervalEndpoints.convolved, add_zero]
      apply or_left_iff hde (by omega)
      rw [homAllowed_ioi_iff, homAllowed_ioi_iff]
      constructor <;> intro h <;> linarith
    | _ => cases hType
  | iio b =>
    cases G with
    | iio g =>
      have hde : d = e := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
        IntervalEndpoints.convolved, add_zero]
      apply or_left_iff hde (by omega)
      rw [homAllowed_iio_iff, homAllowed_iio_iff]
      constructor <;> intro h <;> linarith
    | _ => cases hType
  | univ =>
    cases G with
    | univ =>
      have hde : d = e := by
        simpa [IntervalEndpoints.effectiveDegree,
          IntervalEndpoints.hasDegreeOneOutput] using hDeg
      simp only [rawOutput, degreeJump, IntervalEndpoints.normalized,
        IntervalEndpoints.convolved, add_zero]
      apply or_left_iff hde (by omega)
      exact iff_of_true homAllowed_univ_univ homAllowed_univ_univ
    | _ => cases hType

section Derived

variable {k : Type} [Field k]
  [HasDerivedCategory (realLine.Sheaf (ModuleCat k))]
  [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat k))]

local notation "Sh" => realLine.Sheaf (ModuleCat k)
local notation "D⁺" => Plus Sh
local notation "Single" => Plus.singleFunctor Sh
local notation "ISh[" hp "," J "]" => Functor.obj (extension k hp) (interval _ J)

attribute [local instance] hasExt_sheaf_realLine

variable {m n o : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ} {u : Fin o → ℝ}

omit [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat k))] in
private theorem exists_iso_rawOutput (hp : StrictMono p) (J : GradedInterval m)
    (E : IntervalEndpoints) (hJ : intervalSet p J.interval = E.support)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ L : FiniteInterval (2 * (bandBreakpoints p r).card + 1),
      intervalSet (sortedBreakpoints (bandBreakpoints p r)) L = (rawOutput E r hr).support ∧
      Nonempty ((T k r).obj (J.obj k hp) ≅
        (GradedInterval.mk L (J.degree + degreeJump E r)).obj k
          (strictMono_sortedBreakpoints (bandBreakpoints p r))) := by
  rcases J with ⟨J, d⟩
  cases E with
  | ioo a b hab =>
    let hq := strictMono_sortedBreakpoints (bandBreakpoints p r)
    have transport {L : FiniteInterval (2 * (bandBreakpoints p r).card + 1)} {j : ℤ}
        (e : (T k r).obj ((Single 0).obj ISh[hp,J]) ≅ (Single j).obj ISh[hq,L]) :
        (T k r).obj ((Single d).obj ISh[hp,J]) ≅ (Single (d + j)).obj ISh[hq,L] :=
      (T k r).mapIso (((Plus.singleFunctors Sh).shiftIso (-d) d 0 (by omega)).app _).symm ≪≫
        ((T k r).commShiftIso (-d)).app _ ≪≫ (shiftFunctor D⁺ (-d)).mapIso e ≪≫
        ((Plus.singleFunctors Sh).shiftIso (-d) (d + j) j (by omega)).app _
    by_cases h : 2 * r < b - a
    · obtain ⟨L, hL, ⟨e⟩⟩ :=
        exists_intervalSheaf_T_Ioo_below (k := k) hp J hr hab h hJ
      refine ⟨L, by simpa only [rawOutput, dite_eq_left h, IntervalEndpoints.support] using hL,
        ⟨?_⟩⟩
      change (T k r).obj ((Single d).obj ISh[hp,J]) ≅
        (Single (d + degreeJump (.ioo a b hab) r)).obj ISh[hq,L]
      simpa only [degreeJump, ite_eq_left h] using transport e
    · have ht : outSet1 r (intervalSet p J) = Set.Icc (b - r) (a + r) := by
        rw [hJ]
        exact outSet1_Ioo hr hab
      obtain ⟨L, hL⟩ := exists_intervalSet_outSet1 hp J hr
        (ht.symm ▸ Set.nonempty_Icc.mpr (by linarith))
      obtain ⟨e⟩ := nonempty_iso_T_interval_one (k := k) hp J hr hq L hL
      refine ⟨L, by
        simpa only [rawOutput, dite_eq_right h, IntervalEndpoints.support] using hL.trans ht,
        ⟨?_⟩⟩
      change (T k r).obj ((Single d).obj ISh[hp,J]) ≅
        (Single (d + degreeJump (.ioo a b hab) r)).obj ISh[hq,L]
      simpa only [degreeJump, ite_eq_right h] using transport e
  | _ =>
    all_goals simpa only [rawOutput, degreeJump, add_zero] using
      (exists_iso_convolved_endpoints k hp J d hr _ rfl hJ)

omit [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat k))] in
private theorem nonzero_factor (hp : StrictMono p) (hq : StrictMono q)
    (J : GradedInterval m) (K : GradedInterval n) (E F : IntervalEndpoints)
    (hJ : intervalSet p J.interval = E.support) (hK : intervalSet q K.interval = F.support)
    (f : J.obj k hp ⟶ K.obj k hq) (hf : f ≠ 0) :
    (0 ≤ J.degree - K.degree ∧ J.degree - K.degree ≤ 1) ∧
      (J.degree = K.degree → endpointClass E ≤ endpointClass F) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra! h
    exact hf (gradedInterval_hom_eq_zero_of_lt_degree k hp hq J K (by omega) f)
  · by_contra! h
    exact hf (gradedInterval_hom_eq_zero_of_two_le_degree_sub k hp hq J K (by omega) f)
  · intro h
    apply endpointClass_mono
    by_contra! hn
    let e := (singleHomExtLinearEquiv k ISh[hp,J.interval] ISh[hq,K.interval]
      J.degree K.degree 0 (by omega)).trans (Ext.linearEquiv₀ (R := k))
    have hz := E.hom_eq_zero_of_not_homAllowed k hp hq F hJ hK hn (e f)
    exact hf (e.injective (hz.trans e.map_zero.symm))


private theorem stable_crossBlock (hp : StrictMono p) (hq : StrictMono q) (hu : StrictMono u)
    (A : GradedInterval m) (B : GradedInterval n) (C : GradedInterval o)
    (E F G : IntervalEndpoints)
    (hA : intervalSet p A.interval = E.support) (hB : intervalSet q B.interval = F.support)
    (hC : intervalSet u C.interval = G.support)
    (hE : E.hasDegreeOneOutput = false) (hF : F.hasDegreeOneOutput = false)
    (hBdeg : A.degree = B.degree) (hCdeg : A.degree = C.degree)
    (hOuter : E.sameType G = true) (hMid : E.sameType F = false)
    {r : ℝ} (hr : 0 ≤ r)
    (f : (T k r).obj (A.obj k hp) ⟶ B.obj k hq)
    (g : (T k r).obj (B.obj k hq) ⟶ C.obj k hu) :
    (TComp k hr hr).inv.app (A.obj k hp) ≫ (T k r).map f ≫ g = 0 := by
  let d := A.degree
  let h₂ := add_nonneg hr hr
  obtain ⟨A', hA', ⟨eA⟩⟩ :=
    exists_iso_convolved_endpoints k hp A.interval d h₂ E hE hA
  obtain ⟨B', hB', ⟨iB⟩⟩ :=
    exists_iso_convolved_endpoints k hq B.interval d hr F hF hB
  let hp' := strictMono_sortedBreakpoints (bandBreakpoints p (r + r))
  let hq' := strictMono_sortedBreakpoints (bandBreakpoints q r)
  have hB_eq : (GradedInterval.mk B.interval d) = B := by
    cases B
    simp only [d] at hBdeg ⊢
    subst_vars
    rfl
  let eB : (T k r).obj (B.obj k hq) ≅ (Single d).obj ISh[hq',B'] := by
    rw [← hB_eq]
    exact iB
  let eC : C.obj k hu ≅ (Single d).obj ISh[hu,C.interval] :=
    eqToIso (congrArg (fun i => (Single i).obj ISh[hu,C.interval]) hCdeg.symm)
  let H := Plus.homologyFunctor Sh d
  let e := singleFunctorCompHomologyFunctorIsoPlus Sh d
  let a := H.mapIso eA ≪≫ e.app ISh[hp',A']
  let b := H.mapIso eB ≪≫ e.app ISh[hq',B']
  let c := H.mapIso eC ≪≫ e.app ISh[hu,C.interval]
  let f' := (TComp k hr hr).inv.app (A.obj k hp) ≫ (T k r).map f
  have hout : (E.convolved _ h₂).sameType G = true := by
    simpa only [IntervalEndpoints.sameType_convolved_left] using hOuter
  have hmid : (E.convolved _ h₂).sameType (F.convolved _ hr) = false := by
    simpa only [IntervalEndpoints.sameType_convolved_left,
      IntervalEndpoints.sameType_convolved_right] using hMid
  have hz := (E.convolved _ h₂).hom_comp_eq_zero_of_different_type k hp' hq' hu
    (F.convolved r hr) G hA' hB' hC hout hmid
    (a.inv ≫ H.map f' ≫ b.hom) (b.inv ≫ H.map g ≫ c.hom)
  have hmap : H.map (f' ≫ g) = 0 := by
    rw [H.map_comp]
    apply (cancel_epi a.inv).mp
    apply (cancel_mono c.hom).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, comp_zero, zero_comp] using hz
  rw [← Category.assoc]
  exact (homology_map_bijective_of_iso_single k eA eC).injective
    (hmap.trans (H.map_zero _ _).symm)

private theorem normalized_eq_convolved {E : IntervalEndpoints} (he : E.hasDegreeOneOutput = false)
    {s : ℝ} (hs : 0 ≤ s) (h : E.normalizationThreshold < 2 * s) :
    E.normalized hs h = E.convolved s hs := by
  cases E <;> first | rfl | cases he

/-- Between two occurrences with the same effective degree and normalized endpoint type,
an individual original band composite through an occurrence outside that block vanishes. -/
theorem bandComposite_eq_zero_of_ne_normalized_block
    (hp : StrictMono p) (hq : StrictMono q) (hu : StrictMono u)
    (A : GradedInterval m) (B : GradedInterval n) (C : GradedInterval o)
    (E F G : IntervalEndpoints)
    (hA : intervalSet p A.interval = E.support) (hB : intervalSet q B.interval = F.support)
    (hC : intervalSet u C.interval = G.support)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hE : E.normalizationThreshold < 2 * s) (hF : F.normalizationThreshold < 2 * s)
    (hG : G.normalizationThreshold < 2 * s)
    (hOuterDegree : E.effectiveDegree A.degree = G.effectiveDegree C.degree)
    (hOuterType : (E.normalized hs hE).sameType (G.normalized hs hG) = true)
    (hMid : E.effectiveDegree A.degree ≠ F.effectiveDegree B.degree ∨
      (E.normalized hs hE).sameType (F.normalized hs hF) = false)
    (f : (T k r).obj (A.obj k hp) ⟶ B.obj k hq)
    (g : (T k r).obj (B.obj k hq) ⟶ C.obj k hu) :
    (TComp k hr hr).inv.app (A.obj k hp) ≫ (T k r).map f ≫ g = 0 := by
  by_contra h
  have hf : f ≠ 0 := fun hz => h (by simp [hz])
  have hg : g ≠ 0 := fun hz => h (by simp [hz])
  obtain ⟨A', hA', ⟨eA⟩⟩ := exists_iso_rawOutput (k := k) hp A E hA hr
  obtain ⟨B', hB', ⟨eB⟩⟩ := exists_iso_rawOutput (k := k) hq B F hB hr
  let hp' := strictMono_sortedBreakpoints (bandBreakpoints p r)
  let hq' := strictMono_sortedBreakpoints (bandBreakpoints q r)
  have hf' : eA.inv ≫ f ≠ 0 := fun hz =>
    hf ((cancel_epi eA.inv).mp (hz.trans (comp_zero : eA.inv ≫ 0 = 0).symm))
  have hg' : eB.inv ≫ g ≠ 0 := fun hz =>
    hg ((cancel_epi eB.inv).mp (hz.trans (comp_zero : eB.inv ≫ 0 = 0).symm))
  obtain ⟨hfg, hfc⟩ := nonzero_factor hp' hq ⟨A', A.degree + degreeJump E r⟩ B
    (rawOutput E r hr) F hA' hB (eA.inv ≫ f) hf'
  obtain ⟨hgg, hgc⟩ := nonzero_factor hq' hu ⟨B', B.degree + degreeJump F r⟩ C
    (rawOutput F r hr) G hB' hC (eB.inv ≫ g) hg'
  rw [endpointClass_rawOutput] at hfc hgc
  have hOuterClass := endpointClass_eq_of_sameType hOuterType
  rw [endpointClass_normalized, endpointClass_normalized] at hOuterClass
  obtain ⟨hMidClass, hMidDegree⟩ := class_and_degree_of_two_factors
    (endpointClass E) (endpointClass F) (endpointClass G)
    (endpointClass_le E) (endpointClass_le F)
    A.degree B.degree C.degree (degreeJump E r) (degreeJump F r)
    (degreeJump_cases E r) (degreeJump_cases F r) hOuterClass
    (by simpa only [effectiveDegree_eq] using hOuterDegree) hfg hgg hfc hgc
  have hMidDegree' : E.effectiveDegree A.degree = F.effectiveDegree B.degree := by
    simpa only [effectiveDegree_eq] using hMidDegree
  have hMidType := hMid.resolve_left (not_not_intro hMidDegree')
  by_cases hcentral : normalizedClass (endpointClass E) = 2
  · have he : endpointClass (E.normalized hs hE) = 2 := by
      rw [endpointClass_normalized, hcentral]
    have hb : endpointClass (F.normalized hs hF) = 2 := by
      rw [endpointClass_normalized, ← hMidClass, hcentral]
    cases (sameType_of_closedClass he hb).symm.trans hMidType
  · have hnotcentral {e : ℕ} (hle : e ≤ 2) (hn : normalizedClass e ≠ 2) : e = 1 := by
      interval_cases e <;> simp_all [normalizedClass]
    have he := hnotcentral (endpointClass_le E) hcentral
    have hb := hnotcentral (endpointClass_le F) (hMidClass ▸ hcentral)
    have hc := hnotcentral (endpointClass_le G) (hOuterClass ▸ hcentral)
    have hE' := stable_of_nonzero_class (show endpointClass E ≠ 0 by simp [he])
    have hF' := stable_of_nonzero_class (show endpointClass F ≠ 0 by simp [hb])
    have hG' := stable_of_nonzero_class (show endpointClass G ≠ 0 by simp [hc])
    have hBd : A.degree = B.degree := by
      simpa [effectiveShift, he, hb] using hMidDegree
    have hCd : A.degree = C.degree := by
      simpa [effectiveDegree_eq, effectiveShift, he, hc] using hOuterDegree
    rw [normalized_eq_convolved hE', normalized_eq_convolved hG',
      IntervalEndpoints.sameType_convolved_left, IntervalEndpoints.sameType_convolved_right]
      at hOuterType
    rw [normalized_eq_convolved hE', normalized_eq_convolved hF',
      IntervalEndpoints.sameType_convolved_left, IntervalEndpoints.sameType_convolved_right]
      at hMidType
    exact h (stable_crossBlock hp hq hu A B C E F G hA hB hC hE' hF' hBd hCd
      hOuterType hMidType hr f g)


section Compare

/-- Apply a common convolution to a map of radius `a`, using the band composition
isomorphisms to put the two convolution radii in the required order. -/
def convolveRadiusMap {a s : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    {X Y : D⁺} (f : (T k a).obj X ⟶ Y) : (T k a).obj ((T k s).obj X) ⟶ (T k s).obj Y :=
  (TComp k hs ha).hom.app X ≫ (TCompOfEq k ha hs (add_comm a s)).inv.app X ≫ (T k s).map f

/-- The forward map of the convolved witness is the common convolution of its radius map. -/
theorem Witness.convolve_hom_eq_convolveRadiusMap {a s : ℝ} (hs : 0 ≤ s) {ha : 0 ≤ a}
    {X Y : D⁺} (w : Witness k ha X Y) :
    (w.convolve hs).hom = convolveRadiusMap hs ha w.hom := by
  change (TComp k hs ha).hom.app X ≫
    ((TCompOfEq k ha hs (add_comm a s)).inv.app X ≫ (T k s).map w.hom ≫ 𝟙 _) = _
  exact congrArg (fun g =>
    (TComp k hs ha).hom.app X ≫ (TCompOfEq k ha hs (add_comm a s)).inv.app X ≫ g)
    (Category.comp_id ((T k s).map w.hom))

private def radiusComp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = c)
    {X Y Z : D⁺} (f : (T k a).obj X ⟶ Y) (g : (T k b).obj Y ⟶ Z) : (T k c).obj X ⟶ Z :=
  (TCompOfEq k ha hb h).inv.app X ≫ (T k b).map f ≫ g

private theorem radiusComp_assoc {a b c d e r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : a + b = d) (he : b + c = e) (hr : d + c = r) {W X Y Z : D⁺}
    (f : (T k a).obj W ⟶ X) (g : (T k b).obj X ⟶ Y) (l : (T k c).obj Y ⟶ Z) :
    radiusComp (hd ▸ add_nonneg ha hb) hc hr (radiusComp ha hb hd f g) l =
      radiusComp ha (he ▸ add_nonneg hb hc) (by rw [← hr, ← hd, ← he, add_assoc])
        f (radiusComp hb hc he g l) := by
  subst d
  subst e
  subst r
  have h := NatTrans.congr_app (TComp_assoc_hom k ha hb hc) W
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, Functor.comp_obj] at h
  simp only [radiusComp, TCompOfEq_rfl, Functor.map_comp, Category.assoc]
  have hn : (T k (b + c)).map f ≫ (TComp k hb hc).inv.app X =
      (TComp k hb hc).inv.app ((T k a).obj W) ≫ (T k c).map ((T k b).map f) :=
    (TComp k hb hc).inv.naturality f
  have hn' := congrArg (fun m => m ≫ (T k c).map g ≫ l) hn
  simp only [Category.assoc] at hn'
  erw [hn']
  let μ := (T k c).map ((TComp k ha hb).hom.app W) ≫
    (TComp k (add_nonneg ha hb) hc).hom.app W
  apply (cancel_epi μ).mp
  have hμ : μ = (TComp k hb hc).hom.app ((T k a).obj W) ≫
      (TCompOfEq k ha (add_nonneg hb hc) (add_assoc a b c).symm).hom.app W := h
  conv_rhs => rw [hμ]
  simp only [μ, Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc]

private theorem convolveRadiusMap_comp_id {a s : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    {X Y : D⁺} (f : (T k a).obj X ⟶ Y) :
    radiusComp hs ha rfl (𝟙 ((T k s).obj X)) (convolveRadiusMap hs ha f) =
      radiusComp ha hs (add_comm a s) f (𝟙 ((T k s).obj Y)) := by
  simp only [radiusComp, convolveRadiusMap, TCompOfEq_rfl, Category.comp_id]
  rw [(T k a).map_id]
  let U := (T k a).obj ((T k s).obj X)
  let μ : U ≅ (T k (s + a)).obj X := (TComp k hs ha).app X
  let f' := (TCompOfEq k ha hs (add_comm a s)).inv.app X ≫ (T k s).map f
  change μ.inv ≫ 𝟙 U ≫ μ.hom ≫ f' = f'
  exact (congrArg (μ.inv ≫ ·) (Category.id_comp (μ.hom ≫ f'))).trans
    (Iso.inv_hom_id_assoc μ f')

/-- Common convolution preserves the composition of two individual radius maps. -/
theorem convolveRadiusMap_comp {a b s : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {X Y Z : D⁺} (f : (T k a).obj X ⟶ Y) (g : (T k b).obj Y ⟶ Z) :
    convolveRadiusMap hs (add_nonneg ha hb) ((TComp k ha hb).inv.app X ≫ (T k b).map f ≫ g) =
      (TComp k ha hb).inv.app ((T k s).obj X) ≫ (T k b).map (convolveRadiusMap hs ha f) ≫
        convolveRadiusMap hs hb g := by
  let hab := add_nonneg ha hb
  let e : s + a + b = s + (a + b) := add_assoc s a b
  let e' : a + (s + b) = s + (a + b) := by ring
  let e'' : (a + b) + s = s + (a + b) := add_comm (a + b) s
  let iX := 𝟙 ((T k s).obj X)
  let iY := 𝟙 ((T k s).obj Y)
  let iZ := 𝟙 ((T k s).obj Z)
  let f' := convolveRadiusMap hs ha f
  let g' := convolveRadiusMap hs hb g
  have h :
      radiusComp hs hab rfl iX (radiusComp ha hb rfl f' g') =
        radiusComp hs hab rfl iX (convolveRadiusMap hs hab (radiusComp ha hb rfl f g)) := by
    calc
      _ = radiusComp (add_nonneg hs ha) hb e (radiusComp hs ha rfl iX f') g' :=
        (radiusComp_assoc hs ha hb rfl rfl e iX f' g').symm
      _ = radiusComp (add_nonneg hs ha) hb e
          (radiusComp ha hs (add_comm a s) f iY) g' :=
        congrArg (fun m => radiusComp (add_nonneg hs ha) hb e m g')
          (convolveRadiusMap_comp_id hs ha f)
      _ = radiusComp ha (add_nonneg hs hb) e' f (radiusComp hs hb rfl iY g') :=
        radiusComp_assoc ha hs hb (add_comm a s) rfl e f iY g'
      _ = radiusComp ha (add_nonneg hs hb) e' f (radiusComp hb hs (add_comm b s) g iZ) :=
        congrArg (radiusComp ha (add_nonneg hs hb) e' f) (convolveRadiusMap_comp_id hs hb g)
      _ = radiusComp hab hs e'' (radiusComp ha hb rfl f g) iZ :=
        (radiusComp_assoc ha hb hs rfl (add_comm b s) e'' f g iZ).symm
      _ = _ := (convolveRadiusMap_comp_id hs hab (radiusComp ha hb rfl f g)).symm
  simp only [radiusComp, TCompOfEq_rfl, iX, (T k (a + b)).map_id] at h
  have h' := (cancel_epi ((TComp k hs hab).inv.app X)).mp h
  exact (Category.id_comp _).symm.trans (h'.symm.trans (Category.id_comp _))

end Compare

end Derived

end TDA.Sheaf.BandConvolution
