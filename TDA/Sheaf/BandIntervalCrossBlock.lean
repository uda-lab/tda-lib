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

private theorem endpointClass_eq_zero_iff_ioo (E : IntervalEndpoints) :
    endpointClass E = 0 ↔ ∃ a b hab, E = .ioo a b hab := by
  cases E with
  | ioo a b hab =>
    constructor
    · intro _
      exact ⟨a, b, hab, rfl⟩
    · intro _
      rfl
  | icc _ _ _ => simp [endpointClass]
  | ico _ _ _ => simp [endpointClass]
  | ioc _ _ _ => simp [endpointClass]
  | ici _ => simp [endpointClass]
  | iic _ => simp [endpointClass]
  | ioi _ => simp [endpointClass]
  | iio _ => simp [endpointClass]
  | univ => simp [endpointClass]

private theorem endpointClass_eq_two_iff_icc (E : IntervalEndpoints) :
    endpointClass E = 2 ↔ ∃ a b hab, E = .icc a b hab := by
  cases E with
  | icc a b hab =>
    constructor
    · intro _
      exact ⟨a, b, hab, rfl⟩
    · intro _
      rfl
  | ioo _ _ _ => simp [endpointClass]
  | ico _ _ _ => simp [endpointClass]
  | ioc _ _ _ => simp [endpointClass]
  | ici _ => simp [endpointClass]
  | iic _ => simp [endpointClass]
  | ioi _ => simp [endpointClass]
  | iio _ => simp [endpointClass]
  | univ => simp [endpointClass]

private theorem rawDegree_gap_zero_cases
    (E G : IntervalEndpoints) {r s : ℝ} {d' e' : ℤ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hE : E.normalizationThreshold < 2 * s)
    (hG : G.normalizationThreshold < 2 * s)
    (hType : (E.normalized hs hE).sameType (G.normalized hs hG) = true)
    (hDeg : E.effectiveDegree d' = G.effectiveDegree e')
    (hGap : d' + degreeJump E r = e') :
    (endpointClass (rawOutput E r hr) = 0 ∧ endpointClass G = 0) ∨
      (endpointClass (rawOutput E r hr) ≠ 0 ∧ endpointClass G ≠ 0) := by
  have hclass : normalizedClass (endpointClass E) = normalizedClass (endpointClass G) := by
    rw [← endpointClass_normalized E hs hE, ← endpointClass_normalized G hs hG]
    exact endpointClass_eq_of_sameType hType
  have hdegree : d' + effectiveShift (endpointClass E) =
      e' + effectiveShift (endpointClass G) := by
    simpa only [effectiveDegree_eq] using hDeg
  have hraw := endpointClass_rawOutput E r hr
  by_cases hEz : endpointClass E = 0
  · by_cases hGz : endpointClass G = 0
    · have hdegree' : d' + 1 = e' + 1 := by
        simpa [effectiveShift, hEz, hGz] using hdegree
      have hjump : degreeJump E r = 0 := by omega
      simp only [hraw, hjump]
      exact Or.inl ⟨by simpa [hEz], hGz⟩
    · have hGtwo : endpointClass G = 2 := by
        simpa [normalizedClass, hEz, hGz] using hclass.symm
      have hdegree' : d' + 1 = e' := by
        simpa [effectiveShift, hEz, hGz] using hdegree
      have hjump : degreeJump E r = 1 := by omega
      simp only [hraw, hjump]
      exact Or.inr ⟨by norm_num, by simpa [hGz]⟩
  · by_cases hGz : endpointClass G = 0
    · have hEtwo : endpointClass E = 2 := by
        simpa [normalizedClass, hEz, hGz] using hclass
      have hdegree' : d' = e' + 1 := by
        simpa [effectiveShift, hEz, hGz] using hdegree
      rcases degreeJump_cases E r with hjump | ⟨hjump, hEzero⟩
      · omega
      · exact (hEz hEzero).elim
    · have hdegree' : d' = e' := by
        simpa [effectiveShift, hEz, hGz] using hdegree
      have hjump : degreeJump E r = 0 := by omega
      simp only [hraw, hjump]
      exact Or.inr ⟨by simpa [hEz], hGz⟩

private theorem rawDegree_gap_one_cases
    (E G : IntervalEndpoints) {r s : ℝ} {d' e' : ℤ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hE : E.normalizationThreshold < 2 * s)
    (hG : G.normalizationThreshold < 2 * s)
    (hType : (E.normalized hs hE).sameType (G.normalized hs hG) = true)
    (hDeg : E.effectiveDegree d' = G.effectiveDegree e')
    (hGap : d' + degreeJump E r = e' + 1) :
    endpointClass (rawOutput E r hr) = 2 ∧ endpointClass G = 0 := by
  have hclass : normalizedClass (endpointClass E) = normalizedClass (endpointClass G) := by
    rw [← endpointClass_normalized E hs hE, ← endpointClass_normalized G hs hG]
    exact endpointClass_eq_of_sameType hType
  have hdegree : d' + effectiveShift (endpointClass E) =
      e' + effectiveShift (endpointClass G) := by
    simpa only [effectiveDegree_eq] using hDeg
  have hraw := endpointClass_rawOutput E r hr
  by_cases hEz : endpointClass E = 0
  · by_cases hGz : endpointClass G = 0
    · have hdegree' : d' + 1 = e' + 1 := by
        simpa [effectiveShift, hEz, hGz] using hdegree
      have hjump : degreeJump E r = 1 := by omega
      simp only [hraw, hjump]
      exact ⟨by norm_num, hGz⟩
    · have hGtwo : endpointClass G = 2 := by
        simpa [normalizedClass, hEz, hGz] using hclass.symm
      have hdegree' : d' + 1 = e' := by
        simpa [effectiveShift, hEz, hGz] using hdegree
      rcases degreeJump_cases E r with hjump | ⟨hjump, hEzero⟩
      · omega
      · omega
  · by_cases hGz : endpointClass G = 0
    · have hEtwo : endpointClass E = 2 := by
        simpa [normalizedClass, hEz, hGz] using hclass
      have hdegree' : d' = e' + 1 := by
        simpa [effectiveShift, hEz, hGz] using hdegree
      have hjump : degreeJump E r = 0 := by omega
      simp only [hraw, hjump]
      exact ⟨by simpa [hEtwo], hGz⟩
    · have hdegree' : d' = e' := by
        simpa [effectiveShift, hEz, hGz] using hdegree
      rcases degreeJump_cases E r with hjump | ⟨hjump, hEzero⟩
      · omega
      · exact (hEz hEzero).elim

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

private def extLinearCongr (i : ℕ) {A A' B B' : Sh}
    (a : A ≅ A') (b : B ≅ B') : Ext A B i ≃ₗ[k] Ext A' B' i :=
  ((((linearExtFunctor k (C := Sh) i).mapIso a.op.symm).app B) ≪≫
    (linearExtFunctorObj k A' i).mapIso b).toLinearEquiv

private theorem finiteDimensional_gradedInterval_hom_adjacent
    (hp : StrictMono p) (hq : StrictMono q)
    (J : GradedInterval m) (K : GradedInterval n)
    (hdeg : J.degree = K.degree + 1) :
    FiniteDimensional k (J.obj k hp ⟶ K.obj k hq) := by
  let B := breakpoints p ∪ breakpoints q
  let hs := strictMono_sortedBreakpoints B
  have hps : breakpoints p ⊆ breakpoints (sortedBreakpoints B) := by
    rw [breakpoints_sortedBreakpoints]
    exact Finset.subset_union_left
  have hqs : breakpoints q ⊆ breakpoints (sortedBreakpoints B) := by
    rw [breakpoints_sortedBreakpoints]
    exact Finset.subset_union_right
  let J' := refineInterval hp hs hps J.interval
  let K' := refineInterval hq hs hqs K.interval
  obtain ⟨eJ⟩ := nonempty_iso_intervalSheaf_of_intervalSet_eq k hp hs
    (intervalSet_refineInterval hp hs hps J.interval).symm
  obtain ⟨eK⟩ := nonempty_iso_intervalSheaf_of_intervalSet_eq k hq hs
    (intervalSet_refineInterval hq hs hqs K.interval).symm
  let e := (singleHomExtLinearEquiv k ISh[hp,J.interval] ISh[hq,K.interval]
      J.degree K.degree 1 (by omega)).trans
    ((extLinearCongr 1 eJ eK).trans (intervalExtOneEquiv k hs J' K').symm)
  letI : FiniteDimensional k
      ((intervalExtArrows J' K' → k) ⧸
        LinearMap.range (intervalExtDifferential k J' K')) := inferInstance
  exact e.symm.finiteDimensional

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

/-- A functor preserves every nonzero map when the source Hom space has rank one
and it preserves one nonzero map in that space. -/
theorem rankOne_map_ne_zero {k C D : Type*} [Field k] [Category C]
    [Preadditive C] [Linear k C] [Category D] [HasZeroMorphisms D] (F : C ⥤ D)
    {X Y : C} (hr : Module.finrank k (X ⟶ Y) = 1)
    {g f : X ⟶ Y} (hg : F.map g ≠ 0) (hf : f ≠ 0) : F.map f ≠ 0 := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp hr g
  have hcomp : (c • 𝟙 X) ≫ f = g := by
    simpa only [Linear.smul_comp, Category.id_comp] using hc
  intro h
  apply hg
  rw [← hcomp, F.map_comp, h, comp_zero]

private theorem nonzero_forward {X Y : Plus (realLine.Sheaf (ModuleCat k))}
    {r : ℝ} {hr : 0 ≤ r} (w : Witness k hr X Y)
    (hy : distance Y 0 = ⊤) : w.hom ≠ 0 := by
  intro h
  have hz : (aug k (add_nonneg hr hr)).app Y = 0 := by
    simpa only [h, comp_zero] using w.inv_hom.symm
  obtain ⟨v⟩ := (nonempty_witness_zero_iff (hε := hr)).mpr hz
  exact (distance_eq_top_iff.mp hy ⟨r, hr⟩).false v

/-- Convolution by a band keeps the forward map of a witness nonzero when its
target has infinite distance from zero. -/
theorem map_forward_ne_zero {X Y : Plus (realLine.Sheaf (ModuleCat k))}
    {r s : ℝ} {hr : 0 ≤ r} (hs : 0 ≤ s) (w : Witness k hr X Y)
    (hy : distance ((T k s).obj Y) 0 = ⊤) : (T k s).map w.hom ≠ 0 := by
  intro h
  apply nonzero_forward (w.convolve hs) hy
  exact (w.convolve_hom_eq_convolveRadiusMap hs).trans (by
    simp only [convolveRadiusMap, h, comp_zero])

private theorem open_preimage_radius {a b c e : ℝ} (hab : a ≤ b) (hce : c < e)
    (hae : a ≤ e) (hcb : c ≤ b) :
    ∃ r : ℝ, 0 ≤ r ∧ b - r < a + r ∧ (a + r) - (b - r) ≤ 2 * r ∧
      max |(b - r) - c| |(a + r) - e| ≤ r := by
  let r := 1 + max (b-a) (max (b-c) (e-a))
  have h₁ : b-a < r := by
    dsimp [r]
    linarith [le_max_left (b-a) (max (b-c) (e-a))]
  have h₂ : b-c < r := by
    dsimp [r]
    linarith [(le_max_left (b-c) (e-a)).trans (le_max_right (b-a) _)]
  have h₃ : e-a < r := by
    dsimp [r]
    linarith [(le_max_right (b-c) (e-a)).trans (le_max_right (b-a) _)]
  exact ⟨r, by linarith, by linarith, by linarith,
    max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)⟩

private theorem present_open {l u : ℝ} (h : l < u) :
    ∃ (p : Fin 2 → ℝ) (_ : StrictMono p) (J : FiniteInterval (2 * 2 + 1)),
      intervalSet p J = Set.Ioo l u := by
  let p : Fin 2 → ℝ := ![l, u]
  have hp : StrictMono p := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    exact h
  let J : FiniteInterval (2 * 2 + 1) := ⟨2, 3, by decide, by decide⟩
  exact ⟨p, hp, J, intervalSet_eq_Ioo hp (i := 0) (j := 1) rfl rfl⟩

/-- A nonzero adjacent Ext¹ map from a closed interval to an open interval
survives convolution once the target reaches its closed normalization. -/
theorem map_icc_ioo_ne_zero {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : StrictMono p) (hq : StrictMono q)
    (J : FiniteInterval (2 * m + 1)) (K : FiniteInterval (2 * n + 1))
    {a b c e s : ℝ} (hab : a ≤ b) (hce : c < e) (hae : a ≤ e) (hcb : c ≤ b)
    (hJ : intervalSet p J = Set.Icc a b) (hK : intervalSet q K = Set.Ioo c e)
    (hs : 0 ≤ s) (hjump : e-c < 2*s) (d : ℤ)
    (f : (GradedInterval.mk J (d+1)).obj k hp ⟶ (GradedInterval.mk K d).obj k hq)
    (hf : f ≠ 0) : (T k s).map f ≠ 0 := by
  classical
  obtain ⟨r, hr, hlen, _, hcost⟩ := open_preimage_radius hab hce hae hcb
  obtain ⟨v, hv, U, hU⟩ := present_open hlen
  let Y := (GradedInterval.mk K d).obj k hq
  let V := (GradedInterval.mk U d).obj k hv
  have hout : intervalSet p J = outSet1 r (intervalSet v U) := by
    rw [hJ, hU, outSet1_Ioo hr hlen, add_sub_cancel_right, sub_add_cancel]
  obtain ⟨i⟩ := nonempty_iso_T_interval_one (k := k) hv U hr hp J hout
  let j : (T k r).obj V ≅ (GradedInterval.mk J (d+1)).obj k hp :=
    (T k r).mapIso (((Plus.singleFunctors Sh).shiftIso (-d) d 0 (by omega)).app _).symm ≪≫
      ((T k r).commShiftIso (-d)).app _ ≪≫
      (shiftFunctor (Plus Sh) (-d)).mapIso i ≪≫
      ((Plus.singleFunctors Sh).shiftIso (-d) (d+1) 1 (by omega)).app _
  let E := IntervalEndpoints.ioo (b-r) (a+r) hlen
  let G := IntervalEndpoints.ioo c e hce
  have hw : Nonempty (Witness k hr V Y) := by
    apply (E.nonempty_witness_iff_totalPairCost_le k hv hq
      ⟨U,d⟩ ⟨K,d⟩ G hU hK hr).mpr
    rw [← E.distance_eq_totalPairCost k hv hq ⟨U,d⟩ ⟨K,d⟩ G hU hK,
      distance_interval_Ioo_Ioo k hv hq U K d hlen hce hU hK]
    exact ENNReal.ofReal_le_ofReal hcost
  obtain ⟨w⟩ := hw
  obtain ⟨L, hL, ⟨iY⟩⟩ := G.exists_iso_normalized k hq ⟨K,d⟩ hK hs hjump
  have hY : distance ((T k s).obj Y) 0 = ⊤ :=
    (distance_congr iY (Iso.refl _)).trans (distance_interval_Icc_zero k _
      ⟨L, G.effectiveDegree d⟩ (show e-s ≤ c+s by linarith) hL)
  have hwne := map_forward_ne_zero hs w hY
  let g := j.inv ≫ w.hom
  have hg : (T k s).map g ≠ 0 := by
    dsimp only [g]
    rw [Functor.map_comp]
    exact fun hz => hwne ((Preadditive.IsIso.comp_left_eq_zero _ _).mp hz)
  have hallow := (extOneAllowed_icc_iff_closures_meet hab hce).mpr ⟨hae, hcb⟩
  have hdim := (IntervalEndpoints.icc a b hab).finrank_gradedInterval_hom_adjacent
    (k := k) G hp hq ⟨J,d+1⟩ ⟨K,d⟩ rfl hJ hK
  exact rankOne_map_ne_zero (k := k) (T k s) (hdim.trans (if_pos hallow)) hg hf

/-- A nonzero same-degree Hom map between nested open intervals survives convolution
after the target reaches its closed normalization. -/
theorem map_ioo_ioo_ne_zero {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : StrictMono p) (hq : StrictMono q)
    (J : FiniteInterval (2 * m + 1)) (K : FiniteInterval (2 * n + 1))
    {a b c e s : ℝ} (hab : a < b) (hce : c < e) (hca : c ≤ a) (hbe : b ≤ e)
    (hJ : intervalSet p J = Set.Ioo a b) (hK : intervalSet q K = Set.Ioo c e)
    (hs : 0 ≤ s) (hjump : e-c < 2*s) (d : ℤ)
    (f : (GradedInterval.mk J d).obj k hp ⟶ (GradedInterval.mk K d).obj k hq)
    (hf : f ≠ 0) : (T k s).map f ≠ 0 := by
  classical
  let t := 1 + max (a-c) (e-b)
  have ht : 0 ≤ t := by
    dsimp [t]
    linarith [le_max_left (a-c) (e-b)]
  have hlen : a-t < b+t := by
    linarith [hab]
  have hcost : max |(a-t)-c| |(b+t)-e| ≤ t := by
    apply max_le
    · rw [abs_le]
      constructor <;> dsimp [t] <;> nlinarith [le_max_left (a-c) (e-b)]
    · rw [abs_le]
      constructor <;> dsimp [t] <;> nlinarith [le_max_right (a-c) (e-b)]
  obtain ⟨v, hv, U, hU⟩ := present_open hlen
  let Y := (GradedInterval.mk K d).obj k hq
  let V := (GradedInterval.mk U d).obj k hv
  have hout : intervalSet p J = outSet0 t (intervalSet v U) := by
    rw [hJ, hU, outSet0_Ioo ht hlen, sub_add_cancel, add_sub_cancel_right]
  obtain ⟨i⟩ := nonempty_iso_T_interval_zero (k := k) hv U ht hp J hout
  let j : (T k t).obj V ≅ (GradedInterval.mk J d).obj k hp :=
    (T k t).mapIso (((Plus.singleFunctors Sh).shiftIso (-d) d 0 (by omega)).app _).symm ≪≫
      ((T k t).commShiftIso (-d)).app _ ≪≫
      (shiftFunctor (Plus Sh) (-d)).mapIso i ≪≫
      ((Plus.singleFunctors Sh).shiftIso (-d) d 0 (by omega)).app _
  let E := IntervalEndpoints.ioo (a-t) (b+t) hlen
  let G := IntervalEndpoints.ioo c e hce
  have hw : Nonempty (Witness k ht V Y) := by
    apply (E.nonempty_witness_iff_totalPairCost_le k hv hq
      ⟨U,d⟩ ⟨K,d⟩ G hU hK ht).mpr
    rw [← E.distance_eq_totalPairCost k hv hq ⟨U,d⟩ ⟨K,d⟩ G hU hK,
      distance_interval_Ioo_Ioo k hv hq U K d hlen hce hU hK]
    exact ENNReal.ofReal_le_ofReal hcost
  obtain ⟨w⟩ := hw
  obtain ⟨L, hL, ⟨iY⟩⟩ := G.exists_iso_normalized k hq ⟨K,d⟩ hK hs hjump
  have hY : distance ((T k s).obj Y) 0 = ⊤ :=
    (distance_congr iY (Iso.refl _)).trans (distance_interval_Icc_zero k _
      ⟨L, G.effectiveDegree d⟩ (show e-s ≤ c+s by linarith) hL)
  have hwne := map_forward_ne_zero hs w hY
  let g := j.inv ≫ w.hom
  have hg : (T k s).map g ≠ 0 := by
    dsimp only [g]
    rw [Functor.map_comp]
    exact fun hz => hwne ((Preadditive.IsIso.comp_left_eq_zero _ _).mp hz)
  have hallow := (homAllowed_ioo_iff hab hce).mpr ⟨hca, hbe⟩
  have hdim := (IntervalEndpoints.ioo a b hab).finrank_gradedInterval_hom_same_degree
    (k := k) G hp hq ⟨J,d⟩ ⟨K,d⟩ rfl hJ hK
  exact rankOne_map_ne_zero (k := k) (T k s) (hdim.trans (if_pos hallow)) hg hf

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

/-! ### Stable degree zero -/

/-- Point of the convolved support lying over `y` at distance at most the radius. -/
private def bandPreimage (E : IntervalEndpoints) (r y : ℝ) : ℝ :=
  match E with
  | .ico _ _ _ | .iio _ => y - r
  | .ioc _ _ _ | .ioi _ => y + r
  | .icc _ _ _ | .ioo _ _ _ | .ici _ | .iic _ | .univ => y

private theorem dist_y_bandPreimage (E : IntervalEndpoints) {r y : ℝ} (hr : 0 ≤ r) :
    dist y (bandPreimage E r y) ≤ r := by
  cases E <;> simp only [bandPreimage, Real.dist_eq]
  case ico | iio =>
    rw [show y - (y - r) = r by ring, abs_of_nonneg hr]
  case ioc | ioi =>
    rw [show y - (y + r) = -r by ring, abs_neg, abs_of_nonneg hr]
  all_goals
    rw [sub_self, abs_zero]
    exact hr

private theorem mem_source_convolved_bandPreimage (E : IntervalEndpoints) {r y : ℝ}
    (hr : 0 ≤ r) (hE : E.hasDegreeOneOutput = false) (hy : y ∈ E.support) :
    bandPreimage E r y ∈ (E.convolved r hr).support := by
  cases E with
  | ioo _ _ _ => cases hE
  | icc _ _ _ =>
    simp only [bandPreimage, IntervalEndpoints.convolved, IntervalEndpoints.support] at hy ⊢
    rcases hy with ⟨hy1, hy2⟩
    exact ⟨by linarith, by linarith⟩
  | ico _ _ _ =>
    simp only [bandPreimage, IntervalEndpoints.convolved, IntervalEndpoints.support] at hy ⊢
    rcases hy with ⟨hy1, hy2⟩
    exact ⟨by linarith, by linarith⟩
  | ioc _ _ _ =>
    simp only [bandPreimage, IntervalEndpoints.convolved, IntervalEndpoints.support] at hy ⊢
    rcases hy with ⟨hy1, hy2⟩
    exact ⟨by linarith, by linarith⟩
  | ici a =>
    change a ≤ y at hy
    change a - r ≤ y
    exact (sub_le_self a hr).trans hy
  | iic b =>
    change y ≤ b at hy
    change y ≤ b + r
    exact le_trans hy (le_add_of_nonneg_right hr)
  | ioi a =>
    change a < y at hy
    change a + r < y + r
    simpa only [add_comm] using add_lt_add_right hy r
  | iio b =>
    change y < b at hy
    change y - r < b - r
    exact sub_lt_sub_right hy r
  | univ =>
    simp only [bandPreimage, IntervalEndpoints.convolved, IntervalEndpoints.support]
    trivial

private theorem exists_stable_band_window (E F : IntervalEndpoints) {r : ℝ} (hr : 0 ≤ r)
    (hE : E.hasDegreeOneOutput = false) (h : E.homAllowed F) :
    ∃ (U : TopologicalSpace.Opens realLine) (_ : (U : Set ℝ).OrdConnected)
      (_ : U ≤ (E.convolved r hr).openWindow) (y : ℝ) (_ : y ∈ E.support ∩ F.support),
      y ∈ bandOpen r U := by
  obtain ⟨y, hy⟩ := h.1
  let x := bandPreimage E r y
  have hxE : x ∈ (E.convolved r hr).openWindow :=
    (E.convolved r hr).mem_openWindow (mem_source_convolved_bandPreimage E hr hE hy.1)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (E.convolved r hr).openWindow.isOpen x hxE
  let U : TopologicalSpace.Opens realLine := ⟨Set.Ioo (x - δ / 2) (x + δ / 2), isOpen_Ioo⟩
  have hsub : (U : Set ℝ) ⊆ Metric.ball x δ := by
    intro z hz
    change z ∈ Set.Ioo (x - δ / 2) (x + δ / 2) at hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, half_pos hδ]
  have hxU : x ∈ U := by
    change x ∈ Set.Ioo (x - δ / 2) (x + δ / 2)
    constructor <;> linarith [half_pos hδ]
  have hyB : y ∈ bandOpen r U := mem_bandOpen.mpr ⟨x, hxU, dist_y_bandPreimage E hr⟩
  refine ⟨U, Set.ordConnected_Ioo, ?_, y, hy, hyB⟩
  intro z hz
  exact hball (hsub hz)

private theorem exists_map_of_single {A B : Sh} {d : ℤ}
    (f : (Single d).obj A ⟶ (Single d).obj B) :
    ∃ φ : A ⟶ B, (Single d).map φ = f := by
  obtain ⟨φ, hφ⟩ := (DerivedCategory.singleFunctor Sh d).map_surjective (Plus.ι.map f)
  exact ⟨φ, Plus.ι.map_injective hφ⟩

private theorem T_map_single_zero_of_degree_zero {A B : Sh} (φ : A ⟶ B) (d : ℤ) {r : ℝ}
    (h : (T k r).map ((Single d).map φ) = 0) :
    (T k r).map ((Single 0).map φ) = 0 := by
  let e : (Single d ⋙ T k r) ⋙ shiftFunctor D⁺ d ≅ Single 0 ⋙ T k r :=
    ((Plus.singleFunctors Sh).postcomp (T k r)).shiftIso d 0 d (add_zero d)
  apply (NatIso.naturality_1 e φ).symm.trans
  change e.inv.app A ≫ (shiftFunctor D⁺ d).map ((T k r).map ((Single d).map φ)) ≫
    e.hom.app B = 0
  rw [h, Functor.map_zero, zero_comp, comp_zero]

/-- Degree-zero homology intertwines the band functor on a degree-zero sheaf map
with the underived thickening functor. -/
theorem homology_T_map_single_eq_zero_iff_thickening {F G : Sh} (φ : F ⟶ G) (r : ℝ) :
    (Plus.homologyFunctor Sh 0).map ((T k r).map ((Single 0).map φ)) = 0
      ↔ (thickening k r).map φ = 0 := by
  let e := H0TIso k r
  have hn := e.hom.naturality φ
  have hn' :
      (Plus.homologyFunctor Sh 0).map ((T k r).map ((Single 0).map φ)) ≫ e.hom.app G =
        e.hom.app F ≫ (thickening k r).map φ := by
    simpa only [Functor.comp_map] using hn
  constructor
  · intro hH
    apply (cancel_epi (e.hom.app F)).mp
    rw [← hn', hH, zero_comp, comp_zero]
  · intro ht
    apply (cancel_mono (e.hom.app G)).mp
    rw [hn', ht, comp_zero, zero_comp]

private theorem thickening_map_ne_zero_of_stable_hom (hp : StrictMono p) (hq : StrictMono q)
    {J : FiniteInterval (2 * m + 1)} {K : FiniteInterval (2 * n + 1)}
    (E F : IntervalEndpoints) (hJ : intervalSet p J = E.support)
    (hK : intervalSet q K = F.support) (hE : E.hasDegreeOneOutput = false)
    (hF : F.hasDegreeOneOutput = false) (h : E.homAllowed F) {r : ℝ} (hr : 0 ≤ r)
    (φ : ISh[hp,J] ⟶ ISh[hq,K]) (hφ : φ ≠ 0) : (thickening k r).map φ ≠ 0 := by
  intro hz
  obtain ⟨U, hUord, hUE, y, hy, hyB⟩ := exists_stable_band_window E F hr hE h
  have hBU : bandOpen r U ≤ E.openWindow := E.bandOpen_openWindow_le hr hE hUE
  have hcl : closure (intervalSet p J) ∩ (bandOpen r U : Set ℝ) ⊆ intervalSet p J := by
    rw [hJ]
    exact E.closure_inter_openWindow_subset hBU
  have hyI : y ∈ intervalSet p J := by
    rw [hJ]
    exact hy.1
  let src : Sh := ISh[hp,J]
  let tgt : Sh := ISh[hq,K]
  let isoF := thickeningSectionsIso k r src U hUord
  have hn := thickeningSectionsIso_hom_naturality k r φ U hUord
  have happ : ((thickening k r).map φ).hom.app (Opposite.op U) = 0 :=
    congrArg (fun ψ => ψ.hom.app (Opposite.op U)) hz
  have hsec : isoF.hom ≫ φ.hom.app (Opposite.op (bandOpen r U)) = 0 := by
    rw [← hn, happ, zero_comp]
  have happB : φ.hom.app (Opposite.op (bandOpen r U)) = 0 := by
    have hsec0 : isoF.hom ≫ φ.hom.app (Opposite.op (bandOpen r U)) =
        isoF.hom ≫ (0 : src.presheaf.obj (Opposite.op (bandOpen r U)) ⟶
          tgt.presheaf.obj (Opposite.op (bandOpen r U))) := by
      rw [hsec, comp_zero]
    exact (cancel_epi isoF.hom).mp hsec0
  have hordB : (bandOpen r U : Set ℝ).OrdConnected := ordConnected_bandOpen r hUord
  have := isIso_germ_extension_interval k hp J hordB hcl hyB hyI
  let st := TopCat.Presheaf.stalkFunctor (ModuleCat k) (X := realLine) y
  have hgerm : src.presheaf.germ (bandOpen r U) y hyB ≫ st.map φ.hom =
      φ.hom.app (Opposite.op (bandOpen r U)) ≫
        tgt.presheaf.germ (bandOpen r U) y hyB :=
    TopCat.Presheaf.stalkFunctor_map_germ (bandOpen r U) y hyB φ.hom
  have hst : st.map φ.hom = 0 := by
    apply zero_of_epi_comp (src.presheaf.germ (bandOpen r U) y hyB) (g := st.map φ.hom)
    apply hgerm.trans
    rw [happB]
    exact zero_comp (f := tgt.presheaf.germ (bandOpen r U) y hyB)
  have hst0 : st.map (0 : src.presheaf ⟶ tgt.presheaf) = 0 :=
    Functor.map_zero st _ _
  have hinj := (E.bijective_stalkMap_of_homAllowed k hp hq F hJ hK h hy).1
  apply hφ
  apply hinj
  exact hst.trans hst0.symm

/-- A nonzero map between stable interval sheaves in one degree stays nonzero
after the band functor. -/
theorem map_T_ne_zero_of_stable_hom (hp : StrictMono p) (hq : StrictMono q)
    (J : GradedInterval m) (K : GradedInterval n) (E F : IntervalEndpoints)
    (hJ : intervalSet p J.interval = E.support) (hK : intervalSet q K.interval = F.support)
    (hE : E.hasDegreeOneOutput = false) (hF : F.hasDegreeOneOutput = false)
    (hdeg : J.degree = K.degree) (h : E.homAllowed F) {r : ℝ} (hr : 0 ≤ r)
    (f : J.obj k hp ⟶ K.obj k hq) (hf : f ≠ 0) : (T k r).map f ≠ 0 := by
  intro hz
  let d := J.degree
  let eK : K.obj k hq ≅ (Single d).obj ISh[hq,K.interval] :=
    eqToIso (congrArg (fun i => (Single i).obj ISh[hq,K.interval]) hdeg.symm)
  have hf' : f ≫ eK.hom ≠ 0 := by
    intro h0
    apply hf
    apply (cancel_mono eK.hom).mp
    rw [zero_comp]
    exact h0
  have hz' : (T k r).map (f ≫ eK.hom) = 0 := by
    rw [Functor.map_comp, hz, zero_comp]
  obtain ⟨φ, hφ⟩ := exists_map_of_single (f ≫ eK.hom)
  have hφne : φ ≠ 0 := by
    intro hz0
    apply hf'
    exact hφ.symm.trans ((congrArg ((Single d).map) hz0).trans (Functor.map_zero _ _ _))
  have hzφ : (T k r).map ((Single d).map φ) = 0 :=
    (congrArg ((T k r).map) hφ).trans hz'
  have h0 := T_map_single_zero_of_degree_zero φ d hzφ
  have hH : (Plus.homologyFunctor Sh 0).map ((T k r).map ((Single 0).map φ)) = 0 :=
    (congrArg ((Plus.homologyFunctor Sh 0).map) h0).trans
      ((Plus.homologyFunctor Sh 0).map_zero _ _)
  exact thickening_map_ne_zero_of_stable_hom hp hq (J := J.interval) (K := K.interval)
    E F hJ hK hE hF h hr φ hφne
    ((homology_T_map_single_eq_zero_iff_thickening φ r).mp hH)

/-- Matching normalized endpoint types and effective degrees make the outer map
injective after a common band convolution. -/
theorem convolveRadiusMap_injective_of_normalized_match
    (hp : StrictMono p) (hu : StrictMono u)
    (A : GradedInterval m) (C : GradedInterval o) (E G : IntervalEndpoints)
    (hA : intervalSet p A.interval = E.support)
    (hC : intervalSet u C.interval = G.support)
    {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hE : E.normalizationThreshold < 2 * s)
    (hG : G.normalizationThreshold < 2 * s)
    (hType : (E.normalized hs hE).sameType (G.normalized hs hG) = true)
    (hDeg : E.effectiveDegree A.degree = G.effectiveDegree C.degree)
    (f g : (T k (ε + ε)).obj (A.obj k hp) ⟶ C.obj k hu)
    (hfg : (T k s).map f = (T k s).map g) : f = g := by
  let r := ε + ε
  have hr : 0 ≤ r := add_nonneg hε hε
  letI : Functor.Additive (T k s) := inferInstance
  have hmap : (T k s).map (f - g) = 0 := by
    rw [Functor.map_sub, hfg]
    simp
  obtain ⟨J, hJ, ⟨eA⟩⟩ :=
    exists_iso_rawOutput (k := k) hp A E hA hr
  let hp' := strictMono_sortedBreakpoints (bandBreakpoints p r)
  let R := rawOutput E r hr
  let Araw : GradedInterval (bandBreakpoints p r).card :=
    ⟨J, A.degree + degreeJump E r⟩
  let hraw := eA.inv ≫ (f - g)
  by_contra hfg'
  have hdiff : f - g ≠ 0 := sub_ne_zero.mpr hfg'
  have hraw_ne : hraw ≠ 0 := by
    intro hz
    exact hdiff ((Preadditive.IsIso.comp_left_eq_zero _ _).mp hz)
  have hraw_zero : (T k s).map hraw = 0 := by
    dsimp only [hraw]
    rw [Functor.map_comp, hmap]
    simp
  obtain ⟨⟨hlo, hhi⟩, _⟩ :=
    nonzero_factor hp' hu Araw C R G hJ hC hraw hraw_ne
  have hgapCases : Araw.degree = C.degree ∨ Araw.degree = C.degree + 1 := by omega
  rcases hgapCases with hsame | hgap
  · have hsameRaw : A.degree + degreeJump E r = C.degree := by
      simpa [Araw] using hsame
    have hshape := rawDegree_gap_zero_cases E G hr hs hE hG hType hDeg hsameRaw
    rcases hshape with hopen | hstable
    · obtain ⟨a, b, hab, hR⟩ := (endpointClass_eq_zero_iff_ioo R).mp hopen.1
      obtain ⟨c, e, hce, hG'⟩ := (endpointClass_eq_zero_iff_ioo G).mp hopen.2
      have hJ' : intervalSet (sortedBreakpoints (bandBreakpoints p r)) J =
          Set.Ioo a b := by
        simpa [R, hR, IntervalEndpoints.support] using hJ
      have hC' : intervalSet u C.interval = Set.Ioo c e := by
        simpa [hG', IntervalEndpoints.support] using hC
      have hallow : R.homAllowed G := by
        by_contra hnot
        let e := (singleHomExtLinearEquiv k ISh[hp',J] ISh[hu,C.interval]
          Araw.degree C.degree 0 (by omega)).trans (Ext.linearEquiv₀ (R := k))
        have hz := R.hom_eq_zero_of_not_homAllowed k hp' hu G hJ hC hnot (e hraw)
        exact hraw_ne (e.injective (hz.trans e.map_zero.symm))
      have hnest : c ≤ a ∧ b ≤ e := by
        rw [hR, hG'] at hallow
        exact (homAllowed_ioo_iff hab hce).mp hallow
      let hraw' : (GradedInterval.mk J C.degree).obj k hp' ⟶ C.obj k hu := by
        simpa [Araw, hsameRaw] using hraw
      have hraw'_ne : hraw' ≠ 0 := by
        intro hz
        apply hraw_ne
        simpa [hraw', Araw, hsameRaw] using hz
      have hraw'_zero : (T k s).map hraw' = 0 := by
        simpa [hraw', Araw, hsameRaw] using hraw_zero
      have hmap_ne := map_ioo_ioo_ne_zero hp' hu J C.interval hab hce
        hnest.1 hnest.2 hJ' hC' hs
        (by simpa [hG', IntervalEndpoints.normalizationThreshold] using hG)
        C.degree hraw' hraw'_ne
      exact hmap_ne hraw'_zero
    · have hallow : R.homAllowed G := by
        by_contra hnot
        let e := (singleHomExtLinearEquiv k ISh[hp',J] ISh[hu,C.interval]
          Araw.degree C.degree 0 (by omega)).trans (Ext.linearEquiv₀ (R := k))
        have hz := R.hom_eq_zero_of_not_homAllowed k hp' hu G hJ hC hnot (e hraw)
        exact hraw_ne (e.injective (hz.trans e.map_zero.symm))
      have hRstable : R.hasDegreeOneOutput = false :=
        stable_of_nonzero_class hstable.1
      have hGstable : G.hasDegreeOneOutput = false :=
        stable_of_nonzero_class hstable.2
      have hmap_ne := map_T_ne_zero_of_stable_hom hp' hu Araw C R G hJ hC
        hRstable hGstable hsame hallow hs hraw hraw_ne
      exact hmap_ne hraw_zero
  · have hgapRaw : A.degree + degreeJump E r = C.degree + 1 := by
      simpa [Araw] using hgap
    have hshape := rawDegree_gap_one_cases E G hr hs hE hG hType hDeg hgapRaw
    obtain ⟨a, b, hab, hR⟩ := (endpointClass_eq_two_iff_icc R).mp hshape.1
    obtain ⟨c, e, hce, hG'⟩ := (endpointClass_eq_zero_iff_ioo G).mp hshape.2
    have hJ' : intervalSet (sortedBreakpoints (bandBreakpoints p r)) J =
        Set.Icc a b := by
      simpa [R, hR, IntervalEndpoints.support] using hJ
    have hC' : intervalSet u C.interval = Set.Ioo c e := by
      simpa [hG', IntervalEndpoints.support] using hC
    have hallow : R.extOneAllowed G := by
      by_contra hnot
      have hdim := R.finrank_gradedInterval_hom_adjacent (k := k) G hp' hu Araw C
        hgap hJ hC
      have hdim0 : Module.finrank k (Araw.obj k hp' ⟶ C.obj k hu) = 0 := by
        simpa [hnot] using hdim
      letI : FiniteDimensional k (Araw.obj k hp' ⟶ C.obj k hu) :=
        finiteDimensional_gradedInterval_hom_adjacent hp' hu Araw C hgap
      letI : Subsingleton (Araw.obj k hp' ⟶ C.obj k hu) :=
        (Module.finrank_zero_iff (R := k)).mp hdim0
      exact hraw_ne (Subsingleton.elim hraw 0)
    rw [hR, hG'] at hallow
    have hmeet := (extOneAllowed_icc_iff_closures_meet hab hce).mp hallow
    let hraw' : (GradedInterval.mk J (C.degree + 1)).obj k hp' ⟶ C.obj k hu := by
      simpa [Araw, hgapRaw] using hraw
    have hraw'_ne : hraw' ≠ 0 := by
      intro hz
      apply hraw_ne
      simpa [hraw', Araw, hgapRaw] using hz
    have hraw'_zero : (T k s).map hraw' = 0 := by
      simpa [hraw', Araw, hgapRaw] using hraw_zero
    have hmap_ne := map_icc_ioo_ne_zero hp' hu J C.interval hab hce
      hmeet.1 hmeet.2 hJ' hC' hs
      (by simpa [hG', IntervalEndpoints.normalizationThreshold] using hG)
      C.degree hraw' hraw'_ne
    exact hmap_ne hraw'_zero

end Derived

end TDA.Sheaf.BandConvolution
