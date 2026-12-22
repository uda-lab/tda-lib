import TDA.Persistence.RationalSliceHeightBound

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence

private theorem height_pow_mono (H : ℕ) (hH : 2 ≤ H) {a b : ℕ} (hab : a ≤ b) :
    H ^ a ≤ H ^ b :=
  pow_le_pow_right' (by omega) hab

private theorem height_lift {q : ℚ} (H a b : ℕ) (hH : 2 ≤ H) (hab : a ≤ b)
    (hq : rationalHeight q ≤ H ^ a) : rationalHeight q ≤ H ^ b :=
  hq.trans (height_pow_mono H hH hab)

private theorem cut_height_lift (H a b : ℕ) (hH : 2 ≤ H) (hab : a ≤ b)
    {f : Stored.Cut} (hf : rationalCutHeightBound f H a) :
    rationalCutHeightBound f H b := by
  rcases hf with ⟨hp, hq, hc⟩
  exact ⟨height_lift H a b hH hab hp, height_lift H a b hH hab hq,
    height_lift H a b hH hab hc⟩

private theorem rationalHeight_zero_pow_le (H c : ℕ) (hH : 2 ≤ H) :
    rationalHeight (0 : ℚ) ≤ H ^ c := by
  rw [rationalHeight_zero]
  exact Nat.one_le_pow c H (by omega)

private theorem rationalHeight_one_pow_le (H c : ℕ) (hH : 2 ≤ H) :
    rationalHeight (1 : ℚ) ≤ H ^ c := by
  rw [rationalHeight_one]
  exact Nat.one_le_pow c H (by omega)

private theorem foldr_max_height_le (H : ℕ) (hH : 2 ≤ H) (xs : List ℚ)
    (hxs : ∀ x ∈ xs, rationalHeight x ≤ H) :
    rationalHeight (xs.foldr max 0) ≤ H := by
  induction xs with
  | nil => simpa [rationalHeight_zero] using (show 1 ≤ H from by omega)
  | cons x xs ih =>
      have hx : rationalHeight x ≤ H := hxs x (by simp)
      have htail : rationalHeight (xs.foldr max 0) ≤ H := by
        apply ih
        intro y hy
        exact hxs y (by simp [hy])
      calc
        rationalHeight (max x (xs.foldr max 0)) ≤
            max (rationalHeight x) (rationalHeight (xs.foldr max 0)) :=
          rationalHeight_max_le x _
        _ ≤ H := Nat.max_le.mpr ⟨hx, htail⟩

private theorem presentationRadius_height_le (X : Stored.Presentation) (H : ℕ)
    (hH : 2 ≤ H) (hX : ∀ a ∈ Stored.grades X,
      rationalHeight a.1 ≤ H ∧ rationalHeight a.2 ≤ H) :
    rationalHeight (Stored.radius X) ≤ H := by
  have hGen : ∀ x ∈ (List.finRange X.g).map (fun j =>
      max |X.gen j 0| |X.gen j 1|), rationalHeight x ≤ H := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hgrade : rationalHeight (X.gen j 0) ≤ H ∧ rationalHeight (X.gen j 1) ≤ H :=
      hX (X.gen j 0, X.gen j 1) (by
        unfold Stored.grades
        apply List.mem_append.mpr
        left
        exact List.mem_map.mpr ⟨j, by simp, rfl⟩)
    calc
      rationalHeight (max |X.gen j 0| |X.gen j 1|) ≤
          max (rationalHeight |X.gen j 0|) (rationalHeight |X.gen j 1|) :=
        rationalHeight_max_le _ _
      _ = max (rationalHeight (X.gen j 0)) (rationalHeight (X.gen j 1)) := by
        rw [rationalHeight_abs, rationalHeight_abs]
      _ ≤ H := Nat.max_le.mpr hgrade
  have hRel : ∀ x ∈ (List.finRange X.r).map (fun i =>
      max |X.rel i 0| |X.rel i 1|), rationalHeight x ≤ H := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hgrade : rationalHeight (X.rel i 0) ≤ H ∧ rationalHeight (X.rel i 1) ≤ H :=
      hX (X.rel i 0, X.rel i 1) (by
        unfold Stored.grades
        apply List.mem_append.mpr
        right
        exact List.mem_map.mpr ⟨i, by simp, rfl⟩)
    calc
      rationalHeight (max |X.rel i 0| |X.rel i 1|) ≤
          max (rationalHeight |X.rel i 0|) (rationalHeight |X.rel i 1|) :=
        rationalHeight_max_le _ _
      _ = max (rationalHeight (X.rel i 0)) (rationalHeight (X.rel i 1)) := by
        rw [rationalHeight_abs, rationalHeight_abs]
      _ ≤ H := Nat.max_le.mpr hgrade
  unfold Stored.radius
  exact (rationalHeight_max_le _ _).trans
    (Nat.max_le.mpr
      ⟨foldr_max_height_le H hH _ hGen, foldr_max_height_le H hH _ hRel⟩)

/-- The box bound used by the stored candidate construction has height at most `H ^ 3`. -/
theorem storedBoxBound_height_le
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) :
    rationalHeight (1 + max (Stored.radius I.1) (Stored.radius I.2)) ≤ H ^ 3 := by
  have hleft : rationalHeight (Stored.radius I.1) ≤ H :=
    presentationRadius_height_le I.1 H hH (fun a ha => hI a (List.mem_append.mpr (Or.inl ha)))
  have hright : rationalHeight (Stored.radius I.2) ≤ H :=
    presentationRadius_height_le I.2 H hH (fun a ha => hI a (List.mem_append.mpr (Or.inr ha)))
  have hrad : rationalHeight (max (Stored.radius I.1) (Stored.radius I.2)) ≤ H :=
    (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨hleft, hright⟩)
  have hone : rationalHeight (1 : ℚ) ≤ H := by
    rw [rationalHeight_one]
    omega
  have hone' : rationalHeight (1 : ℚ) ≤ H ^ 1 := by simpa [Nat.pow_one] using hone
  have hrad' : rationalHeight (max (Stored.radius I.1) (Stored.radius I.2)) ≤ H ^ 1 :=
    by simpa [Nat.pow_one] using hrad
  have hsum := rationalHeight_add_pow_le H 1 1 hH (1 : ℚ)
    (max (Stored.radius I.1) (Stored.radius I.2)) hone' hrad'
  exact hsum

private theorem part_height_le (H e : ℕ) (hH : 2 ≤ H) (a b : Stored.Cut)
    (ha : rationalCutHeightBound a H e) (hb : rationalCutHeightBound b H e)
    (flag : Bool) : rationalCutHeightBound (Stored.part a b flag) H (2 * e + 2) := by
  rcases a with ⟨ap, aq, ac⟩
  rcases b with ⟨bp, bq, bc⟩
  have hd : rationalHeight (if flag then (2 : ℚ) else 1) ≤ H := by
    have hone : rationalHeight (1 : ℚ) ≤ H := by rw [rationalHeight_one]; omega
    have htwo : rationalHeight (2 : ℚ) ≤ H := by
      change max 2 1 ≤ H
      omega
    cases flag <;> simp_all
  have hdPow : rationalHeight (if flag then (2 : ℚ) else 1) ≤ H ^ 1 := by
    simpa [Nat.pow_one] using hd
  have hp := rationalHeight_sub_pow_le H e e hH ap bp ha.1 hb.1
  have hq := rationalHeight_sub_pow_le H e e hH aq bq ha.2.1 hb.2.1
  have hc := rationalHeight_sub_pow_le H e e hH ac bc ha.2.2 hb.2.2
  have hprodP := rationalHeight_mul_pow_le H 1 (e + e + 1)
    (if flag then (2 : ℚ) else 1) (ap - bp) hdPow hp
  have hprodQ := rationalHeight_mul_pow_le H 1 (e + e + 1)
    (if flag then (2 : ℚ) else 1) (aq - bq) hdPow hq
  have hprodC := rationalHeight_mul_pow_le H 1 (e + e + 1)
    (if flag then (2 : ℚ) else 1) (ac - bc) hdPow hc
  have hexp : 1 + (e + e + 1) = 2 * e + 2 := by omega
  unfold Stored.part
  dsimp only
  change rationalHeight ((if flag then (2 : ℚ) else 1) * (ap - bp)) ≤ H ^ (2 * e + 2) ∧
    rationalHeight ((if flag then (2 : ℚ) else 1) * (aq - bq)) ≤ H ^ (2 * e + 2) ∧
    rationalHeight ((if flag then (2 : ℚ) else 1) * (ac - bc)) ≤ H ^ (2 * e + 2)
  simpa [hexp] using And.intro hprodP (And.intro hprodQ hprodC)

private theorem sumCut_height_le (H e : ℕ) (hH : 2 ≤ H) (a b : Stored.Cut)
    (ha : rationalCutHeightBound a H e) (hb : rationalCutHeightBound b H e) :
    rationalCutHeightBound (Stored.sumCut a b) H (4 * e + 3) := by
  rcases a with ⟨ap, aq, ac⟩
  rcases b with ⟨bp, bq, bc⟩
  have hp := rationalHeight_add_pow_le H e e hH ap bp ha.1 hb.1
  have hconst := rationalHeight_add_pow_le H e e hH ac bc ha.2.2 hb.2.2
  have hp' := rationalHeight_sub_pow_le H (e + e + 1) (e + e + 1) hH
    (ap + bp) (ac + bc) hp hconst
  have hq := rationalHeight_add_pow_le H e e hH aq bq ha.2.1 hb.2.1
  have hexp : (e + e + 1) + (e + e + 1) + 1 = 4 * e + 3 := by omega
  have hsmall : e + e + 1 ≤ 4 * e + 3 := by omega
  have hq' := height_lift H (e + e + 1) (4 * e + 3) hH hsmall hq
  have hc' := height_lift H (e + e + 1) (4 * e + 3) hH hsmall hconst
  change rationalHeight (ap + bp - (ac + bc)) ≤ H ^ (4 * e + 3) ∧
    rationalHeight (aq + bq) ≤ H ^ (4 * e + 3) ∧
    rationalHeight (ac + bc) ≤ H ^ (4 * e + 3)
  simpa [hexp] using And.intro hp' (And.intro hq' hc')

private theorem branches_height_le (H : ℕ) (hH : 2 ≤ H) (s : List Stored.Point)
    (hs : ∀ p ∈ s, rationalHeight p.1 ≤ H ∧ rationalHeight p.2 ≤ H)
    (f : Stored.Cut) (hf : f ∈ Stored.branches s) :
    rationalCutHeightBound f H 1 := by
  have hraw : f ∈ s.flatMap fun p => Stored.flags.map (Stored.branch p) := by
    simpa [Stored.branches] using hf
  rcases List.mem_flatMap.mp hraw with ⟨p, hp, hmap⟩
  rcases List.mem_map.mp hmap with ⟨flag, hflag, rfl⟩
  have hp' := hs p hp
  have hzero : rationalHeight (0 : ℚ) ≤ H := by rw [rationalHeight_zero]; omega
  have hnegOne : rationalHeight (-1 : ℚ) ≤ H := by
    rw [rationalHeight_neg, rationalHeight_one]
    omega
  cases flag <;> simp [Stored.branch, rationalCutHeightBound, hp', hzero, hnegOne]

private theorem differences_height_le (H : ℕ) (hH : 2 ≤ H) (s : List Stored.Point)
    (hs : ∀ p ∈ s, rationalHeight p.1 ≤ H ∧ rationalHeight p.2 ≤ H)
    (f : Stored.Cut) (hf : f ∈ Stored.differences (Stored.branches s)) :
    rationalCutHeightBound f H 4 := by
  change f ∈ Stored.distinctForms _ at hf
  have hraw := ((Stored.distinctForms_spec _).2 f).mp hf
  rcases List.mem_flatMap.mp hraw with ⟨a, ha, hrest⟩
  rcases List.mem_flatMap.mp hrest with ⟨b, hb, hmap⟩
  rcases List.mem_map.mp hmap with ⟨flag, hflag, rfl⟩
  exact part_height_le H 1 hH a b
    (branches_height_le H hH s hs a ha) (branches_height_le H hH s hs b hb) flag

private theorem cuts_height_le (H : ℕ) (hH : 2 ≤ H) (s : List Stored.Point)
    (hs : ∀ p ∈ s, rationalHeight p.1 ≤ H ∧ rationalHeight p.2 ≤ H)
    (f : Stored.Cut) (hf : f ∈ Stored.cuts (Stored.differences (Stored.branches s))) :
    rationalCutHeightBound f H 19 := by
  rcases List.mem_flatMap.mp hf with ⟨a, ha, hmap⟩
  rcases List.mem_map.mp hmap with ⟨b, hb, rfl⟩
  exact sumCut_height_le H 4 hH a b
    (differences_height_le H hH s hs a ha) (differences_height_le H hH s hs b hb)

private theorem gradeCut_height_le (H : ℕ) (hH : 2 ≤ H) (p : Stored.Point)
    (hp : rationalHeight p.1 ≤ H) (hq : rationalHeight p.2 ≤ H) :
    rationalCutHeightBound ⟨p.1 - -p.2, 1, -p.2⟩ H 3 := by
  have hneg : rationalHeight (-p.2) ≤ H := by rw [rationalHeight_neg]; exact hq
  have hp' : rationalHeight p.1 ≤ H ^ 1 := by simpa [Nat.pow_one] using hp
  have hneg' : rationalHeight (-p.2) ≤ H ^ 1 := by simpa [Nat.pow_one] using hneg
  have hlin := rationalHeight_sub_pow_le H 1 1 hH p.1 (-p.2) hp' hneg'
  have hone : rationalHeight (1 : ℚ) ≤ H := by rw [rationalHeight_one]; omega
  have hconst : rationalHeight (-p.2) ≤ H ^ 3 := height_lift H 1 3 hH (by omega) hneg'
  have hlin' : rationalHeight (p.1 - -p.2) ≤ H ^ 3 := by
    exact hlin
  have hone' : rationalHeight (1 : ℚ) ≤ H ^ 3 := by
    exact height_lift H 1 3 hH (by omega) (by simpa [Nat.pow_one] using hone)
  exact ⟨hlin', hone', hconst⟩

private theorem extraCut_height_le (H : ℕ) (hH : 2 ≤ H) (B : ℚ)
    (hB : rationalHeight B ≤ H ^ 3) (f : Stored.Cut)
    (hf : f ∈ [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
      ⟨0, 1, B⟩, ⟨0, -1, B⟩]) : rationalCutHeightBound f H 19 := by
  have hzero : rationalHeight (0 : ℚ) ≤ H ^ 19 := rationalHeight_zero_pow_le H 19 hH
  have hone : rationalHeight (1 : ℚ) ≤ H ^ 19 := rationalHeight_one_pow_le H 19 hH
  have htwo : rationalHeight (2 : ℚ) ≤ H ^ 19 := by
    have htwoBase : rationalHeight (2 : ℚ) ≤ H := by
      change max 2 1 ≤ H
      omega
    have htwoPow : rationalHeight (2 : ℚ) ≤ H ^ 1 := by simpa [Nat.pow_one] using htwoBase
    exact height_lift H 1 19 hH (by omega) htwoPow
  have hhalf : rationalHeight (-(1 / 2 : ℚ)) ≤ H ^ 19 := by
    have htwoBase : rationalHeight (2 : ℚ) ≤ H := by
      change max 2 1 ≤ H
      omega
    have hhalfBase : rationalHeight (-(1 / 2 : ℚ)) ≤ H := by
      rw [rationalHeight_neg]
      calc
        rationalHeight ((1 : ℚ) / 2) ≤ rationalHeight (1 : ℚ) * rationalHeight (2 : ℚ) :=
          rationalHeight_div_le _ _
        _ ≤ H := by rw [rationalHeight_one]; simpa using htwoBase
    have hhalfPow : rationalHeight (-(1 / 2 : ℚ)) ≤ H ^ 1 := by
      simpa [Nat.pow_one] using hhalfBase
    exact height_lift H 1 19 hH (by omega) hhalfPow
  have hnegOne : rationalHeight (-1 : ℚ) ≤ H ^ 19 := by
    rw [rationalHeight_neg, rationalHeight_one]
    exact rationalHeight_one_pow_le H 19 hH
  have hB' : rationalHeight B ≤ H ^ 19 := height_lift H 3 19 hH (by omega) hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h | h | h | h | h | h <;> subst f
  · exact ⟨hone, hzero, hhalf⟩
  · exact ⟨htwo, hzero, hnegOne⟩
  · exact ⟨hone, hzero, hzero⟩
  · exact ⟨hone, hzero, hone⟩
  · exact ⟨hzero, hone, hB'⟩
  · exact ⟨hzero, hnegOne, hB'⟩

private theorem formsAt_height_le_of
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) (s : List (ℚ × ℚ))
    (hs : ∀ p ∈ s, rationalHeight p.1 ≤ H ∧ rationalHeight p.2 ≤ H) :
    ∀ f ∈ Stored.formsAt (1 + max (Stored.radius I.1) (Stored.radius I.2)) s,
      rationalCutHeightBound f H 19 := by
  intro f hf
  let B := 1 + max (Stored.radius I.1) (Stored.radius I.2)
  have hB : rationalHeight B ≤ H ^ 3 := by
    dsimp [B]
    exact storedBoxBound_height_le I H hH hI
  have hfStored : f ∈ Stored.formsAt B s := by
    dsimp [B]
    exact hf
  change f ∈ Stored.distinctForms _ at hfStored
  have hraw : f ∈
      [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
        ⟨0, 1, B⟩, ⟨0, -1, B⟩] ++
        (s.map fun p => ⟨p.1 - -p.2, 1, -p.2⟩) ++
          Stored.cuts (Stored.differences (Stored.branches s)) := by
    exact ((Stored.distinctForms_spec _).2 f).mp hfStored
  rcases List.mem_append.mp hraw with hleft | hcuts
  · rcases List.mem_append.mp hleft with hextra | hgrades
    · exact extraCut_height_le H hH B hB f hextra
    · rcases List.mem_map.mp hgrades with ⟨p, hp, rfl⟩
      exact cut_height_lift H 3 19 hH (by omega)
        (gradeCut_height_le H hH p (hs p hp).1 (hs p hp).2)
  · exact cuts_height_le H hH s hs f hcuts

/-- Every coefficient of every raw `formsAt` cut from the two grade lists has height at most
`H ^ 19`. -/
theorem storedFormsAt_height_le
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) :
    ∀ f ∈ Stored.formsAt (1 + max (Stored.radius I.1) (Stored.radius I.2))
        (Stored.grades I.1 ++ Stored.grades I.2),
      rationalCutHeightBound f H 19 := by
  exact formsAt_height_le_of I H hH hI (Stored.grades I.1 ++ Stored.grades I.2) hI

/-- Every coefficient of every deduplicated `formsAt` cut used by `Stored.points` has height
at most `H ^ 19`. -/
theorem storedFormsAtDedup_height_le
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) :
    ∀ f ∈ Stored.formsAt (1 + max (Stored.radius I.1) (Stored.radius I.2))
        (Stored.grades I.1 ++ Stored.grades I.2).dedup,
      rationalCutHeightBound f H 19 := by
  let s := Stored.grades I.1 ++ Stored.grades I.2
  have hs : ∀ p ∈ s.dedup, rationalHeight p.1 ≤ H ∧ rationalHeight p.2 ≤ H := by
    intro p hp
    have hpRaw : p ∈ Stored.grades I.1 ++ Stored.grades I.2 := by
      simpa only [List.mem_dedup] using hp
    exact hI p hpRaw
  exact formsAt_height_le_of I H hH hI s.dedup hs

private theorem factor_height_le (H : ℕ) (hH : 2 ≤ H) (a b : ℚ)
    (ha : rationalHeight a ≤ H ^ 19) (hb : rationalHeight b ≤ H ^ 19) :
    rationalHeight (Stored.factor a b) ≤ H ^ 19 := by
  by_cases hb0 : b = 0
  · by_cases ha0 : a = 0
    · simpa [Stored.factor, hb0, ha0] using rationalHeight_one_pow_le H 19 hH
    · simpa [Stored.factor, hb0, ha0] using ha
  · simpa [Stored.factor, hb0] using hb

/-- Every coefficient of the normalized form of every raw `formsAt` cut from the two grade
lists has height at most `H ^ 38`. -/
theorem storedNormalizeCut_height_le
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) :
    ∀ f ∈ Stored.formsAt (1 + max (Stored.radius I.1) (Stored.radius I.2))
        (Stored.grades I.1 ++ Stored.grades I.2),
      rationalCutHeightBound (Stored.normalizeCut f) H 38 := by
  intro f hf
  have hfheight := storedFormsAt_height_le I H hH hI f hf
  rcases f with ⟨a, b, c⟩
  have hk := factor_height_le H hH a b hfheight.1 hfheight.2.1
  exact ⟨rationalHeight_div_pow_le H 19 19 a (Stored.factor a b) hfheight.1 hk,
    rationalHeight_div_pow_le H 19 19 b (Stored.factor a b) hfheight.2.1 hk,
    rationalHeight_div_pow_le H 19 19 c (Stored.factor a b) hfheight.2.2 hk⟩

/-- Every coefficient of the normalized form of every deduplicated `formsAt` cut used by
`Stored.points` has height at most `H ^ 38`. -/
theorem storedNormalizeCutDedup_height_le
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) :
    ∀ f ∈ Stored.formsAt (1 + max (Stored.radius I.1) (Stored.radius I.2))
        (Stored.grades I.1 ++ Stored.grades I.2).dedup,
      rationalCutHeightBound (Stored.normalizeCut f) H 38 := by
  intro f hf
  have hfheight := storedFormsAtDedup_height_le I H hH hI f hf
  rcases f with ⟨a, b, c⟩
  have hk := factor_height_le H hH a b hfheight.1 hfheight.2.1
  exact ⟨rationalHeight_div_pow_le H 19 19 a (Stored.factor a b) hfheight.1 hk,
    rationalHeight_div_pow_le H 19 19 b (Stored.factor a b) hfheight.2.1 hk,
    rationalHeight_div_pow_le H 19 19 c (Stored.factor a b) hfheight.2.2 hk⟩

end TDA.Persistence.RationalSliceMatching
