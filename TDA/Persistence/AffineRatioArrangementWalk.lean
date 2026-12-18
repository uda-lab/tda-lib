import TDA.Persistence.AffineRatioArrangementCandidates
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

noncomputable section

namespace TDA.Persistence.AffineRatioArrangement

open Filter
open scoped Topology

/-- The point reached by moving a real parameter along a direction in the plane. -/
def linePoint (x d : Point) (t : ℝ) : Point :=
  (x.1 + t * d.1, x.2 + t * d.2)

@[simp]
theorem AffineForm.eval_linePoint (f : AffineForm) (x d : Point) (t : ℝ) :
    f.eval (linePoint x d t) = f.eval x + t * f.linearEval d := by
  simp [AffineForm.eval, AffineForm.linearEval, linePoint]
  ring

private def crossingTime (f : AffineForm) (x d : Point) : ℝ :=
  -f.eval x / f.linearEval d

private def crossingTimes {ι : Type*} [Fintype ι] (forms : ι → AffineForm)
    (x d : Point) : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun i => (forms i).linearEval d ≠ 0).image
    fun i => crossingTime (forms i) x d

private def positiveCrossingTimes {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point) : Finset ℝ := by
  classical
  exact (crossingTimes forms x d).filter fun t => 0 < t

private def negativeCrossingTimes {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point) : Finset ℝ := by
  classical
  exact (crossingTimes forms x d).filter fun t => t < 0

private def positiveStop {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (positiveCrossingTimes forms x d).Nonempty) : ℝ :=
  (positiveCrossingTimes forms x d).min' hnonempty

private def negativeStop {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (negativeCrossingTimes forms x d).Nonempty) : ℝ :=
  (negativeCrossingTimes forms x d).max' hnonempty

private theorem positiveStop_spec {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (positiveCrossingTimes forms x d).Nonempty) :
    ∃ i, (forms i).linearEval d ≠ 0 ∧
      crossingTime (forms i) x d = positiveStop forms x d hnonempty ∧
      0 < positiveStop forms x d hnonempty := by
  classical
  have hm : positiveStop forms x d hnonempty ∈ positiveCrossingTimes forms x d := by
    exact Finset.min'_mem _ _
  rcases Finset.mem_filter.mp hm with ⟨hm, hpos⟩
  rcases Finset.mem_image.mp hm with ⟨i, hi, htime⟩
  rcases Finset.mem_filter.mp hi with ⟨_, hlin⟩
  exact ⟨i, hlin, htime, hpos⟩

private theorem negativeStop_spec {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (negativeCrossingTimes forms x d).Nonempty) :
    ∃ i, (forms i).linearEval d ≠ 0 ∧
      crossingTime (forms i) x d = negativeStop forms x d hnonempty ∧
      negativeStop forms x d hnonempty < 0 := by
  classical
  have hm : negativeStop forms x d hnonempty ∈ negativeCrossingTimes forms x d := by
    exact Finset.max'_mem _ _
  rcases Finset.mem_filter.mp hm with ⟨hm, hneg⟩
  rcases Finset.mem_image.mp hm with ⟨i, hi, htime⟩
  rcases Finset.mem_filter.mp hi with ⟨_, hlin⟩
  exact ⟨i, hlin, htime, hneg⟩

private theorem positiveStop_le {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (positiveCrossingTimes forms x d).Nonempty)
    {t : ℝ} (ht : t ∈ positiveCrossingTimes forms x d) :
    positiveStop forms x d hnonempty ≤ t := by
  classical
  exact Finset.min'_le _ _ ht

private theorem negativeStop_ge {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (negativeCrossingTimes forms x d).Nonempty)
    {t : ℝ} (ht : t ∈ negativeCrossingTimes forms x d) :
    t ≤ negativeStop forms x d hnonempty := by
  classical
  exact Finset.le_max' _ _ ht

private theorem eval_at_crossingTime (f : AffineForm) (x d : Point)
    (hlin : f.linearEval d ≠ 0) :
    f.eval (linePoint x d (crossingTime f x d)) = 0 := by
  rw [AffineForm.eval_linePoint, crossingTime]
  dsimp [AffineForm.linearEval]
  have hlin' : f.pCoeff * d.1 + f.qCoeff * d.2 ≠ 0 := by
    simpa [AffineForm.linearEval] using hlin
  field_simp [hlin']
  ring

private theorem no_positive_opposite_sign {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (positiveCrossingTimes forms x d).Nonempty) (i : ι)
    {t : ℝ} (ht : 0 < t)
    (htle : t ≤ positiveStop forms x d hnonempty)
    (hopp : (forms i).eval x *
      (forms i).eval (linePoint x d t) < 0) :
    False := by
  let t₂ := t
  let g : ℝ → ℝ := fun t => (forms i).eval (linePoint x d t)
  have ht₂ : 0 < t₂ := ht
  have hg : Continuous g := by
    dsimp [g]
    unfold AffineForm.eval linePoint
    fun_prop
  have hgOn : ContinuousOn g (Set.Icc 0 t₂) :=
    hg.continuousOn.mono (Set.subset_univ _)
  have hg0 : g 0 = (forms i).eval x := by simp [g, linePoint]
  have hgt : g t₂ = (forms i).eval (linePoint x d t₂) := rfl
  have hxne : (forms i).eval x ≠ 0 := by
    intro hz
    rw [hz] at hopp
    norm_num at hopp
  by_cases hxpos : 0 < (forms i).eval x
  · have hyneg : (forms i).eval (linePoint x d t₂) < 0 := by
      by_contra h
      have hy : 0 ≤ (forms i).eval (linePoint x d t₂) := le_of_not_gt h
      nlinarith [hopp]
    have hzero : (0 : ℝ) ∈ Set.Icc (g t₂) (g 0) := by
      rw [hg0, hgt]
      exact ⟨le_of_lt hyneg, le_of_lt hxpos⟩
    rcases (intermediate_value_Icc' (le_of_lt ht₂) hgOn hzero) with
      ⟨s, hs, hgs⟩
    have hsne0 : s ≠ 0 := by
      intro hs0
      subst s
      rw [hg0] at hgs
      exact (ne_of_gt hxpos) hgs
    have hsne₂ : s ≠ t₂ := by
      intro hs₂
      subst s
      rw [hgt] at hgs
      exact (ne_of_lt hyneg) hgs
    have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hsne0)
    have hslt : s < t₂ := lt_of_le_of_ne hs.2 hsne₂
    have hEq : (forms i).eval x + s * (forms i).linearEval d = 0 := by
      have h := AffineForm.eval_linePoint (forms i) x d s
      simpa [g] using hgs
    have hlin : (forms i).linearEval d ≠ 0 := by
      intro hz
      rw [hz, mul_zero, add_zero] at hEq
      exact (ne_of_gt hxpos) hEq
    have hcross : crossingTime (forms i) x d = s := by
      unfold crossingTime
      rw [div_eq_iff hlin]
      linarith
    have hmem : crossingTime (forms i) x d ∈ positiveCrossingTimes forms x d := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, by rw [hcross]; exact hspos⟩
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin⟩, rfl⟩
    have hmin := positiveStop_le forms x d hnonempty hmem
    dsimp [t₂] at hslt
    rw [hcross] at hmin
    linarith [htle, hmin, hslt]
  · have hxneg : (forms i).eval x < 0 :=
      lt_of_le_of_ne (le_of_not_gt hxpos) hxne
    have hypos : 0 < (forms i).eval (linePoint x d t₂) := by
      by_contra h
      have hy : (forms i).eval (linePoint x d t₂) ≤ 0 := le_of_not_gt h
      nlinarith [hopp]
    have hzero : (0 : ℝ) ∈ Set.Icc (g 0) (g t₂) := by
      rw [hg0, hgt]
      exact ⟨le_of_lt hxneg, le_of_lt hypos⟩
    rcases (intermediate_value_Icc (le_of_lt ht₂) hgOn hzero) with
      ⟨s, hs, hgs⟩
    have hsne0 : s ≠ 0 := by
      intro hs0
      subst s
      rw [hg0] at hgs
      exact (ne_of_lt hxneg) hgs
    have hsne₂ : s ≠ t₂ := by
      intro hs₂
      subst s
      rw [hgt] at hgs
      exact (ne_of_gt hypos) hgs
    have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hsne0)
    have hslt : s < t₂ := lt_of_le_of_ne hs.2 hsne₂
    have hEq : (forms i).eval x + s * (forms i).linearEval d = 0 := by
      have h := AffineForm.eval_linePoint (forms i) x d s
      simpa [g] using hgs
    have hlin : (forms i).linearEval d ≠ 0 := by
      intro hz
      rw [hz, mul_zero, add_zero] at hEq
      exact (ne_of_lt hxneg) hEq
    have hcross : crossingTime (forms i) x d = s := by
      unfold crossingTime
      rw [div_eq_iff hlin]
      linarith
    have hmem : crossingTime (forms i) x d ∈ positiveCrossingTimes forms x d := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, by rw [hcross]; exact hspos⟩
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin⟩, rfl⟩
    have hmin := positiveStop_le forms x d hnonempty hmem
    dsimp [t₂] at hslt
    rw [hcross] at hmin
    linarith [htle, hmin, hslt]

private theorem positiveEndpoint_weaklyCompatible {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (positiveCrossingTimes forms x d).Nonempty)
    (htangent : ∀ i, (forms i).eval x = 0 → (forms i).linearEval d = 0) :
    weaklyCompatible forms (linePoint x d (positiveStop forms x d hnonempty))
      (signVector forms x) := by
  let t₂ := positiveStop forms x d hnonempty
  have ht₂ : 0 < t₂ := (positiveStop_spec forms x d hnonempty).choose_spec.2.2
  constructor
  · intro i
    have hv0 : (forms i).eval x = 0 ∨ (forms i).eval x ≠ 0 :=
      eq_or_ne _ _
    rcases hv0 with hv0 | hv0
    · left
      have hlin := htangent i hv0
      rw [AffineForm.eval_linePoint, hv0, hlin]
      exact sign_eq_zero_iff.mpr (by ring)
    · have hy0 : (forms i).eval (linePoint x d t₂) = 0 ∨
          (forms i).eval (linePoint x d t₂) ≠ 0 := eq_or_ne _ _
      rcases hy0 with hy0 | hy0
      · left
        exact sign_eq_zero_iff.mpr hy0
      · have hxsgn : (forms i).eval x < 0 ∨ 0 < (forms i).eval x :=
          lt_or_gt_of_ne hv0
        rcases hxsgn with hxneg | hxpos
        · have hysgn : (forms i).eval (linePoint x d t₂) < 0 ∨
              0 < (forms i).eval (linePoint x d t₂) := lt_or_gt_of_ne hy0
          rcases hysgn with hyneg | hypos
          · right
            change SignType.sign ((forms i).eval (linePoint x d t₂)) =
              SignType.sign ((forms i).eval x)
            rw [sign_neg hxneg, sign_neg hyneg]
          · have hprod : (forms i).eval x *
                (forms i).eval (linePoint x d t₂) < 0 :=
              mul_neg_of_neg_of_pos hxneg hypos
            exact False.elim (no_positive_opposite_sign forms x d hnonempty i
              (t := t₂) ht₂ le_rfl hprod)
        · have hysgn : (forms i).eval (linePoint x d t₂) < 0 ∨
              0 < (forms i).eval (linePoint x d t₂) := lt_or_gt_of_ne hy0
          rcases hysgn with hyneg | hypos
          · have hprod : (forms i).eval x *
                (forms i).eval (linePoint x d t₂) < 0 :=
              mul_neg_of_pos_of_neg hxpos hyneg
            exact False.elim (no_positive_opposite_sign forms x d hnonempty i
              (t := t₂) ht₂ le_rfl hprod)
          · right
            change SignType.sign ((forms i).eval (linePoint x d t₂)) =
              SignType.sign ((forms i).eval x)
            rw [sign_pos hxpos, sign_pos hypos]
  · intro i hi
    have hv0 : (forms i).eval x = 0 := sign_eq_zero_iff.mp hi
    have hlin := htangent i hv0
    rw [AffineForm.eval_linePoint, hv0, hlin]
    ring

private theorem positiveInterior_sign {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (positiveCrossingTimes forms x d).Nonempty) (i : ι)
    {t : ℝ} (ht : 0 < t)
    (htlt : t < positiveStop forms x d hnonempty)
    (hxne : (forms i).eval x ≠ 0) :
    SignType.sign ((forms i).eval (linePoint x d t)) =
      SignType.sign ((forms i).eval x) := by
  have hval : (forms i).eval (linePoint x d t) ≠ 0 := by
    intro hz
    have hEq : (forms i).eval x + t * (forms i).linearEval d = 0 := by
      have h := AffineForm.eval_linePoint (forms i) x d t
      rw [hz] at h
      linarith
    have hlin : (forms i).linearEval d ≠ 0 := by
      intro hzlin
      rw [hzlin, mul_zero, add_zero] at hEq
      exact hxne hEq
    have hcross : crossingTime (forms i) x d = t := by
      unfold crossingTime
      rw [div_eq_iff hlin]
      linarith
    have hmem : crossingTime (forms i) x d ∈ positiveCrossingTimes forms x d := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, by rw [hcross]; exact ht⟩
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin⟩, rfl⟩
    have hmin := positiveStop_le forms x d hnonempty hmem
    rw [hcross] at hmin
    linarith
  rcases lt_or_gt_of_ne hxne with hxneg | hxpos
  · rcases lt_or_gt_of_ne hval with hyneg | hypos
    · rw [sign_neg hyneg, sign_neg hxneg]
    · have hprod : (forms i).eval x *
          (forms i).eval (linePoint x d t) < 0 :=
        mul_neg_of_neg_of_pos hxneg hypos
      exact False.elim (no_positive_opposite_sign forms x d hnonempty i ht
        (le_of_lt htlt) hprod)
  · rcases lt_or_gt_of_ne hval with hyneg | hypos
    · have hprod : (forms i).eval x *
          (forms i).eval (linePoint x d t) < 0 :=
        mul_neg_of_pos_of_neg hxpos hyneg
      exact False.elim (no_positive_opposite_sign forms x d hnonempty i ht
        (le_of_lt htlt) hprod)
    · rw [sign_pos hypos, sign_pos hxpos]

private theorem positiveInterior_signVector {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (positiveCrossingTimes forms x d).Nonempty)
    (htangent : ∀ i, (forms i).eval x = 0 → (forms i).linearEval d = 0)
    {t : ℝ} (ht : 0 < t)
    (htlt : t < positiveStop forms x d hnonempty) :
    signVector forms (linePoint x d t) = signVector forms x := by
  funext i
  change SignType.sign ((forms i).eval (linePoint x d t)) =
    SignType.sign ((forms i).eval x)
  by_cases hz : (forms i).eval x = 0
  · have hlin := htangent i hz
    rw [AffineForm.eval_linePoint, hz, hlin]
    simp
  · exact positiveInterior_sign forms x d hnonempty i ht htlt hz

private theorem sign_nonneg_or_pos (a : ℝ) (ha : 0 ≤ a) :
    SignType.sign a = 0 ∨ SignType.sign a = 1 := by
  rcases eq_or_lt_of_le ha with hzero | hpos
  · left
    simp [hzero]
  · right
    exact sign_pos hpos

private theorem positiveEndpoint_mem_box {ι : Type*} [Fintype ι]
    (B : Box) (forms : ι → AffineForm) (x d : Point)
    (hnonempty : (positiveCrossingTimes forms x d).Nonempty)
    (htangent : ∀ i, (forms i).eval x = 0 → (forms i).linearEval d = 0)
    (hx : x ∈ B.contains) (hsides : B.hasSideForms forms) :
    linePoint x d (positiveStop forms x d hnonempty) ∈ B.contains := by
  let y := linePoint x d (positiveStop forms x d hnonempty)
  have hcompat := positiveEndpoint_weaklyCompatible forms x d hnonempty htangent
  have hside (j : Fin 4) : 0 ≤ (B.sideForm j).eval y := by
    obtain ⟨i, hi⟩ := hsides j
    have hsideX : 0 ≤ (B.sideForm j).eval x := by
      fin_cases j <;> simp [Box.sideForm, AffineForm.eval] <;>
        linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    have hsx := sign_nonneg_or_pos _ hsideX
    have hsy : SignType.sign ((B.sideForm j).eval y) = 0 ∨
        SignType.sign ((B.sideForm j).eval y) =
          SignType.sign ((B.sideForm j).eval x) := by
      simpa only [hi, signVector] using hcompat.1 i
    rcases hsx with hsx | hsx
    · rcases hsy with hsy | hsy
      · have hy0 := sign_eq_zero_iff.mp hsy
        simp [hy0]
      · rw [hsx] at hsy
        have hy0 := sign_eq_zero_iff.mp hsy
        simp [hy0]
    · rcases hsy with hsy | hsy
      · have hy0 := sign_eq_zero_iff.mp hsy
        simp [hy0]
      · rw [hsx] at hsy
        exact (sign_eq_one_iff.mp hsy).le
  have hpLo : B.pLo ≤ y.1 := by
    simpa [y, Box.sideForm, AffineForm.eval] using hside ⟨0, by omega⟩
  have hpHi : y.1 ≤ B.pHi := by
    simpa [y, Box.sideForm, AffineForm.eval] using hside ⟨1, by omega⟩
  have hqLo : B.qLo ≤ y.2 := by
    simpa [y, Box.sideForm, AffineForm.eval] using hside ⟨2, by omega⟩
  have hqHi : y.2 ≤ B.qHi := by
    simpa [y, Box.sideForm, AffineForm.eval] using hside ⟨3, by omega⟩
  exact ⟨hpLo, hpHi, hqLo, hqHi⟩

private theorem mem_crossingTimes {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point) (i : ι)
    (hlin : (forms i).linearEval d ≠ 0) :
    crossingTime (forms i) x d ∈ crossingTimes forms x d := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin⟩, rfl⟩

private theorem mem_positiveCrossingTimes {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point) (i : ι)
    (hlin : (forms i).linearEval d ≠ 0)
    (hpos : 0 < crossingTime (forms i) x d) :
    crossingTime (forms i) x d ∈ positiveCrossingTimes forms x d := by
  classical
  exact Finset.mem_filter.mpr ⟨mem_crossingTimes forms x d i hlin, hpos⟩

private theorem mem_negativeCrossingTimes {ι : Type*} [Fintype ι]
    (forms : ι → AffineForm) (x d : Point) (i : ι)
    (hlin : (forms i).linearEval d ≠ 0)
    (hneg : crossingTime (forms i) x d < 0) :
    crossingTime (forms i) x d ∈ negativeCrossingTimes forms x d := by
  classical
  exact Finset.mem_filter.mpr ⟨mem_crossingTimes forms x d i hlin, hneg⟩

private theorem crossingTimes_nonempty {ι : Type*} [Fintype ι]
    (B : Box) (forms : ι → AffineForm) {x d : Point}
    (hx : x ∈ B.contains) (hd : d ≠ 0)
    (hsides : B.hasSideForms forms)
    (htangent : ∀ i, (forms i).eval x = 0 → (forms i).linearEval d = 0) :
    (positiveCrossingTimes forms x d).Nonempty ∧
      (negativeCrossingTimes forms x d).Nonempty := by
  classical
  by_cases hd1 : d.1 ≠ 0
  · obtain ⟨iL, hL0⟩ := hsides ⟨0, by omega⟩
    obtain ⟨iR, hR0⟩ := hsides ⟨1, by omega⟩
    have hL : forms iL = (⟨1, 0, -B.pLo⟩ : AffineForm) := by
      simpa [Box.sideForm] using hL0
    have hR : forms iR = (⟨-1, 0, B.pHi⟩ : AffineForm) := by
      simpa [Box.sideForm] using hR0
    have hLnonneg : 0 ≤ (forms iL).eval x := by
      rw [hL]
      simp [AffineForm.eval]
      linarith [hx.1]
    have hRnonneg : 0 ≤ (forms iR).eval x := by
      rw [hR]
      simp [AffineForm.eval]
      linarith [hx.2.1]
    have hLlin : (forms iL).linearEval d = d.1 := by
      simp [hL, AffineForm.linearEval]
    have hRlin : (forms iR).linearEval d = -d.1 := by
      simp [hR, AffineForm.linearEval]
    have hLne : (forms iL).eval x ≠ 0 := by
      intro hz
      have hzero := htangent iL hz
      rw [hLlin] at hzero
      exact hd1 hzero
    have hRne : (forms iR).eval x ≠ 0 := by
      intro hz
      have hzero := htangent iR hz
      rw [hRlin] at hzero
      exact hd1 (neg_eq_zero.mp hzero)
    have hLpos : 0 < (forms iL).eval x :=
      lt_of_le_of_ne hLnonneg (Ne.symm hLne)
    have hRpos : 0 < (forms iR).eval x :=
      lt_of_le_of_ne hRnonneg (Ne.symm hRne)
    by_cases hdpos : 0 < d.1
    · have hltL : crossingTime (forms iL) x d < 0 := by
        rw [crossingTime, hLlin]
        exact div_neg_of_neg_of_pos (by linarith) hdpos
      have hgtR : 0 < crossingTime (forms iR) x d := by
        rw [crossingTime, hRlin]
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      exact ⟨⟨_, mem_positiveCrossingTimes forms x d iR
        (by rw [hRlin]; exact neg_ne_zero.mpr hd1) hgtR⟩,
        ⟨_, mem_negativeCrossingTimes forms x d iL
          (by rw [hLlin]; exact hd1) hltL⟩⟩
    · have hdneg : d.1 < 0 := lt_of_le_of_ne (le_of_not_gt hdpos) hd1
      have hgtL : 0 < crossingTime (forms iL) x d := by
        rw [crossingTime, hLlin]
        exact div_pos_of_neg_of_neg (by linarith) hdneg
      have hltR : crossingTime (forms iR) x d < 0 := by
        rw [crossingTime, hRlin]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      exact ⟨⟨_, mem_positiveCrossingTimes forms x d iL
          (by rw [hLlin]; exact hd1) hgtL⟩,
        ⟨_, mem_negativeCrossingTimes forms x d iR
          (by rw [hRlin]; exact neg_ne_zero.mpr hd1) hltR⟩⟩
  · have hd2 : d.2 ≠ 0 := by
      intro hz
      apply hd
      exact Prod.ext (by simpa using hd1) hz
    obtain ⟨iB, hB0⟩ := hsides ⟨2, by omega⟩
    obtain ⟨iT, hT0⟩ := hsides ⟨3, by omega⟩
    have hB : forms iB = (⟨0, 1, -B.qLo⟩ : AffineForm) := by
      simpa [Box.sideForm] using hB0
    have hT : forms iT = (⟨0, -1, B.qHi⟩ : AffineForm) := by
      simpa [Box.sideForm] using hT0
    have hBnonneg : 0 ≤ (forms iB).eval x := by
      rw [hB]
      simp [AffineForm.eval]
      linarith [hx.2.2.1]
    have hTnonneg : 0 ≤ (forms iT).eval x := by
      rw [hT]
      simp [AffineForm.eval]
      linarith [hx.2.2.2]
    have hBlin : (forms iB).linearEval d = d.2 := by
      simp [hB, AffineForm.linearEval]
    have hTlin : (forms iT).linearEval d = -d.2 := by
      simp [hT, AffineForm.linearEval]
    have hBne : (forms iB).eval x ≠ 0 := by
      intro hz
      have hzero := htangent iB hz
      rw [hBlin] at hzero
      exact hd2 hzero
    have hTne : (forms iT).eval x ≠ 0 := by
      intro hz
      have hzero := htangent iT hz
      rw [hTlin] at hzero
      exact hd2 (neg_eq_zero.mp hzero)
    have hBpos : 0 < (forms iB).eval x :=
      lt_of_le_of_ne hBnonneg (Ne.symm hBne)
    have hTpos : 0 < (forms iT).eval x :=
      lt_of_le_of_ne hTnonneg (Ne.symm hTne)
    by_cases hdpos : 0 < d.2
    · have hltB : crossingTime (forms iB) x d < 0 := by
        rw [crossingTime, hBlin]
        exact div_neg_of_neg_of_pos (by linarith) hdpos
      have hgtT : 0 < crossingTime (forms iT) x d := by
        rw [crossingTime, hTlin]
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      exact ⟨⟨_, mem_positiveCrossingTimes forms x d iT
        (by rw [hTlin]; exact neg_ne_zero.mpr hd2) hgtT⟩,
        ⟨_, mem_negativeCrossingTimes forms x d iB
          (by rw [hBlin]; exact hd2) hltB⟩⟩
    · have hdneg : d.2 < 0 := lt_of_le_of_ne (le_of_not_gt hdpos) hd2
      have hgtB : 0 < crossingTime (forms iB) x d := by
        rw [crossingTime, hBlin]
        exact div_pos_of_neg_of_neg (by linarith) hdneg
      have hltT : crossingTime (forms iT) x d < 0 := by
        rw [crossingTime, hTlin]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      exact ⟨⟨_, mem_positiveCrossingTimes forms x d iB
          (by rw [hBlin]; exact hd2) hgtB⟩,
        ⟨_, mem_negativeCrossingTimes forms x d iT
          (by rw [hTlin]; exact neg_ne_zero.mpr hd2) hltT⟩⟩

private theorem linePoint_neg_dir (x d : Point) (t : ℝ) :
    linePoint x (-d) t = linePoint x d (-t) := by
  apply Prod.ext <;> simp [linePoint]

private theorem interpolate_linePoint (x d : Point) (t₁ t₂ t : ℝ)
    (ht : t₁ < t₂) :
    interpolate (linePoint x d t₁) (linePoint x d t₂) ((t - t₁) / (t₂ - t₁)) =
      linePoint x d t := by
  apply Prod.ext <;> simp [interpolate, linePoint] <;>
    field_simp [ne_of_gt (sub_pos.mpr ht)] <;> ring

private theorem weaklyCompatible_linePoint_of_sign_eq {ι : Type*}
    (forms : ι → AffineForm) (x d : Point)
    (htangent : ∀ i, (forms i).eval x = 0 → (forms i).linearEval d = 0)
    {t : ℝ} (hsv : signVector forms (linePoint x d t) = signVector forms x) :
    weaklyCompatible forms (linePoint x d t) (signVector forms x) := by
  constructor
  · intro i
    right
    exact congrFun hsv i
  · intro i hi
    have hx0 : (forms i).eval x = 0 := sign_eq_zero_iff.mp hi
    have hlin := htangent i hx0
    rw [AffineForm.eval_linePoint, hx0, hlin]
    ring

/-- The first transverse cut on each side of `x` lies in the box, and the sign
vector stays constant between them. The value at `x` is bounded by the larger of
the endpoint values. -/
theorem lineWalk_bound {ι : Type*} [Fintype ι]
    (B : Box) (forms : ι → AffineForm) (F : Point → ℝ)
    (hF : ContinuousOn F B.contains)
    (hformula : HasOpenCellFormula B forms F)
    (hsides : B.hasSideForms forms) {x d : Point}
    (hx : x ∈ B.contains) (hd : d ≠ 0)
    (htangent : ∀ i, (forms i).eval x = 0 → (forms i).linearEval d = 0) :
    ∃ t₁ t₂, t₁ < 0 ∧ 0 < t₂ ∧
      (∀ t, t₁ < t → t < t₂ →
        signVector forms (linePoint x d t) = signVector forms x) ∧
      linePoint x d t₁ ∈ B.contains ∧ linePoint x d t₂ ∈ B.contains ∧
      (∃ i, (forms i).eval (linePoint x d t₁) = 0 ∧
        (forms i).linearEval d ≠ 0) ∧
      (∃ j, (forms j).eval (linePoint x d t₂) = 0 ∧
        (forms j).linearEval d ≠ 0) ∧
      F x ≤ max (F (linePoint x d t₁)) (F (linePoint x d t₂)) := by
  classical
  have hrightPair := crossingTimes_nonempty B forms hx hd hsides htangent
  have hright : (positiveCrossingTimes forms x d).Nonempty := hrightPair.1
  have hdneg : -d ≠ (0 : Point) := by
    intro hz
    apply hd
    exact neg_eq_zero.mp hz
  have htangentNeg : ∀ i, (forms i).eval x = 0 → (forms i).linearEval (-d) = 0 := by
    intro i hi
    have hlin := htangent i hi
    have hlinNeg : (forms i).linearEval (-d) = -(forms i).linearEval d := by
      simp [AffineForm.linearEval]
      ring
    rw [hlinNeg, hlin]
    ring
  have hleftPair := crossingTimes_nonempty B forms hx hdneg hsides htangentNeg
  have hleft : (positiveCrossingTimes forms x (-d)).Nonempty := hleftPair.1
  let s₁ := positiveStop forms x (-d) hleft
  let t₁ := -s₁
  let t₂ := positiveStop forms x d hright
  have hs₁ : 0 < s₁ := (positiveStop_spec forms x (-d) hleft).choose_spec.2.2
  have ht₂ : 0 < t₂ := (positiveStop_spec forms x d hright).choose_spec.2.2
  have ht₁ : t₁ < 0 := by dsimp [t₁]; exact neg_lt_zero.mpr hs₁
  have hleftWeak' := positiveEndpoint_weaklyCompatible forms x (-d) hleft htangentNeg
  have hleftBox' := positiveEndpoint_mem_box B forms x (-d) hleft htangentNeg hx hsides
  have hleftEq : linePoint x (-d) s₁ = linePoint x d t₁ := by
    rw [linePoint_neg_dir]
  have hleftWeak : weaklyCompatible forms (linePoint x d t₁) (signVector forms x) := by
    rw [← hleftEq]
    exact hleftWeak'
  have hleftBox : linePoint x d t₁ ∈ B.contains := by
    rw [← hleftEq]
    exact hleftBox'
  have hrightWeak := positiveEndpoint_weaklyCompatible forms x d hright htangent
  have hrightBox := positiveEndpoint_mem_box B forms x d hright htangent hx hsides
  have hsign : ∀ t, t₁ < t → t < t₂ →
      signVector forms (linePoint x d t) = signVector forms x := by
    intro t htleft htright
    by_cases htzero : t = 0
    · subst t
      simp [linePoint]
    · by_cases htpos : 0 < t
      · exact positiveInterior_signVector forms x d hright htangent htpos htright
      · have htneg' : t < 0 := lt_of_le_of_ne (le_of_not_gt htpos) htzero
        have hnegPos : 0 < -t := neg_pos.mpr htneg'
        have hnegLt : -t < s₁ := by
          dsimp [t₁] at htleft
          linarith
        have hsv := positiveInterior_signVector forms x (-d) hleft htangentNeg
          hnegPos hnegLt
        simpa [linePoint] using hsv
  have hleftCross := positiveStop_spec forms x (-d) hleft
  obtain ⟨i₁, hi₁lin, hi₁time, _⟩ := hleftCross
  have hrightCross := positiveStop_spec forms x d hright
  obtain ⟨i₂, hi₂lin, hi₂time, _⟩ := hrightCross
  have hi₁linD : (forms i₁).linearEval d ≠ 0 := by
    have hrel : (forms i₁).linearEval (-d) = -(forms i₁).linearEval d := by
      simp [AffineForm.linearEval]
      ring
    rw [hrel] at hi₁lin
    exact neg_ne_zero.mp hi₁lin
  have hleftZero : (forms i₁).eval (linePoint x d t₁) = 0 := by
    rw [← hleftEq]
    change (forms i₁).eval
      (linePoint x (-d) (positiveStop forms x (-d) hleft)) = 0
    rw [← hi₁time]
    exact eval_at_crossingTime (forms i₁) x (-d) hi₁lin
  have hrightZero : (forms i₂).eval (linePoint x d t₂) = 0 := by
    change (forms i₂).eval (linePoint x d (positiveStop forms x d hright)) = 0
    rw [← hi₂time]
    exact eval_at_crossingTime (forms i₂) x d hi₂lin
  have ht₁₂ : t₁ < t₂ := lt_trans ht₁ ht₂
  have hdenparam : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  have hboxAt (t : ℝ) (ht : t ∈ Set.Icc t₁ t₂) :
      linePoint x d t ∈ B.contains := by
    rw [← interpolate_linePoint x d t₁ t₂ t ht₁₂]
    have hparam0 : 0 ≤ (t - t₁) / (t₂ - t₁) :=
      div_nonneg (sub_nonneg.mpr ht.1) hdenparam.le
    have hparam1 : (t - t₁) / (t₂ - t₁) ≤ 1 := by
      rw [div_le_iff₀ hdenparam]
      linarith [ht.2]
    exact B.contains_interpolate hleftBox hrightBox hparam0 hparam1
  have hweakAt (t : ℝ) (ht : t ∈ Set.Icc t₁ t₂) :
      weaklyCompatible forms (linePoint x d t) (signVector forms x) := by
    by_cases hEqL : t = t₁
    · subst t
      exact hleftWeak
    · by_cases hEqR : t = t₂
      · subst t
        exact hrightWeak
      · have htL : t₁ < t := lt_of_le_of_ne ht.1 (Ne.symm hEqL)
        have htR : t < t₂ := lt_of_le_of_ne ht.2 hEqR
        exact weaklyCompatible_linePoint_of_sign_eq forms x d htangent (hsign t htL htR)
  obtain ⟨w, hw, hpush, _⟩ := inwardPush B forms hx
  obtain ⟨N, D, hclosed⟩ :=
    openCell_formula_extends_to_closed_compatible B forms F hF hformula hw
  have hclosedLine (t : ℝ) (ht : t ∈ Set.Icc t₁ t₂) :
      0 < D.eval (linePoint x d t) ∧
        F (linePoint x d t) =
          |N.eval (linePoint x d t)| / D.eval (linePoint x d t) := by
    have hweakPush : weaklyCompatible forms (linePoint x d t) (signVector forms w) := by
      rw [hpush]
      exact weaklyCompatible_pushSign B forms (hweakAt t ht)
    exact hclosed (linePoint x d t) (hboxAt t ht) hweakPush
  let a := N.linearEval d
  let b := N.eval x
  let c := D.linearEval d
  let e := D.eval x
  have hNline (t : ℝ) : N.eval (linePoint x d t) = a * t + b := by
    rw [AffineForm.eval_linePoint]
    dsimp [a, b]
    ring
  have hDline (t : ℝ) : D.eval (linePoint x d t) = c * t + e := by
    rw [AffineForm.eval_linePoint]
    dsimp [c, e]
    ring
  have hden (t : ℝ) (ht : t ∈ Set.Icc t₁ t₂) : 0 < c * t + e := by
    have h := (hclosedLine t ht).1
    rw [hDline] at h
    exact h
  have hparam (t : ℝ) (ht : t ∈ Set.Icc t₁ t₂) :
      F (linePoint x d t) = |affineQuotient a b c e t| := by
    have hFval := (hclosedLine t ht).2
    have hdenval := hden t ht
    have habs : |(a * t + b) / (c * t + e)| =
        |a * t + b| / (c * t + e) := by
      rw [abs_div, abs_of_pos hdenval]
    calc
      F (linePoint x d t) =
          |N.eval (linePoint x d t)| / D.eval (linePoint x d t) := hFval
      _ = |a * t + b| / (c * t + e) := by rw [hNline, hDline]
      _ = |(a * t + b) / (c * t + e)| := habs.symm
      _ = |affineQuotient a b c e t| := rfl
  have hzero : (0 : ℝ) ∈ Set.Icc t₁ t₂ := ⟨le_of_lt ht₁, le_of_lt ht₂⟩
  have hbound := abs_affineQuotient_le_max_endpoints a b c e t₁ t₂ 0
    (le_of_lt ht₁₂) hzero (by
      intro t ht
      exact hden t ht)
  have hxparam : F x = |affineQuotient a b c e 0| := by
    simpa [linePoint] using hparam 0 hzero
  have hleftParam : F (linePoint x d t₁) =
      |affineQuotient a b c e t₁| := hparam t₁ ⟨le_rfl, ht₁₂.le⟩
  have hrightParam : F (linePoint x d t₂) =
      |affineQuotient a b c e t₂| := hparam t₂ ⟨ht₁₂.le, le_rfl⟩
  rw [← hxparam, ← hleftParam, ← hrightParam] at hbound
  exact ⟨t₁, t₂, ht₁, ht₂, hsign, hleftBox, hrightBox,
    ⟨i₁, hleftZero, hi₁linD⟩, ⟨i₂, hrightZero, hi₂lin⟩, hbound⟩

end TDA.Persistence.AffineRatioArrangement
