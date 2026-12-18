import TDA.Persistence.AffineRatioArrangement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Basic

set_option autoImplicit false

noncomputable section

namespace TDA.Persistence.AffineRatioArrangement

open Filter
open scoped Topology

/-- A compatible scalar interpolation has the sign of its second endpoint. -/
theorem sign_interpolate (a b t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hcompat : SignType.sign a = 0 ∨ SignType.sign a = SignType.sign b) :
    SignType.sign ((1 - t) * a + t * b) = SignType.sign b := by
  rcases SignType.trichotomy (SignType.sign b) with hbneg | hbzero | hbpos
  · have hb : b < 0 := sign_eq_neg_one_iff.mp hbneg
    have ha : a ≤ 0 := by
      rcases hcompat with ha | ha
      · exact le_of_eq (sign_eq_zero_iff.mp ha)
      · exact le_of_lt (sign_eq_neg_one_iff.mp (ha.trans hbneg))
    have hval : (1 - t) * a + t * b < 0 := by
      have hleft : (1 - t) * a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) ha
      have hright : t * b < 0 := mul_neg_of_pos_of_neg ht hb
      linarith
    rw [sign_neg hval]
    exact hbneg.symm
  · have hb : b = 0 := sign_eq_zero_iff.mp hbzero
    have ha0 : SignType.sign a = 0 := by
      rcases hcompat with ha | ha
      · exact ha
      · simpa [hbzero] using ha
    have ha : a = 0 := sign_eq_zero_iff.mp ha0
    simp [ha, hb]
  · have hb : 0 < b := sign_eq_one_iff.mp hbpos
    have ha : 0 ≤ a := by
      rcases hcompat with ha | ha
      · simp [sign_eq_zero_iff.mp ha]
      · exact (sign_eq_one_iff.mp (ha.trans hbpos)).le
    have hval : 0 < (1 - t) * a + t * b := by
      have hleft : 0 ≤ (1 - t) * a :=
        mul_nonneg (sub_nonneg.mpr ht1) ha
      have hright : 0 < t * b := mul_pos ht hb
      linarith
    rw [sign_pos hval]
    exact hbpos.symm

/-- Interpolation from a closed-box point to an open-box point lies in the open box
for every positive parameter at most one. -/
theorem interpolate_openBox (B : Box) {x w : Point} {t : ℝ}
    (hx : x ∈ B.contains) (hw : w ∈ B.openContains)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    interpolate x w t ∈ B.openContains := by
  change B.pLo < (1 - t) * x.1 + t * w.1 ∧
    (1 - t) * x.1 + t * w.1 < B.pHi ∧
    B.qLo < (1 - t) * x.2 + t * w.2 ∧
    (1 - t) * x.2 + t * w.2 < B.qHi
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx' := hx.1
    have hw' := hw.1
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx'),
      mul_pos ht (sub_pos.mpr hw')]
  · have hx' := hx.2.1
    have hw' := hw.2.1
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx'),
      mul_pos ht (sub_pos.mpr hw')]
  · have hx' := hx.2.2.1
    have hw' := hw.2.2.1
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx'),
      mul_pos ht (sub_pos.mpr hw')]
  · have hx' := hx.2.2.2
    have hw' := hw.2.2.2
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx'),
      mul_pos ht (sub_pos.mpr hw')]

/-- A compatible segment from the box to an open sign class has the class's sign
vector at every positive parameter. -/
theorem interpolate_openBox_and_sign {ι : Type*} (B : Box)
    (forms : ι → AffineForm) {x w : Point} {t : ℝ}
    (hx : x ∈ B.contains) (hw : w ∈ B.openContains)
    (hc : weaklyCompatible forms x (signVector forms w))
    (ht : 0 < t) (ht1 : t ≤ 1) :
    interpolate x w t ∈ B.openContains ∧
      signVector forms (interpolate x w t) = signVector forms w := by
  refine ⟨interpolate_openBox B hx hw ht ht1, ?_⟩
  funext i
  change SignType.sign ((forms i).eval (interpolate x w t)) =
    SignType.sign ((forms i).eval w)
  rw [AffineForm.eval_interpolate]
  apply sign_interpolate
  · exact ht
  · exact ht1
  · exact hc.1 i

private theorem AffineForm.continuous_eval (f : AffineForm) :
    Continuous fun x : Point => f.eval x := by
  unfold AffineForm.eval
  fun_prop

/-- A cell's open-box formula extends to every weakly compatible point of the closed
box, including its boundary faces. -/
theorem closure_formula {ι : Type*} (B : Box) (forms : ι → AffineForm)
    (F : Point → ℝ) (hF : ContinuousOn F B.contains) {w x : Point}
    (hw : w ∈ B.openContains) (hx : x ∈ B.contains)
    (hc : weaklyCompatible forms x (signVector forms w))
    (N D : AffineForm)
    (hD : ∀ z, z ∈ B.contains →
      weaklyCompatible forms z (signVector forms w) → 0 < D.eval z)
    (hcell : ∀ y, y ∈ B.openContains →
      signVector forms y = signVector forms w →
      F y = |N.eval y| / D.eval y) :
    F x = |N.eval x| / D.eval x := by
  let τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let z : ℕ → Point := fun n => interpolate x w (τ n)
  have hτ : Tendsto τ atTop (𝓝 0) := by
    simpa [τ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hτpos (n : ℕ) : 0 < τ n := by
    dsimp [τ]
    exact one_div_pos.mpr (by positivity)
  have hτle (n : ℕ) : τ n ≤ 1 := by
    dsimp [τ]
    have hden : 1 ≤ (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    calc
      1 / ((n : ℝ) + 1) ≤ 1 / 1 := one_div_le_one_div_of_le zero_lt_one hden
      _ = 1 := by norm_num
  have hwK : w ∈ B.contains := by
    exact ⟨le_of_lt hw.1, le_of_lt hw.2.1, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
  have hzcoord : Tendsto (fun n => 1 - τ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hτ
  have hp : Tendsto (fun n => (1 - τ n) * x.1 + τ n * w.1) atTop (𝓝 x.1) := by
    simpa using (hzcoord.mul_const x.1).add (hτ.mul_const w.1)
  have hq : Tendsto (fun n => (1 - τ n) * x.2 + τ n * w.2) atTop (𝓝 x.2) := by
    simpa using (hzcoord.mul_const x.2).add (hτ.mul_const w.2)
  have hz : Tendsto z atTop (𝓝 x) := by
    simpa [z, interpolate] using hp.prodMk_nhds hq
  have hzK (n : ℕ) : z n ∈ B.contains := by
    exact B.contains_interpolate hx hwK (le_of_lt (hτpos n)) (hτle n)
  have hzWithin : Tendsto z atTop (𝓝[B.contains] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Filter.Eventually.of_forall hzK⟩
  have hFseq : Tendsto (fun n => F (z n)) atTop (𝓝 (F x)) :=
    Filter.Tendsto.comp (hF x hx) hzWithin
  have hNseq : Tendsto (fun n => N.eval (z n)) atTop (𝓝 (N.eval x)) :=
    Filter.Tendsto.comp (N.continuous_eval.continuousAt (x := x)) hz
  have hDseq : Tendsto (fun n => D.eval (z n)) atTop (𝓝 (D.eval x)) :=
    Filter.Tendsto.comp (D.continuous_eval.continuousAt (x := x)) hz
  have hDx : 0 < D.eval x := hD x hx hc
  have hratio : Tendsto (fun n => |N.eval (z n)| / D.eval (z n)) atTop
      (𝓝 (|N.eval x| / D.eval x)) := by
    have hnum : Tendsto (fun n => |N.eval (z n)|) atTop (𝓝 |N.eval x|) :=
      Filter.Tendsto.comp (continuous_abs.continuousAt (x := N.eval x)) hNseq
    exact hnum.div hDseq (ne_of_gt hDx)
  have hformula (n : ℕ) : F (z n) = |N.eval (z n)| / D.eval (z n) := by
    have hseg := interpolate_openBox_and_sign B forms hx hw hc (hτpos n) (hτle n)
    exact hcell (z n) hseg.1 hseg.2
  have hFseq' := hFseq.congr' (Filter.Eventually.of_forall hformula)
  exact tendsto_nhds_unique hFseq' hratio

/-- For each open-box sign vector, one pair of affine forms gives the formula on all
weakly compatible points of the closed box. -/
theorem openCell_formula_extends_to_closed_compatible {ι : Type*} (B : Box)
    (forms : ι → AffineForm) (F : Point → ℝ)
    (hF : ContinuousOn F B.contains) (hformula : HasOpenCellFormula B forms F)
    {w : Point} (hw : w ∈ B.openContains) :
    ∃ N D : AffineForm, ∀ x, x ∈ B.contains →
      weaklyCompatible forms x (signVector forms w) →
      0 < D.eval x ∧ F x = |N.eval x| / D.eval x := by
  obtain ⟨N, D, hD, hcell⟩ := hformula w hw
  refine ⟨N, D, ?_⟩
  intro x hx hc
  exact ⟨hD x hx hc, closure_formula B forms F hF hw hx hc N D hD hcell⟩

end TDA.Persistence.AffineRatioArrangement
