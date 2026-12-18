import TDA.Persistence.AffineRatioArrangementClosure
import Mathlib.Basic.Sign.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FunProp

set_option autoImplicit false

noncomputable section

namespace TDA.Persistence.AffineRatioArrangement

open Filter
open scoped Topology

/-- Replace zero signs by the corresponding signs at the box center. -/
def pushSign {ι : Type*} (B : Box) (forms : ι → AffineForm)
    (σ : ι → SignType) : ι → SignType :=
  fun i => if σ i = 0 then SignType.sign ((forms i).eval B.center) else σ i

/-- Weak compatibility is preserved when zero signs are replaced by the signs at
the box center. -/
theorem weaklyCompatible_pushSign {ι : Type*} (B : Box)
    (forms : ι → AffineForm) {x : Point} {σ : ι → SignType}
    (hc : weaklyCompatible forms x σ) :
    weaklyCompatible forms x (pushSign B forms σ) := by
  constructor
  · intro i
    by_cases hσ : σ i = 0
    · left
      exact sign_eq_zero_iff.mpr (hc.2 i hσ)
    · simpa [pushSign, hσ] using hc.1 i
  · intro i hi
    by_cases hσ : σ i = 0
    · exact hc.2 i hσ
    · simp [pushSign, hσ] at hi

private theorem eventually_sign_interpolate_center {ι : Type*} (B : Box)
    (forms : ι → AffineForm) (x : Point) (i : ι) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      SignType.sign ((forms i).eval (interpolate x B.center t)) =
        pushSign B forms (signVector forms x) i := by
  let f : ℝ → ℝ := fun t => (forms i).eval (interpolate x B.center t)
  have hf : Continuous f := by
    dsimp [f, AffineForm.eval, interpolate]
    fun_prop
  have hf0 : f 0 = (forms i).eval x := by
    simp [f, AffineForm.eval, interpolate]
  by_cases hzero : (forms i).eval x = 0
  · have hformula (t : ℝ) : f t = t * (forms i).eval B.center := by
      rw [show f t = (forms i).eval (interpolate x B.center t) by rfl]
      rw [AffineForm.eval_interpolate, hzero]
      ring
    filter_upwards [self_mem_nhdsWithin] with t ht
    change SignType.sign (f t) = pushSign B forms (signVector forms x) i
    rw [hformula t, sign_mul, sign_pos ht]
    simp [pushSign, signVector, hzero]
  · rcases lt_or_gt_of_ne hzero with hneg | hpos
    · have hneg' : f 0 < 0 := by simpa [hf0] using hneg
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), f t < 0 :=
        (hf.continuousAt (x := 0)).eventually (isOpen_Iio.mem_nhds hneg')
      filter_upwards [hnear.filter_mono inf_le_left] with t ht
      change SignType.sign (f t) = pushSign B forms (signVector forms x) i
      rw [sign_neg ht]
      have hs : SignType.sign ((forms i).eval x) ≠ 0 := by
        intro hs
        exact hzero (sign_eq_zero_iff.mp hs)
      simp [pushSign, signVector, sign_neg hneg]
    · have hpos' : 0 < f 0 := by simpa [hf0] using hpos
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t :=
        (hf.continuousAt (x := 0)).eventually (isOpen_Ioi.mem_nhds hpos')
      filter_upwards [hnear.filter_mono inf_le_left] with t ht
      change SignType.sign (f t) = pushSign B forms (signVector forms x) i
      rw [sign_pos ht]
      have hs : SignType.sign ((forms i).eval x) ≠ 0 := by
        intro hs
        exact hzero (sign_eq_zero_iff.mp hs)
      simp [pushSign, signVector, sign_pos hpos]

/-- Move a closed-box point inward to an open-box point with its zero signs replaced
by the signs at the center. The result depends only on the original sign vector. -/
theorem inwardPush {ι : Type*} [Fintype ι] (B : Box)
    (forms : ι → AffineForm) {x : Point} (hx : x ∈ B.contains) :
    ∃ w, w ∈ B.openContains ∧
      signVector forms w = pushSign B forms (signVector forms x) ∧
      weaklyCompatible forms x (signVector forms w) := by
  let τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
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
  have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      SignType.sign ((forms i).eval (interpolate x B.center t)) =
        pushSign B forms (signVector forms x) i :=
    eventually_all.2 fun i => eventually_sign_interpolate_center B forms x i
  have hτwithin : Tendsto τ atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hτ, Filter.Eventually.of_forall ?_⟩
    intro n
    exact Set.mem_Ioi.mpr (hτpos n)
  obtain ⟨n, hn⟩ := hτwithin.eventually hsign |>.exists
  let w := interpolate x B.center (τ n)
  have hw : w ∈ B.openContains := by
    dsimp [w]
    exact interpolate_openBox B hx B.center_mem_openContains (hτpos n) (hτle n)
  have hvec : signVector forms w = pushSign B forms (signVector forms x) := by
    funext i
    exact hn i
  refine ⟨w, hw, hvec, ?_⟩
  rw [hvec]
  apply weaklyCompatible_pushSign B forms
  constructor
  · intro i
    right
    rfl
  · intro i hi
    exact sign_eq_zero_iff.mp (by simpa [signVector] using hi)

end TDA.Persistence.AffineRatioArrangement
