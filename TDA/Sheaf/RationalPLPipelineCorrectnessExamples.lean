import TDA.Sheaf.RationalPLPipelineCorrectness
import TDA.Sheaf.RationalPLPipelineExamples

/-!
# Certified fixtures for the finite rational PL reference pipeline

These fixtures record exact projected barcode supports and matching bounds for the listed
small rational inputs. They make no performance claim.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory
open scoped ENNReal

namespace TDA.Sheaf.RationalPLPipeline

open RationalPLStars RationalPLBarcode RationalGraded RationalPointProjection
open BandConvolution (distanceB IntervalEndpoints)

variable {n m : ℕ}

attribute [local instance] HasDerivedCategory.standard
attribute [local irreducible] bars best run row proj projectedSets planeDistance

private theorem singleton_run_correct (X : PL n) (Y : PL m) {rs : List Row}
    {c : Cost} {q : ℝ≥0∞}
    (h : run X Y [x] = some (rs, c)) (hc : val c = q ^ 2) :
    distanceB (proj X x) (proj Y x) = q ∧ q ≤ planeDistance X Y := by
  obtain ⟨_, he, hb⟩ := run_ok X Y h
  have hs : StrictMono (fun d : ℝ≥0∞ => d ^ 2) :=
    WithTop.pow_right_strictMono (α := NNReal) (n := 2) (by decide)
  rw [hc] at he hb
  refine ⟨hs.injective ?_, hs.le_iff_le.mp hb⟩
  simpa using he.symm

private theorem val_rat (t : ℚ) : val (t : Cost) = ENNReal.ofReal (t : ℝ) := by
  change ENNReal.ofReal (1 * (t : ℝ)) = _
  rw [one_mul]

private theorem val_quarter : val ((1 / 4 : ℚ) : Cost) = (1 / 2 : ℝ≥0∞) ^ 2 := by
  rw [val_rat, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
  norm_num

private theorem val_half : val ((1 / 2 : ℚ) : Cost) = (1 / 2 : ℝ≥0∞) := by
  rw [val_rat, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private theorem val_four : val 4 = (2 : ℝ≥0∞) ^ 2 := by
  change val ((4 : ℚ) : Cost) = _
  rw [val_rat, Rat.cast_ofNat, ENNReal.ofReal_ofNat]
  norm_num

private theorem val_top : val ⊤ = (⊤ : ℝ≥0∞) ^ 2 := by
  rw [ENNReal.top_pow (n := 2) (by decide)]
  exact (scale_eq_top_iff 1 ⊤).mpr rfl

private theorem sx : s x = 1 := by simp [s, x, directionSq]

private theorem supports_cons (a : ℝ) (ha : 0 < a) (b : Bar) (bs : List Bar) (z : ℤ) :
    supports a ha (b :: bs) z =
      if z = b.2 then (realizeE a ha b.1).support ::ₘ supports a ha bs z
      else supports a ha bs z := by
  simp only [supports, ← Multiset.cons_coe]
  by_cases h : z = b.2
  · rw [ite_eq_left h, Multiset.filter_cons_of_pos (p := fun u : Bar => u.2 = z) (a := b) _
      h.symm, Multiset.map_cons]
  · rw [ite_eq_right h, Multiset.filter_cons_of_neg (p := fun u : Bar => u.2 = z) (a := b) _
      (Ne.symm h)]

private theorem supports_nil (a : ℝ) (ha : 0 < a) (z : ℤ) : supports a ha [] z = 0 := by
  simp [supports]

/-- The triangle boundary has one closed and one open interval, both in degree zero. -/
theorem projected_T (z : ℤ) :
    projectedSets T x (by decide) z =
      if z = 0 then {Set.Icc 0 2, Set.Ioo 0 2} else 0 := by
  rw [← projected_bars_ok T (v := x) (by decide) z, bars_T]
  by_cases h : z = 0
  · subst z
    simp [supports_cons, supports_nil, realizeE, IntervalEndpoints.support, sx]
  · simp [supports_cons, supports_nil, h]

/-- The filled triangle has its closed degree-zero interval and no other bars. -/
theorem projected_D (z : ℤ) :
    projectedSets D x (by decide) z = if z = 0 then {Set.Icc 0 2} else 0 := by
  rw [← projected_bars_ok D (v := x) (by decide) z, bars_D]
  by_cases h : z = 0
  · subst z
    simp [supports_cons, supports_nil, realizeE, IntervalEndpoints.support, sx]
  · simp [supports_cons, supports_nil, h]

/-- The constant triangle has singleton bars in degrees zero and one. -/
theorem projected_C (z : ℤ) :
    projectedSets C x (by decide) z =
      if z = 0 ∨ z = 1 then {{1}} else 0 := by
  rw [← projected_bars_ok C (v := x) (by decide) z, bars_C]
  by_cases h : z = 0
  · subst z
    simp [supports_cons, supports_nil, realizeE, IntervalEndpoints.support, sx]
  · by_cases h' : z = 1
    · subst z
      simp [supports_cons, supports_nil, realizeE, IntervalEndpoints.support, sx]
    · simp [supports_cons, supports_nil, h, h']

/-- The path with a strict middle maximum has a half-open right interval. -/
theorem projected_P (z : ℤ) :
    projectedSets P x (by decide) z =
      if z = 0 then {Set.Icc 0 2, Set.Ico 1 2} else 0 := by
  rw [← projected_bars_ok P (v := x) (by decide) z, bars_P]
  by_cases h : z = 0
  · subst z
    simp [supports_cons, supports_nil, realizeE, IntervalEndpoints.support, sx]
  · simp [supports_cons, supports_nil, h]

/-- The plateau path retains only its closed degree-zero interval. -/
theorem projected_Q (z : ℤ) :
    projectedSets Q x (by decide) z = if z = 0 then {Set.Icc 0 2} else 0 := by
  rw [← projected_bars_ok Q (v := x) (by decide) z, bars_Q]
  by_cases h : z = 0
  · subst z
    simp [supports_cons, supports_nil, realizeE, IntervalEndpoints.support, sx]
  · simp [supports_cons, supports_nil, h]

/-- Reflection changes the path's half-open interval to an open-left, closed-right one. -/
theorem projected_R (z : ℤ) :
    projectedSets R x (by decide) z =
      if z = 0 then {Set.Icc (-2) 0, Set.Ioc (-2) (-1)} else 0 := by
  rw [← projected_bars_ok R (v := x) (by decide) z, bars_R]
  by_cases h : z = 0
  · subst z
    simp [supports_cons, supports_nil, realizeE, IntervalEndpoints.support, sx]
  · simp [supports_cons, supports_nil, h]

/-- The diagonal cloud fixture retains both tied singleton bars after unit normalization. -/
theorem projected_Bg (z : ℤ) :
    projectedSets B g (by decide) z = if z = 0 then {{s g}, {s g}} else 0 := by
  rw [← projected_bars_ok B (v := g) (by decide) z, bars_Bg]
  by_cases h : z = 0
  · subst z
    simp [supports_cons, supports_nil, realizeE, IntervalEndpoints.support]
  · simp [supports_cons, supports_nil, h]

/-- The triangle boundary and its constant version match at distance one in the
normalized horizontal height, giving the same lower bound for planar convolution. -/
theorem distance_T_C :
    distanceB (proj T x) (proj C x) = 1 ∧ 1 ≤ planeDistance T C := by
  exact singleton_run_correct T C run_T_C (by
    change val ((1 : ℚ) : Cost) = (1 : ℝ≥0∞) ^ 2
    rw [val_rat, Rat.cast_one, ENNReal.ofReal_one, one_pow])

/-- The missing open essential bar makes the boundary-to-filled comparison infinite. -/
theorem distance_T_D :
    distanceB (proj T x) (proj D x) = ⊤ ∧ ⊤ ≤ planeDistance T D := by
  exact singleton_run_correct T D run_T_D val_top

/-- The constant cycle's degree-one essential bar is unmatched by the filled triangle. -/
theorem distance_D_C :
    distanceB (proj D x) (proj C x) = ⊤ ∧ ⊤ ≤ planeDistance D C := by
  exact singleton_run_correct D C run_D_C val_top

/-- The degree-one bar of the constant cycle is unmatched by a point. -/
theorem distance_C_point :
    distanceB (proj C x) (proj point x) = ⊤ ∧ ⊤ ≤ planeDistance C point := by
  exact singleton_run_correct C point run_C_point val_top

/-- The half-open endpoint regression gives an unsquared distance of one half. -/
theorem distance_P_Q :
    distanceB (proj P x) (proj Q x) = 1 / 2 ∧ 1 / 2 ≤ planeDistance P Q := by
  exact singleton_run_correct P Q run_P_Q val_quarter

/-- The path-to-filled comparison has the same half-open deletion cost. -/
theorem distance_P_D :
    distanceB (proj P x) (proj D x) = 1 / 2 ∧ 1 / 2 ≤ planeDistance P D := by
  exact singleton_run_correct P D run_P_D val_quarter

/-- The reflected path and the plateau path are two units apart. -/
theorem distance_R_Q :
    distanceB (proj R x) (proj Q x) = 2 ∧ 2 ≤ planeDistance R Q := by
  exact singleton_run_correct R Q run_R_Q val_four

/-- The two endpoint regressions are two units apart. -/
theorem distance_P_R :
    distanceB (proj P x) (proj R x) = 2 ∧ 2 ≤ planeDistance P R := by
  exact singleton_run_correct P R run_P_R val_four

/-- Empty PL inputs have zero projected distance and satisfy the planar lower bound. -/
theorem distance_emptyPL_emptyPL :
    distanceB (proj emptyPL x) (proj emptyPL x) = 0 ∧
      0 ≤ planeDistance emptyPL emptyPL := by
  exact singleton_run_correct emptyPL emptyPL run_emptyPL_emptyPL (by simp [val])

/-- Unequal numbers of coincident point bars force infinite projected distance. -/
theorem distance_point_doublePoint :
    distanceB (proj point x) (proj doublePoint x) = ⊤ ∧
      ⊤ ≤ planeDistance point doublePoint := by
  exact singleton_run_correct point doublePoint run_point_doublePoint
    val_top

/-- The two axis projections of the crossed point clouds have zero distance. -/
theorem distance_axes :
    distanceB (proj A x) (proj B x) = 0 ∧ distanceB (proj A y) (proj B y) = 0 := by
  have he := (run_ok A B run_axes).2.1
  have hsq : (⨆ v ∈ [x, y], distanceB (proj A v) (proj B v)) ^ 2 = 0 ^ 2 := by
    calc
      _ = val (0 : Cost) := he.symm
      _ = 0 ^ 2 := by rw [val, scale_zero]; norm_num
  have hz : (⨆ v ∈ [x, y], distanceB (proj A v) (proj B v)) = 0 :=
    (WithTop.pow_right_strictMono (α := NNReal) (n := 2) (by decide)).injective hsq
  simpa [iSup_or, iSup_sup_eq] using hz

/-- The unit diagonal gives squared distance one half and the same lower bound
on the squared planar convolution distance. -/
theorem distance_clouds :
    distanceB (proj A g) (proj B g) ^ 2 = 1 / 2 ∧
      1 / 2 ≤ planeDistance A B ^ 2 := by
  obtain ⟨_, he, hb⟩ := run_ok A B run_clouds
  refine ⟨?_, val_half.ge.trans hb⟩
  simpa [iSup_or, iSup_sup_eq, distance_axes.1, distance_axes.2] using he.symm.trans val_half

/-- Repeating the diagonal direction leaves the squared supremum unchanged. -/
theorem distance_repeat :
    (⨆ v ∈ [x, y, g, g], distanceB (proj A v) (proj B v)) ^ 2 = 1 / 2 :=
  (run_ok A B run_repeat).2.1.symm.trans val_half

end TDA.Sheaf.RationalPLPipeline
