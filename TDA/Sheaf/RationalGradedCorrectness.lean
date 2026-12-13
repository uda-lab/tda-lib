import TDA.Sheaf.RationalGraded
import TDA.Sheaf.BandIntervalCostTable
import Mathlib.Data.Rat.Cast.Order

/-!
# Real interpretation of rational graded charges

A positive real scale multiplies every endpoint and every finite charge in a direction.
-/

set_option autoImplicit false

namespace TDA.Sheaf.RationalGraded

open BandConvolution
open scoped ENNReal

/-- Interpret the rational endpoint data on the real line at a common positive scale. -/
noncomputable def realizeE (a : ℝ) (ha : 0 < a) : QE → IntervalEndpoints
  | .icc l r h => .icc (a * l) (a * r) (mul_le_mul_of_nonneg_left (Rat.cast_le.2 h) ha.le)
  | .ico l r h => .ico (a * l) (a * r) (mul_lt_mul_of_pos_left (Rat.cast_lt.2 h) ha)
  | .ioc l r h => .ioc (a * l) (a * r) (mul_lt_mul_of_pos_left (Rat.cast_lt.2 h) ha)
  | .ioo l r h => .ioo (a * l) (a * r) (mul_lt_mul_of_pos_left (Rat.cast_lt.2 h) ha)
  | .ici l => .ici (a * l)
  | .iic r => .iic (a * r)
  | .ioi l => .ioi (a * l)
  | .iio r => .iio (a * r)
  | .univ => .univ

/-- Multiply finite rational costs by the real scale before mapping into extended
nonnegative reals. Infinity is preserved. -/
noncomputable def scale (a : ℝ) (c : Cost) : ℝ≥0∞ :=
  c.recTopCoe ⊤ (fun t => ENNReal.ofReal (a * (t : ℝ)))

/-- The real interpretation is infinite precisely for an infinite input cost. -/
@[simp] theorem scale_eq_top_iff (a : ℝ) (c : Cost) : scale a c = ⊤ ↔ c = ⊤ := by
  cases c using WithTop.recTopCoe <;> simp [scale, ENNReal.ofReal_ne_top]

/-- The real interpretation preserves zero. -/
@[simp] theorem scale_zero (a : ℝ) : scale a 0 = 0 := by
  change ENNReal.ofReal (a * ((0 : ℚ) : ℝ)) = 0
  simp

/-- A positive common scale preserves cost bounds. -/
theorem scale_mono {a : ℝ} (ha : 0 < a) : Monotone (scale a) := by
  intro c d h
  cases d using WithTop.recTopCoe with
  | top => exact le_top
  | coe q =>
    cases c using WithTop.recTopCoe with
    | top => exact (WithTop.not_top_le_coe q h).elim
    | coe p =>
      exact ENNReal.ofReal_mono
        (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (WithTop.coe_le_coe.mp h)) ha.le)

private theorem scaledSub (a : ℝ) (x y : ℚ) :
    a * ((x - y : ℚ) : ℝ) = a * x - a * y := by
  rw [Rat.cast_sub, mul_sub]

private theorem scaledHalf (a : ℝ) (l r : ℚ) :
    a * (((r - l) / 2 : ℚ) : ℝ) = (a * r - a * l) / 2 := by
  rw [Rat.cast_div, Rat.cast_ofNat, ← mul_div_assoc, scaledSub]

private theorem scaledAbs {a : ℝ} (ha : 0 < a) (x y : ℚ) :
    a * ((|x - y| : ℚ) : ℝ) = |a * x - a * y| := by
  rw [← scaledSub, abs_mul, abs_of_pos ha, Rat.cast_abs]

private theorem scaledMax {a : ℝ} (ha : 0 < a) (x y : ℚ) :
    a * ((max x y : ℚ) : ℝ) = max (a * x) (a * y) :=
  (show Monotone (fun q : ℚ => a * (q : ℝ)) from
    fun _ _ h => mul_le_mul_of_nonneg_left (Rat.cast_le.mpr h) ha.le).map_max

private theorem scaledMin {a : ℝ} (ha : 0 < a) (x y : ℚ) :
    a * ((min x y : ℚ) : ℝ) = min (a * x) (a * y) :=
  (show Monotone (fun q : ℚ => a * (q : ℝ)) from
    fun _ _ h => mul_le_mul_of_nonneg_left (Rat.cast_le.mpr h) ha.le).map_min

/-- For any positive scale, the rational deletion charge realizes the real interval deletion
cost. -/
theorem drop_ok {a : ℝ} (ha : 0 < a) (E : QE) :
    scale a (dropCost E) = (realizeE a ha E).deletionCost := by
  cases E <;> first
  | rfl
  | exact congrArg ENNReal.ofReal (scaledHalf a _ _)

private theorem scale_jointDeletion {a : ℝ} (ha : 0 < a) (E G : QE) :
    scale a (max (dropCost E) (dropCost G)) =
      (realizeE a ha E).deletionCost ⊔ (realizeE a ha G).deletionCost := by
  rw [(scale_mono ha).map_max, drop_ok ha, drop_ok ha]

private theorem scale_gap {a : ℝ} (ha : 0 < a) (l u : ℚ) :
    scale a ↑(|l - u|) = ENNReal.ofReal |a * l - a * u| :=
  congrArg ENNReal.ofReal (scaledAbs ha l u)

private theorem scale_endpointGaps {a : ℝ} (ha : 0 < a) (l r u v : ℚ) :
    scale a ↑(max |l - u| |r - v|) =
      ENNReal.ofReal (max |a * l - a * u| |a * r - a * v|) := by
  change ENNReal.ofReal (a * ((max |l - u| |r - v| : ℚ) : ℝ)) = _
  rw [scaledMax ha, scaledAbs ha, scaledAbs ha]

private theorem scale_cappedEndpointGaps {a : ℝ} (ha : 0 < a) (l r u v : ℚ) :
    scale a ↑(min (max |l - u| |r - v|) (max ((r - l) / 2) ((v - u) / 2))) =
      ENNReal.ofReal (max |a * l - a * u| |a * r - a * v|) ⊓
        ENNReal.ofReal (max ((a * r - a * l) / 2) ((a * v - a * u) / 2)) := by
  change ENNReal.ofReal
    (a * ((min (max |l - u| |r - v|) (max ((r - l) / 2) ((v - u) / 2)) : ℚ) : ℝ)) = _
  rw [scaledMin ha, scaledMax ha, scaledMax ha, scaledAbs ha, scaledAbs ha,
    scaledHalf, scaledHalf, ENNReal.ofReal_min]

private theorem same_ok {a : ℝ} (ha : 0 < a) (E G : QE) (i : ℤ) :
    scale a (same E G) = (realizeE a ha E).totalPairCost (realizeE a ha G) i i := by
  simp only [IntervalEndpoints.totalPairCost, lt_irrefl, ite_false]
  have hd := scale_jointDeletion ha E G
  cases E <;> cases G
  case icc.icc | ioo.ioo =>
    rename_i l r h u v g
    exact scale_endpointGaps ha l r u v
  case ico.ico | ioc.ioc =>
    rename_i l r h u v g
    exact scale_cappedEndpointGaps ha l r u v
  case ici.ici | iic.iic | ioi.ioi | iio.iio =>
    rename_i l u
    exact scale_gap ha l u
  case univ.univ =>
    exact scale_zero a
  all_goals exact hd

private theorem lower_ok {a : ℝ} (ha : 0 < a) (E G : QE) (i j : ℤ) (hij : i < j) :
    scale a (lower E G i j) = (realizeE a ha E).totalPairCost (realizeE a ha G) i j := by
  rw [IntervalEndpoints.totalPairCost, ite_eq_left hij]
  change _ = if i + 1 < j ∨ (realizeE a ha E).hasDegreeOneOutput = false
    then (realizeE a ha E).deletionCost ⊔ (realizeE a ha G).deletionCost else _
  unfold lower
  by_cases hgap : i + 1 < j
  · rw [ite_eq_left hgap, ite_eq_left (Or.inl hgap)]
    exact scale_jointDeletion ha E G
  · rw [ite_eq_right hgap]
    have hd := scale_jointDeletion ha E G
    cases E <;> simp only [realizeE, IntervalEndpoints.hasDegreeOneOutput, hgap, false_or,
      Bool.true_eq_false, ite_true, ite_false]
    case ioo l r h =>
      have ht := hd.trans (top_sup_eq _)
      cases G
      case icc u v g =>
        change ENNReal.ofReal (a * ((max (r - u) (v - l) : ℚ) : ℝ)) = _
        rw [scaledMax ha, scaledSub, scaledSub]
      all_goals exact ht
    all_goals exact hd

/-- For any positive scale and integer degrees, the rational pair charge realizes the real
band cost of the two scaled intervals. -/
theorem pair_ok {a : ℝ} (ha : 0 < a) (E G : QE) (i j : ℤ) :
    scale a (pair (E, i) (G, j)) =
      (realizeE a ha E).totalPairCost (realizeE a ha G) i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa only [pair, ite_eq_left hij] using lower_ok ha E G i j hij
  · simpa only [pair, lt_irrefl, ite_false] using same_ok ha E G i
  · rw [pair, ite_eq_right (not_lt_of_gt hji), ite_eq_left hji]
    rw [IntervalEndpoints.totalPairCost, ite_eq_right (not_lt_of_gt hji), ite_eq_left hji]
    simpa only [IntervalEndpoints.totalPairCost, ite_eq_left hji] using lower_ok ha G E j i hji

end TDA.Sheaf.RationalGraded
