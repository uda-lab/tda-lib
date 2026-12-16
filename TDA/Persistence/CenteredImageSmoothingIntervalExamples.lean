import TDA.Persistence.CenteredImageSmoothingRank
import TDA.Persistence.SupportInterval

set_option autoImplicit false

universe u

namespace TDA.Persistence.CenteredImageSmoothing.Examples

open CategoryTheory.Limits
open scoped NNReal

variable {k : Type u} [Field k]

/-- The field-valued support-interval module on the closed interval `[a, b]`. -/
noncomputable abbrev closedIntervalModule (a b : ℝ) :
    PModule.{u,0,u} k ℝ :=
  SupportInterval.module (Set.Icc a b) Set.ordConnected_Icc

/-- The field-valued support-interval module on the closed ray `[a, ∞)`. -/
noncomputable abbrev rightRayModule (a : ℝ) : PModule.{u,0,u} k ℝ :=
  SupportInterval.module (Set.Ici a) Set.ordConnected_Ici

/-- The interval module on `[a, a + 2η]`, whose smoothing has a singleton fiber. -/
noncomputable abbrev equalityIntervalModule (a : ℝ) (η : ℝ≥0) :
    PModule.{u,0,u} k ℝ :=
  closedIntervalModule a (a + 2 * (η : ℝ))

private theorem supportModule_qTame (S : Set ℝ) (hS : S.OrdConnected) :
    (SupportInterval.module (k := k) S hS).QTame := by
  classical
  apply PModule.qTame_of_finiteDimensional
  intro t
  change FiniteDimensional k (SupportInterval.fiber S t)
  infer_instance

private theorem supportMap_finrank_one (S : Set ℝ) (hS : S.OrdConnected)
    {s t : ℝ} (hst : s ≤ t) (hs : s ∈ S) (ht : t ∈ S) :
    Module.finrank k (persistenceImage (SupportInterval.module (k := k) S hS) hst) = 1 := by
  have hinj : Function.Injective (structureMapLinear
      (SupportInterval.module (k := k) S hS) hst) := by
    intro x y hxy
    apply Subtype.ext
    have hx := SupportInterval.structureMap_val (k := k) S hS hst x
    have hy := SupportInterval.structureMap_val (k := k) S hS hst y
    have hval := congrArg (fun z : SupportInterval.fiber (k := k) S t => (z : k)) hxy
    calc
      (x : k) = (structureMapLinear (SupportInterval.module (k := k) S hS) hst x : k) := by
        simpa [ht] using hx.symm
      _ = (structureMapLinear (SupportInterval.module (k := k) S hS) hst y : k) := hval
      _ = (y : k) := by simpa [ht] using hy
  change Module.finrank k (LinearMap.range
    (structureMapLinear (SupportInterval.module (k := k) S hS) hst)) = 1
  rw [LinearMap.finrank_range_of_inj hinj]
  classical
  change Module.finrank k (SupportInterval.fiber S s) = 1
  have hfiber : SupportInterval.fiber (k := k) S s = ⊤ := by
    simp [SupportInterval.fiber, hs]
  let e : SupportInterval.fiber (k := k) S s ≃ₗ[k] k :=
    (LinearEquiv.ofEq (SupportInterval.fiber (k := k) S s) ⊤ hfiber).trans
      Submodule.topEquiv
  exact e.finrank_eq.trans (Module.finrank_self k)

private theorem closedInterval_qTame (a b : ℝ) :
    (closedIntervalModule (k := k) a b).QTame :=
  supportModule_qTame (Set.Icc a b) Set.ordConnected_Icc

private theorem rightRay_qTame (a : ℝ) :
    (rightRayModule (k := k) a).QTame :=
  supportModule_qTame (Set.Ici a) Set.ordConnected_Ici

/-- The fibers of an interval smoothing are nonzero exactly on the eroded closed interval. -/
theorem closedInterval_smoothed_nonzero_iff (η : ℝ≥0) (a b : ℝ) (t : ℝ) :
    ¬ IsZero ((module η (closedIntervalModule (k := k) a b)).obj t) ↔
      a + (η : ℝ) ≤ t ∧ t ≤ b - (η : ℝ) := by
  rw [isZero_obj_iff_structureMap_eq_zero]
  let h : t - (η : ℝ) ≤ t + (η : ℝ) := by linarith [η.coe_nonneg]
  change structureMapLinear
      (SupportInterval.module (k := k) (Set.Icc a b) Set.ordConnected_Icc) h ≠ 0 ↔ _
  have hzero := SupportInterval.structureMap_eq_zero_iff (k := k) (Set.Icc a b)
    Set.ordConnected_Icc h
  have hendpoints :
      (t - (η : ℝ) ∈ Set.Icc a b ∧ t + (η : ℝ) ∈ Set.Icc a b) ↔
        (a + (η : ℝ) ≤ t ∧ t ≤ b - (η : ℝ)) := by
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨⟨hsa, hsb⟩, ⟨hta, htb⟩⟩
      constructor <;> linarith
    · rintro ⟨hlo, hhi⟩
      constructor
      · constructor <;> linarith [η.coe_nonneg]
      · constructor <;> linarith [η.coe_nonneg]
  exact (not_congr hzero).trans (not_not.trans hendpoints)

/-- A closed interval wider than `2η` retains its midpoint after smoothing. -/
theorem closedInterval_wide_midpoint_nonzero (η : ℝ≥0) (a b : ℝ)
    (hwidth : 2 * (η : ℝ) < b - a) :
    ¬ IsZero ((module η (closedIntervalModule (k := k) a b)).obj ((a + b) / 2)) := by
  apply (closedInterval_smoothed_nonzero_iff η a b ((a + b) / 2)).2
  constructor <;> linarith

/-- Every fiber vanishes when a closed interval is narrower than `2η`. -/
theorem closedInterval_narrow_smoothed_zero (η : ℝ≥0) (a b : ℝ)
    (hwidth : b - a < 2 * (η : ℝ)) (t : ℝ) :
    IsZero ((module η (closedIntervalModule (k := k) a b)).obj t) := by
  by_contra hzero
  have hsupport := (closedInterval_smoothed_nonzero_iff η a b t).mp hzero
  linarith

/-- The support at equality width is the singleton grade `a + η`. -/
theorem equalityInterval_smoothed_nonzero_iff (η : ℝ≥0) (a t : ℝ) :
    ¬ IsZero ((module η (equalityIntervalModule (k := k) a η)).obj t) ↔
      t = a + (η : ℝ) := by
  change ¬ IsZero ((module η (closedIntervalModule (k := k) a (a + 2 * (η : ℝ)))).obj t) ↔ _
  rw [closedInterval_smoothed_nonzero_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    linarith
  · intro h
    subst t
    constructor <;> linarith [η.coe_nonneg]

/-- On its nonzero grades, a positive smoothing of a q-tame closed interval has rank one. -/
theorem closedInterval_smoothed_rank_one (η : ℝ≥0) (hη : 0 < η)
    (a b : ℝ) {s t : ℝ} (hst : s ≤ t)
    (hs : a + (η : ℝ) ≤ s) (ht : t ≤ b - (η : ℝ)) :
    Module.finrank k (persistenceImage
      (module η (closedIntervalModule (k := k) a b)) hst) = 1 := by
  rw [finrank_eq_of_qTame η hη (closedIntervalModule (k := k) a b)
    (closedInterval_qTame (k := k) a b) hst]
  apply supportMap_finrank_one (Set.Icc a b) Set.ordConnected_Icc
  · simp only [Set.mem_Icc]
    constructor <;> linarith
  · simp only [Set.mem_Icc]
    constructor <;> linarith

/-- The equality-width interval has diagonal rank one at its sole smoothed grade. -/
theorem equalityInterval_diagonal_rank_one (η : ℝ≥0) (hη : 0 < η) (a : ℝ) :
    Module.finrank k (persistenceImage (module η (equalityIntervalModule (k := k) a η))
      (le_refl (a + (η : ℝ)))) = 1 := by
  apply closedInterval_smoothed_rank_one η hη a (a + 2 * (η : ℝ))
    (le_refl _) <;> linarith [η.coe_nonneg]

/-- Every strict structure-map rank of the equality-width smoothing is zero. -/
theorem equalityInterval_strict_rank_zero (η : ℝ≥0) (hη : 0 < η) (a : ℝ)
    {s t : ℝ} (hst : s < t) :
    Module.finrank k (persistenceImage (module η (equalityIntervalModule (k := k) a η))
      (le_of_lt hst)) = 0 := by
  rw [finrank_eq_of_qTame η hη (equalityIntervalModule (k := k) a η)
    (closedInterval_qTame (k := k) a (a + 2 * (η : ℝ)))
    (le_of_lt hst)]
  have hzero : structureMapLinear (equalityIntervalModule (k := k) a η)
      (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg]) = 0 := by
    apply (SupportInterval.structureMap_eq_zero_iff (k := k)
      (Set.Icc a (a + 2 * (η : ℝ))) Set.ordConnected_Icc _).2
    rintro ⟨hsupport, tsupport⟩
    simp only [Set.mem_Icc] at hsupport tsupport
    have hleft : a + (η : ℝ) ≤ s := by linarith
    have hright : t ≤ a + (η : ℝ) := by linarith
    linarith
  change Module.finrank k (LinearMap.range (structureMapLinear
    (equalityIntervalModule (k := k) a η)
      (show s - (η : ℝ) ≤ t + (η : ℝ) by linarith [hst, η.coe_nonneg]))) = 0
  rw [hzero]
  rw [LinearMap.range_zero]
  exact finrank_bot k _

/-- A right ray is shifted to the closed ray beginning at `a + η`. -/
theorem rightRay_smoothed_nonzero_iff (η : ℝ≥0) (a t : ℝ) :
    ¬ IsZero ((module η (rightRayModule (k := k) a)).obj t) ↔
      a + (η : ℝ) ≤ t := by
  rw [isZero_obj_iff_structureMap_eq_zero]
  let h : t - (η : ℝ) ≤ t + (η : ℝ) := by linarith [η.coe_nonneg]
  change structureMapLinear
      (SupportInterval.module (k := k) (Set.Ici a) Set.ordConnected_Ici) h ≠ 0 ↔ _
  have hzero := SupportInterval.structureMap_eq_zero_iff (k := k) (Set.Ici a)
    Set.ordConnected_Ici h
  have hendpoints :
      (a ≤ t - (η : ℝ) ∧ a ≤ t + (η : ℝ)) ↔ a + (η : ℝ) ≤ t := by
    constructor
    · rintro ⟨hs, ht⟩
      linarith
    · intro hs
      exact ⟨by linarith, by linarith [η.coe_nonneg]⟩
  exact (not_congr hzero).trans (not_not.trans hendpoints)

/-- The first smoothed grade of a right ray maps with rank one to every later grade. -/
theorem rightRay_smoothed_rank_one (η : ℝ≥0) (hη : 0 < η) (a : ℝ)
    {t : ℝ} (ht : a + (η : ℝ) ≤ t) :
    Module.finrank k (persistenceImage (module η (rightRayModule (k := k) a))
      (show a + (η : ℝ) ≤ t by exact ht)) = 1 := by
  rw [finrank_eq_of_qTame η hη (rightRayModule (k := k) a)
    (rightRay_qTame (k := k) a) ht]
  apply supportMap_finrank_one (Set.Ici a) Set.ordConnected_Ici
  · change a ≤ (a + (η : ℝ)) - (η : ℝ)
    linarith [η.coe_nonneg]
  · change a ≤ t + (η : ℝ)
    linarith [η.coe_nonneg]

end TDA.Persistence.CenteredImageSmoothing.Examples

