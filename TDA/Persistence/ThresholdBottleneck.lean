import TDA.Persistence.ThresholdBottleneck.Algorithm
import TDA.Persistence.ThresholdMatching.TreeGrowth.Correctness
import TDA.Persistence.ThresholdMatching.TreeGrowth.Count
import TDA.Persistence.ThresholdMatching.RationalExactBridge

/-!
# Correctness of the counted rational bottleneck algorithm
-/

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

universe u

open TDA.Persistence.RationalBottleneck

private theorem treeGrowth_value_le_of_perfect {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {t : κ}
    (ht : 0 ≤ t) (P : PerfectMatching C t) :
    (treeGrowth C).value ≤ t := by
  obtain ⟨u, hu, hle, hpartial⟩ :=
    PartialMatching.exists_threshold_below_partial_matching ht P.toPartial
  have hperfectU : Nonempty (PerfectMatching C u) :=
    (nonempty_perfect_iff_partial C u).2 hpartial
  obtain ⟨_, _, hleast⟩ := C.leastFeasibleThreshold_spec
    (treeGrowth_value_eq_leastFeasibleThreshold C)
  exact (hleast u hu hperfectU).trans hle

private theorem thresholdBottleneck_combined_feasible (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length) :
    feasibleAt D E (max (treeGrowth (rationalFiniteCostTable D E)).value
      (rationalEssentialBottleneckCounted D E).1) := by
  let C := rationalFiniteCostTable D E
  let finiteValue := (treeGrowth C).value
  let essentialValue := (rationalEssentialBottleneckCounted D E).1
  let value := max finiteValue essentialValue
  obtain ⟨e, he⟩ := (rationalEssentialBottleneck_spec D E hlen).1
  have hnonneg : 0 ≤ value := by
    exact (rationalEssentialBottleneck_nonneg D E).trans (le_max_right _ _)
  have hcheck := treeGrowth_correct C
  obtain ⟨P, _⟩ := (treeGrowthMatchingCheck_eq_true_iff C finiteValue
    (treeGrowth C)).1 hcheck
  refine ⟨hnonneg, ⟨P.mono (le_max_left _ _)⟩, e, ?_⟩
  intro i
  exact (he i).trans (le_max_right _ _)

private theorem thresholdBottleneck_combined_le_of_feasible
    (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length)
    {u : ℚ} (hu : 0 ≤ u)
    (hfeasible : feasibleAt D E u) :
    max (treeGrowth (rationalFiniteCostTable D E)).value
      (rationalEssentialBottleneckCounted D E).1 ≤ u := by
  rcases hfeasible with ⟨_, ⟨P⟩, e, he⟩
  have hfinite := treeGrowth_value_le_of_perfect hu P
  have hessential := (rationalEssentialBottleneck_spec D E hlen).2 u hu ⟨e, he⟩
  exact max_le hfinite hessential

/-- The sorted essential value is attained by a bijection and is minimal among
thresholds admitting an essential bijection of equal-length lists. -/
theorem thresholdBottleneck_essential_spec
    (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length) :
    (∃ e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length,
      ∀ i, rationalEssentialCost D E i (e i) ≤
        (thresholdBottleneck D E).essentialValue) ∧
    ∀ t, 0 ≤ t →
      (∃ e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length,
        ∀ i, rationalEssentialCost D E i (e i) ≤ t) →
      (thresholdBottleneck D E).essentialValue ≤ t := by
  simpa [thresholdBottleneck, thresholdBottleneckCounted] using
    rationalEssentialBottleneck_spec D E hlen

/-- The returned finite map passes its checker at the combined value, yielding a perfect
matching whose `toPartial` is the finite partial-matching witness; the essential bijection
also has cost at most the combined value. -/
theorem thresholdBottleneck_witness_cost
    (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length) :
    treeGrowthMatchingCheck (rationalFiniteCostTable D E)
      (max (thresholdBottleneck D E).finite.value
        (thresholdBottleneck D E).essentialValue)
      (thresholdBottleneck D E).finite = true ∧
      ∃ P : PerfectMatching (rationalFiniteCostTable D E)
          (max (thresholdBottleneck D E).finite.value
            (thresholdBottleneck D E).essentialValue),
        (∀ x, (thresholdBottleneck D E).finite.candidate x = some (P.partner x)) ∧
      ∃ e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length,
        ∀ i, rationalEssentialCost D E i (e i) ≤
          max (thresholdBottleneck D E).finite.value
            (thresholdBottleneck D E).essentialValue := by
  let result := thresholdBottleneck D E
  let C := rationalFiniteCostTable D E
  have hcheck : treeGrowthMatchingCheck C result.finite.value result.finite = true := by
    simpa [result, thresholdBottleneck, thresholdBottleneckCounted, treeGrowth] using
      treeGrowth_correct C
  obtain ⟨P, hcandidate⟩ :=
    (treeGrowthMatchingCheck_eq_true_iff C result.finite.value result.finite).1 hcheck
  constructor
  · let Pmax := P.mono (le_max_left result.finite.value result.essentialValue)
    have hcandidateMax : ∀ x,
        result.finite.candidate x = some (Pmax.partner x) := by
      intro x
      simpa [Pmax, PerfectMatching.mono] using hcandidate x
    apply (treeGrowthMatchingCheck_eq_true_iff C
      (max result.finite.value result.essentialValue) result.finite).2
    exact ⟨Pmax, hcandidateMax⟩
  · have hcheckMax : treeGrowthMatchingCheck C
        (max result.finite.value result.essentialValue) result.finite = true := by
      apply (treeGrowthMatchingCheck_eq_true_iff C
        (max result.finite.value result.essentialValue) result.finite).2
      refine ⟨P.mono (le_max_left _ _), hcandidate⟩
    obtain ⟨Pmax, hcandidateMax⟩ :=
      (treeGrowthMatchingCheck_eq_true_iff C
        (max result.finite.value result.essentialValue) result.finite).1 hcheckMax
    obtain ⟨e, he⟩ := (rationalEssentialBottleneck_spec D E hlen).1
    exact ⟨Pmax, hcandidateMax, e, fun i => (he i).trans (le_max_right _ _)⟩

/-- The counted rational backend agrees with the exact rational bottleneck on every diagram pair. -/
theorem thresholdBottleneck_value_eq_exactBottleneck
    (D E : RationalDiagram) :
    (thresholdBottleneck D E).value = RationalBottleneck.exactBottleneck D E := by
  by_cases hlen : D.essentialBirths.length = E.essentialBirths.length
  · let value := max (treeGrowth (rationalFiniteCostTable D E)).value
      (rationalEssentialBottleneckCounted D E).1
    have hfeasible := thresholdBottleneck_combined_feasible D E hlen
    have hexactLe : RationalBottleneck.exactBottleneck D E ≤ (value : WithTop ℚ) :=
      (feasibleAt_iff_exactBottleneck_le D E value).1 hfeasible
    cases hexact : RationalBottleneck.exactBottleneck D E using WithTop.recTopCoe with
    | top =>
        have hcounts := (RationalBottleneck.exactBottleneck_top_iff D E).1 hexact
        exact (hcounts hlen).elim
    | coe q =>
        have hqFeasible : feasibleAt D E q := by
          exact (feasibleAt_iff_exactBottleneck_le D E q).2 (by simpa [hexact])
        have hqnonneg := hqFeasible.1
        have hvalueLe := thresholdBottleneck_combined_le_of_feasible D E hlen
          hqnonneg hqFeasible
        have hqLe : (q : WithTop ℚ) ≤ (value : WithTop ℚ) := by
          rw [hexact] at hexactLe
          exact hexactLe
        have hvalueEq : value = q :=
          le_antisymm hvalueLe (WithTop.coe_le_coe.mp hqLe)
        have hresultValue : (thresholdBottleneck D E).value = (value : WithTop ℚ) := by
          simp [thresholdBottleneck, thresholdBottleneckCounted, hlen, value, treeGrowth]
        have hcoerceValue : (value : WithTop ℚ) = (q : WithTop ℚ) :=
          congrArg (fun x : ℚ => (x : WithTop ℚ)) hvalueEq
        rw [hresultValue, hcoerceValue]
  · have hexactTop : RationalBottleneck.exactBottleneck D E = ⊤ :=
      (RationalBottleneck.exactBottleneck_top_iff D E).2 hlen
    simp [thresholdBottleneck, thresholdBottleneckCounted, hlen, hexactTop]

/-- At equal essential lengths, the reported value is the threshold used by the checked
finite and essential witnesses. -/
theorem thresholdBottleneck_value_eq_max_of_len_eq
    (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length) :
    (thresholdBottleneck D E).value =
      ((max (thresholdBottleneck D E).finite.value
        (thresholdBottleneck D E).essentialValue : ℚ) : WithTop ℚ) := by
  simp [thresholdBottleneck, thresholdBottleneckCounted, hlen]

/-- The rational backend returns `⊤` exactly when essential occurrence counts differ. -/
theorem thresholdBottleneck_top_iff
    (D E : RationalDiagram) :
    (thresholdBottleneck D E).value = ⊤ ↔
      D.essentialBirths.length ≠ E.essentialBirths.length := by
  rw [thresholdBottleneck_value_eq_exactBottleneck,
    RationalBottleneck.exactBottleneck_top_iff]

/-- The combined finite and essential counter is cubic in the total bar-list lengths. -/
theorem thresholdBottleneck_count_le (D E : RationalDiagram) :
    (thresholdBottleneckCounted D E).2 ≤ 8192 *
      (D.finiteBars.length + D.essentialBirths.length +
        E.finiteBars.length + E.essentialBirths.length + 1) ^ 3 := by
  let p := D.offDiagonalBars.length
  let q := E.offDiagonalBars.length
  let n := D.finiteBars.length + D.essentialBirths.length +
    E.finiteBars.length + E.essentialBirths.length + 1
  have hp : D.offDiagonalBars.length ≤ D.finiteBars.length := by
    unfold RationalDiagram.offDiagonalBars
    exact List.length_filter_le _ _
  have hq : E.offDiagonalBars.length ≤ E.finiteBars.length := by
    unfold RationalDiagram.offDiagonalBars
    exact List.length_filter_le _ _
  have hbase : p + q + 1 ≤ n := by dsimp [p, q, n]; omega
  have hessBase : D.essentialBirths.length + E.essentialBirths.length + 1 ≤ n := by
    dsimp [n]
    omega
  have hnpos : 1 ≤ n := by dsimp [n]; omega
  have htreePow : (p + q + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hbase 3
  have hessSq : (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 ≤ n ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hessBase hessBase
  have hnSq : n ≤ n ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left n hnpos
  have hnSqCube : n ^ 2 ≤ n ^ 3 := by
    calc
      n ^ 2 = n ^ 2 * 1 := by simp
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) hnpos
      _ = n ^ 3 := by simp [pow_succ]
  have hessPow : (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 ≤ n ^ 3 :=
    hessSq.trans hnSqCube
  have hnCube : n ≤ n ^ 3 := hnSq.trans hnSqCube
  have hsmall : D.essentialBirths.length + E.essentialBirths.length + 3 ≤ 3 * n ^ 3 := by
    have hlinear : D.essentialBirths.length + E.essentialBirths.length + 3 ≤ 3 * n := by
      dsimp [n]
      omega
    exact hlinear.trans (Nat.mul_le_mul_left 3 hnCube)
  have htree := treeGrowthCounted_count_le (rationalFiniteCostTable D E) none
  have hessential := rationalEssentialBottleneckCounted_count_le D E
  change (treeGrowthCounted (rationalFiniteCostTable D E) none).2 +
      (rationalEssentialBottleneckCounted D E).2 +
        D.essentialBirths.length + E.essentialBirths.length + 3 ≤ 8192 * n ^ 3
  calc
    _ ≤ 64 * (p + q + 1) ^ 3 +
        20 * (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 +
        (D.essentialBirths.length + E.essentialBirths.length + 3) := by
      dsimp [p, q]
      omega
    _ ≤ 64 * n ^ 3 + 20 * n ^ 3 + 3 * n ^ 3 := by
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left 64 htreePow) (Nat.mul_le_mul_left 20 hessPow)) hsmall
    _ ≤ 8192 * n ^ 3 := by omega

end TDA.Persistence.ThresholdMatching
