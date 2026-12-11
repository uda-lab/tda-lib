import TDA.Persistence.FiniteUpsetInterleaving

set_option autoImplicit false

namespace TDA.Persistence

open scoped NNReal ENNReal

/-- Two coordinate births, at `(0, 2)` and `(2, 0)`. -/
def twoBirths (i : Fin 2) : Fin 2 → ℝ :=
  if i.val = 0 then ![0, 2] else ![2, 0]

/-- The origin birth in two coordinates. -/
def originBirth (_ : Fin 1) : Fin 2 → ℝ := ![0, 0]

theorem twoBirths_directed_costs :
    directedFiniteUpsetCost (n := 2) (by decide) (by decide)
        twoBirths originBirth = 0 ∧
      directedFiniteUpsetCost (n := 2) (by decide) (by decide)
        originBirth twoBirths = 2 := by
  constructor
  · unfold directedFiniteUpsetCost
    apply Finset.sup'_eq_of_forall (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    intro i hi
    apply Finset.inf'_eq_of_forall (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    intro j hj
    fin_cases i <;> fin_cases j <;>
      (apply Subtype.ext; norm_num [finiteUpsetPairCost, finitePositivePartMax, Finset.univ_fin2,
        twoBirths, originBirth, NNReal.coe_max, Real.coe_toNNReal'])
  · unfold directedFiniteUpsetCost
    apply Finset.sup'_eq_of_forall (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    intro i hi
    apply Finset.inf'_eq_of_forall (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    intro j hj
    fin_cases i
    fin_cases j <;>
      (apply Subtype.ext; norm_num [finiteUpsetPairCost, finitePositivePartMax, Finset.univ_fin2,
        twoBirths, originBirth, NNReal.coe_max, Real.coe_toNNReal'])

theorem twoBirths_interleave_at_two :
    Nonempty (CoordinateInterleaving (R := ℚ) (n := 2) (2 : ℝ≥0)
      (finiteUpsetModule ℚ twoBirths) (finiteUpsetModule ℚ originBirth)) := by
  apply (finiteUpsetCoordinateInterleaving_iff ℚ (by decide) (by decide)
    (2 : ℝ≥0) twoBirths originBirth).2
  obtain ⟨hA, hB⟩ := twoBirths_directed_costs
  rw [finiteUpsetInterleavingBound, hA, hB]
  norm_num

theorem twoBirths_do_not_interleave_at_zero :
    IsEmpty (CoordinateInterleaving (R := ℚ) (n := 2) (0 : ℝ≥0)
      (finiteUpsetModule ℚ twoBirths) (finiteUpsetModule ℚ originBirth)) := by
  refine ⟨fun i => ?_⟩
  have hbound := (finiteUpsetCoordinateInterleaving_iff ℚ (by decide) (by decide)
    (0 : ℝ≥0) twoBirths originBirth).1 ⟨i⟩
  obtain ⟨hA, hB⟩ := twoBirths_directed_costs
  rw [finiteUpsetInterleavingBound, hA, hB] at hbound
  norm_num at hbound

theorem twoBirths_distance_is_two :
    coordinateInterleavingDistance (finiteUpsetModule ℚ twoBirths)
        (finiteUpsetModule ℚ originBirth) = 2 := by
  rw [coordinateInterleavingDistance_finiteUpsetModule_eq ℚ (by decide) (by decide)
    twoBirths originBirth]
  obtain ⟨hA, hB⟩ := twoBirths_directed_costs
  rw [finiteUpsetInterleavingBound, hA, hB]
  norm_num

private def middleBirth (_ : Fin 1) : Fin 2 → ℝ := ![1, 1]

/-- At radius one both supports translate into their intersection. -/
example :
    let Q := finiteUpsetSupport twoBirths ∩ finiteUpsetSupport middleBirth
    IsUpperSet Q ∧
      (∀ p ∈ finiteUpsetSupport twoBirths, CoordinateShift.translation 1 p ∈ Q) ∧
      (∀ p ∈ finiteUpsetSupport middleBirth, CoordinateShift.translation 1 p ∈ Q) := by
  have upper {m : ℕ} (f : Fin m → Fin 2 → ℝ) : IsUpperSet (finiteUpsetSupport f) := by
    intro p q hpq hp
    obtain ⟨i, hi⟩ := (mem_finiteUpsetSupport_iff f p).1 hp
    exact (mem_finiteUpsetSupport_iff f q).2 ⟨i, hi.trans hpq⟩
  have shift_le (p : Fin 2 → ℝ) : p ≤ CoordinateShift.translation 1 p := by
    intro i
    simp [CoordinateShift.translation_apply]
  have hbound :
      finiteUpsetInterleavingBound (by decide) (by decide) twoBirths middleBirth ≤ 1 := by
    rw [finiteUpsetInterleavingBound, max_le_iff, directedFiniteUpsetCost_le_iff,
      directedFiniteUpsetCost_le_iff]
    constructor
    · intro i
      refine ⟨0, fun j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        norm_num [twoBirths, middleBirth, CoordinateShift.translation_apply]
    · intro i
      refine ⟨0, fun j => ?_⟩
      fin_cases j <;> norm_num [twoBirths, middleBirth, CoordinateShift.translation_apply]
  obtain ⟨hfg, hgf⟩ := (finiteUpsetInterleavingBound_le_iff_supports
    (by decide) (by decide) 1 twoBirths middleBirth).1 hbound
  exact ⟨(upper _).inter (upper _),
    fun p hp => ⟨upper _ (shift_le p) hp, hfg p hp⟩,
    fun p hp => ⟨hgf p hp, upper _ (shift_le p) hp⟩⟩

/-- Two nonempty presentations of different sizes have cost and distance zero in dimension zero. -/
example (f : Fin 2 → Fin 0 → ℝ) (g : Fin 1 → Fin 0 → ℝ) :
    finiteUpsetPairCost (f 0) (g 0) = 0 ∧
      directedFiniteUpsetCost (by decide) (by decide) f g = 0 ∧
      finiteUpsetInterleavingBound (by decide) (by decide) f g = 0 ∧
      Nonempty (CoordinateInterleaving 0 (finiteUpsetModule ℚ f) (finiteUpsetModule ℚ g)) ∧
      coordinateInterleavingDistance (finiteUpsetModule ℚ f) (finiteUpsetModule ℚ g) = 0 := by
  have hpair (a b : Fin 0 → ℝ) : finiteUpsetPairCost a b = 0 :=
    finitePositivePartMax_eq_zero_of_isEmpty a b
  have hcost {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
      (a : Fin m → Fin 0 → ℝ) (b : Fin l → Fin 0 → ℝ) :
      directedFiniteUpsetCost hm hl a b = 0 := by
    apply le_antisymm _ zero_le
    apply (directedFiniteUpsetCost_le_iff hm hl a b 0).2
    intro i
    exact ⟨⟨0, hl⟩, (finiteUpsetPairCost_le_iff _ _ _).1 (le_of_eq (hpair _ _))⟩
  have hbound : finiteUpsetInterleavingBound (by decide) (by decide) f g = 0 := by
    simp only [finiteUpsetInterleavingBound, hcost, max_self]
  refine ⟨hpair _ _, hcost _ _ _ _, hbound, ?_, ?_⟩
  · apply (finiteUpsetCoordinateInterleaving_iff ℚ (by decide) (by decide) 0 f g).2
    exact le_of_eq hbound
  · rw [coordinateInterleavingDistance_finiteUpsetModule_eq ℚ (by decide) (by decide), hbound]
    exact ENNReal.coe_zero

end TDA.Persistence
