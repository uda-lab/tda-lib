import TDA.Persistence.FiniteUpsetInterleaving

set_option autoImplicit false

namespace TDA.Persistence

open scoped NNReal

/-- Two coordinate births, at `(0, 2)` and `(2, 0)`. -/
def twoBirths (i : Fin 2) : Fin 2 → ℝ :=
  if i.val = 0 then ![0, 2] else ![2, 0]

/-- The origin birth in two coordinates. -/
def originBirth (_ : Fin 1) : Fin 2 → ℝ := ![0, 0]

private theorem finTwo_sup'_eq_max (f : Fin 2 → ℝ) :
    Finset.univ.sup' (show (Finset.univ : Finset (Fin 2)).Nonempty from
      ⟨0, Finset.mem_univ _⟩) f =
      max (f 0) (f 1) := by
  apply le_antisymm
  · apply (Finset.sup'_le_iff
      (show (Finset.univ : Finset (Fin 2)).Nonempty from ⟨0, Finset.mem_univ _⟩)
      f).2
    intro i hi
    fin_cases i <;> simp
  · apply max_le
    · exact Finset.le_sup' f (Finset.mem_univ 0)
    · exact Finset.le_sup' f (Finset.mem_univ 1)

theorem twoBirths_directed_costs :
    directedFiniteUpsetCost (n := 2) (by decide) (by decide) (by decide)
        twoBirths originBirth = 0 ∧
      directedFiniteUpsetCost (n := 2) (by decide) (by decide) (by decide)
        originBirth twoBirths = 2 := by
  constructor
  · unfold directedFiniteUpsetCost
    apply Finset.sup'_eq_of_forall (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    intro i hi
    apply Finset.inf'_eq_of_forall (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    intro j hj
    fin_cases i <;> fin_cases j <;>
      (apply Subtype.ext; norm_num [finiteUpsetPairCost, twoBirths, originBirth,
        finTwo_sup'_eq_max])
  · unfold directedFiniteUpsetCost
    apply Finset.sup'_eq_of_forall (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    intro i hi
    apply Finset.inf'_eq_of_forall (Finset.univ_nonempty_iff.mpr ⟨0⟩)
    intro j hj
    fin_cases i
    fin_cases j <;>
      (apply Subtype.ext; norm_num [finiteUpsetPairCost, twoBirths, originBirth,
        finTwo_sup'_eq_max])

theorem twoBirths_interleave_at_two :
    Nonempty (CoordinateInterleaving (R := ℚ) (n := 2) (2 : ℝ≥0)
      (finiteUpsetModule ℚ twoBirths) (finiteUpsetModule ℚ originBirth)) := by
  apply (finiteUpsetCoordinateInterleaving_iff ℚ (by decide) (by decide) (by decide)
    (2 : ℝ≥0) twoBirths originBirth).2
  obtain ⟨hA, hB⟩ := twoBirths_directed_costs
  rw [finiteUpsetInterleavingBound, hA, hB]
  norm_num

theorem twoBirths_do_not_interleave_at_zero :
    IsEmpty (CoordinateInterleaving (R := ℚ) (n := 2) (0 : ℝ≥0)
      (finiteUpsetModule ℚ twoBirths) (finiteUpsetModule ℚ originBirth)) := by
  refine ⟨fun i => ?_⟩
  have hbound := (finiteUpsetCoordinateInterleaving_iff ℚ (by decide) (by decide)
    (by decide) (0 : ℝ≥0) twoBirths originBirth).1 ⟨i⟩
  obtain ⟨hA, hB⟩ := twoBirths_directed_costs
  rw [finiteUpsetInterleavingBound, hA, hB] at hbound
  norm_num at hbound

theorem twoBirths_distance_is_two :
    coordinateInterleavingDistance (finiteUpsetModule ℚ twoBirths)
        (finiteUpsetModule ℚ originBirth) = 2 := by
  rw [coordinateInterleavingDistance_finiteUpsetModule_eq ℚ (by decide) (by decide)
    (by decide) twoBirths originBirth]
  obtain ⟨hA, hB⟩ := twoBirths_directed_costs
  rw [finiteUpsetInterleavingBound, hA, hB]
  norm_num

end TDA.Persistence
