import TDA.Sheaf.RationalPointProjectionSheaf
import TDA.Sheaf.BandConvolutionWitness
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Diagonal and off-diagonal rational point clouds

The projections agree along both axes. For nonzero rational covectors, the squared
distance reaches one half exactly when the coordinates have the same absolute value.
-/

namespace TDA.Sheaf.RationalPointProjection

private def diagonalPoints : List Pt := [(0, 0), (1, 1)]

private def offDiagonalPoints : List Pt := [(0, 1), (1, 0)]

/-- The two diagonal vertices of the unit square. -/
def diagonalCloud : PointCloud := diagonalPoints

/-- The two off-diagonal vertices of the unit square. -/
def offDiagonalCloud : PointCloud := offDiagonalPoints

private theorem maxGap_fin_two (x y : Fin 2 → ℚ) (e : Equiv.Perm (Fin 2)) :
    maxGap x y e = max |x 0 - y (e 0)| |x 1 - y (e 1)| := by
  have h := ((maxGap_le_iff x y e).mp le_rfl).2
  refine le_antisymm ((maxGap_le_iff x y e).mpr ⟨?_, ?_⟩) (max_le (h 0) (h 1))
  · exact (abs_nonneg _).trans (le_max_left _ _)
  · intro i
    fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

/-- The two bijections of the projected fixture occurrences have costs
the absolute values of the two covector coordinates. -/
theorem fixture_pair_costs (v : Pt) :
    maxGap ![0, v.1 + v.2] ![v.2, v.1] (Equiv.refl _) = |v.2| ∧
    maxGap ![0, v.1 + v.2] ![v.2, v.1] (Equiv.swap 0 1) = |v.1| := by
  simp [maxGap_fin_two, add_sub_cancel_left]

private theorem perm_fin_two (e : Equiv.Perm (Fin 2)) :
    e = Equiv.refl _ ∨ e = Equiv.swap 0 1 := by
  have h0 : e 0 = 0 ∨ e 0 = 1 := by
    generalize e 0 = i
    fin_cases i <;> decide
  have h1 : e 1 = 0 ∨ e 1 = 1 := by
    generalize e 1 = i
    fin_cases i <;> decide
  have hn := e.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact (hn (h0.trans h1.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · exact (hn (h0.trans h1.symm)).elim

private theorem sortedHeight_eq_comp_sort (v : Pt) (A : PointCloud)
    (x : Fin A.card → ℚ) (hx : (List.ofFn x : Multiset ℚ) = A.map (dot v)) :
    sortedHeight v A = x ∘ Tuple.sort x := by
  apply List.ofFn_injective
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact (monotone_sortedHeight v A).sortedLE_ofFn.pairwise
  · exact (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
  · refine Multiset.coe_eq_coe.mp ((multiset_ofFn_sortedHeight v A).trans (hx.symm.trans ?_))
    exact Multiset.coe_eq_coe.mpr ((Tuple.sort x).ofFn_comp_perm x).symm

private theorem maxGap_reindex {m n : ℕ} (x : Fin m → ℚ) (y : Fin n → ℚ)
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (e : Fin m ≃ Fin n) :
    maxGap (x ∘ p) (y ∘ q) e = maxGap x y ((p.symm.trans e).trans q) := by
  apply eq_of_forall_ge_iff
  intro r
  simp only [maxGap_le_iff, Function.comp_apply, Equiv.trans_apply, and_congr_right_iff]
  intro _
  exact ⟨fun h i => by simpa using h (p.symm i), fun h i => by simpa using h (p i)⟩

private theorem fixture_gap (v : Pt) :
    maxGap (sortedHeight v diagonalCloud) (sortedHeight v offDiagonalCloud)
      (Equiv.refl _) = min |v.1| |v.2| := by
  let x : Fin 2 → ℚ := ![0, v.1 + v.2]
  let y : Fin 2 → ℚ := ![v.2, v.1]
  have hx : (List.ofFn x : Multiset ℚ) = diagonalCloud.map (dot v) := by
    simp [x, diagonalCloud, diagonalPoints, List.ofFn_succ, dot]
  have hy : (List.ofFn y : Multiset ℚ) = offDiagonalCloud.map (dot v) := by
    simp [y, offDiagonalCloud, offDiagonalPoints, List.ofFn_succ, dot]
  rw [sortedHeight_eq_comp_sort v diagonalCloud x hx,
    sortedHeight_eq_comp_sort v offDiagonalCloud y hy]
  let p := Tuple.sort x
  let q := Tuple.sort y
  let g := maxGap (x ∘ p) (y ∘ q) (Equiv.refl _)
  have hg : g = maxGap x y (p.symm.trans q) := by
    simpa [g] using maxGap_reindex x y p q (Equiv.refl _)
  have hle (e : Equiv.Perm (Fin 2)) : g ≤ maxGap x y e := by
    calc
      _ ≤ maxGap (x ∘ p) (y ∘ q) ((p.trans e).trans q.symm) :=
        maxGap_sorted_le (Tuple.monotone_sort x) (Tuple.monotone_sort y) rfl _
      _ = _ := by
        rw [maxGap_reindex]
        congr 1
        ext i
        simp
  obtain ⟨hId, hSwap⟩ := fixture_pair_costs v
  change g = _
  refine le_antisymm (le_min ((hle _).trans_eq hSwap) ((hle _).trans_eq hId)) ?_
  rw [hg]
  rcases perm_fin_two (p.symm.trans q) with h | h
  · rw [h, hId]
    exact min_le_right _ _
  · rw [h, hSwap]
    exact min_le_left _ _

/-- For every nonzero rational covector the fixture's squared distance is the
smaller squared coordinate divided by the sum of both squared coordinates. -/
theorem fixture_all_directions (v : Pt) (hv : v ≠ 0) :
    squaredDistance v diagonalCloud offDiagonalCloud =
      .finite (min (v.1 ^ 2) (v.2 ^ 2) / (v.1 ^ 2 + v.2 ^ 2)) := by
  rw [squaredDistance_of_card_eq (A := diagonalCloud) (B := offDiagonalCloud) hv rfl]
  change SquaredDistance.finite
    (maxGap (sortedHeight v diagonalCloud) (sortedHeight v offDiagonalCloud) (Equiv.refl _) ^ 2 /
      directionSq v) = _
  rw [fixture_gap]
  rcases le_total |v.1| |v.2| with h | h
  · rw [min_eq_left h, min_eq_left (sq_le_sq.mpr h), sq_abs]
    rfl
  · rw [min_eq_right h, min_eq_right (sq_le_sq.mpr h), sq_abs]
    rfl

/-- For nonzero rational covectors, the fixture has squared distance one half exactly
when the absolute coordinates agree. -/
theorem fixture_half_iff (v : Pt) (hv : v ≠ 0) :
    squaredDistance v diagonalCloud offDiagonalCloud = .finite (1 / 2) ↔ |v.1| = |v.2| := by
  have hn : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := ne_of_gt (directionSq_pos hv)
  rw [fixture_all_directions v hv, SquaredDistance.finite.injEq, div_eq_iff hn,
    ← sq_eq_sq_iff_abs_eq_abs]
  rcases le_total (v.1 ^ 2) (v.2 ^ 2) with h | h
  · rw [min_eq_left h]
    constructor <;> intro he <;> linarith
  · rw [min_eq_right h]
    constructor <;> intro he <;> linarith

private def insertionSortedHeight (v : Pt) (A : List Pt) (i : Fin A.length) : ℚ :=
  ((A.map (dot v)).insertionSort (· ≤ ·)).get (Fin.cast (by simp [List.length_insertionSort]) i)

private theorem sortedHeight_coe (v : Pt) (A : List Pt) :
    sortedHeight v (A : PointCloud) = insertionSortedHeight v A := by
  have hl : ((A : PointCloud).map (dot v)).sort =
      (A.map (dot v)).insertionSort (· ≤ ·) := by
    rw [Multiset.map_coe, Multiset.coe_sort, List.mergeSort_eq_insertionSort]
  funext i
  exact List.get_of_eq hl _

private theorem squaredDistance_coe_of_card_eq (v : Pt) (A B : List Pt)
    (hv : v ≠ 0) (h : A.length = B.length) :
    squaredDistance v (A : PointCloud) (B : PointCloud) = .finite
      (maxGap (insertionSortedHeight v A) (insertionSortedHeight v B)
        (Fin.castOrderIso h).toEquiv ^ 2 / directionSq v) := by
  rw [squaredDistance_of_card_eq hv (show (A : PointCloud).card = (B : PointCloud).card from h),
    sortedHeight_coe, sortedHeight_coe]
  rfl

/-- The horizontal projections of the fixture coincide. -/
theorem fixture_horizontal :
    squaredDistance (1, 0) diagonalCloud offDiagonalCloud = .finite 0 := by
  unfold diagonalCloud offDiagonalCloud
  rw [squaredDistance_coe_of_card_eq _ diagonalPoints offDiagonalPoints (by decide) rfl]
  decide +kernel

/-- The vertical projections of the fixture coincide. -/
theorem fixture_vertical :
    squaredDistance (0, 1) diagonalCloud offDiagonalCloud = .finite 0 := by
  unfold diagonalCloud offDiagonalCloud
  rw [squaredDistance_coe_of_card_eq _ diagonalPoints offDiagonalPoints (by decide) rfl]
  decide +kernel

/-- The fixture's squared distance in the direction of `(1,1)` is one half. -/
theorem fixture_diagonal :
    squaredDistance (1, 1) diagonalCloud offDiagonalCloud = .finite (1 / 2) := by
  unfold diagonalCloud offDiagonalCloud
  rw [squaredDistance_coe_of_card_eq _ diagonalPoints offDiagonalPoints (by decide) rfl]
  decide +kernel

example : squaredDistance (-2, 2) diagonalCloud offDiagonalCloud = .finite (1 / 2) := by
  unfold diagonalCloud offDiagonalCloud
  rw [squaredDistance_coe_of_card_eq _ diagonalPoints offDiagonalPoints (by decide) rfl]
  decide +kernel

example :
    squaredDistance (1, 0) ([(0, 0), (0, 0), (2, 0)] : List (ℚ × ℚ))
      ([(0, 0), (2, 0), (2, 0)] : List (ℚ × ℚ)) = .finite 4 := by
  rw [squaredDistance_coe_of_card_eq _ [(0, 0), (0, 0), (2, 0)] [(0, 0), (2, 0), (2, 0)]
    (by decide) rfl]
  decide +kernel

example : squaredDistance 0 diagonalCloud 0 = .invalidDirection := by decide +kernel

example : squaredDistance (1, 0) diagonalCloud 0 = .infinite := by decide +kernel

example : squaredDistance (1, 0) 0 0 = .finite 0 := by decide +kernel

section Convolution

open CategoryTheory CategoryTheory.Limits DerivedCategory BandConvolution
open scoped BigOperators ENNReal

attribute [local instance] HasDerivedCategory.standard

example :
    (convolutionDistance ℚ
      (⨁ fun i => skyscraper ℚ (unitHeight (1, 1) diagonalCloud i))
      (⨁ fun j => skyscraper ℚ (unitHeight (1, 1) offDiagonalCloud j))).toReal ^ 2 =
        (1 : ℝ) / 2 := by
  rw [convolutionDistance_eq, distance_skyscraper_biproduct]
  simpa using ((squaredDistance_finite_iff ℚ (1, 1) diagonalCloud offDiagonalCloud
    (by decide) rfl (1 / 2)).1 fixture_diagonal).symm

end Convolution

end TDA.Sheaf.RationalPointProjection
