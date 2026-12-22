import TDA.Filtration.RationalAlpha.Candidates
import Mathlib.Algebra.Order.Ring.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Squared projection distance for rational point clouds

Project along a rational covector and match occurrences in sorted order.
Dividing the squared cost by the sum of the squared covector coordinates
gives the squared distance in the Euclidean unit direction.
-/

namespace TDA.Sheaf.RationalPointProjection

/-- A rational planar point or covector in coordinate form. -/
abbrev Pt := TDA.Filtration.RationalAlpha.Point

/-- A finite multiset of rational planar points. -/
abbrev PointCloud := Multiset Pt

/-- The outcomes of a squared projection distance calculation. -/
inductive SquaredDistance where
  | invalidDirection
  | infinite
  | finite (value : ℚ)
  deriving DecidableEq, Repr

/-- The rational projection of a point by a covector. -/
def dot (v p : Pt) : ℚ :=
  v.1 * p.1 + v.2 * p.2

/-- The squared Euclidean norm of a rational covector. -/
def directionSq (v : Pt) : ℚ :=
  v.1 ^ 2 + v.2 ^ 2

/-- A nonzero rational covector has positive squared Euclidean norm. -/
theorem directionSq_pos {v : Pt} (hv : v ≠ 0) : 0 < directionSq v := by
  rcases v with ⟨a, b⟩
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hv (by simp [ha, hb])
    exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)

/-- The sorted rational projections, indexed once for every point occurrence. -/
def sortedHeight (v : Pt) (A : PointCloud) : Fin A.card → ℚ :=
  let heights := (A.map (dot v)).sort
  fun i => heights.get (Fin.cast (by simp [heights]) i)

/-- Sorting preserves the projected multiset of occurrences. -/
theorem multiset_ofFn_sortedHeight (v : Pt) (A : PointCloud) :
    (List.ofFn (sortedHeight v A) : Multiset ℚ) = A.map (dot v) := by
  let heights := (A.map (dot v)).sort
  have h : A.card = heights.length := by simp [heights]
  rw [List.ofFn_congr h (sortedHeight v A)]
  change (List.ofFn (fun i => heights.get (Fin.cast h (Fin.cast h.symm i))) : Multiset ℚ) = _
  rw [show (fun i => heights.get (Fin.cast h (Fin.cast h.symm i))) = heights.get from by
    funext i
    rfl, List.ofFn_get]
  simp [heights]

/-- The occurrence enumeration is nondecreasing in height. -/
theorem monotone_sortedHeight (v : Pt) (A : PointCloud) :
    Monotone (sortedHeight v A) := by
  let heights := (A.map (dot v)).sort
  have h : A.card = heights.length := by simp [heights]
  exact (Multiset.pairwise_sort _ _).sortedLE.monotone_get.comp (Fin.castOrderIso h).monotone

/-- The maximum absolute height gap along an occurrence bijection, with empty maximum zero. -/
def maxGap {m n : ℕ} (x : Fin m → ℚ) (y : Fin n → ℚ) (e : Fin m ≃ Fin n) : ℚ :=
  (0 :: List.ofFn (fun i => |x i - y (e i)|)).max (List.cons_ne_nil _ _)

/-- A maximum gap bound is nonnegative and bounds every paired gap. -/
theorem maxGap_le_iff {m n : ℕ} (x : Fin m → ℚ) (y : Fin n → ℚ)
    (e : Fin m ≃ Fin n) {r : ℚ} :
    maxGap x y e ≤ r ↔ 0 ≤ r ∧ ∀ i, |x i - y (e i)| ≤ r := by
  simp [maxGap, List.max_le_iff, or_imp, forall_and]

/-- The maximum gap is zero or occurs at a matched pair. -/
theorem maxGap_eq_zero_or_exists {m n : ℕ}
    (x : Fin m → ℚ) (y : Fin n → ℚ) (e : Fin m ≃ Fin n) :
    maxGap x y e = 0 ∨ ∃ i, maxGap x y e = |x i - y (e i)| := by
  have h := List.max_mem (List.cons_ne_nil 0 (List.ofFn fun i => |x i - y (e i)|))
  change maxGap x y e ∈ 0 :: List.ofFn (fun i => |x i - y (e i)|) at h
  simpa [eq_comm (a := maxGap x y e)] using h

/-- Every maximum gap is nonnegative. -/
theorem maxGap_nonneg {m n : ℕ} (x : Fin m → ℚ) (y : Fin n → ℚ) (e : Fin m ≃ Fin n) :
    0 ≤ maxGap x y e :=
  ((maxGap_le_iff x y e).mp le_rfl).1

private theorem exists_crossing_index {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ j ≤ i, i ≤ e j := by
  by_contra! h
  have hc := Finset.card_le_card_of_injOn e
    (s := Finset.Iic i) (t := Finset.Iio i)
    (by simpa [Set.MapsTo] using h) e.injective.injOn
  simp at hc

/-- Matching in increasing order minimizes the maximum gap over all occurrence bijections. -/
theorem maxGap_sorted_le {m n : ℕ} {x : Fin m → ℚ} {y : Fin n → ℚ}
    (hx : Monotone x) (hy : Monotone y) (h : m = n) (e : Fin m ≃ Fin n) :
    maxGap x y (Fin.castOrderIso h).toEquiv ≤ maxGap x y e := by
  subst n
  obtain ⟨hr, he⟩ := (maxGap_le_iff x y e).mp le_rfl
  refine (maxGap_le_iff _ _ _).mpr ⟨hr, fun i => abs_le.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨j, hji, hij⟩ := exists_crossing_index e i
    have hj := (abs_le.mp (he j)).1
    change -maxGap x y e ≤ x i - y i
    linarith [hx hji, hy hij]
  · obtain ⟨j, hji, hij⟩ := exists_crossing_index e.symm i
    have hj := (abs_le.mp (he (e.symm j))).2
    rw [e.apply_symm_apply] at hj
    change x i - y i ≤ maxGap x y e
    linarith [hx hij, hy hji]

/-- The sorted matching attains the least cost among all projected occurrence bijections. -/
theorem sortedHeight_maxGap_isLeast (v : Pt) (A B : PointCloud) (h : A.card = B.card) :
    IsLeast (Set.range (maxGap (sortedHeight v A) (sortedHeight v B)))
      (maxGap (sortedHeight v A) (sortedHeight v B) (Fin.castOrderIso h).toEquiv) :=
  ⟨⟨_, rfl⟩, fun _ ⟨e, he⟩ => he ▸
    maxGap_sorted_le (monotone_sortedHeight v A) (monotone_sortedHeight v B) h e⟩

/-- The exact squared distance in the unit direction of a rational covector.
The zero covector is invalid. For nonzero covectors, unequal cardinalities give infinite
distance and equal cardinalities give a finite value. -/
def squaredDistance (v : Pt) (A B : PointCloud) : SquaredDistance :=
  if v = 0 then .invalidDirection
  else if h : A.card = B.card then
    .finite (maxGap (sortedHeight v A) (sortedHeight v B) (Fin.castOrderIso h).toEquiv ^ 2 /
      directionSq v)
  else .infinite

/-- A zero covector is rejected for all point clouds. -/
theorem squaredDistance_zero (A B : PointCloud) :
    squaredDistance 0 A B = .invalidDirection := by
  simp [squaredDistance]

/-- Point clouds of unequal cardinalities have infinite distance in every unit direction. -/
theorem squaredDistance_of_card_ne {v : Pt} {A B : PointCloud}
    (hv : v ≠ 0) (h : A.card ≠ B.card) : squaredDistance v A B = .infinite := by
  simp [squaredDistance, hv, h]

/-- For equal cardinalities and a nonzero covector, the result is the squared normalized gap. -/
theorem squaredDistance_of_card_eq {v : Pt} {A B : PointCloud}
    (hv : v ≠ 0) (h : A.card = B.card) :
    squaredDistance v A B = .finite
      (maxGap (sortedHeight v A) (sortedHeight v B) (Fin.castOrderIso h).toEquiv ^ 2 /
        directionSq v) := by
  simp [squaredDistance, hv, h]

end TDA.Sheaf.RationalPointProjection
