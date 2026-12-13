import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Exact rational graded matching costs

Finite lists of nonempty rational intervals carry an integer degree at each position.
The search takes the minimum of the maximum pair and deletion charges over partial matchings.
-/

set_option autoImplicit false

namespace TDA.Sheaf.RationalGraded

/-- Rational endpoint data for a nonempty interval, including closed singletons. -/
inductive QE where
  | icc (l r : ℚ) (h : l ≤ r)
  | ico (l r : ℚ) (h : l < r)
  | ioc (l r : ℚ) (h : l < r)
  | ioo (l r : ℚ) (h : l < r)
  | ici (l : ℚ)
  | iic (r : ℚ)
  | ioi (l : ℚ)
  | iio (r : ℚ)
  | univ
  deriving DecidableEq

/-- A rational interval and its cohomological degree. -/
abbrev Bar := QE × ℤ

/-- A rational cost with an additional infinite value. -/
abbrev Cost := WithTop ℚ

/-- Deleting a bounded half-open interval costs half its length. Other deletions cost infinity. -/
def dropCost : QE → Cost
  | .ico l r _ | .ioc l r _ => ↑((r - l) / 2)
  | _ => ⊤

/-- Same-degree costs use endpoint gaps for equal shapes, capped by joint deletion for bounded
half-open intervals. Different shapes incur the joint deletion cost. -/
def same : QE → QE → Cost
  | .icc l r _, .icc u v _ | .ioo l r _, .ioo u v _ =>
    ↑(max |l - u| |r - v|)
  | .ico l r _, .ico u v _ | .ioc l r _, .ioc u v _ =>
    ↑(min (max |l - u| |r - v|) (max ((r - l) / 2) ((v - u) / 2)))
  | .ici l, .ici u | .iic l, .iic u | .ioi l, .ioi u | .iio l, .iio u =>
    ↑(|l - u|)
  | .univ, .univ => 0
  | E, G => max (dropCost E) (dropCost G)

/-- With `i < j`, the different-degree cost is joint deletion except for a bounded open
interval at degree `i` and a bounded closed interval at degree `i + 1 = j`. -/
def lower (E G : QE) (i j : ℤ) : Cost :=
  if i + 1 < j then max (dropCost E) (dropCost G)
  else
    match E, G with
    | .ioo l r _, .icc u v _ => ↑(max (r - u) (v - l))
    | _, _ => max (dropCost E) (dropCost G)

/-- The rational pair charge at the two given cohomological degrees. -/
def pair (x y : Bar) : Cost :=
  if x.2 < y.2 then lower x.1 y.1 x.2 y.2
  else if y.2 < x.2 then lower y.1 x.1 y.2 x.2
  else same x.1 y.1

private theorem coe_nonneg {q : ℚ} (h : 0 ≤ q) : (0 : Cost) ≤ ↑q :=
  WithTop.coe_le_coe.mpr h

private theorem halfLength_nonneg {l r : ℚ} (h : l < r) : 0 ≤ (r - l) / 2 :=
  div_nonneg (sub_nonneg.mpr h.le) (by decide)

/-- Every deletion charge is nonnegative. -/
theorem dropCost_nonneg (E : QE) : 0 ≤ dropCost E := by
  cases E <;> first
  | exact le_top
  | exact coe_nonneg (halfLength_nonneg ‹_›)

private theorem jointDeletion_nonneg (E G : QE) : 0 ≤ max (dropCost E) (dropCost G) :=
  (dropCost_nonneg E).trans (le_max_left _ _)

private theorem same_nonneg (E G : QE) : 0 ≤ same E G := by
  unfold same
  split
  case h_1 | h_2 =>
    exact coe_nonneg (le_max_of_le_left (abs_nonneg _))
  case h_3 | h_4 =>
    rename_i l r h u v g
    have hgaps : 0 ≤ max |l - u| |r - v| := le_max_of_le_left (abs_nonneg _)
    have hcap : 0 ≤ max ((r - l) / 2) ((v - u) / 2) :=
      le_max_of_le_left (halfLength_nonneg h)
    exact coe_nonneg (le_min hgaps hcap)
  case h_5 | h_6 | h_7 | h_8 =>
    exact coe_nonneg (abs_nonneg _)
  case h_9 =>
    exact le_rfl
  case h_10 =>
    exact jointDeletion_nonneg _ _

private theorem lower_nonneg (E G : QE) (i j : ℤ) : 0 ≤ lower E G i j := by
  unfold lower
  split
  · exact jointDeletion_nonneg E G
  · cases E <;> cases G <;> try exact jointDeletion_nonneg _ _
    apply coe_nonneg
    apply le_max_iff.mpr
    by_contra! h
    obtain ⟨_, _⟩ := h
    linarith

/-- Every pair charge is nonnegative, including the adjacent-degree charge. -/
theorem pair_nonneg (x y : Bar) : 0 ≤ pair x y := by
  unfold pair
  split
  · exact lower_nonneg _ _ _ _
  split
  · exact lower_nonneg _ _ _ _
  · exact same_nonneg _ _

/-- The positions of bar occurrences in a list. -/
abbrev Idx (xs : List Bar) := Fin xs.length

/-- For each source position choose deletion or a target position. -/
abbrev ChoiceMap (xs ys : List Bar) := Idx xs → Option (Idx ys)

/-- A partial matching uses each selected target position at most once. -/
def Legal (xs ys : List Bar) (f : ChoiceMap xs ys) : Prop :=
  ∀ i k j, f i = some j → f k = some j → i = k

instance {xs ys : List Bar} (f : ChoiceMap xs ys) : Decidable (Legal xs ys f) := by
  unfold Legal
  infer_instance

/-- The maximum of the pair charges and deletion charges on both sides, with empty maximum zero. -/
def score (xs ys : List Bar) (f : ChoiceMap xs ys) : Cost :=
  let left := List.ofFn fun i : Idx xs =>
    match f i with
    | none => dropCost (xs.get i).1
    | some j => pair (xs.get i) (ys.get j)
  let right := List.ofFn fun j : Idx ys =>
    if ∃ i, f i = some j then (0 : Cost) else dropCost (ys.get j).1
  (0 :: (left ++ right)).max (List.cons_ne_nil _ _)

/-- A score bound is nonnegative and bounds each selected pair and each deletion. -/
theorem score_le_iff (xs ys : List Bar) (f : ChoiceMap xs ys) {r : Cost} :
    score xs ys f ≤ r ↔ 0 ≤ r ∧
      (∀ i j, f i = some j → pair (xs.get i) (ys.get j) ≤ r) ∧
      (∀ i, f i = none → dropCost (xs.get i).1 ≤ r) ∧
      (∀ j, (∀ i, f i ≠ some j) → dropCost (ys.get j).1 ≤ r) := by
  simp only [score, List.max_le_iff, List.forall_mem_cons, List.forall_mem_append,
    List.forall_mem_ofFn_iff]
  constructor
  · rintro ⟨h₀, hleft, hright⟩
    refine ⟨h₀, fun i j hij => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · simpa [hij] using hleft i
    · simpa [hi] using hleft i
    · simpa [show ¬ ∃ i, f i = some j from not_exists.mpr hj] using hright j
  · rintro ⟨h₀, hpair, hdrop, hmiss⟩
    refine ⟨h₀, ?_, ?_⟩
    · intro i
      cases hi : f i with
      | none => exact hdrop i hi
      | some j => exact hpair i j hi
    · intro j
      split
      · exact h₀
      · exact hmiss j (not_exists.mp ‹_›)

private def legalChoices (xs ys : List Bar) : Finset (ChoiceMap xs ys) :=
  Finset.univ.filter (Legal xs ys)

/-- The exact minimum over all partial matchings of the two lists of occurrences. -/
def best (xs ys : List Bar) : Cost :=
  (legalChoices xs ys).inf (score xs ys)

/-- Some legal partial matching attains the minimum, which bounds every legal score below. -/
theorem best_optimal (xs ys : List Bar) :
    (∃ f : ChoiceMap xs ys, Legal xs ys f ∧ best xs ys = score xs ys f) ∧
    ∀ f : ChoiceMap xs ys, Legal xs ys f → best xs ys ≤ score xs ys f := by
  have h : (legalChoices xs ys).Nonempty :=
    ⟨fun _ => none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Legal]⟩⟩
  obtain ⟨f, hf, hcost⟩ := Finset.exists_mem_eq_inf _ h (score xs ys)
  exact ⟨⟨f, (Finset.mem_filter.mp hf).2, hcost⟩,
    fun g hg => Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩)⟩

/-- The exact minimum is nonnegative, including for empty lists. -/
theorem best_nonneg (xs ys : List Bar) : 0 ≤ best xs ys := by
  obtain ⟨f, _, hf⟩ := (best_optimal xs ys).1
  rw [hf]
  exact ((score_le_iff xs ys f).mp le_rfl).1

end TDA.Sheaf.RationalGraded
