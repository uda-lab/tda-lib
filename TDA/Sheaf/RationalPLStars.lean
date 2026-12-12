import TDA.Filtration.RationalAlpha.Candidates
import TDA.Sheaf.PLConstructible
import TDA.Sheaf.RealIntervalSets
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Cast.Order

/-!
# Rational open stars for projected PL heights

A finite labelled simplicial presentation has one rational planar position per label. The
projected heights give a sorted list of distinct cuts and an alternating path of open stars.
Windows store strict rational bounds, with missing bounds representing infinite ends.
-/

namespace TDA.Sheaf.RationalPLStars

open TDA.Filtration.RationalAlpha (Point)
open TDA.Simplicial TopologicalSpace CategoryTheory Opposite
open RealStratification AlternatingDiagram
open BandConvolution (vertexHeights realizationHeight)

variable {n : ℕ}

/-- Labelled planar positions and a list of generating simplices. -/
abbrev PL (n : ℕ) := (Fin n → Point) × List (Finset (Fin n))

/-- Optional strict lower and upper rational bounds. -/
abbrev Win := Option ℚ × Option ℚ

/-- Evaluation of a rational planar covector. -/
def projectionDot (v x : Point) : ℚ := v.1 * x.1 + v.2 * x.2

/-- The projected rational height of each vertex label. -/
def heights (X : PL n) (v : Point) (i : Fin n) : ℚ := projectionDot v (X.1 i)

/-- The distinct projected heights in increasing order. -/
def cuts (X : PL n) (v : Point) : List ℚ :=
  ((List.ofFn (heights X v)).dedup).insertionSort (· ≤ ·)

/-- The nearest breakpoint strictly below and above the index of the star. -/
def win (p : List ℚ) (i : Fin (2 * p.length + 1)) : Win :=
  (if i.val / 2 = 0 then none else p[i.val / 2 - 1]?, p[(i.val + 1) / 2]?)

/-- Test the two strict bounds of the window at a rational height. -/
def contains (W : Win) (x : ℚ) : Bool :=
  W.1.all (fun l => decide (l < x)) && W.2.all (fun u => decide (x < u))

/-- The input simplices followed by every labelled singleton. -/
def generators (X : PL n) : List (Finset (Fin n)) :=
  X.2 ++ List.ofFn fun i : Fin n => {i}

/-- The complex of nonempty subfaces of the generators. -/
def K (X : PL n) : PreAbstractSimplicialComplex (Fin n) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ generators X, s ⊆ t}
  isRelLowerSet_faces := fun {_} ⟨hn, t, ht, hst⟩ =>
    ⟨hn, fun _ hus hu => ⟨hu, t, ht, hus.trans hst⟩⟩

/-- Membership in the complex is exactly nonempty containment in a generator. -/
theorem mem_K {X : PL n} {s : Finset (Fin n)} :
    s ∈ K X ↔ s.Nonempty ∧ ∃ t ∈ generators X, s ⊆ t :=
  Iff.rfl

/-- Every label is a vertex of the presented complex. -/
theorem singleton_mem_K (X : PL n) (i : Fin n) : ({i} : Finset (Fin n)) ∈ K X :=
  mem_K.2 ⟨Finset.singleton_nonempty _, {i}, by simp [generators], le_rfl⟩

/-- Consecutive and nonconsecutive cuts are strictly ordered. -/
theorem cuts_pairwise (X : PL n) (v : Point) : (cuts X v).Pairwise (· < ·) := by
  unfold cuts
  have hs := List.pairwise_insertionSort (· ≤ ·) ((List.ofFn (heights X v)).dedup)
  have hn := (List.perm_insertionSort (· ≤ ·) _).nodup_iff.2
    (List.nodup_dedup (List.ofFn (heights X v)))
  exact (hs.and hn).imp fun h => lt_of_le_of_ne h.1 h.2

/-- A rational number is a cut exactly when it is the height of a vertex label. -/
theorem mem_cuts {X : PL n} {v : Point} {q : ℚ} :
    q ∈ cuts X v ↔ ∃ i, heights X v i = q := by
  simp only [cuts, List.mem_insertionSort, List.mem_dedup, List.mem_ofFn]

/-- Vertex heights after rational cast and multiplication by a real factor. -/
noncomputable def hReal (X : PL n) (v : Point) (a : ℝ) (i : Fin n) : ℝ :=
  a * (heights X v i : ℝ)

/-- The indexed cuts after rational cast and multiplication by a real factor. -/
noncomputable def pReal (X : PL n) (v : Point) (a : ℝ) (i : Fin (cuts X v).length) : ℝ :=
  a * ((cuts X v).get i : ℝ)

/-- A rational window interpreted with its finite endpoints multiplied by a real factor. -/
def Ω (a : ℝ) (W : Win) : Opens realLine where
  carrier := {x | (∀ l ∈ W.1, a * (l : ℝ) < x) ∧ (∀ u ∈ W.2, x < a * (u : ℝ))}
  is_open' := by
    rcases W with ⟨_ | l, _ | u⟩
    · simp
    · simpa [Set.Iio, Option.mem_some] using (isOpen_Iio : IsOpen (Set.Iio (a * (u : ℝ))))
    · simpa [Set.Ioi, Option.mem_some] using (isOpen_Ioi : IsOpen (Set.Ioi (a * (l : ℝ))))
    · simpa [Set.Ioo, Option.mem_some] using
        (isOpen_Ioo : IsOpen (Set.Ioo (a * (l : ℝ)) (a * (u : ℝ))))

/-- Membership in the real window is given by its strict scaled bounds. -/
theorem mem_Ω {a : ℝ} {W : Win} {x : ℝ} :
    x ∈ Ω a W ↔
      (∀ l ∈ W.1, a * (l : ℝ) < x) ∧ (∀ u ∈ W.2, x < a * (u : ℝ)) :=
  Iff.rfl

/-- The exact rational membership test agrees with the real window at positive scale. -/
theorem contains_iff {a : ℝ} (ha : 0 < a) (W : Win) (q : ℚ) :
    contains W q = true ↔ a * (q : ℝ) ∈ Ω a W := by
  refine Iff.trans ?_ (mem_Ω (a := a) (W := W) (x := a * (q : ℝ))).symm
  rcases W with ⟨_ | l, _ | u⟩ <;>
    simp [contains, mul_lt_mul_iff_right₀ ha]

/-- The scaled cuts strictly increase and enumerate exactly the scaled vertex heights. -/
theorem cuts_ok (X : PL n) (v : Point) {a : ℝ} (ha : 0 < a) :
    StrictMono (pReal X v a) ∧ breakpoints (pReal X v a) = vertexHeights (hReal X v a) := by
  refine ⟨fun _ _ hij => mul_lt_mul_of_pos_left (Rat.cast_lt.2 ?_) ha, ?_⟩
  · exact List.pairwise_iff_get.1 (cuts_pairwise X v) _ _ hij
  · classical
    ext x
    rw [mem_breakpoints]
    simp only [vertexHeights, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := mem_cuts.1 (List.get_mem (cuts X v) i)
      exact ⟨j, by simp [hReal, pReal, hj]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 (mem_cuts.2 ⟨j, rfl⟩)
      refine ⟨i, ?_⟩
      change a * ((cuts X v).get i : ℝ) = a * (heights X v j : ℝ)
      rw [hi]

private theorem lower_bound_iff {p : List ℚ} {f : Fin p.length → ℝ} {a x : ℝ}
    (hf : ∀ i, f i = a * (p.get i : ℝ)) (hm : Monotone f)
    (i : Fin (2 * p.length + 1)) :
    (∀ l ∈ (win p i).1, a * (l : ℝ) < x) ↔
      ∀ j : Fin p.length, 2 * j.val + 1 < i.val → f j < x := by
  have hi := i.isLt
  by_cases h : i.val / 2 = 0
  · simp only [win, h, ↓reduceIte, Option.not_mem_none, false_implies, forall_const, true_iff]
    exact fun j hj => by omega
  · let k : Fin p.length := ⟨i.val / 2 - 1, by omega⟩
    have hk : p[i.val / 2 - 1]? = some (p.get k) := List.getElem?_eq_getElem k.isLt
    simp only [win, h, ↓reduceIte, hk, Option.mem_some, forall_eq', ← hf]
    exact ⟨fun hx j hj => (hm (Fin.le_def.2 (by dsimp [k]; omega))).trans_lt hx,
      fun hx => hx k (by dsimp [k]; omega)⟩

private theorem upper_bound_iff {p : List ℚ} {f : Fin p.length → ℝ} {a x : ℝ}
    (hf : ∀ i, f i = a * (p.get i : ℝ)) (hm : Monotone f)
    (i : Fin (2 * p.length + 1)) :
    (∀ u ∈ (win p i).2, x < a * (u : ℝ)) ↔
      ∀ j : Fin p.length, i.val < 2 * j.val + 1 → x < f j := by
  by_cases h : (i.val + 1) / 2 < p.length
  · let k : Fin p.length := ⟨(i.val + 1) / 2, h⟩
    have hk : p[(i.val + 1) / 2]? = some (p.get k) := List.getElem?_eq_getElem h
    simp only [win, hk, Option.mem_some, forall_eq', ← hf]
    exact ⟨fun hx j hj => hx.trans_le (hm (Fin.le_def.2 (by dsimp [k]; omega))),
      fun hx => hx k (by dsimp [k]; omega)⟩
  · rw [win]
    simp only [List.getElem?_eq_none (Nat.le_of_not_lt h), Option.not_mem_none, false_implies,
      forall_const, true_iff]
    exact fun j hj => by have := j.isLt; omega

/-- Every computed window represents the open star at its index on the scaled grid. -/
theorem win_ok (X : PL n) (v : Point) {a : ℝ} (ha : 0 < a)
    (i : Fin (2 * (cuts X v).length + 1)) :
    Ω a (win (cuts X v) i) = star (pReal X v a) i := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_Ω, mem_star, forall_and]
  have hm := (cuts_ok X v ha).1.monotone
  exact and_congr (lower_bound_iff (fun _ => rfl) hm i)
    (upper_bound_iff (fun _ => rfl) hm i)

/-- The inclusions between interpreted windows are identities and the reverse of path arrows. -/
theorem star_le_star_iff (X : PL n) (v : Point) {a : ℝ} (ha : 0 < a)
    {i j : Fin (2 * (cuts X v).length + 1)} :
    Ω a (win (cuts X v) j) ≤ Ω a (win (cuts X v) i) ↔
      i = j ∨ Arrow (orient (cuts X v).length) i j := by
  rw [win_ok X v ha, win_ok X v ha]
  let p := pReal X v a
  have hp : StrictMono p := (cuts_ok X v ha).1
  constructor
  · intro h
    have hj := isBasicOpen_star hp j
    have hi := isBasicOpen_star hp i
    have ht := tau_eq_or_arrow (p := p) hp ⟨star p j, hj⟩ ⟨star p i, hi⟩ h
    rw [tau_star (p := p) hp i hi, tau_star (p := p) hp j hj] at ht
    exact ht
  · rintro (rfl | e)
    · exact le_rfl
    · exact star_le_star_of_arrow p e

/-- The target window of a path arrow is contained in its source window. -/
theorem win_le_win (X : PL n) (v : Point) {a : ℝ} (ha : 0 < a)
    {i j : Fin (2 * (cuts X v).length + 1)}
    (e : Arrow (orient (cuts X v).length) i j) :
    Ω a (win (cuts X v) j) ≤ Ω a (win (cuts X v) i) := by
  rw [win_ok X v ha, win_ok X v ha]
  exact star_le_star_of_arrow _ e

/-- A path arrow restricts from the larger open to the smaller open. -/
def starRestr (X : PL n) (v : Point) {a : ℝ} (ha : 0 < a)
    {i j : Fin (2 * (cuts X v).length + 1)}
    (e : Arrow (orient (cuts X v).length) i j) :
    op (Ω a (win (cuts X v) i)) ⟶ op (Ω a (win (cuts X v) j)) :=
  (homOfLE (win_le_win X v ha e)).op

/-- Positive dilation transports membership in the real interpretation of any window. -/
theorem scale_Ω {a : ℝ} (ha : 0 < a) (W : Win) (x : ℝ) :
    a * x ∈ Ω a W ↔ x ∈ Ω 1 W := by
  refine (mem_Ω (a := a) (W := W) (x := a * x)).trans (Iff.trans ?_
    (mem_Ω (a := 1) (W := W) (x := x)).symm)
  simp only [one_mul, mul_lt_mul_iff_right₀ ha]

/-- Positive dilation transports every star of the projected grid. -/
theorem scale_star (X : PL n) (v : Point) {a : ℝ} (ha : 0 < a)
    (i : Fin (2 * (cuts X v).length + 1)) (x : ℝ) :
    a * x ∈ star (pReal X v a) i ↔ x ∈ star (pReal X v 1) i := by
  rw [← win_ok X v ha, ← win_ok X v one_pos]
  exact scale_Ω ha _ x

/-- Positive dilation transports every cell and point stratum of the projected grid. -/
theorem scale_stratum (X : PL n) (v : Point) {a : ℝ} (ha : 0 < a)
    (i : Fin (2 * (cuts X v).length + 1)) (x : ℝ) :
    a * x ∈ stratum (pReal X v a) i ↔ x ∈ stratum (pReal X v 1) i := by
  simp only [mem_stratum, scale_star X v ha, pReal, one_mul, mul_right_inj' ha.ne']

/-- Positive dilation preserves and reflects inclusion between every pair of stars. -/
theorem scale_star_le_iff (X : PL n) (v : Point) {a : ℝ} (ha : 0 < a)
    (i j : Fin (2 * (cuts X v).length + 1)) :
    star (pReal X v a) j ≤ star (pReal X v a) i ↔
      star (pReal X v 1) j ≤ star (pReal X v 1) i := by
  rw [← win_ok X v ha, ← win_ok X v ha, ← win_ok X v one_pos, ← win_ok X v one_pos,
    star_le_star_iff X v ha, star_le_star_iff X v one_pos]

/-- Scaling the affine height and the window together preserves its preimage in the realization. -/
theorem realizationHeight_preimage_Ω (X : PL n) (v : Point) {a : ℝ} (ha : 0 < a)
    (W : Win) :
    (realizationHeight (K X) (hReal X v a)) ⁻¹' (Ω a W : Set ℝ) =
      (realizationHeight (K X) (hReal X v 1)) ⁻¹' (Ω 1 W : Set ℝ) := by
  ext x
  have hx : realizationHeight (K X) (hReal X v a) x =
      a * realizationHeight (K X) (hReal X v 1) x := by
    change (∑ i, x.val.weights i • hReal X v a i) =
      a * ∑ i, x.val.weights i • hReal X v 1 i
    simp only [hReal, one_mul, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  change realizationHeight (K X) (hReal X v a) x ∈ Ω a W ↔
    realizationHeight (K X) (hReal X v 1) x ∈ Ω 1 W
  rw [hx]
  exact scale_Ω ha W _

end TDA.Sheaf.RationalPLStars
