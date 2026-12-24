import TDA.Persistence.RationalSliceStoredKernel
import TDA.Persistence.Reduction.CountedPresentationBarcode
import TDA.Persistence.RationalSlicePolynomialThreshold

/-!
# Counted polynomial slice matching

The counters are upper charges: each primitive on the evaluated path is covered by at least
one tick, while extra ticks are allowed. They charge rational arithmetic and comparisons,
list visits, array and vector reads and writes, and loop iterations. List append charges
three left-list traversals for reversal, prepend, and length. Grade and coefficient access
are unit cost. The counter measures abstract operations on stored data.
-/

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalBottleneck Stored
open TDA.Persistence.Reduction.Counted.PresentationBarcode
open TDA.Persistence.ThresholdMatching

private def countedMap {α β : Type*} (f : α → β × ℕ) : List α → List β × ℕ
  | [] => ([], 0)
  | x :: xs =>
      let y := f x
      let ys := countedMap f xs
      (y.1 :: ys.1, y.2 + ys.2 + 1)

private def countedFlatMap {α β : Type*}
    (f : α → List β × ℕ) : List α → List β × ℕ
  | [] => ([], 0)
  | x :: xs =>
      let y := f x
      let ys := countedFlatMap f xs
      (y.1 ++ ys.1, y.2 + ys.2 + 3 * y.1.length + 1)

private def countedAppend {α : Type*} (xs ys : List α) : List α × ℕ :=
  (xs ++ ys, 3 * xs.length + 1)

private theorem countedMap_count_le {α β : Type*} (f : α → β × ℕ) (xs : List α)
    (C : ℕ) (hf : ∀ x, (f x).2 ≤ C) :
    (countedMap f xs).2 ≤ (C + 1) * xs.length := by
  induction xs with
  | nil => simp [countedMap]
  | cons x xs ih =>
      simp only [countedMap, List.length_cons]
      have hx := hf x
      have htail := ih
      have hfactor : (C + 1) * (xs.length + 1) = (C + 1) * xs.length + (C + 1) := by
        rw [Nat.mul_add]
        simp
      rw [hfactor]
      omega

private theorem countedFlatMap_count_le {α β : Type*}
    (f : α → List β × ℕ) (xs : List α) (C K : ℕ)
    (hc : ∀ x, (f x).2 ≤ C) (hl : ∀ x, (f x).1.length ≤ K) :
    (countedFlatMap f xs).2 ≤ (C + 3 * K + 1) * xs.length := by
  induction xs with
  | nil => simp [countedFlatMap]
  | cons x xs ih =>
      simp only [countedFlatMap, List.length_cons]
      have hx := hc x
      have hxlen := hl x
      have htail := ih
      have hfactor : (C + 3 * K + 1) * (xs.length + 1) =
          (C + 3 * K + 1) * xs.length + (C + 3 * K + 1) := by
        rw [Nat.mul_add]
        simp
      rw [hfactor]
      omega

private theorem countedMap_count_eq {α β : Type*} (f : α → β × ℕ) (xs : List α)
    (C : ℕ) (hf : ∀ x, (f x).2 = C) :
    (countedMap f xs).2 = (C + 1) * xs.length := by
  induction xs with
  | nil => simp [countedMap]
  | cons x xs ih =>
      simp only [countedMap, List.length_cons]
      rw [hf x, ih]
      rw [Nat.mul_add]
      simp
      omega

private theorem countedFlatMap_count_eq {α β : Type*}
    (f : α → List β × ℕ) (xs : List α) (C K : ℕ)
    (hc : ∀ x, (f x).2 = C) (hl : ∀ x, (f x).1.length = K) :
    (countedFlatMap f xs).2 = (C + 3 * K + 1) * xs.length := by
  induction xs with
  | nil => simp [countedFlatMap]
  | cons x xs ih =>
      simp only [countedFlatMap, List.length_cons]
      rw [hc x, hl x, ih]
      rw [Nat.mul_add]
      simp
      omega

private theorem countedMap_fst {α β : Type*} (f : α → β × ℕ) :
    ∀ xs : List α, (countedMap f xs).1 = xs.map fun x => (f x).1
  | [] => rfl
  | x :: xs => by simp [countedMap, countedMap_fst f xs]

private theorem countedFlatMap_fst {α β : Type*} (f : α → List β × ℕ) :
    ∀ xs : List α, (countedFlatMap f xs).1 = xs.flatMap fun x => (f x).1
  | [] => rfl
  | x :: xs => by simp [countedFlatMap, countedFlatMap_fst f xs]

private def presentationGradesCounted (X : Stored.Presentation) : List Stored.Point × ℕ :=
  let gens := countedMap (fun j : Fin X.g => ((X.gen j 0, X.gen j 1), 2))
    (List.finRange X.g)
  let rels := countedMap (fun i : Fin X.r => ((X.rel i 0, X.rel i 1), 2))
    (List.finRange X.r)
  let joined := countedAppend gens.1 rels.1
  (joined.1, gens.2 + rels.2 + X.g + X.r + joined.2)

private def rawBranches (s : List Stored.Point) : List Stored.Cut :=
  s.flatMap fun p => Stored.flags.map (Stored.branch p)

private def rawDifferences (l : List Stored.Cut) : List Stored.Cut :=
  l.flatMap fun a => l.flatMap fun b => Stored.flags.map (Stored.part a b)

private def rawCuts (l : List Stored.Cut) : List Stored.Cut :=
  l.flatMap fun a => l.map (Stored.sumCut a)

private def rawPolynomialForms (I : Stored.Input) : List Stored.Cut :=
  let s := Stored.grades I.1 ++ Stored.grades I.2
  let extra : List Stored.Cut :=
    [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
      ⟨0, 1, 1 + max (Stored.radius I.1) (Stored.radius I.2)⟩,
      ⟨0, -1, 1 + max (Stored.radius I.1) (Stored.radius I.2)⟩]
  extra ++ s.map (fun p => ⟨p.1 - -p.2, 1, -p.2⟩) ++
    rawCuts (rawDifferences (rawBranches s))

private def rawBranchesCounted (s : List Stored.Point) : List Stored.Cut × ℕ :=
  countedFlatMap
    (fun p => countedMap (fun b => (Stored.branch p b, 0)) Stored.flags) s

private def rawDifferencesAtCounted (l : List Stored.Cut) (a : Stored.Cut) :
    List Stored.Cut × ℕ :=
  countedFlatMap
    (fun b => countedMap (fun flag => (Stored.part a b flag, 6)) Stored.flags) l

private def rawDifferencesCounted (l : List Stored.Cut) : List Stored.Cut × ℕ :=
  countedFlatMap (rawDifferencesAtCounted l) l

private def rawCutsCounted (l : List Stored.Cut) : List Stored.Cut × ℕ :=
  countedFlatMap (fun a => countedMap (fun b => (Stored.sumCut a b, 5)) l) l

private def rawPolynomialFormsCounted (I : Stored.Input) (bound : ℚ) : List Stored.Cut × ℕ :=
  let left := presentationGradesCounted I.1
  let right := presentationGradesCounted I.2
  let joinedGrades := countedAppend left.1 right.1
  let s := joinedGrades.1
  let branches := rawBranchesCounted s
  let differences := rawDifferencesCounted branches.1
  let cuts := rawCutsCounted differences.1
  let gradeForms := countedMap
    (fun p => ((⟨p.1 - -p.2, 1, -p.2⟩ : Stored.Cut), 3)) s
  let extra : List Stored.Cut :=
    [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
      ⟨0, 1, bound⟩, ⟨0, -1, bound⟩]
  let extraGrades := countedAppend extra gradeForms.1
  let allForms := countedAppend extraGrades.1 cuts.1
  -- The fixed half takes one division and one negation.
  (allForms.1,
    left.2 + right.2 + joinedGrades.2 + branches.2 + differences.2 + cuts.2 +
      gradeForms.2 + extraGrades.2 + allForms.2 + 2)

private theorem presentationGradesCounted_fst (X : Stored.Presentation) :
    (presentationGradesCounted X).1 = Stored.grades X := by
  simp [presentationGradesCounted, countedAppend, countedMap_fst, Stored.grades]

private theorem presentationGradesCounted_count_le (X : Stored.Presentation) :
    (presentationGradesCounted X).2 ≤ 7 * (X.g + X.r) + 1 := by
  let gens := countedMap (fun j : Fin X.g => ((X.gen j 0, X.gen j 1), 2))
    (List.finRange X.g)
  let rels := countedMap (fun i : Fin X.r => ((X.rel i 0, X.rel i 1), 2))
    (List.finRange X.r)
  have hg : gens.2 ≤ 3 * X.g := by
    dsimp [gens]
    have h := countedMap_count_le
      (fun j : Fin X.g => ((X.gen j 0, X.gen j 1), 2)) (List.finRange X.g) 2
      (by intro j; rfl)
    simpa using h
  have hr : rels.2 ≤ 3 * X.r := by
    dsimp [rels]
    have h := countedMap_count_le
      (fun i : Fin X.r => ((X.rel i 0, X.rel i 1), 2)) (List.finRange X.r) 2
      (by intro i; rfl)
    simpa using h
  have hlen : gens.1.length = X.g := by
    dsimp [gens]
    simp [countedMap_fst]
  change gens.2 + rels.2 + X.g + X.r + (3 * gens.1.length + 1) ≤
    7 * (X.g + X.r) + 1
  rw [hlen]
  omega

private theorem presentationGradesCounted_count_eq (X : Stored.Presentation) :
    (presentationGradesCounted X).2 = 7 * X.g + 4 * X.r + 1 := by
  let gens := countedMap
    (fun j : Fin X.g => ((X.gen j 0, X.gen j 1), 2)) (List.finRange X.g)
  let rels := countedMap
    (fun i : Fin X.r => ((X.rel i 0, X.rel i 1), 2)) (List.finRange X.r)
  have hgens : gens.2 = 3 * X.g := by
    dsimp [gens]
    simpa using countedMap_count_eq
      (fun j : Fin X.g => ((X.gen j 0, X.gen j 1), 2)) (List.finRange X.g) 2
      (by intro j; rfl)
  have hrels : rels.2 = 3 * X.r := by
    dsimp [rels]
    simpa using countedMap_count_eq
      (fun i : Fin X.r => ((X.rel i 0, X.rel i 1), 2)) (List.finRange X.r) 2
      (by intro i; rfl)
  have hlen : gens.1.length = X.g := by
    dsimp [gens]
    simp [countedMap_fst]
  simp only [presentationGradesCounted, countedAppend]
  rw [hgens, hrels, hlen]
  omega

private theorem rawBranchesCounted_fst (s : List Stored.Point) :
    (rawBranchesCounted s).1 = rawBranches s := by
  simp [rawBranchesCounted, countedFlatMap_fst, countedMap_fst, rawBranches]

private theorem rawDifferencesAtCounted_fst (l : List Stored.Cut) (a : Stored.Cut) :
    (rawDifferencesAtCounted l a).1 = l.flatMap fun b => Stored.flags.map (Stored.part a b) := by
  simp [rawDifferencesAtCounted, countedFlatMap_fst, countedMap_fst]

private theorem rawDifferencesCounted_fst (l : List Stored.Cut) :
    (rawDifferencesCounted l).1 = rawDifferences l := by
  simp [rawDifferencesCounted, countedFlatMap_fst, rawDifferencesAtCounted_fst,
    rawDifferences]

private theorem rawCutsCounted_fst (l : List Stored.Cut) :
    (rawCutsCounted l).1 = rawCuts l := by
  simp [rawCutsCounted, countedFlatMap_fst, countedMap_fst, rawCuts]

/-- The size parameter `n` of the counter bounds: the total number of generators and relations
of both stored presentations. Defined for every stored input. -/
def polynomialInputSize (I : Stored.Input) : ℕ := I.1.g + I.1.r + I.2.g + I.2.r

/-- The affine cuts scanned by the evaluator, before normalization: four fixed slope cuts, two
box cuts at the box bound, one cut for each generator and relation grade of either
presentation, and, for every ordered pair of branch differences of the grades scaled by `1` and
`2` (self-pairs included), the chart cut `Stored.sumCut` of the pair. Duplicates are kept.
Defined for every stored input; its length is `64 * n^4 + n + 6` for
`n = polynomialInputSize I`. -/
def polynomialRawForms (I : Stored.Input) : List Stored.Cut := rawPolynomialForms I

private theorem rawPolynomialFormsCounted_fst (I : Stored.Input) (bound : ℚ)
    (hbound : bound = 1 + max (Stored.radius I.1) (Stored.radius I.2)) :
    (rawPolynomialFormsCounted I bound).1 = rawPolynomialForms I := by
  subst bound
  simp [rawPolynomialFormsCounted, rawPolynomialForms, countedAppend, countedMap_fst,
    presentationGradesCounted_fst, rawBranchesCounted_fst, rawDifferencesCounted_fst,
    rawCutsCounted_fst]

/-- The number `m * (m - 1) / 2` of unordered position pairs of the raw form list of length
`m`. -/
def polynomialPairCount (I : Stored.Input) : ℕ :=
  let m := (polynomialRawForms I).length
  m * (m - 1) / 2

private theorem length_flatMap_fixed {α β : Type*} (xs : List α)
    (f : α → List β) (k : ℕ) (hf : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hf x (by simp)
      have htail : ∀ y ∈ xs, (f y).length = k := by
        intro y hy
        exact hf y (by simp [hy])
      simp only [List.flatMap_cons, List.length_append, hx, List.length_cons]
      rw [ih htail]
      ring

private theorem rawBranches_length (s : List Stored.Point) :
    (rawBranches s).length = 2 * s.length := by
  unfold rawBranches
  calc
    (s.flatMap fun p => Stored.flags.map (Stored.branch p)).length = s.length * 2 := by
      apply length_flatMap_fixed s (fun p => Stored.flags.map (Stored.branch p)) 2
      intro p hp
      simp [Stored.flags]
    _ = 2 * s.length := by omega

private theorem rawDifferences_length (l : List Stored.Cut) :
    (rawDifferences l).length = 2 * l.length ^ 2 := by
  unfold rawDifferences
  have hinner (a : Stored.Cut) :
      (l.flatMap fun b => Stored.flags.map (Stored.part a b)).length = l.length * 2 := by
    apply length_flatMap_fixed l (fun b => Stored.flags.map (Stored.part a b)) 2
    intro b hb
    simp [Stored.flags]
  calc
    (l.flatMap fun a => l.flatMap fun b => Stored.flags.map (Stored.part a b)).length =
        l.length * (2 * l.length) := by
      apply length_flatMap_fixed l
        (fun a => l.flatMap fun b => Stored.flags.map (Stored.part a b)) (2 * l.length)
      intro a ha
      calc
        (l.flatMap fun b => Stored.flags.map (Stored.part a b)).length = l.length * 2 := hinner a
        _ = 2 * l.length := Nat.mul_comm _ _
    _ = 2 * l.length ^ 2 := by ring

private theorem rawCuts_length (l : List Stored.Cut) :
    (rawCuts l).length = l.length ^ 2 := by
  unfold rawCuts
  calc
    (l.flatMap fun a => l.map (Stored.sumCut a)).length = l.length * l.length := by
      apply length_flatMap_fixed l (fun a => l.map (Stored.sumCut a)) l.length
      intro a ha
      simp
    _ = l.length ^ 2 := by ring

private theorem rawBranchesCounted_count_le (s : List Stored.Point) :
    (rawBranchesCounted s).2 ≤ 9 * s.length := by
  have h := countedFlatMap_count_le
    (fun p => countedMap (fun b => (Stored.branch p b, 0)) Stored.flags)
    s 2 2 (by intro p; simp [countedMap, Stored.flags])
    (by intro p; simp [countedMap, Stored.flags])
  simpa [rawBranchesCounted] using h

private theorem rawBranchesCounted_count_eq (s : List Stored.Point) :
    (rawBranchesCounted s).2 = 9 * s.length := by
  have h := countedFlatMap_count_eq
    (fun p => countedMap (fun b => (Stored.branch p b, 0)) Stored.flags) s 2 2
    (by intro p; simp [countedMap, Stored.flags])
    (by intro p; simp [countedMap_fst, Stored.flags])
  simpa [rawBranchesCounted] using h

private theorem rawDifferencesAtCounted_count_le (l : List Stored.Cut) (a : Stored.Cut) :
    (rawDifferencesAtCounted l a).2 ≤ 21 * l.length := by
  have h := countedFlatMap_count_le
    (fun b => countedMap (fun flag => (Stored.part a b flag, 6)) Stored.flags)
    l 14 2 (by intro b; simp [countedMap, Stored.flags])
    (by intro b; simp [countedMap, Stored.flags])
  simpa [rawDifferencesAtCounted] using h

private theorem rawDifferencesAtCounted_count_eq (l : List Stored.Cut) (a : Stored.Cut) :
    (rawDifferencesAtCounted l a).2 = 21 * l.length := by
  have h := countedFlatMap_count_eq
    (fun b => countedMap (fun flag => (Stored.part a b flag, 6)) Stored.flags)
    l 14 2 (by intro b; simp [countedMap, Stored.flags])
    (by intro b; simp [countedMap_fst, Stored.flags])
  simpa [rawDifferencesAtCounted] using h

private theorem rawDifferencesAtCounted_length_le (l : List Stored.Cut) (a : Stored.Cut) :
    (rawDifferencesAtCounted l a).1.length = 2 * l.length := by
  rw [rawDifferencesAtCounted_fst]
  calc
    (l.flatMap fun b => Stored.flags.map (Stored.part a b)).length = l.length * 2 :=
      length_flatMap_fixed l
        (fun b => Stored.flags.map (Stored.part a b)) 2
        (by intro b hb; simp [Stored.flags])
    _ = 2 * l.length := by omega

private theorem rawDifferencesCounted_count_le (l : List Stored.Cut) :
    (rawDifferencesCounted l).2 ≤ 27 * l.length ^ 2 + l.length := by
  have h := countedFlatMap_count_le (rawDifferencesAtCounted l) l
    (21 * l.length) (2 * l.length)
    (fun a => rawDifferencesAtCounted_count_le l a)
    (fun a => (rawDifferencesAtCounted_length_le l a).le)
  have hcoeff : 21 * l.length + 3 * (2 * l.length) + 1 =
      21 * l.length + 6 * l.length + 1 := by omega
  calc
    (rawDifferencesCounted l).2 ≤ (21 * l.length + 6 * l.length + 1) * l.length := by
      simpa [rawDifferencesCounted, hcoeff] using h
    _ = 27 * l.length ^ 2 + l.length := by ring

private theorem rawDifferencesCounted_count_eq (l : List Stored.Cut) :
    (rawDifferencesCounted l).2 = 27 * l.length ^ 2 + l.length := by
  have h := countedFlatMap_count_eq (rawDifferencesAtCounted l) l
    (21 * l.length) (2 * l.length)
    (fun a => rawDifferencesAtCounted_count_eq l a)
    (fun a => rawDifferencesAtCounted_length_le l a)
  have hcoeff : 21 * l.length + 3 * (2 * l.length) + 1 =
      21 * l.length + 6 * l.length + 1 := by omega
  calc
    (rawDifferencesCounted l).2 = (21 * l.length + 6 * l.length + 1) * l.length := by
      simpa [rawDifferencesCounted, hcoeff] using h
    _ = 27 * l.length ^ 2 + l.length := by ring

private theorem rawCutsCounted_count_le (l : List Stored.Cut) :
    (rawCutsCounted l).2 ≤ 9 * l.length ^ 2 + l.length := by
  have h := countedFlatMap_count_le
    (fun a => countedMap (fun b => (Stored.sumCut a b, 5)) l)
    l (6 * l.length) l.length
    (by intro a; exact countedMap_count_le _ _ 5 (by intro b; omega))
    (by intro a; simp [countedMap_fst])
  calc
    (rawCutsCounted l).2 ≤ (6 * l.length + 3 * l.length + 1) * l.length := by
      simpa [rawCutsCounted] using h
    _ = 9 * l.length ^ 2 + l.length := by ring

private theorem rawCutsCounted_count_eq (l : List Stored.Cut) :
    (rawCutsCounted l).2 = 9 * l.length ^ 2 + l.length := by
  have h := countedFlatMap_count_eq
    (fun a => countedMap (fun b => (Stored.sumCut a b, 5)) l)
    l (6 * l.length) l.length
    (by intro a; exact countedMap_count_eq _ _ 5 (by intro b; rfl))
    (by intro a; simp [countedMap_fst])
  calc
    (rawCutsCounted l).2 = (6 * l.length + 3 * l.length + 1) * l.length := by
      simpa [rawCutsCounted] using h
    _ = 9 * l.length ^ 2 + l.length := by ring

private theorem presentationGrades_length (X : Stored.Presentation) :
    (Stored.grades X).length = X.g + X.r := by
  simp [Stored.grades]

theorem polynomialRawForms_length (I : Stored.Input) :
    (polynomialRawForms I).length =
      64 * polynomialInputSize I ^ 4 + polynomialInputSize I + 6 := by
  let s := Stored.grades I.1 ++ Stored.grades I.2
  have hs : s.length = polynomialInputSize I := by
    simp [s, polynomialInputSize, presentationGrades_length]; omega
  unfold polynomialRawForms rawPolynomialForms
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  rw [rawCuts_length, rawDifferences_length, rawBranches_length]
  rw [presentationGrades_length I.1, presentationGrades_length I.2]
  rw [hs]
  unfold polynomialInputSize
  ring

private theorem rawPolynomialFormsCounted_count_le (I : Stored.Input) (bound : ℚ) :
    (rawPolynomialFormsCounted I bound).2 ≤
      576 * polynomialInputSize I ^ 4 + 128 * polynomialInputSize I ^ 2 +
        32 * polynomialInputSize I + 50 := by
  let n := polynomialInputSize I
  let left := presentationGradesCounted I.1
  let right := presentationGradesCounted I.2
  let joinedGrades := countedAppend left.1 right.1
  let s := joinedGrades.1
  let branches := rawBranchesCounted s
  let differences := rawDifferencesCounted branches.1
  let cuts := rawCutsCounted differences.1
  let gradeForms := countedMap
    (fun p => ((⟨p.1 - -p.2, 1, -p.2⟩ : Stored.Cut), 3)) s
  let extra : List Stored.Cut :=
    [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
      ⟨0, 1, bound⟩, ⟨0, -1, bound⟩]
  let extraGrades := countedAppend extra gradeForms.1
  let allForms := countedAppend extraGrades.1 cuts.1
  have hleftLen : left.1.length = I.1.g + I.1.r := by
    simpa [left, presentationGrades_length] using congrArg List.length
      (presentationGradesCounted_fst I.1)
  have hrightLen : right.1.length = I.2.g + I.2.r := by
    simpa [right, presentationGrades_length] using congrArg List.length
      (presentationGradesCounted_fst I.2)
  have hs : s.length = n := by
    dsimp [s, joinedGrades, countedAppend]
    simp only [List.length_append]
    rw [hleftLen, hrightLen]
    dsimp [n, polynomialInputSize]
    omega
  have hbranchLen : branches.1.length = 2 * n := by
    dsimp [branches]
    rw [rawBranchesCounted_fst, rawBranches_length, hs]
  have hdifferenceLen : differences.1.length = 8 * n ^ 2 := by
    dsimp [differences]
    rw [rawDifferencesCounted_fst, rawDifferences_length, hbranchLen]
    ring
  have hleftCount := presentationGradesCounted_count_le I.1
  have hrightCount := presentationGradesCounted_count_le I.2
  have hbranchesCount : branches.2 ≤ 9 * n := by
    dsimp [branches]
    have h := rawBranchesCounted_count_le s
    rw [hs] at h
    exact h
  have hdifferencesCount : differences.2 ≤ 108 * n ^ 2 + 2 * n := by
    dsimp [differences]
    have h := rawDifferencesCounted_count_le branches.1
    rw [hbranchLen] at h
    nlinarith [h]
  have hcutsCount : cuts.2 ≤ 576 * n ^ 4 + 8 * n ^ 2 := by
    dsimp [cuts]
    have h := rawCutsCounted_count_le differences.1
    rw [hdifferenceLen] at h
    nlinarith [h]
  have hgradeCount : gradeForms.2 ≤ 4 * n := by
    dsimp [gradeForms]
    have h := countedMap_count_le
      (fun p => ((⟨p.1 - -p.2, 1, -p.2⟩ : Stored.Cut), 3)) s 3
      (by intro p; rfl)
    rw [hs] at h
    exact h
  have hextraCount : extraGrades.2 = 19 := by rfl
  have hgradeLen : gradeForms.1.length = n := by
    dsimp [gradeForms]
    simp [countedMap_fst, hs]
  have hextraGradesLen : extraGrades.1.length = 6 + n := by
    dsimp [extraGrades, countedAppend, extra]
    rw [hgradeLen]
    omega
  have hallCount : allForms.2 = 3 * n + 19 := by
    dsimp [allForms, countedAppend]
    rw [hextraGradesLen]
    omega
  have hjoinedCount : joinedGrades.2 = 3 * (I.1.g + I.1.r) + 1 := by
    dsimp [joinedGrades, countedAppend]
    omega
  have hn : I.1.g + I.1.r + (I.2.g + I.2.r) = n := by
    dsimp [n, polynomialInputSize]
    omega
  change left.2 + right.2 + joinedGrades.2 + branches.2 + differences.2 + cuts.2 +
      gradeForms.2 + extraGrades.2 + allForms.2 + 2 ≤
    576 * n ^ 4 + 128 * n ^ 2 + 32 * n + 50
  rw [hjoinedCount, hextraCount, hallCount]
  nlinarith [hleftCount, hrightCount, hbranchesCount, hdifferencesCount, hcutsCount,
    hgradeCount, hleftLen, hrightLen, hn]

private theorem rawPolynomialFormsCounted_count_eq (I : Stored.Input) (bound : ℚ) :
    (rawPolynomialFormsCounted I bound).2 =
        (7 * I.1.g + 4 * I.1.r + 1) + (7 * I.2.g + 4 * I.2.r + 1) +
        (3 * (I.1.g + I.1.r) + 1) + 9 * polynomialInputSize I +
        108 * polynomialInputSize I ^ 2 + 2 * polynomialInputSize I +
        576 * polynomialInputSize I ^ 4 + 8 * polynomialInputSize I ^ 2 +
        4 * polynomialInputSize I + 19 + 3 * polynomialInputSize I + 19 + 2 := by
  let n := polynomialInputSize I
  let left := presentationGradesCounted I.1
  let right := presentationGradesCounted I.2
  let joinedGrades := countedAppend left.1 right.1
  let s := joinedGrades.1
  let branches := rawBranchesCounted s
  let differences := rawDifferencesCounted branches.1
  let cuts := rawCutsCounted differences.1
  let gradeForms := countedMap
    (fun p => ((⟨p.1 - -p.2, 1, -p.2⟩ : Stored.Cut), 3)) s
  let extra : List Stored.Cut :=
    [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
      ⟨0, 1, bound⟩, ⟨0, -1, bound⟩]
  let extraGrades := countedAppend extra gradeForms.1
  let allForms := countedAppend extraGrades.1 cuts.1
  have hleftLen : left.1.length = I.1.g + I.1.r := by
    simpa [left, presentationGrades_length] using congrArg List.length
      (presentationGradesCounted_fst I.1)
  have hrightLen : right.1.length = I.2.g + I.2.r := by
    simpa [right, presentationGrades_length] using congrArg List.length
      (presentationGradesCounted_fst I.2)
  have hs : s.length = n := by
    dsimp [s, joinedGrades, countedAppend]
    simp only [List.length_append]
    rw [hleftLen, hrightLen]
    dsimp [n, polynomialInputSize]
    omega
  have hbranchLen : branches.1.length = 2 * n := by
    dsimp [branches]
    rw [rawBranchesCounted_fst, rawBranches_length, hs]
  have hdifferenceLen : differences.1.length = 8 * n ^ 2 := by
    dsimp [differences]
    rw [rawDifferencesCounted_fst, rawDifferences_length, hbranchLen]
    ring
  have hleftCount := presentationGradesCounted_count_eq I.1
  have hrightCount := presentationGradesCounted_count_eq I.2
  have hbranchesCount : branches.2 = 9 * n := by
    dsimp [branches]
    rw [rawBranchesCounted_count_eq, hs]
  have hdifferencesCount : differences.2 = 108 * n ^ 2 + 2 * n := by
    dsimp [differences]
    rw [rawDifferencesCounted_count_eq, hbranchLen]
    ring
  have hcutsCount : cuts.2 = 576 * n ^ 4 + 8 * n ^ 2 := by
    dsimp [cuts]
    rw [rawCutsCounted_count_eq, hdifferenceLen]
    ring
  have hgradeCount : gradeForms.2 = 4 * n := by
    dsimp [gradeForms]
    rw [countedMap_count_eq _ _ 3 (by intro p; rfl), hs]
  have hgradeLen : gradeForms.1.length = n := by
    dsimp [gradeForms]
    simp [countedMap_fst, hs]
  have hextraCount : extraGrades.2 = 19 := by rfl
  have hextraGradesLen : extraGrades.1.length = 6 + n := by
    dsimp [extraGrades, countedAppend, extra]
    rw [hgradeLen]
    omega
  have hallCount : allForms.2 = 3 * n + 19 := by
    dsimp [allForms, countedAppend]
    rw [hextraGradesLen]
    omega
  have hjoinedCount : joinedGrades.2 = 3 * (I.1.g + I.1.r) + 1 := by
    dsimp [joinedGrades, countedAppend]
    omega
  have hn : I.1.g + I.1.r + (I.2.g + I.2.r) = n := by
    dsimp [n, polynomialInputSize]
    omega
  change left.2 + right.2 + joinedGrades.2 + branches.2 + differences.2 + cuts.2 +
      gradeForms.2 + extraGrades.2 + allForms.2 + 2 = _
  rw [hleftCount, hrightCount, hjoinedCount, hbranchesCount, hdifferencesCount,
    hcutsCount, hgradeCount, hextraCount, hallCount]
  dsimp [n]
  ring

private theorem rawBranches_mem (s : List Stored.Point) (f : Stored.Cut) :
    f ∈ rawBranches s ↔ f ∈ Stored.branches s := by
  simp [rawBranches, Stored.branches, List.mem_dedup]

private theorem rawDifferences_mem_iff (l₁ l₂ : List Stored.Cut)
    (hl : ∀ f, f ∈ l₁ ↔ f ∈ l₂) (f : Stored.Cut) :
    f ∈ rawDifferences l₁ ↔ f ∈ Stored.differences l₂ := by
  change f ∈ l₁.flatMap (fun a => l₁.flatMap fun b => Stored.flags.map
    (Stored.part a b)) ↔ f ∈ Stored.distinctForms
      (l₂.flatMap fun a => l₂.flatMap fun b => Stored.flags.map (Stored.part a b))
  rw [(Stored.distinctForms_spec _).2 f]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, d, hd, rfl⟩
    exact ⟨a, (hl a).mp ha, b, (hl b).mp hb, d, hd, rfl⟩
  · rintro ⟨a, ha, b, hb, d, hd, rfl⟩
    exact ⟨a, (hl a).mpr ha, b, (hl b).mpr hb, d, hd, rfl⟩

private theorem rawCuts_mem_iff (l₁ l₂ : List Stored.Cut)
    (hl : ∀ f, f ∈ l₁ ↔ f ∈ l₂) (f : Stored.Cut) :
    f ∈ rawCuts l₁ ↔ f ∈ Stored.cuts l₂ := by
  simp [rawCuts, Stored.cuts, List.mem_flatMap, List.mem_map, hl]

theorem polynomialRawForms_mem_formsAt (I : Stored.Input) (f : Stored.Cut) :
    f ∈ polynomialRawForms I ↔
      f ∈ Stored.formsAt (1 + max (Stored.radius I.1) (Stored.radius I.2))
        (Stored.grades I.1 ++ Stored.grades I.2) := by
  let s := Stored.grades I.1 ++ Stored.grades I.2
  have hbranches : ∀ a, a ∈ rawBranches s ↔ a ∈ Stored.branches s :=
    fun a => rawBranches_mem s a
  have hdifferences : ∀ a,
      a ∈ rawDifferences (rawBranches s) ↔
        a ∈ Stored.differences (Stored.branches s) :=
    fun a => rawDifferences_mem_iff _ _ hbranches a
  have hcuts : ∀ a,
      a ∈ rawCuts (rawDifferences (rawBranches s)) ↔
        a ∈ Stored.cuts (Stored.differences (Stored.branches s)) :=
    fun a => rawCuts_mem_iff _ _ hdifferences a
  unfold polynomialRawForms rawPolynomialForms Stored.formsAt
  rw [(Stored.distinctForms_spec _).2 f]
  simp only [List.mem_append]
  rw [hcuts]

private def countedAbs (q : ℚ) : ℚ × ℕ :=
  if q < 0 then (-q, 2) else (q, 1)

private def maxListCounted : List ℚ → ℚ × ℕ
  | [] => (0, 0)
  | q :: qs =>
      let tail := maxListCounted qs
      (max q tail.1, tail.2 + 2)

private def presentationGenAbsCounted (X : Stored.Presentation) : List ℚ × ℕ :=
  countedMap (fun j : Fin X.g =>
    let a := countedAbs (X.gen j 0)
    let b := countedAbs (X.gen j 1)
    (max a.1 b.1, a.2 + b.2 + 3)) (List.finRange X.g)

private def presentationRelAbsCounted (X : Stored.Presentation) : List ℚ × ℕ :=
  countedMap (fun i : Fin X.r =>
    let a := countedAbs (X.rel i 0)
    let b := countedAbs (X.rel i 1)
    (max a.1 b.1, a.2 + b.2 + 3)) (List.finRange X.r)

private def presentationRadiusCounted (X : Stored.Presentation) : ℚ × ℕ :=
  let gens := presentationGenAbsCounted X
  let rels := presentationRelAbsCounted X
  let gmax := maxListCounted gens.1
  let rmax := maxListCounted rels.1
  (max gmax.1 rmax.1,
    gens.2 + rels.2 + X.g + X.r + gmax.2 + rmax.2 + 1)

private theorem countedAbs_fst (q : ℚ) : (countedAbs q).1 = |q| := by
  by_cases h : q < 0
  · simp [countedAbs, h, abs_of_neg h]
  · have hn : 0 ≤ q := le_of_not_gt h
    simp [countedAbs, h, abs_of_nonneg hn]

private theorem maxListCounted_fst :
    ∀ xs : List ℚ, (maxListCounted xs).1 = xs.foldr max 0
  | [] => rfl
  | q :: qs => by simp [maxListCounted, maxListCounted_fst qs]

private theorem presentationRadiusCounted_fst (X : Stored.Presentation) :
    (presentationRadiusCounted X).1 = Stored.radius X := by
  simp [presentationRadiusCounted, presentationGenAbsCounted, presentationRelAbsCounted,
    Stored.radius, countedMap_fst, maxListCounted_fst, countedAbs_fst]

private theorem maxListCounted_count (xs : List ℚ) :
    (maxListCounted xs).2 = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
      simp only [maxListCounted, List.length_cons]
      omega

private theorem countedAbs_count_le (q : ℚ) : (countedAbs q).2 ≤ 2 := by
  dsimp only [countedAbs]
  split_ifs <;> omega

private theorem presentationRadiusCounted_count_le (X : Stored.Presentation) :
    (presentationRadiusCounted X).2 ≤ 11 * (X.g + X.r) + 1 := by
  have hg : (presentationGenAbsCounted X).2 ≤ 8 * X.g := by
    unfold presentationGenAbsCounted
    have h := countedMap_count_le
      (fun j : Fin X.g =>
        let a := countedAbs (X.gen j 0)
        let b := countedAbs (X.gen j 1)
        (max a.1 b.1, a.2 + b.2 + 3)) (List.finRange X.g) 7
      (by
        intro j
        have ha := countedAbs_count_le (X.gen j 0)
        have hb := countedAbs_count_le (X.gen j 1)
        dsimp
        omega)
    simpa using h
  have hr : (presentationRelAbsCounted X).2 ≤ 8 * X.r := by
    unfold presentationRelAbsCounted
    have h := countedMap_count_le
      (fun i : Fin X.r =>
        let a := countedAbs (X.rel i 0)
        let b := countedAbs (X.rel i 1)
        (max a.1 b.1, a.2 + b.2 + 3)) (List.finRange X.r) 7
      (by
        intro i
        have ha := countedAbs_count_le (X.rel i 0)
        have hb := countedAbs_count_le (X.rel i 1)
        dsimp
        omega)
    simpa using h
  have hgm : (maxListCounted (presentationGenAbsCounted X).1).2 = 2 * X.g := by
    rw [maxListCounted_count]
    simp [presentationGenAbsCounted, countedMap_fst]
  have hrm : (maxListCounted (presentationRelAbsCounted X).1).2 = 2 * X.r := by
    rw [maxListCounted_count]
    simp [presentationRelAbsCounted, countedMap_fst]
  unfold presentationRadiusCounted
  dsimp only
  omega

private def boxBoundCounted (I : Stored.Input) : ℚ × ℕ :=
  let left := presentationRadiusCounted I.1
  let right := presentationRadiusCounted I.2
  (1 + max left.1 right.1, left.2 + right.2 + 2)

private theorem boxBoundCounted_fst (I : Stored.Input) :
    (boxBoundCounted I).1 = 1 + max (Stored.radius I.1) (Stored.radius I.2) := by
  simp [boxBoundCounted, presentationRadiusCounted_fst]

private theorem boxBoundCounted_count_le (I : Stored.Input) :
    (boxBoundCounted I).2 ≤ 11 * (I.1.g + I.1.r + I.2.g + I.2.r) + 4 := by
  have hl := presentationRadiusCounted_count_le I.1
  have hr := presentationRadiusCounted_count_le I.2
  unfold boxBoundCounted
  dsimp only
  omega

private def normalizeCutCounted (f : Stored.Cut) : Stored.Cut × ℕ :=
  let k := Stored.factor f.pCoeff f.qCoeff
  (⟨f.pCoeff / k, f.qCoeff / k, f.const / k⟩, 5)

private theorem normalizeCutCounted_fst (f : Stored.Cut) :
    (normalizeCutCounted f).1 = Stored.normalizeCut f := by
  cases f
  rfl

private theorem normalizeCutCountedMap_count_eq (xs : List Stored.Cut) :
    (countedMap normalizeCutCounted xs).2 = 6 * xs.length := by
  exact countedMap_count_eq normalizeCutCounted xs 5 (by intro f; rfl)

/-- The box bound `1 + max (radius I.1) (radius I.2)` with its counter. Defined for every
stored input. -/
def polynomialBoundCounted (I : Stored.Input) : ℚ × ℕ := boxBoundCounted I

/-- The counted raw form stage at a given box bound; at the box bound of `I` its list is
`polynomialRawForms I`. -/
def polynomialRawFormsStageCounted (I : Stored.Input) (bound : ℚ) :
    List Stored.Cut × ℕ := rawPolynomialFormsCounted I bound

/-- The box bound and the normalized raw forms, with the combined counter of the bound, raw
form and normalization stages. Defined for every stored input. -/
def polynomialFormsCounted (I : Stored.Input) : (ℚ × List Stored.Cut) × ℕ :=
  let bound := boxBoundCounted I
  let raw := rawPolynomialFormsCounted I bound.1
  let forms := countedMap normalizeCutCounted raw.1
  ((bound.1, forms.1), bound.2 + raw.2 + forms.2)

theorem polynomialFormsCounted_count_le (I : Stored.Input) :
    (polynomialFormsCounted I).2 ≤ 1024 * (polynomialInputSize I + 1) ^ 4 := by
  let n := polynomialInputSize I
  let bound := boxBoundCounted I
  let raw := rawPolynomialFormsCounted I bound.1
  let forms := countedMap normalizeCutCounted raw.1
  have hbound := boxBoundCounted_count_le I
  have hraw := rawPolynomialFormsCounted_count_le I bound.1
  have hrawLen : raw.1.length = 64 * n ^ 4 + n + 6 := by
    dsimp [raw]
    rw [rawPolynomialFormsCounted_fst I bound.1 (boxBoundCounted_fst I)]
    simpa [n, polynomialRawForms] using polynomialRawForms_length I
  have hforms : forms.2 ≤ 6 * raw.1.length := by
    dsimp [forms]
    exact countedMap_count_le normalizeCutCounted raw.1 5 (by
      intro f
      unfold normalizeCutCounted
      by_cases h : f.qCoeff = 0 <;> simp)
  change bound.2 + raw.2 + forms.2 ≤
    1024 * (n + 1) ^ 4
  rw [hrawLen] at hforms
  have hbound' : bound.2 ≤ 11 * n + 4 := by
    simpa [n, polynomialInputSize] using hbound
  have hraw' : raw.2 ≤ 576 * n ^ 4 + 128 * n ^ 2 + 32 * n + 50 := by
    simpa [n] using hraw
  nlinarith [hbound', hraw', hforms, Nat.zero_le n, Nat.zero_le (n ^ 2),
    Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]

theorem polynomialFormsCounted_bound_eq (I : Stored.Input) :
    (polynomialFormsCounted I).1.1 =
      1 + max (Stored.radius I.1) (Stored.radius I.2) := by
  simp [polynomialFormsCounted, boxBoundCounted_fst]

theorem polynomialFormsCounted_forms_eq (I : Stored.Input) :
    (polynomialFormsCounted I).1.2 = (polynomialRawForms I).map Stored.normalizeCut := by
  dsimp [polynomialFormsCounted]
  rw [rawPolynomialFormsCounted_fst I _ (boxBoundCounted_fst I)]
  simp [polynomialRawForms, countedMap_fst, normalizeCutCounted_fst]

/-- The raw forms stage at the evaluator's box bound produces the raw form list. -/
theorem polynomialRawFormsStage_forms_eq (I : Stored.Input) :
    (polynomialRawFormsStageCounted I (polynomialBoundCounted I).1).1 =
      polynomialRawForms I :=
  rawPolynomialFormsCounted_fst I _ (boxBoundCounted_fst I)

theorem polynomialRawFormsStage_count_eq (I : Stored.Input) (bound : ℚ) :
    (polynomialRawFormsStageCounted I bound).2 =
      (7 * I.1.g + 4 * I.1.r + 1) + (7 * I.2.g + 4 * I.2.r + 1) +
        (3 * (I.1.g + I.1.r) + 1) + 9 * polynomialInputSize I +
        108 * polynomialInputSize I ^ 2 + 2 * polynomialInputSize I +
        576 * polynomialInputSize I ^ 4 + 8 * polynomialInputSize I ^ 2 +
        4 * polynomialInputSize I + 19 + 3 * polynomialInputSize I + 19 + 2 := by
  exact rawPolynomialFormsCounted_count_eq I bound

theorem polynomialFormsCounted_count_decomposition (I : Stored.Input) :
    (polynomialFormsCounted I).2 =
      (polynomialBoundCounted I).2 +
        (polynomialRawFormsStageCounted I (polynomialBoundCounted I).1).2 +
        6 * (polynomialRawForms I).length := by
  dsimp only [polynomialFormsCounted]
  rw [normalizeCutCountedMap_count_eq]
  have hraw := rawPolynomialFormsCounted_fst I _ (boxBoundCounted_fst I)
  rw [hraw]
  dsimp only [polynomialBoundCounted, polynomialRawFormsStageCounted]
  rfl

private def meetCounted (bound : ℚ) (a b : Stored.Cut) : Option Stored.Point × ℕ :=
  let det := a.pCoeff * b.qCoeff - a.qCoeff * b.pCoeff
  if _hdet : det = 0 then
    (none, 4)
  else
    let u := a.qCoeff * b.const - b.qCoeff * a.const
    let p := u / det
    if _hp : 0 ≤ p then
      if _hp1 : p ≤ 1 then
        let v := b.pCoeff * a.const - a.pCoeff * b.const
        let q := v / det
        if _hq : -bound ≤ q then
          if _hq1 : q ≤ bound then
            (some (p, q), 17)
          else
            (none, 17)
        else
          (none, 16)
      else
        (none, 10)
    else
      (none, 9)

private theorem polynomialMeetCounted_fst (bound : ℚ) (a b : Stored.Cut) :
    (meetCounted bound a b).1 = Stored.meet bound a b := by
  unfold meetCounted Stored.meet
  simp only [StoredRational.withRat_eq]
  split_ifs <;> simp_all

/-- A value together with a chart point. In the results of `polynomialRunCounted` the value is
the score of that point, or the zero-valued fallback at `(0, 0)`. -/
structure PolynomialResult where
  value : WithTop ℚ
  chartPoint : Stored.Point
  deriving DecidableEq, Repr

/-- The normalized score of one chart point `z`, with its counter: both counted barcode outputs with
every grade `x` replaced by the chart height `max (z.1 * x 0) ((1 - z.1) * x 1 - z.2)`, the counted
threshold bottleneck of the two diagrams, and division by `max z.1 (1 - z.1)`. Defined for every
stored input and point; `polynomialCandidateScore_value_eq_candidateValue` identifies the value at
`encode I` with `candidateValue I z` for every raw input `I`. -/
def polynomialCandidateScoreCounted (I : Stored.Input) (z : Stored.Point) :
    WithTop ℚ × ℕ :=
  let leftMatrix := storeRectColumns I.1.coeff
  let leftStoreTicks := 2 * I.1.g + 3 * (I.1.g * I.1.r)
  let leftBars := countedBarcodeOutput leftMatrix
    (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
    (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
  let rightMatrix := storeRectColumns I.2.coeff
  let rightStoreTicks := 2 * I.2.g + 3 * (I.2.g * I.2.r)
  let rightBars := countedBarcodeOutput rightMatrix
    (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
    (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
  let D : RationalDiagram := ⟨leftBars.1.1, leftBars.1.2⟩
  let E : RationalDiagram := ⟨rightBars.1.1, rightBars.1.2⟩
  let bottleneck := polynomialThresholdBottleneckCounted D E
  let denominator := max z.1 (1 - z.1)
  let value := bottleneck.1.value.map fun q => q / denominator
  -- Each column incurs a loop step and write, and each entry adds a coefficient read.
  -- Each event has one key height and at most four output height calls.
  let heightCount := 35 * polynomialInputSize I
  let normalizeCount := 3
  (value, heightCount + leftStoreTicks + rightStoreTicks + leftBars.2 + rightBars.2 +
    bottleneck.2 + normalizeCount)

/-- Score the chart point `z` and update the running maximum: `z` replaces the current
result when its value is at least the current value (the first point is always taken). -/
def polynomialCandidateCounted (I : Stored.Input) (z : Stored.Point)
    (best : Option PolynomialResult) : Option PolynomialResult × ℕ :=
  let score := polynomialCandidateScoreCounted I z
  let result :=
    match best with
    | none => some ⟨score.1, z⟩
    | some old => if old.value ≤ score.1 then some ⟨score.1, z⟩ else some old
  let compareCount := match best with | none => 0 | some _ => 1
  (result, score.2 + compareCount)

theorem polynomialCandidateCounted_preserves_best (I : Stored.Input) (z : Stored.Point)
    (old : PolynomialResult) :
    ∃ result, (polynomialCandidateCounted I z (some old)).1 = some result ∧
      old.value ≤ result.value ∧
      (polynomialCandidateScoreCounted I z).1 ≤ result.value := by
  by_cases h : old.value ≤ (polynomialCandidateScoreCounted I z).1
  · refine ⟨⟨(polynomialCandidateScoreCounted I z).1, z⟩, ?_, h, le_rfl⟩
    simp [polynomialCandidateCounted, h]
  · have hlt : (polynomialCandidateScoreCounted I z).1 < old.value := lt_of_not_ge h
    refine ⟨old, ?_, le_rfl, le_of_lt hlt⟩
    simp [polynomialCandidateCounted, h]

theorem polynomialCandidateCounted_none (I : Stored.Input) (z : Stored.Point) :
    (polynomialCandidateCounted I z none).1 =
      some ⟨(polynomialCandidateScoreCounted I z).1, z⟩ := by
  rfl

private def foldPairsFirst (I : Stored.Input) (bound : ℚ) (f : Stored.Cut) :
    List Stored.Cut → Option PolynomialResult → Option PolynomialResult × (ℕ × ℕ × ℕ)
  | [], best => (best, (0, 0, 0))
  | g :: gs, best =>
      let candidate := meetCounted bound f g
      let updated :=
        match candidate.1 with
        | none => (best, 0)
        | some z => polynomialCandidateCounted I z best
      let tail := foldPairsFirst I bound f gs updated.1
      (tail.1, (candidate.2 + 1 + tail.2.1,
        updated.2 + tail.2.2.1, tail.2.2.2 + 1))

private def foldPairs (I : Stored.Input) (bound : ℚ) :
    List Stored.Cut → Option PolynomialResult → Option PolynomialResult × (ℕ × ℕ × ℕ)
  | [], best => (best, (0, 0, 0))
  | f :: fs, best =>
      let inner := foldPairsFirst I bound f fs best
      let tail := foldPairs I bound fs inner.1
      (tail.1, (inner.2.1 + tail.2.1 + 1,
        inner.2.2.1 + tail.2.2.1, inner.2.2.2 + tail.2.2.2))

private theorem polynomialCandidateCounted_result_origin (I : Stored.Input)
    (z : Stored.Point) (best : Option PolynomialResult) (result : PolynomialResult)
    (hresult : (polynomialCandidateCounted I z best).1 = some result) :
    result = ⟨(polynomialCandidateScoreCounted I z).1, z⟩ ∨
      ∃ old, best = some old ∧ result = old := by
  cases best with
  | none =>
      simp [polynomialCandidateCounted] at hresult
      cases hresult
      exact Or.inl rfl
  | some old =>
      by_cases h : old.value ≤ (polynomialCandidateScoreCounted I z).1
      · simp [polynomialCandidateCounted, h] at hresult
        cases hresult
        exact Or.inl rfl
      · simp [polynomialCandidateCounted, h] at hresult
        have hresult' : old = result := by
          simpa [polynomialCandidateCounted, h] using hresult
        exact Or.inr ⟨old, rfl, hresult'.symm⟩

private theorem foldPairsFirst_result_origin (I : Stored.Input) (bound : ℚ)
    (f : Stored.Cut) :
    ∀ (gs : List Stored.Cut) (best : Option PolynomialResult) (result : PolynomialResult),
      (foldPairsFirst I bound f gs best).1 = some result →
        (∃ old, best = some old ∧ result = old) ∨
          ∃ g ∈ gs, ∃ z, Stored.meet bound f g = some z ∧
            result = ⟨(polynomialCandidateScoreCounted I z).1, z⟩ := by
  intro gs
  induction gs with
  | nil =>
      intro best result hresult
      simp only [foldPairsFirst] at hresult
      cases hresult
      exact Or.inl ⟨result, rfl, rfl⟩
  | cons g gs ih =>
      intro best result hresult
      have hmeetFst : (meetCounted bound f g).1 = Stored.meet bound f g :=
        polynomialMeetCounted_fst bound f g
      cases h : Stored.meet bound f g with
      | none =>
          have htail : (foldPairsFirst I bound f gs best).1 = some result := by
            simpa [foldPairsFirst, hmeetFst, h] using hresult
          rcases ih best result htail with hbest | hpair
          · exact Or.inl hbest
          · rcases hpair with ⟨g', hg', z, hmeet, hsource⟩
            exact Or.inr ⟨g', by simp [hg'], z, hmeet, hsource⟩
      | some z =>
          have htail :
              (foldPairsFirst I bound f gs
                (polynomialCandidateCounted I z best).1).1 = some result := by
            simpa [foldPairsFirst, hmeetFst, h] using hresult
          rcases ih (polynomialCandidateCounted I z best).1 result htail with
            hbest | hpair
          · rcases hbest with ⟨old, hold, hsource⟩
            rcases polynomialCandidateCounted_result_origin I z best old hold with
              hnew | holdBest
            · exact Or.inr ⟨g, by simp, z, h, hsource.trans hnew⟩
            · rcases holdBest with ⟨oldBest, hbestEq, holdEq⟩
              exact Or.inl ⟨oldBest, hbestEq, hsource.trans holdEq⟩
          · rcases hpair with ⟨g', hg', z', hmeet, hsource⟩
            exact Or.inr ⟨g', by simp [hg'], z', hmeet, hsource⟩

private theorem foldPairs_result_origin (I : Stored.Input) (bound : ℚ) :
    ∀ (forms : List Stored.Cut) (best : Option PolynomialResult) (result : PolynomialResult),
      (foldPairs I bound forms best).1 = some result →
        (∃ old, best = some old ∧ result = old) ∨
          ∃ f ∈ forms, ∃ g ∈ forms, ∃ z, Stored.meet bound f g = some z ∧
            result = ⟨(polynomialCandidateScoreCounted I z).1, z⟩ := by
  intro forms
  induction forms with
  | nil =>
      intro best result hresult
      simp only [foldPairs] at hresult
      cases hresult
      exact Or.inl ⟨result, rfl, rfl⟩
  | cons f fs ih =>
      intro best result hresult
      let inner := foldPairsFirst I bound f fs best
      have htail : (foldPairs I bound fs inner.1).1 = some result := by
        simpa [foldPairs, inner] using hresult
      rcases ih inner.1 result htail with hbest | hpair
      · rcases hbest with ⟨old, hold, hsource⟩
        rcases foldPairsFirst_result_origin I bound f fs best old hold with
          hprior | hcurrent
        · rcases hprior with ⟨oldBest, hbestEq, holdEq⟩
          exact Or.inl ⟨oldBest, hbestEq, hsource.trans holdEq⟩
        · rcases hcurrent with ⟨g, hg, z, hmeet, hscore⟩
          exact Or.inr ⟨f, by simp, g, by simp [hg], z, hmeet,
            hsource.trans hscore⟩
      · rcases hpair with ⟨f', hf', g, hg, z, hmeet, hscore⟩
        exact Or.inr ⟨f', by simp [hf'], g, by simp [hg], z, hmeet, hscore⟩

private theorem polynomialCandidateCounted_some_spec (I : Stored.Input)
    (z : Stored.Point) (best : Option PolynomialResult) :
    ∃ result, (polynomialCandidateCounted I z best).1 = some result ∧
      (polynomialCandidateScoreCounted I z).1 ≤ result.value ∧
      (∀ old, best = some old → old.value ≤ result.value) := by
  cases best with
  | none =>
      refine ⟨⟨(polynomialCandidateScoreCounted I z).1, z⟩, ?_, le_rfl, ?_⟩
      · rfl
      · simp
  | some old =>
      by_cases h : old.value ≤ (polynomialCandidateScoreCounted I z).1
      · refine ⟨⟨(polynomialCandidateScoreCounted I z).1, z⟩, ?_, le_rfl, ?_⟩
        · simp [polynomialCandidateCounted, h]
        · intro old' hold
          cases hold
          exact h
      · have hlt : (polynomialCandidateScoreCounted I z).1 < old.value := lt_of_not_ge h
        refine ⟨old, ?_, le_of_lt hlt, ?_⟩
        · simp [polynomialCandidateCounted, h]
        · intro old' hold
          cases hold
          exact le_rfl

private theorem foldPairsFirst_preserves (I : Stored.Input) (bound : ℚ)
    (f : Stored.Cut) :
    ∀ (gs : List Stored.Cut) (best : Option PolynomialResult) (old : PolynomialResult),
      best = some old →
        ∃ result, (foldPairsFirst I bound f gs best).1 = some result ∧
          old.value ≤ result.value := by
  intro gs
  induction gs with
  | nil =>
      intro best old hbest
      cases hbest
      exact ⟨old, rfl, le_rfl⟩
  | cons g gs ih =>
      intro best old hbest
      let candidate := meetCounted bound f g
      let updated :=
        match candidate.1 with
        | none => (best, 0)
        | some z => polynomialCandidateCounted I z best
      have hupdated : ∃ current, updated.1 = some current ∧ old.value ≤ current.value := by
        dsimp [updated, candidate]
        rw [polynomialMeetCounted_fst]
        cases hmeet : Stored.meet bound f g with
        | none =>
            exact ⟨old, by simp [hbest], le_rfl⟩
        | some z =>
            obtain ⟨current, hc, _, hmono⟩ :=
              polynomialCandidateCounted_some_spec I z best
            exact ⟨current, by simpa [hmeet] using hc, hmono old hbest⟩
      obtain ⟨current, hcurrent, hmono⟩ := hupdated
      obtain ⟨result, hresult, htail⟩ := ih updated.1 current hcurrent
      exact ⟨result, by simpa [foldPairsFirst, candidate, updated] using hresult,
        le_trans hmono htail⟩

private theorem foldPairs_preserves (I : Stored.Input) (bound : ℚ) :
    ∀ (forms : List Stored.Cut) (best : Option PolynomialResult) (old : PolynomialResult),
      best = some old →
        ∃ result, (foldPairs I bound forms best).1 = some result ∧
          old.value ≤ result.value := by
  intro forms
  induction forms with
  | nil =>
      intro best old hbest
      cases hbest
      exact ⟨old, rfl, le_rfl⟩
  | cons f fs ih =>
      intro best old hbest
      let inner := foldPairsFirst I bound f fs best
      obtain ⟨current, hcurrent, hmono⟩ :=
        foldPairsFirst_preserves I bound f fs best old hbest
      obtain ⟨result, hresult, htail⟩ := ih inner.1 current hcurrent
      exact ⟨result, by simpa [foldPairs, inner] using hresult, le_trans hmono htail⟩

private theorem foldPairsFirst_dominates (I : Stored.Input) (bound : ℚ)
    (f : Stored.Cut) :
    ∀ (gs : List Stored.Cut) (g : Stored.Cut) (z : Stored.Point)
      (best : Option PolynomialResult),
      g ∈ gs → Stored.meet bound f g = some z →
        ∃ result, (foldPairsFirst I bound f gs best).1 = some result ∧
          (polynomialCandidateScoreCounted I z).1 ≤ result.value := by
  intro gs
  induction gs with
  | nil =>
      simp
  | cons h hs ih =>
      intro g z best hg hmeet
      rcases List.mem_cons.mp hg with rfl | hg
      · obtain ⟨current, hcurrent, hscore, _hmono⟩ :=
          polynomialCandidateCounted_some_spec I z best
        have hscore' : (polynomialCandidateScoreCounted I z).1 ≤ current.value := hscore
        obtain ⟨result, hresult, hmono⟩ :=
          foldPairsFirst_preserves I bound f hs (some current) current rfl
        refine ⟨result, ?_, le_trans hscore' hmono⟩
        simpa [foldPairsFirst, hmeet, polynomialMeetCounted_fst, hcurrent] using hresult
      · let candidate := meetCounted bound f h
        let updated :=
          match candidate.1 with
          | none => (best, 0)
          | some q => polynomialCandidateCounted I q best
        obtain ⟨result, hresult, hscore⟩ := ih g z updated.1 hg hmeet
        exact ⟨result, by simpa [foldPairsFirst, candidate, updated] using hresult, hscore⟩

private theorem storedMeet_self_none (bound : ℚ) (f : Stored.Cut) :
    Stored.meet bound f f = none := by
  cases f with
  | mk a b c =>
      have hdet : a * b - b * a = 0 := by ring
      simp [Stored.meet, hdet]

private theorem foldPairs_dominates (I : Stored.Input) (bound : ℚ) :
    ∀ (forms : List Stored.Cut) (f g : Stored.Cut) (z : Stored.Point)
      (best : Option PolynomialResult),
      (∀ a b p, Stored.meet bound a b = some p ↔ Stored.meet bound b a = some p) →
      f ∈ forms → g ∈ forms → Stored.meet bound f g = some z →
        ∃ result, (foldPairs I bound forms best).1 = some result ∧
          (polynomialCandidateScoreCounted I z).1 ≤ result.value := by
  intro forms
  induction forms with
  | nil =>
      simp
  | cons h hs ih =>
      intro f g z best hswap hf hg hmeet
      let inner := foldPairsFirst I bound h hs best
      rcases List.mem_cons.mp hf with hfeq | hf
      · subst f
        rcases List.mem_cons.mp hg with hgeq | hg
        · subst g
          rw [storedMeet_self_none bound h] at hmeet
          contradiction
        · obtain ⟨current, hcurrent, hscore⟩ :=
            foldPairsFirst_dominates I bound h hs g z best hg hmeet
          obtain ⟨result, hresult, hmono⟩ :=
            foldPairs_preserves I bound hs (some current) current rfl
          exact ⟨result, by simpa [foldPairs, inner, hcurrent] using hresult,
            le_trans hscore hmono⟩
      · rcases List.mem_cons.mp hg with hgeq | hg
        · subst g
          obtain ⟨current, hcurrent, hscore⟩ :=
            foldPairsFirst_dominates I bound h hs f z best hf ((hswap h f z).mpr hmeet)
          obtain ⟨result, hresult, hmono⟩ :=
            foldPairs_preserves I bound hs (some current) current rfl
          exact ⟨result, by simpa [foldPairs, inner, hcurrent] using hresult,
            le_trans hscore hmono⟩
        · obtain ⟨result, hresult, hscore⟩ :=
            ih f g z inner.1 hswap hf hg hmeet
          exact ⟨result, by simpa [foldPairs, inner] using hresult, hscore⟩

private theorem polynomialCandidateCounted_upper (I : Stored.Input) (z : Stored.Point)
    (M : WithTop ℚ) (hscore : (polynomialCandidateScoreCounted I z).1 ≤ M)
    (best : Option PolynomialResult)
    (hbest : ∀ old, best = some old → old.value ≤ M) :
    ∀ result, (polynomialCandidateCounted I z best).1 = some result → result.value ≤ M := by
  cases best with
  | none =>
      intro result hresult
      simp [polynomialCandidateCounted] at hresult
      cases hresult
      exact hscore
  | some old =>
      intro result hresult
      by_cases h : old.value ≤ (polynomialCandidateScoreCounted I z).1
      · simp [polynomialCandidateCounted, h] at hresult
        cases hresult
        exact hscore
      · simp [polynomialCandidateCounted, h] at hresult
        cases hresult
        exact hbest old rfl

private theorem foldPairsFirst_upper (I : Stored.Input) (bound : ℚ)
    (f : Stored.Cut) (M : WithTop ℚ) :
    ∀ (gs : List Stored.Cut) (best : Option PolynomialResult),
      (∀ old, best = some old → old.value ≤ M) →
      (∀ g ∈ gs, ∀ z, Stored.meet bound f g = some z →
        (polynomialCandidateScoreCounted I z).1 ≤ M) →
      ∀ result, (foldPairsFirst I bound f gs best).1 = some result → result.value ≤ M := by
  intro gs
  induction gs with
  | nil =>
      intro best hbest _ result hresult
      simp only [foldPairsFirst] at hresult
      cases hresult
      exact hbest result rfl
  | cons g gs ih =>
      intro best hbest hscore result hresult
      let candidate := meetCounted bound f g
      let updated :=
        match candidate.1 with
        | none => (best, 0)
        | some z => polynomialCandidateCounted I z best
      have hupdated : ∀ old, updated.1 = some old → old.value ≤ M := by
        intro old hold
        dsimp [updated, candidate] at hold
        cases hmeet : Stored.meet bound f g with
        | none =>
            apply hbest old
            simpa [polynomialMeetCounted_fst, hmeet] using hold
        | some z =>
            have hz : (polynomialCandidateScoreCounted I z).1 ≤ M :=
              hscore g (by simp) z hmeet
            have hhold : (polynomialCandidateCounted I z best).1 = some old := by
              simpa [polynomialMeetCounted_fst, hmeet] using hold
            exact polynomialCandidateCounted_upper I z M hz best hbest old hhold
      apply ih updated.1 hupdated
        (fun q hq z hmeet => hscore q (by simp [hq]) z hmeet)
        result ?_
      simpa [foldPairsFirst, candidate, updated] using hresult

private theorem foldPairs_upper (I : Stored.Input) (bound : ℚ) (M : WithTop ℚ) :
    ∀ (forms : List Stored.Cut) (best : Option PolynomialResult),
      (∀ old, best = some old → old.value ≤ M) →
      (∀ f ∈ forms, ∀ g ∈ forms, ∀ z, Stored.meet bound f g = some z →
        (polynomialCandidateScoreCounted I z).1 ≤ M) →
      ∀ result, (foldPairs I bound forms best).1 = some result → result.value ≤ M := by
  intro forms
  induction forms with
  | nil =>
      intro best hbest _ result hresult
      simp only [foldPairs] at hresult
      cases hresult
      exact hbest result rfl
  | cons f fs ih =>
      intro best hbest hscore result hresult
      let inner := foldPairsFirst I bound f fs best
      have hinner : ∀ old, inner.1 = some old → old.value ≤ M := by
        intro old hold
        exact foldPairsFirst_upper I bound f M fs best hbest
          (fun g hg z hm => hscore f (by simp) g (by simp [hg]) z hm) old hold
      apply ih inner.1 hinner
        (fun a ha b hb z hm => hscore a (by simp [ha]) b (by simp [hb]) z hm)
        result ?_
      simpa [foldPairs, inner] using hresult

private def fallbackResult : PolynomialResult := ⟨0, (0, 0)⟩

/-- The third counter component is an exact visit tally, not an operation counter. -/
def polynomialPairsCountedWithAttempts (I : Stored.Input) (bound : ℚ)
    (forms : List Stored.Cut) : PolynomialResult × (ℕ × ℕ × ℕ) :=
  let result := foldPairs I bound forms none
  (result.1.getD fallbackResult, result.2)

/-- Fold every unordered position pair of `forms` with one precomputed box bound.
If no pair has a meeting, the result is the zero-valued fallback at `(0, 0)`; on
nonempty streams, `polynomialPairsCounted_winner_spec` and the upper-bound theorem
identify the returned result with a maximum over the visited candidates. -/
def polynomialPairsCounted (I : Stored.Input) (bound : ℚ)
    (forms : List Stored.Cut) : PolynomialResult × (ℕ × ℕ) :=
  let result := polynomialPairsCountedWithAttempts I bound forms
  (result.1, (result.2.1, result.2.2.1))

private theorem meetCounted_count_le (bound : ℚ) (f g : Stored.Cut) :
    (meetCounted bound f g).2 ≤ 17 := by
  unfold meetCounted
  dsimp only
  split_ifs <;> omega

private theorem foldPairsFirst_pair_count_le (I : Stored.Input) (bound : ℚ)
    (f : Stored.Cut) :
    ∀ (gs : List Stored.Cut) (best : Option PolynomialResult),
      (foldPairsFirst I bound f gs best).2.1 ≤ 18 * gs.length := by
  intro gs
  induction gs with
  | nil => intro best; simp [foldPairsFirst]
  | cons g gs ih =>
      intro best
      let candidate := meetCounted bound f g
      let updated :=
        match candidate.1 with
        | none => (best, 0)
        | some z => polynomialCandidateCounted I z best
      have hc : candidate.2 ≤ 17 := by
        dsimp [candidate]
        exact meetCounted_count_le bound f g
      have ht := ih updated.1
      have hfactor : 18 * (gs.length + 1) = 18 * gs.length + 18 := by omega
      change candidate.2 + 1 + (foldPairsFirst I bound f gs updated.1).2.1 ≤
        18 * (gs.length + 1)
      rw [hfactor]
      omega

private theorem foldPairs_pair_count_le (I : Stored.Input) (bound : ℚ) :
    ∀ (forms : List Stored.Cut) (best : Option PolynomialResult),
      (foldPairs I bound forms best).2.1 ≤ 18 * forms.length ^ 2 + forms.length := by
  intro forms
  induction forms with
  | nil => intro best; simp [foldPairs]
  | cons f fs ih =>
      intro best
      let inner := foldPairsFirst I bound f fs best
      have hi := foldPairsFirst_pair_count_le I bound f fs best
      have ht := ih inner.1
      change inner.2.1 + (foldPairs I bound fs inner.1).2.1 + 1 ≤
        18 * (fs.length + 1) ^ 2 + (fs.length + 1)
      nlinarith [hi, ht]

private theorem foldPairsFirst_attempt_count (I : Stored.Input) (bound : ℚ)
    (f : Stored.Cut) :
    ∀ (gs : List Stored.Cut) (best : Option PolynomialResult),
      (foldPairsFirst I bound f gs best).2.2.2 = gs.length := by
  intro gs
  induction gs with
  | nil => intro best; rfl
  | cons g gs ih =>
      intro best
      simp [foldPairsFirst, ih]

private theorem foldPairs_attempt_count (I : Stored.Input) (bound : ℚ) :
    ∀ (forms : List Stored.Cut) (best : Option PolynomialResult),
      (foldPairs I bound forms best).2.2.2 = forms.length.choose 2 := by
  intro forms
  induction forms with
  | nil => intro best; simp [foldPairs]
  | cons f fs ih =>
      intro best
      have hinner := foldPairsFirst_attempt_count I bound f fs best
      simp only [foldPairs, hinner, ih]
      simpa [Nat.choose_one_right, Nat.add_comm] using
        (Nat.choose_succ_succ' fs.length 1).symm

theorem polynomialPairsCounted_attempt_count_eq (I : Stored.Input) (bound : ℚ)
    (forms : List Stored.Cut) :
    (polynomialPairsCountedWithAttempts I bound forms).2.2.2 =
      forms.length * (forms.length - 1) / 2 := by
  have h := foldPairs_attempt_count I bound forms none
  simpa [polynomialPairsCountedWithAttempts, Nat.choose_two_right] using h

theorem polynomialPairsCounted_pair_count_le_length (I : Stored.Input) (bound : ℚ)
    (forms : List Stored.Cut) :
    (polynomialPairsCounted I bound forms).2.1 ≤ 18 * forms.length ^ 2 + forms.length := by
  have h := foldPairs_pair_count_le I bound forms none
  simpa [polynomialPairsCounted, polynomialPairsCountedWithAttempts] using h

private theorem foldPairsFirst_candidate_count_le (I : Stored.Input) (bound : ℚ)
    (f : Stored.Cut) (K : ℕ)
    (hcount : ∀ z best, (polynomialCandidateCounted I z best).2 ≤ K) :
    ∀ (gs : List Stored.Cut) (best : Option PolynomialResult),
      (foldPairsFirst I bound f gs best).2.2.1 ≤ K * gs.length := by
  intro gs
  induction gs with
  | nil => intro best; simp [foldPairsFirst]
  | cons g gs ih =>
      intro best
      let candidate := meetCounted bound f g
      let updated :=
        match candidate.1 with
        | none => (best, 0)
        | some z => polynomialCandidateCounted I z best
      have hu : updated.2 ≤ K := by
        dsimp [updated, candidate]
        cases h : (meetCounted bound f g).1 with
        | none => simp
        | some z => exact hcount z best
      have ht := ih updated.1
      change updated.2 + (foldPairsFirst I bound f gs updated.1).2.2.1 ≤
        K * (gs.length + 1)
      have hfactor : K * (gs.length + 1) = K * gs.length + K := by
        rw [Nat.mul_add]
        simp
      rw [hfactor]
      omega

private theorem foldPairs_candidate_count_le (I : Stored.Input) (bound : ℚ)
    (K : ℕ) (hcount : ∀ z best, (polynomialCandidateCounted I z best).2 ≤ K) :
    ∀ (forms : List Stored.Cut) (best : Option PolynomialResult),
      (foldPairs I bound forms best).2.2.1 ≤ K * forms.length ^ 2 := by
  intro forms
  induction forms with
  | nil => intro best; simp [foldPairs]
  | cons f fs ih =>
      intro best
      let inner := foldPairsFirst I bound f fs best
      have hi := foldPairsFirst_candidate_count_le I bound f K hcount fs best
      have ht := ih inner.1
      change inner.2.2.1 + (foldPairs I bound fs inner.1).2.2.1 ≤
        K * (fs.length + 1) ^ 2
      nlinarith [hi, ht]

theorem polynomialPairsCounted_candidate_count_le_of
    (I : Stored.Input) (bound : ℚ) (forms : List Stored.Cut) (K : ℕ)
    (hcount : ∀ z best, (polynomialCandidateCounted I z best).2 ≤ K) :
    (polynomialPairsCounted I bound forms).2.2 ≤ K * forms.length ^ 2 := by
  have h := foldPairs_candidate_count_le I bound K hcount forms none
  simpa [polynomialPairsCounted, polynomialPairsCountedWithAttempts] using h

theorem polynomialPairsCounted_candidate_le (I : Stored.Input) (bound : ℚ)
    (forms : List Stored.Cut) (f g : Stored.Cut) (z : Stored.Point)
    (hswap : ∀ a b p, Stored.meet bound a b = some p ↔ Stored.meet bound b a = some p)
    (hf : f ∈ forms) (hg : g ∈ forms)
    (hmeet : Stored.meet bound f g = some z) :
    (polynomialCandidateScoreCounted I z).1 ≤
      (polynomialPairsCounted I bound forms).1.value := by
  obtain ⟨result, hresult, hscore⟩ :=
    foldPairs_dominates I bound forms f g z none hswap hf hg hmeet
  have houtput : (polynomialPairsCountedWithAttempts I bound forms).1 = result := by
    simp [polynomialPairsCountedWithAttempts, hresult]
  change (polynomialCandidateScoreCounted I z).1 ≤
    (polynomialPairsCountedWithAttempts I bound forms).1.value
  rw [houtput]
  exact hscore

theorem polynomialPairsCounted_le_of_candidate_scores (I : Stored.Input) (bound : ℚ)
    (forms : List Stored.Cut) (M : WithTop ℚ)
    (hswap : ∀ a b p, Stored.meet bound a b = some p ↔ Stored.meet bound b a = some p)
    (hpair : ∃ f ∈ forms, ∃ g ∈ forms, ∃ z, Stored.meet bound f g = some z)
    (hscores : ∀ f ∈ forms, ∀ g ∈ forms, ∀ z,
      Stored.meet bound f g = some z → (polynomialCandidateScoreCounted I z).1 ≤ M) :
    (polynomialPairsCounted I bound forms).1.value ≤ M := by
  obtain ⟨f, hf, g, hg, z, hmeet⟩ := hpair
  obtain ⟨result, hresult, _⟩ :=
    foldPairs_dominates I bound forms f g z none hswap hf hg hmeet
  have hbound := foldPairs_upper I bound M forms none (by simp) hscores result hresult
  have houtput : (polynomialPairsCountedWithAttempts I bound forms).1 = result := by
    simp [polynomialPairsCountedWithAttempts, hresult]
  change (polynomialPairsCountedWithAttempts I bound forms).1.value ≤ M
  rw [houtput]
  exact hbound

theorem polynomialPairsCounted_winner_spec (I : Stored.Input) (bound : ℚ)
    (forms : List Stored.Cut)
    (hswap : ∀ a b p, Stored.meet bound a b = some p ↔ Stored.meet bound b a = some p)
    (hpair : ∃ f ∈ forms, ∃ g ∈ forms, ∃ z, Stored.meet bound f g = some z) :
    ∃ f ∈ forms, ∃ g ∈ forms, ∃ z, Stored.meet bound f g = some z ∧
      (polynomialPairsCounted I bound forms).1.chartPoint = z ∧
      (polynomialPairsCounted I bound forms).1.value =
        (polynomialCandidateScoreCounted I z).1 := by
  obtain ⟨f, hf, g, hg, z, hmeet⟩ := hpair
  obtain ⟨result, hresult, _⟩ :=
    foldPairs_dominates I bound forms f g z none hswap hf hg hmeet
  have houtput : (polynomialPairsCounted I bound forms).1 = result := by
    simp [polynomialPairsCounted, polynomialPairsCountedWithAttempts, hresult]
  rcases foldPairs_result_origin I bound forms none result hresult with hnone | hsource
  · rcases hnone with ⟨old, hnone, _⟩
    simp at hnone
  · rcases hsource with ⟨f', hf', g', hg', z', hmeet', hscore⟩
    refine ⟨f', hf', g', hg', z', hmeet', ?_, ?_⟩
    · rw [houtput, hscore]
    · rw [houtput, hscore]

/-- The counted polynomial evaluator: compute the normalized forms once and fold all unordered
position pairs of that list. Defined for every stored input; when no pair meets, the result is
the zero-valued fallback at `(0, 0)`. Its correctness theorems apply to the encoding
`encode ⟨X.left.raw, X.right.raw⟩` of a validated input `X`. -/
def polynomialRunCounted (I : Stored.Input) : PolynomialResult × ℕ :=
  let forms := polynomialFormsCounted I
  let pairs := polynomialPairsCounted I forms.1.1 forms.1.2
  (pairs.1, forms.2 + pairs.2.1 + pairs.2.2)

/-- The result of `polynomialRunCounted` without its counter. -/
def polynomialRun (I : Stored.Input) : PolynomialResult :=
  (polynomialRunCounted I).1

theorem polynomialRun_eq_counted_fst (I : Stored.Input) :
    polynomialRun I = (polynomialRunCounted I).1 := rfl

end TDA.Persistence.RationalSliceMatching
