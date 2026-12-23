import TDA.Persistence.RationalSliceStoredCuts
import TDA.Persistence.Reduction.StoredRows
import TDA.Persistence.IntegerBottleneckStored
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.Stored

open Reduction.PresentationBarcode

/-- Rational grades and an F₂ matrix indexed by relations and generators. -/
structure Presentation where
  g : ℕ
  r : ℕ
  gen : Fin g → Fin 2 → ℚ
  rel : Fin r → Fin 2 → ℚ
  coeff : Matrix (Fin r) (Fin g) (ZMod 2)

/-- A pair of raw stored presentations for the rational slice evaluator. -/
abbrev Input := Presentation × Presentation

/-- Return `true` exactly when every nonzero coefficient has generator grades at most its
relation grades in both coordinates. -/
def support (X : Presentation) : Bool :=
  (List.finRange X.r).all fun i =>
    (List.finRange X.g).all fun j =>
      (List.finRange 2).all fun c => decide (X.coeff i j = 0 ∨ X.gen j c ≤ X.rel i c)

/-- List the grade pairs of all generator and relation occurrences in `X`. -/
def grades (X : Presentation) : List Point :=
  (List.finRange X.g).map (fun j => (X.gen j 0, X.gen j 1)) ++
    (List.finRange X.r).map (fun i => (X.rel i 0, X.rel i 1))

/-- Take the maximum absolute coordinate among all generator and relation grades. -/
def radius (X : Presentation) : ℚ :=
  max (((List.finRange X.g).map fun j => max |X.gen j 0| |X.gen j 1|).foldr max 0)
    (((List.finRange X.r).map fun i => max |X.rel i 0| |X.rel i 1|).foldr max 0)

/-- Enumerate candidate points from both inputs using a bound one above their grade radius. -/
def points (I : Input) : List Point :=
  pointsAt (1 + max (radius I.1) (radius I.2)) (grades I.1 ++ grades I.2)

/-- A finite-bar list paired with a list of essential birth coordinates. -/
abbrev Bars := List Point × List ℚ

/-- Finite bars and essential births in the chart at a rational point. -/
def diagram (X : Presentation) (z : Point) : Bars :=
  let heights := fun (a : Fin 2 → ℚ) => max (z.1 * a 0) ((1 - z.1) * a 1 - z.2)
  let hg := Vector.ofFn fun j => heights (X.gen j)
  let hr := Vector.ofFn fun i => heights (X.rel i)
  barcodeOutputStored X.coeff (fun j => hg[j]) (fun i => hr[i])

/-- Collect denominators of finite-bar endpoints and essential births. -/
def denominators (D : Bars) : List ℕ :=
  D.1.map (fun p => p.1.den) ++ (D.1.map (fun p => p.2.den) ++ D.2.map Rat.den)

/-- Convert off-diagonal bars and essential births using numerator times `N / denominator`.
When all denominators divide `N`, this gives their exact integer coordinates at scale `N`. -/
def scale (N : ℕ) (D : Bars) : IntegerBottleneck.Presentation :=
  let f := fun (q : ℚ) => q.num * ((N / q.den : ℕ) : ℤ)
  ⟨(D.1.filter fun p => p.1 ≠ p.2).map fun p => (f p.1, f p.2), D.2.map f⟩

/-- The possible outside, lower-limit, upper-limit and positive-line chart classifications. -/
inductive Kind where
  | positiveLine
  | lowerSlopeLimit
  | upperSlopeLimit
  | outsideChart
  deriving DecidableEq

/-- Classify `p < 0` or `1 < p` as outside, `p = 0` and `p = 1` as the two limits, and all
other `p` as a positive line. -/
def classify (p : ℚ) : Kind :=
  if p < 0 ∨ 1 < p then .outsideChart
  else if p = 0 then .lowerSlopeLimit
  else if p = 1 then .upperSlopeLimit
  else .positiveLine

/-- A list of pairs of natural-number occurrence indices. -/
abbrev Pairs := List (ℕ × ℕ)

/-- Exact score and the two lists of matched occurrence positions, when a matching exists. -/
structure Entry where
  value : WithTop ℚ
  chartKind : Kind
  chartPoint : Point
  matching : Option (Pairs × Pairs)

/-- Observable value, chart classification, point and existence of a matching. -/
def Entry.report (e : Entry) : WithTop ℚ × Kind × Point × Bool :=
  (e.value, e.chartKind, e.chartPoint, e.matching.isSome)

/-- For chart point `z` and diagrams `D`, `E`, scale to integers, run the stored bottleneck
search and normalize its cost, retaining the chart classification and any matching. -/
def score (z : Point) (D E : Bars) : Entry :=
  let N := (denominators D ++ denominators E).foldr (· * ·) 1
  let result := IntegerBottleneck.runStored (scale N D) (scale N E)
  let cost := result.twiceDistance.map (fun (q : ℕ) => (q : ℚ) / (2 * (N : ℚ)))
  ⟨cost.map (fun q => q / max z.1 (1 - z.1)), classify z.1, z,
    result.matching.map fun a => (a.finitePairs, a.essentialPairs)⟩

private def withBars {α : Type} :
    List (ℚ × ℚ) → (List (ℚ × ℚ) → α) → α
  | [], f => f []
  | (p, q) :: xs, f =>
    StoredRational.withRat p fun a => StoredRational.withRat q fun b =>
    withBars xs fun ys => f ((a, b) :: ys)

private theorem withBars_eq {α : Type} (xs : List (ℚ × ℚ)) (f : List (ℚ × ℚ) → α) :
    withBars xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [withBars, StoredRational.withRat_eq, StoredRational.withRat_eq, ih]

private def withBirths {α : Type} : List ℚ → (List ℚ → α) → α
  | [], f => f []
  | x :: xs, f =>
    StoredRational.withRat x fun a => withBirths xs fun ys => f (a :: ys)

private theorem withBirths_eq {α : Type} (xs : List ℚ) (f : List ℚ → α) :
    withBirths xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => rw [withBirths, StoredRational.withRat_eq, ih]

/-- Expose the rational coordinates of both bar lists before applying `f`. -/
def withDiagram {α : Type} (D : Bars) (f : Bars → α) : α :=
  withBars D.1 fun bs => withBirths D.2 fun es => f ⟨bs, es⟩

/-- `withDiagram` passes its input diagram unchanged to the continuation. -/
theorem withDiagram_eq {α : Type} (D : Bars) (f : Bars → α) :
    withDiagram D f = f D := by
  rw [withDiagram, withBars_eq, withBirths_eq]

/-- Materialize both rational diagrams before scoring one chart point. -/
def evaluate (I : Input) (z : Point) : Entry :=
  withDiagram (diagram I.1 z) fun D => withDiagram (diagram I.2 z) fun E => score z D E

/-- Select the first maximizing entry for every stored input pair, retaining its assignments.
The validated-evaluator bridge applies when `support` returns `true` for both presentations. -/
def run (I : Input) : Entry :=
  let entries := (points I).map (evaluate I)
  (entries.argmax Entry.value).getD (evaluate I (0, 0))

/-- Check both supports and return the stored winner on valid inputs. -/
def compute (I : Input) : Option Entry :=
  if support I.1 && support I.2 then some (run I) else none

end TDA.Persistence.RationalSliceMatching.Stored
