import TDA.Persistence.StoredRationalList
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.Stored

open StoredRational

/-- Coefficients of an affine cut in the rational chart. -/
structure Cut where
  pCoeff : ℚ
  qCoeff : ℚ
  const : ℚ
  deriving DecidableEq

/-- A pair of rational slope and shear coordinates used by the compact chart. -/
abbrev Point := ℚ × ℚ

private def storeForm : Cut → Cut
  | ⟨p, q, c⟩ => withRat p fun a => withRat q fun b => withRat c fun d => ⟨a, b, d⟩

private def formKey : Cut → ℕ
  | ⟨p, q, c⟩ => Nat.pair (key p) (Nat.pair (key q) (key c))

private theorem formKey_injective : Function.Injective formKey := by
  rintro ⟨p, q, c⟩ ⟨a, b, d⟩ h
  simp only [formKey, Nat.pair_eq_pair, key_injective.eq_iff] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Store the distinct rational coefficient triples of a list of cuts. -/
def distinctForms (xs : List Cut) : List Cut :=
  distinct formKey (xs.map storeForm)

/-- `distinctForms` has no duplicates and retains exactly the cuts in `xs`. -/
theorem distinctForms_spec (xs : List Cut) :
    (distinctForms xs).Nodup ∧ ∀ f, f ∈ distinctForms xs ↔ f ∈ xs := by
  have h : storeForm = id := by
    funext f
    cases f
    simp only [storeForm, withRat_eq, id_eq]
  simpa only [distinctForms, h, List.map_id] using distinct_spec formKey formKey_injective xs

/-- The two Boolean choices for an affine branch. -/
def flags := [false, true]

/-- For a grade pair `p`, return `⟨p.1, 0, 0⟩` if `b` is true and `⟨0, -1, p.2⟩` otherwise. -/
def branch (p : ℚ × ℚ) (b : Bool) : Cut :=
  if b then ⟨p.1, 0, 0⟩ else ⟨0, -1, p.2⟩

/-- The coefficientwise difference of two cuts, scaled by one or two according to `flag`. -/
def part (a b : Cut) (flag : Bool) : Cut :=
  let d : ℚ := if flag then 2 else 1
  ⟨d * (a.pCoeff - b.pCoeff), d * (a.qCoeff - b.qCoeff), d * (a.const - b.const)⟩

/-- Collect both branch cuts for each grade pair, removing repeated cuts. -/
def branches (s : List (ℚ × ℚ)) : List Cut :=
  (s.flatMap fun p => flags.map (branch p)).dedup

/-- Form distinct scaled coefficient differences for every ordered pair of cuts in `l`. -/
def differences (l : List Cut) : List Cut :=
  distinctForms (l.flatMap fun a => l.flatMap fun b => flags.map (part a b))

/-- Combine two cuts using the coefficient formula `(a+d-c-f, b+e, c+f)`. -/
def sumCut : Cut → Cut → Cut
  | ⟨a, b, c⟩, ⟨d, e, f⟩ => ⟨a + d - (c + f), b + e, c + f⟩

/-- Form `sumCut a b` for every ordered pair of cuts in `l`. -/
def cuts (l : List Cut) : List Cut :=
  l.flatMap fun a => l.map (sumCut a)

/-- Build the box, grade and branch-switch cuts for a shear bound and grade list. -/
def formsAt (bound : ℚ) (s : List (ℚ × ℚ)) : List Cut :=
  let extra : List Cut := [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
    ⟨0, 1, bound⟩, ⟨0, -1, bound⟩]
  distinctForms (extra ++ (s.map fun p => ⟨p.1 - -p.2, 1, -p.2⟩) ++
    cuts (differences (branches s)))

/-- Choose `b` when nonzero, otherwise `1` if `a = 0` and `a` if not. -/
def factor (a b : ℚ) : ℚ :=
  if b = 0 then (if a = 0 then 1 else a) else b

/-- Divide all three coefficients of a cut by `factor` of its first two coefficients. -/
def normalizeCut : Cut → Cut
  | ⟨a, b, c⟩ =>
    let k := factor a b
    ⟨a / k, b / k, c / k⟩

/-- Solve two cuts and return their intersection when the determinant is nonzero and the point
lies in `[0, 1] × [-bound, bound]`. -/
def meet (bound : ℚ) : Cut → Cut → Option Point
  | ⟨a, b, c⟩, ⟨d, e, f⟩ =>
    let det := a * e - b * d
    if det = 0 then none else
    withRat (b * f - e * c) fun u => withRat det fun t =>
    withRat (u / t) fun p =>
    if 0 ≤ p ∧ p ≤ 1 then
      withRat (d * c - a * f) fun v => withRat (v / t) fun q =>
      if -bound ≤ q ∧ q ≤ bound then some (p, q) else none
    else none

/-- Enumerate in-box intersections of each cut with later cuts in the list. -/
def intersections (B : ℚ) : List Cut → List Point
  | [] => []
  | x :: xs => xs.filterMap (meet B x) ++ intersections B xs

/-- Encode a rational chart point by pairing the exact keys of its coordinates. -/
def pointKey : Point → ℕ
  | (p, q) => Nat.pair (key p) (key q)

/-- Move `p` to the front when it occurs in `l`; otherwise leave `l` unchanged. -/
def prioritize (p : Point) (l : List Point) : List Point :=
  if p ∈ l then p :: l.erase p else l

/-- Enumerate distinct in-box intersections, with zero-shear axis points first. -/
def pointsAt (bound : ℚ) (s : List Point) : List Point :=
  let lines := distinctForms ((formsAt bound s.dedup).map normalizeCut)
  let xs := intersections bound lines
  prioritize (0, 0) (prioritize (1, 0) (distinct pointKey xs))

end TDA.Persistence.RationalSliceMatching.Stored
