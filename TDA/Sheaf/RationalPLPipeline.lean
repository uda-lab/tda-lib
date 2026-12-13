import TDA.Sheaf.RationalPLBarcode

/-!
# Finite rational PL projection and matching over F₂

For each nonzero rational direction the two bar lists use raw projected coordinates.
Only the squared matching cost is normalized to the Euclidean unit direction.

This reference algorithm enumerates nonempty subsets of the facets for each window,
binary vectors for the block ranks, and partial matchings of the bar occurrences.
These searches are exponential in the respective input sizes and are intended for small
examples.
-/

set_option autoImplicit false

namespace TDA.Sheaf.RationalPLPipeline

open RationalPLStars RationalPointProjection RationalGraded RationalPLBarcode

variable {n m : ℕ}

/-- Direction, two lists of unscaled graded bars and normalized squared cost. -/
abbrev Row := Pt × List Bar × List Bar × Cost

/-- Square a raw cost and divide by the squared length of a nonzero direction.
An infinite cost stays infinite. -/
def normalizedSq (v : Pt) : Cost → Cost :=
  WithTop.map (fun t : ℚ => t ^ 2 / directionSq v)

/-- Compute both graded barcodes and their normalized squared matching cost for nonzero `v`. -/
def row (X : PL n) (Y : PL m) (v : Pt) : Row :=
  let xs := bars X v
  let ys := bars Y v
  (v, xs, ys, normalizedSq v (best xs ys))

/-- Return one row per direction in input order, retaining duplicates, and the maximum
normalized squared cost. Reject empty direction lists and lists containing zero. -/
def run (X : PL n) (Y : PL m) (vs : List Pt) : Option (List Row × Cost) :=
  if vs = [] ∨ (0 : Pt) ∈ vs then none
  else
    let rs := vs.map (row X Y)
    some (rs, (rs.map (fun r => r.2.2.2)).foldr max 0)

/-- Failure depends only on the directions, including for empty presentations. -/
theorem invalid (X : PL n) (Y : PL m) (vs : List Pt) :
    run X Y vs = none ↔ vs = [] ∨ (0 : Pt) ∈ vs := by
  by_cases h : vs = [] ∨ (0 : Pt) ∈ vs <;> simp [run, h]

end TDA.Sheaf.RationalPLPipeline
