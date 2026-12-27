import TDA.Sheaf.RationalPLRestrictionBarcode
import TDA.Sheaf.RationalPLMatching

/-!
# Example: from client PL inputs through restriction data to compared barcodes

Two planar inputs projected horizontally: a filled triangle over `[0, 3]` with its middle vertex
at height one, and an edge over `[1, 5]`. For each input the restriction matrices of the star
path are computed from the nerves of its windows, a checked rank table certifies the ranks, and
the barcode is assembled from that table. The two barcodes are then compared at scale two.
-/

set_option autoImplicit false

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.RationalPLPipeline.RestrictionBarcodeClientExamples

open AlternatingDiagram RealStratification
open RationalPLStars RationalPLNerve RationalPLBarcode
open RationalGraded BandConvolution RealConstructible
open RationalPointProjection (Pt)

attribute [local instance] HasDerivedCategory.standard

private def horizontal : Pt := (1, 0)

/-- A filled triangle with vertex heights `0`, `1` and `3`. -/
private def triangle : PL 3 := (![(0, 0), (1, 2), (3, 1)], [{0, 1, 2}])

/-- An edge with vertex heights `1` and `5`. -/
private def edge : PL 2 := (![(1, 0), (5, 1)], [{0, 1}])

private theorem cuts_triangle : cuts triangle horizontal = [0, 1, 3] := by decide +kernel

private theorem cuts_edge : cuts edge horizontal = [1, 5] := by decide +kernel

private theorem restrictions_triangle :
    restrictions (stars triangle horizontal 0) =
      ([0, 1, 1, 1, 1, 1, 0], [[], [[1]], [[1]], [[1]], [[1]], []]) := by
  rw [restrictions_stars, cuts_triangle]
  decide +kernel

private theorem restrictions_edge :
    restrictions (stars edge horizontal 0) = ([0, 1, 1, 1, 0], [[], [[1]], [[1]], []]) := by
  rw [restrictions_stars, cuts_edge]
  decide +kernel

private theorem bars_triangle : bars triangle horizontal = [(.icc 0 3 (by decide), 0)] := by
  have hf : (facets triangle).length = 1 := by decide +kernel
  rw [bars_eq_of_restrictions triangle horizontal (fun _ => [0, 1, 1, 1, 1, 1, 0])
    (fun _ =>
      [[0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 0],
       [0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 0],
       [0, 0, 0, 0, 0, 0, 0]]), hf, cuts_triangle]
  · decide +kernel
  · intro d hd
    obtain rfl : d = 0 := by omega
    rw [restrictions_triangle, cuts_triangle]
    decide +kernel

private theorem bars_edge : bars edge horizontal = [(.icc 1 5 (by decide), 0)] := by
  have hf : (facets edge).length = 1 := by decide +kernel
  rw [bars_eq_of_restrictions edge horizontal (fun _ => [0, 1, 1, 1, 0])
    (fun _ =>
      [[0, 0, 0, 0, 0], [0, 1, 1, 1, 0], [0, 0, 1, 1, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0]]),
    hf, cuts_edge]
  · decide +kernel
  · intro d hd
    obtain rfl : d = 0 := by omega
    rw [restrictions_edge, cuts_edge]
    decide +kernel

/-- The unscaled matching cost of the two assembled barcodes is two. -/
private theorem best_bars :
    best (bars triangle horizontal) (bars edge horizontal) = ((2 : ℚ) : Cost) := by
  rw [bars_triangle, bars_edge]
  decide +kernel

/-- At scale two the matching distance of the two graded barcode families is twice that cost. -/
example :
    let hp := (cuts_ok triangle horizontal (a := 2) (by norm_num)).1
    let hq := (cuts_ok edge horizontal (a := 2) (by norm_num)).1
    let B := gradedBarcode F hp
      (boundedDirectImageRealizationHeight F (K triangle) (hReal triangle horizontal 2)).obj
      (gridConstructible triangle horizontal (by norm_num))
    let C := gradedBarcode F hq
      (boundedDirectImageRealizationHeight F (K edge) (hReal edge horizontal 2)).obj
      (gridConstructible edge horizontal (by norm_num))
    matchingDistance
        (fun i => (gradedBarcodeOccurrence
          (Finset.Icc (0 : ℤ) ((facets triangle).length - 1 : ℤ)) B i).obj F hp)
        (fun j => (gradedBarcodeOccurrence
          (Finset.Icc (0 : ℤ) ((facets edge).length - 1 : ℤ)) C j).obj F hq) =
      scale 2 ((2 : ℚ) : Cost) := by
  intro hp hq B C
  rw [← best_bars]
  exact (bars_best_ok triangle horizontal edge 2 (by norm_num)).symm

end TDA.Sheaf.RationalPLPipeline.RestrictionBarcodeClientExamples
