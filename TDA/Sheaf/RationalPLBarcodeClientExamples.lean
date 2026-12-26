import TDA.Sheaf.RationalPLPipelineCertificates
import TDA.Sheaf.RationalPLMatching

/-! Fresh client data for rational PL rank and graded-barcode consumers. -/

set_option autoImplicit false

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.RationalPLBarcode.ClientExamples

open RationalPLStars RationalPLNerve RationalPLPipeline
open RationalGraded BandConvolution RealConstructible
open RationalPointProjection (Pt)
open TDA.Sheaf.AlternatingDiagram

attribute [local instance] HasDerivedCategory.standard

private def orientation : Fin 1 → Bool := fun _ => false

private def clientPath : PathData orientation := standard orientation [1, 2]

example : ranks clientPath = [[1, 1], [0, 2]] := by
  apply ranks_of_restrictions clientPath [1, 2] [[1, 1], [0, 2]]
  · rfl
  · decide

#eval ranks clientPath

private def clientA : PL 2 :=
  (fun i => if i = 0 then (0, 0) else (1, 0), [{0, 1}])

private def clientB : PL 2 :=
  (fun i => if i = 0 then (0, 1) else (2, 1), [{0, 1}])

private def horizontal : Pt := (1, 0)

example (z : ℤ) :
    supports 1 (by norm_num) (bars clientA horizontal) z =
      gradedBarcodeSets F (cuts_ok clientA horizontal (by norm_num)).1
        (boundedDirectImageRealizationHeight F (K clientA)
          (hReal clientA horizontal 1)).obj
        (gridConstructible clientA horizontal (by norm_num)) z := by
  exact bars_ok clientA horizontal (by norm_num) z

example (z : ℤ) :
    supports 1 (by norm_num) (bars clientB horizontal) z =
      gradedBarcodeSets F (cuts_ok clientB horizontal (by norm_num)).1
        (boundedDirectImageRealizationHeight F (K clientB)
          (hReal clientB horizontal 1)).obj
        (gridConstructible clientB horizontal (by norm_num)) z := by
  exact bars_ok clientB horizontal (by norm_num) z

example :
    let hp := (cuts_ok clientA horizontal (by norm_num)).1
    let hq := (cuts_ok clientB horizontal (by norm_num)).1
    let B := gradedBarcode F hp
      (boundedDirectImageRealizationHeight F (K clientA)
        (hReal clientA horizontal 1)).obj
      (gridConstructible clientA horizontal (by norm_num))
    let C := gradedBarcode F hq
      (boundedDirectImageRealizationHeight F (K clientB)
        (hReal clientB horizontal 1)).obj
      (gridConstructible clientB horizontal (by norm_num))
    scale 1 (best (bars clientA horizontal) (bars clientB horizontal)) =
      matchingDistance
        (fun i =>
          (gradedBarcodeOccurrence
            (Finset.Icc (0 : ℤ) ((facets clientA).length - 1 : ℤ)) B i).obj F hp)
        (fun j =>
          (gradedBarcodeOccurrence
            (Finset.Icc (0 : ℤ) ((facets clientB).length - 1 : ℤ)) C j).obj F hq) := by
  exact bars_best_ok clientA horizontal clientB 1 (by norm_num)

end TDA.Sheaf.RationalPLBarcode.ClientExamples
