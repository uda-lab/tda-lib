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

private def clientPath : PathData orientation where
  dim := fun _ => 1
  mat := fun {_ _} _ => 1

example : ranks clientPath = [[1, 1], [0, 1]] := by
  apply ranks_of_restrictions clientPath [1, 1] [[1, 1], [0, 1]]
  · rfl
  · decide

private def clientA : PL 2 :=
  (fun i => if i = 0 then (0, 0) else (1, 0), [{0, 1}])

private def clientB : PL 2 :=
  (fun i => if i = 0 then (0, 1) else (2, 1), [{0, 1}])

private def horizontal : Pt := (1, 0)

example (ha : 0 < (1 : ℝ)) (z : ℤ) :
    supports 1 ha (bars clientA horizontal) z =
      gradedBarcodeSets F (cuts_ok clientA horizontal ha).1
        (boundedDirectImageRealizationHeight F (K clientA)
          (hReal clientA horizontal 1)).obj
        (gridConstructible clientA horizontal ha) z := by
  exact bars_ok clientA horizontal ha z

example (ha : 0 < (1 : ℝ)) (z : ℤ) :
    supports 1 ha (bars clientB horizontal) z =
      gradedBarcodeSets F (cuts_ok clientB horizontal ha).1
        (boundedDirectImageRealizationHeight F (K clientB)
          (hReal clientB horizontal 1)).obj
        (gridConstructible clientB horizontal ha) z := by
  exact bars_ok clientB horizontal ha z

example (ha : 0 < (1 : ℝ)) :
    let hp := (cuts_ok clientA horizontal ha).1
    let hq := (cuts_ok clientB horizontal ha).1
    let B := gradedBarcode F hp
      (boundedDirectImageRealizationHeight F (K clientA)
        (hReal clientA horizontal 1)).obj
      (gridConstructible clientA horizontal ha)
    let C := gradedBarcode F hq
      (boundedDirectImageRealizationHeight F (K clientB)
        (hReal clientB horizontal 1)).obj
      (gridConstructible clientB horizontal ha)
    scale 1 (best (bars clientA horizontal) (bars clientB horizontal)) =
      matchingDistance
        (fun i =>
          (gradedBarcodeOccurrence
            (Finset.Icc (0 : ℤ) ((facets clientA).length - 1 : ℤ)) B i).obj F hp)
        (fun j =>
          (gradedBarcodeOccurrence
            (Finset.Icc (0 : ℤ) ((facets clientB).length - 1 : ℤ)) C j).obj F hq) := by
  exact bars_best_ok clientA horizontal clientB 1 ha

end TDA.Sheaf.RationalPLBarcode.ClientExamples
