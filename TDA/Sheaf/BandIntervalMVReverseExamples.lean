import TDA.Sheaf.BandIntervalMVReverse
import TDA.Sheaf.TriangleBarcodeExamples

/-!
# Finite PL Mayer–Vietoris comparison fixture

The general comparison computes the interval Mayer–Vietoris distance between
the triangle boundary height with vertex values 0, 1, 2 and its translate by t.
-/

noncomputable section

open CategoryTheory DerivedCategory TDA.Reeb TDA.Simplicial
open TDA.Sheaf.BandConvolution TDA.Sheaf.TriangleBarcodeExamples

attribute [local instance] HasDerivedCategory.standard

private abbrev triangle := TDA.Topology.RealizationExamples.triangleBoundary

example (t : ℝ) :
    intervalMVDistance ℚ (realizationHeight triangle (height 0)).hom
      (realizationHeight triangle (height t)).hom = ENNReal.ofReal |t| :=
  (intervalMVDistance_eq_distanceB_realizationHeight ℚ triangle triangle
    (height 0) (height t)).trans (distanceB_translate ℚ t)
