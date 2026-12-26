import TDA.Sheaf.PLClosedFaceCech
import TDA.Sheaf.RationalPLNerve

/-!
# Window cohomology for rational PL presentations
-/

noncomputable section

open CategoryTheory DerivedCategory TopologicalSpace Opposite
open TDA.Simplicial TDA.Topology TDA.Topology.DualCochains

namespace TDA.Sheaf.RationalPLNerve

open RationalPLStars
open RationalPointProjection (Pt)
open BandConvolution (constantCoefficients)

variable (k : Type) [Field k] {n : ℕ} (X : PL n) (v : Pt) (a : ℝ)
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization (K X))))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (ModuleCat.{0} k)]

/-- Derived direct image of the constant coefficients under the scaled PL height. -/
abbrev imagePlus := (pushforwardPlus k (f X v a)).obj (constantCoefficients k _)

/-- Window cohomology of the scaled height image is dual to the simplicial
homology of the nerve of its clipped closed facets. -/
def cech (U : Opens realLine) (hU : (U : Set ℝ).OrdConnected) (d : ℕ) :
    (Plus.homologyFunctor (ModuleCat.{0} k) (d : ℤ)).obj
      ((derivedSections k U).obj (imagePlus k X v a)) ≅
      (moduleDual k).obj (op (simplicialHomology (N X v a U) k d)) :=
  FiniteClosedResolution.cech k (J X) (K X) (τ X) (hReal X v a) (facet_mem X)
    (facet_cover X) (N X v a) (mem_N X v a) U hU d

/-- Restriction to a smaller order-connected open corresponds to the dual of
the homology map of the facet nerve inclusion. -/
theorem cech_res {W U : Opens realLine} (i : W ≤ U)
    (hU : (U : Set ℝ).OrdConnected) (hW : (W : Set ℝ).OrdConnected) (d : ℕ) :
    (Plus.homologyFunctor (ModuleCat.{0} k) (d : ℤ)).map
      ((derivedSectionsRestr k i).app (imagePlus k X v a)) ≫ (cech k X v a W hW d).hom =
    (cech k X v a U hU d).hom ≫
      (moduleDual k).map (simplicialHomologyIncl k (incl X v a i) d).op :=
  FiniteClosedResolution.cech_res k (J X) (K X) (τ X) (hReal X v a) (facet_mem X)
    (facet_cover X) (N X v a) (mem_N X v a) i (incl X v a i) hU hW d

end TDA.Sheaf.RationalPLNerve
