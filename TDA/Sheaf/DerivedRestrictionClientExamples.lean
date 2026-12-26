import TDA.Sheaf.TopologicalSheaf
import TDA.Sheaf.ConstantSheaf
import TDA.Sheaf.DerivedPlus
import TDA.Sheaf.OpenDerivedSections
import TDA.Sheaf.FiniteClosedComparison
import TDA.Sheaf.PLClosedFaceSections
import TDA.Sheaf.RationalPLNerve
import TDA.Sheaf.RationalPLCech

noncomputable section

open CategoryTheory DerivedCategory HomologicalComplex Limits Opposite TopologicalSpace
open TDA.Simplicial TDA.Topology TDA.Topology.DualCochains TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.DerivedRestrictionClientExamples

private abbrev Source := TopCat.of ℝ
private abbrev Target := TopCat.of PUnit

private def collapse : Source ⟶ Target := TopCat.ofHom ⟨fun _ => PUnit.unit, by fun_prop⟩

private def coefficients : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

private def clientSheaf : Source.Sheaf (ModuleCat.{0} ℚ) :=
  (constantSheaf (Opens.grothendieckTopology Source) (ModuleCat.{0} ℚ)).obj coefficients

example :
    TopologicalSheaf.toMathlib (TopologicalSheaf.ofMathlib clientSheaf) = clientSheaf :=
  TopologicalSheaf.toMathlib_ofMathlib clientSheaf

private def carrierMap (f : clientSheaf ⟶ clientSheaf) :
    TopologicalSheaf.ofMathlib clientSheaf ⟶ TopologicalSheaf.ofMathlib clientSheaf := f

example (f : clientSheaf ⟶ clientSheaf) :
    TopologicalSheaf.homToMathlib (carrierMap f) = f :=
  TopologicalSheaf.homToMathlib_ofMathlib f

example :
    TopologicalSheaf.homToMathlib (𝟙 (TopologicalSheaf.ofMathlib clientSheaf)) =
      𝟙 clientSheaf := TopologicalSheaf.homToMathlib_id _

example (f g : clientSheaf ⟶ clientSheaf) :
    TopologicalSheaf.homToMathlib (carrierMap f ≫ carrierMap g) =
      TopologicalSheaf.homToMathlib (carrierMap f) ≫ TopologicalSheaf.homToMathlib (carrierMap g) :=
  TopologicalSheaf.homToMathlib_comp (carrierMap f) (carrierMap g)

example :
    TopologicalSheaf.toMathlib
        ((TopologicalSheaf.pushforward (ModuleCat.{0} ℚ) collapse).obj
          (TopologicalSheaf.ofMathlib clientSheaf)) =
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) collapse).obj clientSheaf :=
  TopologicalSheaf.toMathlib_pushforward_obj (C := ModuleCat.{0} ℚ)
    (f := collapse) clientSheaf

example (f : clientSheaf ⟶ clientSheaf) :
    TopologicalSheaf.homToMathlib
        ((TopologicalSheaf.pushforward (ModuleCat.{0} ℚ) collapse).map (carrierMap f)) =
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) collapse).map f :=
  TopologicalSheaf.homToMathlib_pushforward_map (C := ModuleCat.{0} ℚ)
    (f := collapse) (g := f)

private abbrev ClientPoint : TopCat.{0} := TopCat.of PUnit.{1}

private def pointAdjunction :=
  constantSheafAdj (Opens.grothendieckTopology ClientPoint) (ModuleCat.{0} ℚ) isTerminalTop

private def pointConstant : ModuleCat.{0} ℚ ⥤ TopologicalSheaf (ModuleCat.{0} ℚ) ClientPoint :=
  TopologicalSheaf.asTarget
    (constantSheaf (Opens.grothendieckTopology ClientPoint) (ModuleCat.{0} ℚ))

private def pointSections : TopologicalSheaf (ModuleCat.{0} ℚ) ClientPoint ⥤ ModuleCat.{0} ℚ :=
  TopologicalSheaf.asSource
    ((sheafSections (Opens.grothendieckTopology ClientPoint) (ModuleCat.{0} ℚ)).obj (op ⊤))

private def pointCounit : pointSections ⋙ pointConstant ⟶
    𝟭 (TopologicalSheaf (ModuleCat.{0} ℚ) ClientPoint) :=
  pointAdjunction.counit

private instance : pointSections.Additive := pointAdjunction.right_adjoint_additive

private instance : PreservesFiniteLimits pointSections :=
  TopologicalSheaf.asSource_preservesFiniteLimits_of_rightAdjoint
    (C := ModuleCat.{0} ℚ) (X := ClientPoint) (D := ModuleCat.{0} ℚ) pointAdjunction

attribute [local instance] HasDerivedCategory.standard

example :
    (DerivedCategory.Plus.singleFunctor
      (TopologicalSheaf (ModuleCat.{0} ℚ) ClientPoint) 0 ⋙
        pointSections.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) 0).map
      (pointCounit.app (pointConstant.obj coefficients)) ≫
        (homologyZeroRightDerivedSingleIso pointSections).hom.app
          (pointConstant.obj coefficients) =
    (homologyZeroRightDerivedSingleIso pointSections).hom.app
        ((pointSections ⋙ pointConstant).obj (pointConstant.obj coefficients)) ≫
      pointSections.map (pointCounit.app (pointConstant.obj coefficients)) :=
  (homologyZeroRightDerivedSingleIso pointSections).hom.naturality
    (pointCounit.app (pointConstant.obj coefficients))

private def clientTriangle : RationalPLStars.PL 3 :=
  ((fun i => if i = 0 then (0, 0) else if i = 1 then (1, 0) else (0, 1)),
    [{0, 1}, {1, 2}, {0, 2}])

private def clientAxis : RationalPointProjection.Pt := (1, 0)

private def smallWindow : RationalPLStars.Win := (some (1 / 2), some 2)

private def largeWindow : RationalPLStars.Win := (some (-1), some 2)

private abbrev smallOpen : Opens realLine := RationalPLStars.Ω 1 smallWindow

private abbrev largeOpen : Opens realLine := RationalPLStars.Ω 1 largeWindow

private theorem small_le_large : smallOpen ≤ largeOpen := by
  intro x hx
  have hx' : (1 / 2 : ℝ) < x ∧ x < 2 := by
    have h := (RationalPLStars.mem_Ω (a := 1) (W := smallWindow) (x := x)).1 hx
    constructor
    · simpa using h.1 (1 / 2) (by simp [smallWindow])
    · simpa using h.2 2 (by simp [smallWindow])
  apply (RationalPLStars.mem_Ω (a := 1) (W := largeWindow) (x := x)).2
  norm_num [largeWindow]
  exact ⟨by linarith [hx'.1], hx'.2⟩

private abbrev smallOrdConnected : (smallOpen : Set ℝ).OrdConnected :=
  RationalPLNerve.ord_Ω 1 smallWindow

private abbrev largeOrdConnected : (largeOpen : Set ℝ).OrdConnected :=
  RationalPLNerve.ord_Ω 1 largeWindow

example (x : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) (0 : ℤ)).obj
    ((derivedSections ℚ largeOpen).obj
      (RationalPLNerve.imagePlus ℚ clientTriangle clientAxis 1))) :
    ((((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) (0 : ℤ)).map
      ((derivedSectionsRestr ℚ small_le_large).app
        (RationalPLNerve.imagePlus ℚ clientTriangle clientAxis 1))) ≫
        (RationalPLNerve.cech ℚ clientTriangle clientAxis 1 smallOpen
          smallOrdConnected 0).hom).hom x) =
      (((RationalPLNerve.cech ℚ clientTriangle clientAxis 1 largeOpen
        largeOrdConnected 0).hom ≫
        (moduleDual ℚ).map
          (simplicialHomologyIncl ℚ
            (RationalPLNerve.incl clientTriangle clientAxis 1 small_le_large) 0).op).hom x) := by
  exact ConcreteCategory.congr_hom
    (RationalPLNerve.cech_res ℚ clientTriangle clientAxis 1 small_le_large
      largeOrdConnected smallOrdConnected 0) x

private abbrev clientSpace := TopCat.of (Realization (RationalPLStars.K clientTriangle))

private abbrev clientFaces : ℕ → Set clientSpace :=
  FiniteClosedResolution.faces (RationalPLStars.K clientTriangle)
    (RationalPLNerve.τ clientTriangle)

private abbrev clientHeight : clientSpace ⟶ realLine :=
  RationalPLNerve.f clientTriangle clientAxis 1

private abbrev clientConstant : TopologicalSheaf (ModuleCat.{0} ℚ) clientSpace :=
  constSh ℚ clientSpace (pointCoefficients ℚ)

private theorem clientFaces_closed :
    ∀ i ∈ RationalPLNerve.J clientTriangle, IsClosed (clientFaces i) := by
  intro i hi
  exact isClosed_closedFace (RationalPLStars.K clientTriangle) (RationalPLNerve.τ clientTriangle i)

private theorem clientFaces_adapted (U : Opens realLine)
    (hU : (U : Set ℝ).OrdConnected) :
    FiniteClosedResolution.adapted (RationalPLNerve.J clientTriangle) clientFaces
      clientConstant clientHeight U :=
  FiniteClosedResolution.adapted_faces ℚ (RationalPLStars.K clientTriangle)
    (RationalPLNerve.τ clientTriangle) (RationalPLStars.hReal clientTriangle clientAxis 1)
    (RationalPLNerve.facet_mem clientTriangle) U hU

example (x : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) (0 : ℤ)).obj
    ((derivedSections ℚ largeOpen).obj
      ((pushforwardPlus ℚ clientHeight).obj
        ((Plus.singleFunctor _ 0).obj clientConstant)))) :
    (((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) (0 : ℤ)).map
      ((derivedSectionsRestr ℚ small_le_large).app
        ((pushforwardPlus ℚ clientHeight).obj
          ((Plus.singleFunctor _ 0).obj clientConstant))) ≫
      (FiniteClosedResolution.compare (RationalPLNerve.J clientTriangle) clientFaces
        clientConstant clientFaces_closed clientHeight (RationalPLNerve.facet_cover clientTriangle)
        smallOpen (clientFaces_adapted smallOpen smallOrdConnected) 0).hom).hom x) =
    (((FiniteClosedResolution.compare (RationalPLNerve.J clientTriangle) clientFaces
      clientConstant clientFaces_closed clientHeight (RationalPLNerve.facet_cover clientTriangle)
      largeOpen (clientFaces_adapted largeOpen largeOrdConnected) 0).hom ≫
      homologyMap (FiniteClosedResolution.res (RationalPLNerve.J clientTriangle) clientFaces
        clientConstant clientFaces_closed clientHeight small_le_large) 0).hom x) := by
  exact ConcreteCategory.congr_hom
    (FiniteClosedResolution.compare_res (RationalPLNerve.J clientTriangle) clientFaces
      clientConstant clientFaces_closed clientHeight (RationalPLNerve.facet_cover clientTriangle)
      small_le_large (clientFaces_adapted largeOpen largeOrdConnected)
      (clientFaces_adapted smallOpen smallOrdConnected) 0) x

end TDA.Sheaf.DerivedRestrictionClientExamples
