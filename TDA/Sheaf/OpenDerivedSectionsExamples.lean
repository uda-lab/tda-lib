import TDA.Sheaf.OpenDerivedSections
import TDA.Sheaf.IntervalCohomology
import TDA.Sheaf.ConstantSheaf
import TDA.Sheaf.PointDetection
import TDA.Sheaf.BandDirectImageApplications

/-!
# Fixtures for derived sections on opens

The constant rational sheaf has degree-zero sections `ℚ` and vanishing higher cohomology
on nonempty order-connected opens of the real line. Restriction between such opens
induces an isomorphism in degree zero. The direct-image comparison applies to the
affine height on the segment with vertex heights zero and one.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace
open TDA.Sheaf TDA.Sheaf.BandConvolution TDA.Simplicial

attribute [local instance] HasDerivedCategory.standard Classical.propDecidable

local notation "QMod" => ModuleCat ℚ

local notation "N" => pointCoefficients ℚ
private abbrev K := constantCoefficients ℚ realLine

example (U : Opens realLine) (hne : (U : Set ℝ).Nonempty) (hU : (U : Set ℝ).OrdConnected) :
    (Plus.homologyFunctor QMod 0).obj ((derivedSections ℚ U).obj K) ≅ ModuleCat.of ℚ ℚ := by
  let u := pullbackUnitRes ℚ (toPt realLine) N (B := ⊤) (W := U) le_top
  haveI : IsIso u := isIso_constSh_unitRes ℚ N hne hU.isPreconnected
  exact (derivedSectionsH0Iso ℚ U).app (constSh ℚ realLine N) ≪≫ (asIso u).symm ≪≫
    eqToIso (ite_eq_left (show PUnit.unit ∈ (⊤ : Opens pt) from trivial))

example (U : Opens realLine) (hU : (U : Set ℝ).OrdConnected) {i : ℤ} (hi : 1 ≤ i) :
    IsZero ((Plus.homologyFunctor QMod i).obj ((derivedSections ℚ U).obj K)) := by
  let Y := (Opens.toTopCat realLine).obj U
  let pull := TopologicalSheaf.pullback QMod U.inclusion'
  have w : U.inclusion' ≫ toPt realLine = toPt Y := TopCat.ext fun _ => Subsingleton.elim _ _
  let e₁ : pull.obj (constSh ℚ realLine N) ≅ constSh ℚ Y N :=
    (pullbackCompIso ℚ U.inclusion' (toPt realLine)).app N ≪≫
      (eqToIso (congrArg (TopologicalSheaf.pullback QMod) w)).app N
  let e₂ := rightDerivedFunctorPlusSingleIso pull 0 (constSh ℚ realLine N) ≪≫
    (Plus.singleFunctor _ 0).mapIso e₁
  let P := pushforwardPlus ℚ (toPt Y)
  let E := derivedSections ℚ (⊤ : Opens pt)
  let F := openSections ℚ (⊤ : Opens pt)
  have : F.Additive := openSections_additive ℚ _
  have : PreservesFiniteLimits F := openSections_preservesFiniteLimits ℚ _
  have : PreservesFiniteColimits F := openSections_point_preservesFiniteColimits ℚ
  let H := Plus.homologyFunctor QMod i
  let C := Plus.homologyFunctor (TopologicalSheaf QMod pt) i
  let e : H.obj ((derivedSections ℚ U).obj K) ≅ F.obj (C.obj (P.obj
      ((Plus.singleFunctor _ 0).obj (constSh ℚ Y N)))) :=
    H.mapIso ((derivedSectionsOpenIso ℚ U).app K) ≪≫
      H.mapIso ((P ⋙ E).mapIso e₂) ≪≫
      (rightDerivedFunctorPlusCompHomologyIso F i).app _
  exact (F.map_isZero (isZero_H_constSh_ordConnected hU N hi)).of_iso e

example {U V : Opens realLine} (h : V ≤ U) (hne : (V : Set ℝ).Nonempty)
    (hU : (U : Set ℝ).OrdConnected) (hV : (V : Set ℝ).OrdConnected) :
    IsIso ((Plus.homologyFunctor QMod 0).map ((derivedSectionsRestr ℚ h).app K)) := by
  let F := TopologicalSheaf.ofMathlib (constSh ℚ realLine N)
  let eU := (derivedSectionsH0Iso ℚ U).app F
  let eV := (derivedSectionsH0Iso ℚ V).app F
  let f := (Plus.homologyFunctor QMod 0).map ((derivedSectionsRestr ℚ h).app K)
  let r := (openSectionsRestr ℚ h).app F
  have hres : f ≫ eV.hom = eU.hom ≫ r := derivedSectionsH0Iso_restrict ℚ h F
  have hr : IsIso r := isIso_restrict_constSh ℚ N h hne hV.isPreconnected hU.isPreconnected
  have hcomp : IsIso (f ≫ eV.hom) := hres.symm ▸ IsIso.comp_isIso' eU.isIso_hom hr
  exact @IsIso.of_isIso_comp_right QMod _ _ _ _ f eV.hom eV.isIso_hom hcomp

private abbrev segmentHeight : TopCat.of (TDA.Topology.Realization
    (⊤ : PreAbstractSimplicialComplex (Fin 2))) ⟶ realLine :=
  realizationHeight (⊤ : PreAbstractSimplicialComplex (Fin 2)) fun i => (i.val : ℝ)

private def window : Opens realLine :=
  ⟨Set.Ioo (1 / 4 : ℝ) (3 / 4), isOpen_Ioo⟩

example :
    (derivedSections ℚ window).obj
        ((pushforwardPlus ℚ segmentHeight).obj (constantCoefficients ℚ _)) ≅
      (derivedSections ℚ ((Opens.map segmentHeight).obj window)).obj
        (constantCoefficients ℚ _) :=
  (derivedSectionsPushforwardIso ℚ segmentHeight window).app (constantCoefficients ℚ _)
