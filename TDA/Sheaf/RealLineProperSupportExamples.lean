import TDA.Sheaf.RealLineProperSupport
import TDA.Sheaf.OpenDerivedSections

/-! Rational ordinary and compactly supported cohomology of the real line over a point. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits DerivedCategory TopologicalSpace
open TDA.Sheaf TDA.Sheaf.BandConvolution TDA.Sheaf.RealLineProperSupport

namespace TDA.Sheaf.RealLineProperSupportExamples

attribute [local instance] HasDerivedCategory.standard Classical.propDecidable

private abbrev sections := openSections ℚ (⊤ : Opens pt)
private abbrev K := constantCoefficients ℚ realLine
private abbrev p := toPt realLine

private def coefficientIso : sections.obj (pointCoefficients ℚ) ≅ ModuleCat.of ℚ ℚ :=
  eqToIso (ite_eq_left (show PUnit.unit ∈ (⊤ : Opens pt) from trivial))

example {X Y : TopCat.{0}} (f : X ⟶ Y) (F : Plus (TopologicalSheaf (ModuleCat ℚ) X)) (n : ℤ)
    [F.IsGE n] : ((pushforwardWithProperSupportPlus ℚ f).obj F).IsGE n :=
  isGE_rightDerivedFunctorPlus_obj (pushforwardWithProperSupport ℚ f) F n

example :
    sections.obj ((Plus.homologyFunctor _ 0).obj ((pushforwardPlus ℚ p).obj K)) ≅
      ModuleCat.of ℚ ℚ :=
  sections.mapIso (ordinaryH0RealLineIso ℚ _) ≪≫ coefficientIso

example : IsZero ((Plus.homologyFunctor _ 0).obj ((pushforwardWithProperSupportPlus ℚ p).obj K)) :=
  isZero_compactSupportH0RealLine ℚ _

example :
    sections.obj ((Plus.homologyFunctor _ 1).obj ((pushforwardWithProperSupportPlus ℚ p).obj K)) ≅
      ModuleCat.of ℚ ℚ :=
  sections.mapIso (compactSupportH1RealLineIso ℚ _) ≪≫ coefficientIso

example : ¬IsIso ((pushforwardWithProperSupportPlusToPushforward ℚ p).app K) := by
  intro h
  let H := Plus.homologyFunctor (TopologicalSheaf (ModuleCat ℚ) pt) 0
  let e := H.mapIso (asIso ((pushforwardWithProperSupportPlusToPushforward ℚ p).app K)) ≪≫
    ordinaryH0RealLineIso ℚ (pointCoefficients ℚ)
  have hz := (sections.map_isZero (isZero_compactSupportH0RealLine ℚ (pointCoefficients ℚ))).of_iso
    (sections.mapIso e ≪≫ coefficientIso).symm
  exact zero_ne_one ((ModuleCat.subsingleton_of_isZero hz).elim (0 : ℚ) 1)

end TDA.Sheaf.RealLineProperSupportExamples
