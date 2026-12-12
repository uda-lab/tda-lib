import TDA.Sheaf.DerivedProperSupport
import TDA.Sheaf.RealLine
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Derived proper support on a point of the real line

A rational skyscraper at the origin has a common closed proper support over the
point. Its proper-support and ordinary derived global sections agree.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Topology
open DerivedCategory.Plus

namespace TDA.Sheaf.DerivedProperSupportExamples

attribute [local instance] HasDerivedCategory.standard Classical.propDecidable

private abbrev C := realLine.Sheaf (ModuleCat.{0} ℚ)
private abbrev i : pt ⟶ realLine := ptOf (0 : ℝ)
private abbrev f : realLine ⟶ pt := toPt realLine
private abbrev F : C := skyscraperSheaf (0 : realLine) (ModuleCat.of ℚ ℚ)

private theorem hi : IsClosedEmbedding i :=
  .of_continuous_injective_isClosedMap i.hom.continuous
    (fun x y _ => Subsingleton.elim x y) isClosedMap_const

example :
    IsIso ((pushforwardWithProperSupportPlusToPushforward ℚ f).app
      ((singleFunctor C 0).obj F)) := by
  let K := (singleFunctor C 0).obj F
  apply isIso_pushforwardWithProperSupportPlusToPushforward_of_closedSupport ℚ i hi f
    ((i ≫ f).hom.continuous.isProperMap) K
  intro n x hx
  rcases lt_trichotomy n 0 with h | rfl | h
  · exact Functor.map_isZero
      (TopCat.Sheaf.forget (ModuleCat.{0} ℚ) realLine ⋙ TopCat.Presheaf.stalkFunctor _ x)
      (isZero_homology_of_isGE K 0 n h)
  · have hx' : ¬ (0 : realLine) ⤳ x := by
      rw [specializes_iff_eq]
      rintro rfl
      exact hx ⟨PUnit.unit, rfl⟩
    let e := (singleFunctorCompHomologyFunctorIsoPlus C 0).app F
    have hz := (skyscraperPresheafStalkOfNotSpecializesIsTerminal
      (0 : realLine) (ModuleCat.of ℚ ℚ) hx').isZero
    let stalk := TopCat.Sheaf.forget (ModuleCat.{0} ℚ) realLine ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x
    exact hz.of_iso (stalk.mapIso e)
  · exact Functor.map_isZero
      (TopCat.Sheaf.forget (ModuleCat.{0} ℚ) realLine ⋙ TopCat.Presheaf.stalkFunctor _ x)
      (isZero_homology_of_isLE K 0 n h)

end TDA.Sheaf.DerivedProperSupportExamples
