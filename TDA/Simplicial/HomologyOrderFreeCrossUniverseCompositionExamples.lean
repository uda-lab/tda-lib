import TDA.Simplicial.HomologyOrderFreeCrossUniverseComposition
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-! A composition across vertex universes zero, one and two. -/

namespace TDA.Simplicial.CrossUniverseExamples

open CategoryTheory TDA.Simplicial

private abbrev V₀ : Type := Fin 2
private abbrev V₁ : Type 1 := ULift.{1} (Fin 2)
private abbrev V₂ : Type 2 := ULift.{2} (Fin 2)

private abbrev K₀ : PreAbstractSimplicialComplex V₀ := ⊤
private abbrev K₁ : PreAbstractSimplicialComplex V₁ := ⊤
private abbrev K₂ : PreAbstractSimplicialComplex V₂ := ⊤

private def f : VertexMap K₀ K₁ :=
  VertexMap.ofFaceImage (fun _ => ULift.up (0 : Fin 2)) (by
    intro s hs
    change (s.image (fun _ => ULift.up (0 : Fin 2))).Nonempty
    exact hs.image _)

private def g : VertexMap K₁ K₂ :=
  VertexMap.ofFaceImage (fun _ => ULift.up (0 : Fin 2)) (by
    intro s hs
    change (s.image (fun _ => ULift.up (0 : Fin 2))).Nonempty
    exact hs.image _)

/-- The cross-universe composition law applies to a concrete three-level vertex chain. -/
theorem crossUniverse_comp_three_universes :
    let R := ZMod 3
    let Ff := ModuleCat.uliftFunctor.{2,1} R
    let Fg := ModuleCat.uliftFunctor.{0,2} R
    let Ffg := ModuleCat.uliftFunctor.{1,2} R
    let eK := moduleCatULiftSwapIso.{2,1,0,0} R (simplicialHomologyOrderFree K₀ R 0)
    let eL := moduleCatULiftSwapIso.{0,2,1,0} R (simplicialHomologyOrderFree K₁ R 0)
    let eM := moduleCatULiftSwapIso.{1,0,2,0} R (simplicialHomologyOrderFree K₂ R 0)
    Ffg.map (simplicialHomologyMapOrderFreeCrossUniverse R 0 (VertexMap.comp f g)) =
      eK.hom ≫ Ff.map (simplicialHomologyMapOrderFreeCrossUniverse R 0 f) ≫
        eL.hom ≫ Fg.map (simplicialHomologyMapOrderFreeCrossUniverse R 0 g) ≫ eM.hom :=
  simplicialHomologyMapOrderFreeCrossUniverse_comp (R := ZMod 3) (n := 0) f g

end TDA.Simplicial.CrossUniverseExamples
