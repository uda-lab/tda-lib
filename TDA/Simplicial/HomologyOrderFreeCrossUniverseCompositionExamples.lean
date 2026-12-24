import TDA.Simplicial.HomologyOrderFreeCrossUniverseComposition
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-! A composition across vertex universes zero, one and two. -/

namespace TDA.Simplicial.HomologyOrderFreeCrossUniverseCompositionExamples

open CategoryTheory TDA.Simplicial

private abbrev V₀ : Type := Fin 2
private abbrev V₁ : Type 1 := ULift.{1} (Fin 2)
private abbrev V₂ : Type 2 := ULift.{2} (Fin 2)

private abbrev K₀ : PreAbstractSimplicialComplex V₀ := ⊤
private abbrev K₁ : PreAbstractSimplicialComplex V₁ := ⊤
private abbrev K₂ : PreAbstractSimplicialComplex V₂ := ⊤

private def f : VertexMap K₀ K₁ where
  toFun _ := ULift.up (0 : Fin 2)
  map_face s hs := by
    change s.Nonempty at hs
    change (s.image (fun _ : Fin 2 => ULift.up (0 : Fin 2))).Nonempty
    rcases hs with ⟨x, hx⟩
    exact ⟨ULift.up (0 : Fin 2), Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

private def g : VertexMap K₁ K₂ where
  toFun _ := ULift.up (0 : Fin 2)
  map_face s hs := by
    change s.Nonempty at hs
    change (s.image (fun _ : V₁ => ULift.up (0 : Fin 2))).Nonempty
    rcases hs with ⟨x, hx⟩
    exact ⟨ULift.up (0 : Fin 2), Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- The cross-universe composition law applies to a concrete three-level vertex chain. -/
theorem crossUniverse_comp_three_universes :=
  simplicialHomologyMapOrderFreeCrossUniverse_comp (R := ZMod 3) (n := 0) f g

end TDA.Simplicial.HomologyOrderFreeCrossUniverseCompositionExamples
