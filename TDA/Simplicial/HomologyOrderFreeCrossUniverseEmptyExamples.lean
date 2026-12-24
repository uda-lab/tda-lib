import TDA.Simplicial.HomologyOrderFreeCrossUniverse

set_option autoImplicit false

/-! The induced map out of an empty complex is zero in every degree and over every ring. -/

namespace TDA.Simplicial.HomologyOrderFreeCrossUniverseEmptyExamples

open CategoryTheory

private theorem emptyOrderFreeHomology_isZero.{u,v} {V : Type u}
    (R : Type v) [Ring R] (n : ℕ) :
    IsZero (simplicialHomologyOrderFree (⊥ : PreAbstractSimplicialComplex V) R n) := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  change IsZero (simplicialHomology (⊥ : PreAbstractSimplicialComplex V) R n)
  exact isZero_simplicialHomology_bot (R := R) n

/-- A vertex map from the empty complex induces the zero map on cross-universe homology. -/
theorem emptyComplex_crossUniverse_map_eq_zero.{u,u',v} {V : Type u} {W : Type u'}
    (R : Type v) [Ring R] (n : ℕ)
    (f : VertexMap (⊥ : PreAbstractSimplicialComplex V)
      (⊥ : PreAbstractSimplicialComplex W)) :
    simplicialHomologyMapOrderFreeCrossUniverse R n f = 0 := by
  let e := simplicialHomologyOrderFreeULiftIso.{u, v, u'}
    (⊥ : PreAbstractSimplicialComplex V) R n
  have hsource : IsZero
      ((ModuleCat.uliftFunctor.{u', max u v} R).obj
        (simplicialHomologyOrderFree (⊥ : PreAbstractSimplicialComplex V) R n)) := by
    exact IsZero.of_iso
      (emptyOrderFreeHomology_isZero (R := R) n) e
  exact IsZero.eq_zero_of_src hsource _

end TDA.Simplicial.HomologyOrderFreeCrossUniverseEmptyExamples
