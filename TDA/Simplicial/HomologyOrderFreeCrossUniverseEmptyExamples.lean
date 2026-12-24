import TDA.Simplicial.HomologyOrderFreeCrossUniverse

set_option autoImplicit false

/-! A map between empty complexes induces zero homology maps in every degree over any ring. -/

namespace TDA.Simplicial.CrossUniverseExamples

open CategoryTheory CategoryTheory.Limits

private theorem emptyOrderFreeHomology_isZero.{u,v} {V : Type u}
    (R : Type v) [Ring R] (n : ℕ) :
    IsZero (simplicialHomologyOrderFree (⊥ : PreAbstractSimplicialComplex V) R n) := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  change IsZero (simplicialHomology (⊥ : PreAbstractSimplicialComplex V) R n)
  exact isZero_simplicialHomology_bot (R := R) n

/-- A vertex map between empty complexes induces the zero map on cross-universe homology. -/
theorem emptyComplex_crossUniverse_map_eq_zero.{u,u',v} {V : Type u} {W : Type u'}
    (R : Type v) [Ring R] (n : ℕ)
    (f : VertexMap (⊥ : PreAbstractSimplicialComplex V)
      (⊥ : PreAbstractSimplicialComplex W)) :
    simplicialHomologyMapOrderFreeCrossUniverse R n f = 0 := by
  let X := simplicialHomologyOrderFree (⊥ : PreAbstractSimplicialComplex V) R n
  let F := ModuleCat.uliftFunctor.{u', max u v} R
  letI : Subsingleton ↑X :=
    ModuleCat.subsingleton_of_isZero (emptyOrderFreeHomology_isZero (V := V) R n)
  letI : Subsingleton ↑(F.obj X) := by
    change Subsingleton (ULift.{u'} ↑X)
    infer_instance
  exact (ModuleCat.isZero_of_subsingleton (F.obj X)).eq_zero_of_src _

end TDA.Simplicial.CrossUniverseExamples
