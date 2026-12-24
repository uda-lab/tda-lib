import TDA.Simplicial.HomologyOrderFreeCrossUniverse

set_option autoImplicit false

/-! The induced map out of an empty complex is zero in every degree and over every ring. -/

namespace TDA.Simplicial.CrossUniverseExamples

open CategoryTheory CategoryTheory.Limits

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
  letI := ModuleCat.subsingleton_of_isZero (emptyOrderFreeHomology_isZero
    (V := V) R n)
  have hsource : IsZero
      ((ModuleCat.uliftFunctor.{u', max u v} R).obj
        (simplicialHomologyOrderFree (⊥ : PreAbstractSimplicialComplex V) R n)) := by
    letI : Subsingleton
        (ULift.{u'} (simplicialHomologyOrderFree (⊥ : PreAbstractSimplicialComplex V) R n)) :=
      inferInstance
    exact ModuleCat.isZero_of_subsingleton _
  exact hsource.eq_zero_of_src _

end TDA.Simplicial.CrossUniverseExamples
