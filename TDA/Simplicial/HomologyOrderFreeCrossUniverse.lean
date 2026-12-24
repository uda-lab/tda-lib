import TDA.Simplicial.HomologyOrderFreeULiftNaturality

set_option autoImplicit false

/-!
# Order-free homology maps across vertex universes

Vertex maps between simplicial complexes may have vertex types in different universes. This
module defines their induced maps on order-free homology by lifting both complexes to a common
universe.
-/

namespace TDA.Simplicial

open CategoryTheory

noncomputable section

universe u u' v

/-- The map of order-free homology induced by a vertex map whose source and target vertex types
may lie in different universes. -/
def simplicialHomologyMapOrderFreeCrossUniverse {V : Type u} {W : Type u'}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (R : Type v) [Ring R] (n : ℕ) (f : VertexMap K L) :
    (ModuleCat.uliftFunctor.{u', max u v} R).obj
        (simplicialHomologyOrderFree K R n) ⟶
      (ModuleCat.uliftFunctor.{u, max u' v} R).obj
        (simplicialHomologyOrderFree L R n) :=
  (simplicialHomologyOrderFreeULiftIso.{u, v, u'} K R n).hom ≫
    simplicialHomologyMapOrderFree R n (VertexMap.ulift f) ≫
    (simplicialHomologyOrderFreeULiftIso.{u', v, u} L R n).inv

end

end TDA.Simplicial
