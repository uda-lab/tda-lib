import TDA.Simplicial.HomologyOrderFreeULift

set_option autoImplicit false

/-!
# Vertex maps between universe lifts

Lift the source and target of a simplicial vertex map independently. The cross-universe
specialization uses the other vertex universe for each lift.
-/

universe u u' a b

namespace TDA.Simplicial

noncomputable section

private local instance {V : Type u} : DecidableEq (ULift.{a} V) := Classical.decEq _
private local instance {W : Type u'} : DecidableEq (ULift.{b} W) := Classical.decEq _

/-- Lift both sides of a vertex map to independently chosen universe levels. -/
def VertexMap.uliftTo {V : Type u} {W : Type u'}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : VertexMap K L) :
    VertexMap (simplicialComplexULift.{u, a} K) (simplicialComplexULift.{u', b} L) where
  toFun x := ULift.up (f x.down)
  map_face s hs := by
    classical
    change ∃ t ∈ K.faces,
      t.image (ULift.up : V → ULift.{a} V) = s at hs
    rcases hs with ⟨t, ht, rfl⟩
    change ∃ q ∈ L.faces,
      q.image (ULift.up : W → ULift.{b} W) = _
    refine ⟨t.image f, f.map_face t ht, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    rfl

/-- Lift a vertex map across the two vertex universes, swapping the lift levels. -/
def VertexMap.ulift {V : Type u} {W : Type u'}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : VertexMap K L) :
    VertexMap (simplicialComplexULift.{u, u'} K) (simplicialComplexULift.{u', u} L) :=
  VertexMap.uliftTo.{u, u', u', u} f

end

end TDA.Simplicial
