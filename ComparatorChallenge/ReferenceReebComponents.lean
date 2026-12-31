import ComparatorChallenge.ReferenceTopologyPathComponents
import Mathlib.Topology.Sets.Opens
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory

namespace TDA.Reeb

universe u v w

export TDA.Topology (componentMap)

section functor

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def preimageInclusion (f : C(X, Y)) {U V : TopologicalSpace.Opens Y} (hUV : U ≤ V) :
    C({x : X // f x ∈ U}, {x : X // f x ∈ V}) :=
  TDA.Topology.preimageSetInclusion f hUV

def componentFunctor (f : C(X, Y)) : TopologicalSpace.Opens Y ⥤ Type u where
  obj U := ZerothHomotopy {x : X // f x ∈ U}
  map {U V} i := TypeCat.ofHom (componentMap (preimageInclusion f (leOfHom i)))
  map_id U := by
    ext c
    induction c using ZerothHomotopy.rec with
    | mk x => rfl
  map_comp i j := by
    ext c
    induction c using ZerothHomotopy.rec with
    | mk x => rfl

end functor

end TDA.Reeb
