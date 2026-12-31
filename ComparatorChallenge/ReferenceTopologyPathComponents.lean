import Mathlib.Topology.Connected.PathConnected

namespace TDA.Topology

universe u v w

section componentMap

variable {X : Type u} {Z : Type w} {W : Type*}
  [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace W]

def componentMap (h : C(X, Z)) : ZerothHomotopy X → ZerothHomotopy Z :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (h x))
    (fun _ _ p => ZerothHomotopy.sound (p.map h.continuous))

end componentMap

section inverseImage

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def preimageSetInclusion (f : C(X, Y)) {A B : Set Y} (hAB : A ⊆ B) :
    C({x : X // f x ∈ A}, {x : X // f x ∈ B}) where
  toFun x := ⟨x.1, hAB x.2⟩
  continuous_toFun := by fun_prop

end inverseImage

end TDA.Topology
