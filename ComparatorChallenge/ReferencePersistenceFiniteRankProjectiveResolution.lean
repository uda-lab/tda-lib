import ComparatorChallenge.ReferencePersistenceBasic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

universe u v

namespace TDA.Persistence

open CategoryTheory
open scoped ZeroObject

variable {k : Type u} [Field k] {P : Type v} [Preorder P]

noncomputable def rankOfStructureMap (M : PModule.{u,v,u} k P) {a b : P}
    (hab : a ≤ b) : ℕ :=
  Module.finrank k (LinearMap.range (structureMapLinear M hab))

end TDA.Persistence
