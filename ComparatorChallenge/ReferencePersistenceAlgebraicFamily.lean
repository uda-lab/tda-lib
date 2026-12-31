import ComparatorChallenge.ReferencePersistenceBasic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false

universe u

namespace TDA.Persistence.AlgebraicFamily

open CategoryTheory

variable {k : Type u} [Field k] {ι : Type}

noncomputable def familyModule (F : ι → PModule.{u,0,u} k ℝ) :
    PModule.{u,0,u} k ℝ where
  obj t := ModuleCat.of k (DirectSum ι (fun i => (F i).obj t))
  map f := ModuleCat.ofHom (DirectSum.lmap (fun i : ι => ((F i).map f).hom))
  map_id t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro i
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro i
    simp [Functor.map_comp]

end TDA.Persistence.AlgebraicFamily
