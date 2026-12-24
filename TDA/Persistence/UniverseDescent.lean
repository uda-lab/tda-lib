import TDA.Persistence.Basic
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Universe descent of pointwise finite-dimensional persistence modules

A persistence module `M : PModule.{u,v,w} k P` over a field `k : Type u` whose stages are
finite-dimensional has a copy `PModule.descend M : PModule.{u,v,u} k P` with carriers in the
field's universe: the stage at `p` is `Fin (finrank k (M.obj p)) → k`, and the structure maps
are transported along the coordinate equivalences of `Module.finBasis`.

`PModule.descendUliftIso` identifies `M` and its descent after lifting both to a common carrier
universe with `ModuleCat.uliftFunctor`; `PModule.descendIso` is the form for carriers in a
universe `max u w`. Ranks of structure maps are unchanged
(`finrank_range_structureMapLinear_descend`), and isomorphic modules have isomorphic descents
(`nonempty_iso_descend_of_iso`).
-/

set_option autoImplicit false

universe u v w w'

namespace TDA.Persistence

open CategoryTheory

namespace PModule

variable {k : Type u} [Field k] {P : Type v} [Preorder P]

/-- Build an isomorphism of persistence modules from stagewise linear equivalences that commute
with the structure maps. -/
private def isoOfLinearEquiv {A B : PModule.{u,v,w} k P} (E : ∀ p, A.obj p ≃ₗ[k] B.obj p)
    (h : ∀ {p q : P} (f : p ⟶ q) (x : A.obj p), E q ((A.map f).hom x) = (B.map f).hom (E p x)) :
    A ≅ B :=
  NatIso.ofComponents (fun p => (E p).toModuleIso) (fun f => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact h f x)

/-- Lifting the carriers by `ModuleCat.uliftFunctor` keeps every stage finite-dimensional. -/
instance finiteDimensional_comp_uliftFunctor_obj (A : PModule.{u,v,w} k P)
    [∀ p, FiniteDimensional k (A.obj p)] (p : P) :
    FiniteDimensional k ((A ⋙ ModuleCat.uliftFunctor.{w', w} k).obj p) :=
  inferInstanceAs (FiniteDimensional k (ULift.{w'} (A.obj p)))

/-- The coordinate equivalence of a finite-dimensional stage, from `Module.finBasis`. -/
noncomputable def descendEquiv (M : PModule.{u,v,w} k P) [∀ p, FiniteDimensional k (M.obj p)]
    (p : P) : M.obj p ≃ₗ[k] (Fin (Module.finrank k (M.obj p)) → k) :=
  (Module.finBasis k (M.obj p)).equivFun

/-- The descent of a pointwise finite-dimensional persistence module to carriers in the field's
universe: the stage at `p` is `Fin (finrank k (M.obj p)) → k`, and each structure map is the
original one conjugated by the coordinate equivalences `descendEquiv`. -/
noncomputable def descend (M : PModule.{u,v,w} k P) [∀ p, FiniteDimensional k (M.obj p)] :
    PModule.{u,v,u} k P where
  obj p := ModuleCat.of k (Fin (Module.finrank k (M.obj p)) → k)
  map {p q} f := ModuleCat.ofHom ((descendEquiv M q).toLinearMap ∘ₗ (M.map f).hom ∘ₗ
    (descendEquiv M p).symm.toLinearMap)
  map_id p := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp
  map_comp {p q r} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp

variable (M : PModule.{u,v,w} k P) [∀ p, FiniteDimensional k (M.obj p)]

/-- The stage of the descent at `p` is the coordinate space of `M.obj p`. -/
theorem descend_obj (p : P) :
    (descend M).obj p = ModuleCat.of k (Fin (Module.finrank k (M.obj p)) → k) := rfl

/-- Every stage of the descent is finite-dimensional. -/
instance finiteDimensional_descend_obj (p : P) : FiniteDimensional k ((descend M).obj p) :=
  inferInstanceAs (FiniteDimensional k (Fin (Module.finrank k (M.obj p)) → k))

/-- The structure maps of the descent are the original ones in coordinates. -/
theorem structureMapLinear_descend {p q : P} (h : p ≤ q) :
    structureMapLinear (descend M) h =
      (descendEquiv M q).toLinearMap ∘ₗ structureMapLinear M h ∘ₗ
        (descendEquiv M p).symm.toLinearMap := rfl

/-- The descent identifies with `M` after lifting both to the carrier universe `max u w`. -/
noncomputable def descendUliftIso :
    M ⋙ ModuleCat.uliftFunctor.{u, w} k ≅ descend M ⋙ ModuleCat.uliftFunctor.{w, u} k :=
  isoOfLinearEquiv
    (fun p => ULift.moduleEquiv.trans ((descendEquiv M p).trans ULift.moduleEquiv.symm))
    (fun {p q} f x => by
      apply ULift.ext
      change descendEquiv M q ((M.map f).hom x.down) =
        descendEquiv M q ((M.map f).hom ((descendEquiv M p).symm (descendEquiv M p x.down)))
      rw [LinearEquiv.symm_apply_apply])

/-- A module with carriers in `max u w` is isomorphic to its descent lifted by
`ModuleCat.uliftFunctor`. -/
noncomputable def descendIso (M : PModule.{u,v,max u w} k P)
    [∀ p, FiniteDimensional k (M.obj p)] :
    M ≅ descend M ⋙ ModuleCat.uliftFunctor.{w, u} k :=
  isoOfLinearEquiv (fun p => (descendEquiv M p).trans ULift.moduleEquiv.symm)
    (fun {p q} f x => by
      apply ULift.ext
      change descendEquiv M q ((M.map f).hom x) =
        descendEquiv M q ((M.map f).hom ((descendEquiv M p).symm (descendEquiv M p x)))
      rw [LinearEquiv.symm_apply_apply])

/-- Conjugating a linear map by linear equivalences keeps the dimension of its range; the four
spaces may lie in different universes. -/
theorem finrank_range_equiv_comp_comp {X : Type*} {Y : Type*} {X' : Type*} {Y' : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (e₀ : X' ≃ₗ[k] X) (g : X →ₗ[k] Y) (e₁ : Y ≃ₗ[k] Y') :
    Module.finrank k (LinearMap.range (e₁.toLinearMap ∘ₗ g ∘ₗ e₀.toLinearMap)) =
      Module.finrank k (LinearMap.range g) := by
  have hsource : LinearMap.range e₀.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr e₀.surjective
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ hsource]
  exact e₁.finrank_map_eq (LinearMap.range g)

/-- The structure maps of the descent have the ranks of the structure maps of `M`. -/
theorem finrank_range_structureMapLinear_descend {p q : P} (h : p ≤ q) :
    Module.finrank k (LinearMap.range (structureMapLinear (descend M) h)) =
      Module.finrank k (LinearMap.range (structureMapLinear M h)) := by
  rw [structureMapLinear_descend]
  exact finrank_range_equiv_comp_comp (descendEquiv M p).symm _ (descendEquiv M q)

/-- An isomorphism of modules induces an isomorphism of their descents. -/
noncomputable def descendMapIso {M N : PModule.{u,v,w} k P}
    [∀ p, FiniteDimensional k (M.obj p)] [∀ p, FiniteDimensional k (N.obj p)] (e : M ≅ N) :
    descend M ≅ descend N :=
  isoOfLinearEquiv
    (fun p => (descendEquiv M p).symm.trans ((e.app p).toLinearEquiv.trans (descendEquiv N p)))
    (fun {p q} f x => by
      have hnat := congrArg (fun g => g.hom ((descendEquiv M p).symm x)) (e.hom.naturality f)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
      change descendEquiv N q ((e.hom.app q).hom ((descendEquiv M q).symm (descendEquiv M q
          ((M.map f).hom ((descendEquiv M p).symm x))))) =
        descendEquiv N q ((N.map f).hom ((descendEquiv N p).symm (descendEquiv N p
          ((e.hom.app p).hom ((descendEquiv M p).symm x)))))
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hnat])

/-- Isomorphic modules have isomorphic descents. -/
theorem nonempty_iso_descend_of_iso {M N : PModule.{u,v,w} k P}
    [∀ p, FiniteDimensional k (M.obj p)] [∀ p, FiniteDimensional k (N.obj p)] (e : M ≅ N) :
    Nonempty (descend M ≅ descend N) :=
  ⟨descendMapIso e⟩

end PModule

end TDA.Persistence
