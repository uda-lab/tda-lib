import ComparatorChallenge.ReferencePersistenceInterval
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

universe u

namespace TDA.Persistence

open CategoryTheory

def barcodeModuleOfList {N : ℕ} {k : Type u} [Field k]
    (xs : List (FiniteInterval N)) : PModule.{u,0,u} k (Fin N) where
  obj i := ModuleCat.of k
    (∀ t : Fin xs.length, (intervalModule (k := k) (xs.get t)).obj i)
  map {i j} f := ModuleCat.ofHom <|
    LinearMap.piMap (fun t : Fin xs.length =>
      structureMapLinear (intervalModule (k := k) (xs.get t)) (leOfHom f))
  map_id i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext t
    simp [LinearMap.piMap]
  map_comp {i j ℓ} f g := by
    apply ModuleCat.hom_ext
    have hfg : leOfHom (f ≫ g) = (leOfHom f).trans (leOfHom g) := rfl
    change LinearMap.piMap (fun t : Fin xs.length =>
        structureMapLinear (intervalModule (k := k) (xs.get t)) (leOfHom (f ≫ g))) =
      (LinearMap.piMap (fun t : Fin xs.length =>
        structureMapLinear (intervalModule (k := k) (xs.get t)) (leOfHom g))).comp
      (LinearMap.piMap (fun t : Fin xs.length =>
        structureMapLinear (intervalModule (k := k) (xs.get t)) (leOfHom f))
      )
    apply LinearMap.ext
    intro x
    funext t
    change structureMapLinear (intervalModule (k := k) (xs.get t))
        (leOfHom (f ≫ g)) (x t) =
      structureMapLinear (intervalModule (k := k) (xs.get t)) (leOfHom g)
        (structureMapLinear (intervalModule (k := k) (xs.get t)) (leOfHom f) (x t))
    rw [hfg]
    simpa only [LinearMap.comp_apply] using congrArg
      (fun L : _ →ₗ[k] _ => L (x t))
      (structureMapLinear_comp (intervalModule (k := k) (xs.get t))
        (leOfHom f) (leOfHom g))

noncomputable def barcodeModule {N : ℕ} {k : Type u} [Field k]
    (B : Multiset (FiniteInterval N)) : PModule.{u,0,u} k (Fin N) :=
  barcodeModuleOfList (k := k) B.toList

end TDA.Persistence
