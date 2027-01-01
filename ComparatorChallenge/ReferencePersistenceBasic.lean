import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.ZMod.Basic

universe u v w x

namespace TDA.Persistence

open CategoryTheory

-- finite-interval-decomposition.md, opening sentence introducing M : PModule k (Fin N).
abbrev PModule (R : Type u) [Ring R] (P : Type v) [Preorder P] :=
  P ⥤ ModuleCat.{w} R

section

variable {R : Type u} [inst : Ring R] {P : Type v} [Preorder P]

-- finite-rank-isomorphism.md, the naturality sentence referring to the structure map from i to j.
def structureMap (M : PModule.{u,v,w} R P) {p q : P} (h : p ≤ q) :
    @Quiver.Hom.{w, max u (w + 1)} (ModuleCat.{w} R)
      (@CategoryTheory.CategoryStruct.toQuiver.{w, max u (w + 1)} (ModuleCat.{w} R)
        (@CategoryTheory.Category.toCategoryStruct.{w, max u (w + 1)} (ModuleCat.{w} R)
          (@ModuleCat.moduleCategory.{w, u} R inst)))
      (M.obj p) (M.obj q) :=
  M.map (homOfLE h)

-- finite-rank-nonnegativity.md, the map M(i → j) in the sentence defining r(i,j).
def structureMapLinear (M : PModule.{u,v,w} R P) {p q : P} (h : p ≤ q) :
    M.obj p →ₗ[R] M.obj q :=
  (structureMap M h).hom

end

variable {R : Type u} [Ring R] {P : Type v} [Preorder P]

@[simp]
theorem structureMap_self (M : PModule.{u,v,w} R P) {p : P} (h : p ≤ p) :
    structureMap M h = 𝟙 (M.obj p) := by
  simp [structureMap]

theorem structureMap_comp (M : PModule.{u,v,w} R P) {p q r : P}
    (hpq : p ≤ q) (hqr : q ≤ r) :
    structureMap M hpq ≫ structureMap M hqr = structureMap M (hpq.trans hqr) := by
  change M.map (homOfLE hpq) ≫ M.map (homOfLE hqr) =
    M.map (homOfLE (hpq.trans hqr))
  rw [← M.map_comp, CategoryTheory.homOfLE_comp]

@[simp]
theorem structureMapLinear_self (M : PModule.{u,v,w} R P) {p : P} (h : p ≤ p) :
    structureMapLinear M h = LinearMap.id := by
  simp [structureMapLinear, structureMap_self]

theorem structureMapLinear_comp (M : PModule.{u,v,w} R P) {p q r : P}
    (hpq : p ≤ q) (hqr : q ≤ r) :
    structureMapLinear M (hpq.trans hqr) =
      (structureMapLinear M hqr).comp (structureMapLinear M hpq) := by
  change (structureMap M (hpq.trans hqr)).hom = _
  rw [← structureMap_comp M hpq hqr]
  exact ModuleCat.hom_comp _ _

def reindex {Q : Type x} [Preorder Q] (u : Q →o P) (M : PModule.{u,v,w} R P) :
    PModule.{u,x,w} R Q :=
  u.toFunctor ⋙ M

def reindexNatTrans {Q : Type x} [Preorder Q] (u : Q →o P)
    {M N : PModule.{u,v,w} R P} (α : M ⟶ N) : reindex u M ⟶ reindex u N :=
  Functor.whiskerLeft u.toFunctor α

end TDA.Persistence
