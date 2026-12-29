import Mathlib

universe u v w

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

-- finite-rank-nonnegativity.md, the sentence defining r(i,j) as the image dimension of M(i → j).
noncomputable def structureMapRank {N : ℕ} {k : Type u} [Field k]
    (M : PModule.{u,0,u} k (Fin N)) (i j : Fin N) (hij : i ≤ j)
    [FiniteDimensional k (M.obj i)] : ℕ :=
  Module.finrank k (LinearMap.range (structureMapLinear M hij))

variable {N : ℕ} {k : Type u} [Field k]
variable (M L : PModule.{u,0,u} k (Fin N))
variable [∀ i : Fin N, FiniteDimensional k (M.obj i)]
variable [∀ i : Fin N, FiniteDimensional k (L.obj i)]

-- finite-interval-decomposition.md, the sentence equating isomorphism existence with rank equality.
theorem nonempty_iso_iff_structureMapRank_eq :
    Nonempty (M ≅ L) ↔ ∀ (i j : Fin N) (hij : i ≤ j),
      structureMapRank M i j hij = structureMapRank L i j hij := by sorry

end TDA.Persistence
