import TDA.Persistence.Simplicial
import TDA.Simplicial.HomologyOrderFree

set_option autoImplicit false

/-!
# Simplicial homology persistence modules with the vertex order chosen internally

`simplicialHomologyPModule R F n` takes a linear order on the vertex type: the signed boundary
of the ordered chain complex enumerates the vertices of a face increasingly.  For two linear
orders the componentwise comparison isomorphisms `simplicialHomologyIso_of_linearOrder` commute
with the inclusion maps, so they form an isomorphism of persistence modules
(`simplicialHomologyPModuleIso_of_linearOrder`).

`simplicialHomologyPModuleOrderFree R F n` is the module for the order chosen classically (the
well-ordering `WellOrderingRel`).  It is defined for an arbitrary vertex type; its value at `p` is
`simplicialHomologyOrderFree (F p) R n`, its structure maps are the order-free homology maps of
the inclusions, and `simplicialHomologyPModuleOrderFreeIso` identifies it with
`simplicialHomologyPModule` for every supplied order.
-/

namespace TDA.Persistence

open CategoryTheory TDA.Simplicial

noncomputable section

universe u v w

variable {V : Type u} (R : Type v) [Ring R] {P : Type w} [Preorder P]

/-- The simplicial homology persistence modules of a filtration for two linear orders on the
vertices are isomorphic; the components are `simplicialHomologyIso_of_linearOrder`. -/
def simplicialHomologyPModuleIso_of_linearOrder (o₁ o₂ : LinearOrder V)
    (F : Filtration.SimplicialFiltration P V) (n : ℕ) :
    (letI := o₁; simplicialHomologyPModule R F n) ≅
      (letI := o₂; simplicialHomologyPModule R F n) :=
  NatIso.ofComponents (fun p => simplicialHomologyIso_of_linearOrder o₁ o₂ (F p) R n)
    (fun {p q} h => by
      have hnat := simplicialHomologyMap_comp_iso_of_linearOrder o₁ o₂ (F p) R n o₁ o₂
        (inclusionVertexMap (F.monotone (leOfHom h)))
      rw [@simplicialHomologyMap_inclusion V o₁ R _ _ _ (F.monotone (leOfHom h)) n,
        @simplicialHomologyMap_inclusion V o₂ R _ _ _ (F.monotone (leOfHom h)) n] at hnat
      exact hnat)

/-- The component of `simplicialHomologyPModuleIso_of_linearOrder` at `p` is the comparison
isomorphism of the homology of `F p`. -/
@[simp]
theorem simplicialHomologyPModuleIso_of_linearOrder_hom_app (o₁ o₂ : LinearOrder V)
    (F : Filtration.SimplicialFiltration P V) (n : ℕ) (p : P) :
    (simplicialHomologyPModuleIso_of_linearOrder R o₁ o₂ F n).hom.app p =
      (simplicialHomologyIso_of_linearOrder o₁ o₂ (F p) R n).hom :=
  rfl

/-- The simplicial homology persistence module of a filtration with the vertex order chosen
classically (the well-ordering `WellOrderingRel`).  It takes no order instance; by
`simplicialHomologyPModuleOrderFreeIso` it is isomorphic to `simplicialHomologyPModule` for every
supplied order. -/
def simplicialHomologyPModuleOrderFree (F : Filtration.SimplicialFiltration P V) (n : ℕ) :
    PModule.{v, w, max u v} R P :=
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  simplicialHomologyPModule R F n

/-- The value of the order-free module at `p` is the order-free homology of `F p`. -/
@[simp]
theorem simplicialHomologyPModuleOrderFree_obj (F : Filtration.SimplicialFiltration P V)
    (n : ℕ) (p : P) :
    (simplicialHomologyPModuleOrderFree R F n).obj p = simplicialHomologyOrderFree (F p) R n :=
  rfl

/-- The structure map of the order-free module is the order-free homology map of the inclusion
of the two stages. -/
theorem structureMap_simplicialHomologyPModuleOrderFree
    (F : Filtration.SimplicialFiltration P V) (n : ℕ) {p q : P} (h : p ≤ q) :
    structureMap (simplicialHomologyPModuleOrderFree R F n) h =
      simplicialHomologyMapOrderFree R n (inclusionVertexMap (F.monotone h)) := by
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  exact (simplicialHomologyMap_inclusion R (F.monotone h) n).symm

/-- The order-free module is isomorphic to the simplicial homology persistence module of every
supplied linear order on the vertices. -/
def simplicialHomologyPModuleOrderFreeIso [o : LinearOrder V]
    (F : Filtration.SimplicialFiltration P V) (n : ℕ) :
    simplicialHomologyPModuleOrderFree R F n ≅ simplicialHomologyPModule R F n :=
  simplicialHomologyPModuleIso_of_linearOrder R (IsWellOrder.linearOrder WellOrderingRel) o F n

/-- The component of `simplicialHomologyPModuleOrderFreeIso` at `p` is
`simplicialHomologyOrderFreeIso` of `F p`. -/
@[simp]
theorem simplicialHomologyPModuleOrderFreeIso_hom_app [LinearOrder V]
    (F : Filtration.SimplicialFiltration P V) (n : ℕ) (p : P) :
    (simplicialHomologyPModuleOrderFreeIso R F n).hom.app p =
      (simplicialHomologyOrderFreeIso (F p) R n).hom :=
  rfl

end

end TDA.Persistence
