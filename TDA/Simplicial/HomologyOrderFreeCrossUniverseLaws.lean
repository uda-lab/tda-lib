import TDA.Simplicial.HomologyOrderFreeCrossUniverse

set_option autoImplicit false

/-!
# Basic laws for order-free homology maps across vertex universes

The cross-universe map agrees with the ordinary induced map in one universe, preserves
identities, and acts on cycle classes by the vertex-chain map.
-/

namespace TDA.Simplicial

open CategoryTheory

noncomputable section

/-- For vertex types in one universe, the cross-universe definition is the ordinary map with
the homology carrier lifted once. -/
theorem simplicialHomologyMapOrderFreeCrossUniverse_eq_of_sameUniverse.{u,v}
    {V W : Type u} {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W}
    (R : Type v) [Ring R] (n : ℕ) (f : VertexMap K L) :
    simplicialHomologyMapOrderFreeCrossUniverse R n f =
      (ModuleCat.uliftFunctor.{u, max u v} R).map
        (simplicialHomologyMapOrderFree R n f) := by
  let eK := simplicialHomologyOrderFreeULiftIso.{u, v, u} K R n
  let eL := simplicialHomologyOrderFreeULiftIso.{u, v, u} L R n
  have h := simplicialHomologyOrderFreeULiftIso_naturality_vertexMap.{u, v, u} R n f
  change eK.hom ≫ simplicialHomologyMapOrderFree R n
      (VertexMap.uliftTo.{u, u, u, u} f) ≫ eL.inv = _
  calc
    eK.hom ≫ simplicialHomologyMapOrderFree R n
        (VertexMap.uliftTo.{u, u, u, u} f) ≫ eL.inv =
        ((ModuleCat.uliftFunctor.{u, max u v} R).map
          (simplicialHomologyMapOrderFree R n f) ≫ eL.hom) ≫ eL.inv := by
      simpa only [Category.assoc] using
        (congrArg (fun q => q ≫ eL.inv) h).symm
    _ = (ModuleCat.uliftFunctor.{u, max u v} R).map
          (simplicialHomologyMapOrderFree R n f) := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The identity vertex map induces the identity after lifting its homology carrier. -/
theorem simplicialHomologyMapOrderFreeCrossUniverse_id.{u,v}
    {V : Type u} (K : PreAbstractSimplicialComplex V)
    (R : Type v) [Ring R] (n : ℕ) :
    simplicialHomologyMapOrderFreeCrossUniverse R n (VertexMap.id K) =
      𝟙 ((ModuleCat.uliftFunctor.{u, max u v} R).obj
        (simplicialHomologyOrderFree K R n)) := by
  rw [simplicialHomologyMapOrderFreeCrossUniverse_eq_of_sameUniverse]
  have h : simplicialHomologyMapOrderFree R n (VertexMap.id K) =
      𝟙 (simplicialHomologyOrderFree K R n) :=
    @simplicialHomologyMap_id V (IsWellOrder.linearOrder WellOrderingRel) R _ K n
  rw [h]
  exact (ModuleCat.uliftFunctor.{u, max u v} R).map_id _

/-- The cycle whose chain is the vertex-chain image of the chain of a cycle. -/
def vertexMapCycle.{s,v} {V W : Type s}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    [LinearOrder V] [LinearOrder W]
    (R : Type v) [Ring R] (n : ℕ) (f : VertexMap K L)
    (z : simplicialCycles K R n) : simplicialCycles L R n := by
  refine ⟨vertexChainMap R f n (z : Chain K R n), ?_⟩
  cases n with
  | zero =>
      rw [simplicialCycles_zero]
      trivial
  | succ n =>
      have hz : boundary K R n (z : Chain K R (n + 1)) = 0 :=
        LinearMap.mem_ker.mp ((le_of_eq (simplicialCycles_succ R K n)) z.property)
      have h := LinearMap.congr_fun (boundary_vertexChainMap R f n)
        (z : Chain K R (n + 1))
      change boundary L R n
          (vertexChainMap R f (n + 1) (z : Chain K R (n + 1))) =
        vertexChainMap R f n (boundary K R n (z : Chain K R (n + 1))) at h
      rw [hz, map_zero] at h
      rw [simplicialCycles_succ R L n]
      exact LinearMap.mem_ker.mpr h

/-- The chain of `vertexMapCycle` is the vertex-chain image of the chain of the cycle. -/
@[simp]
theorem vertexMapCycle_coe.{s,v} {V W : Type s}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    [LinearOrder V] [LinearOrder W]
    (R : Type v) [Ring R] (n : ℕ) (f : VertexMap K L)
    (z : simplicialCycles K R n) :
    ((vertexMapCycle R n f z : simplicialCycles L R n) : Chain L R n) =
      vertexChainMap R f n (z : Chain K R n) :=
  rfl

/-- After transport along the lift isomorphisms, the cross-universe map sends the class of a
cycle of the lifted source complex to the class of its image under the lifted vertex map. -/
theorem simplicialHomologyMapOrderFreeCrossUniverse_apply_simplicialHomologyClass.{u,u',v}
    {V : Type u} {W : Type u'}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (R : Type v) [Ring R] (n : ℕ) (f : VertexMap K L)
    (z : letI : LinearOrder (ULift.{u'} V) := IsWellOrder.linearOrder WellOrderingRel
      simplicialCycles (simplicialComplexULift.{u, u'} K) R n) :
    letI : LinearOrder (ULift.{u'} V) := IsWellOrder.linearOrder WellOrderingRel
    letI : LinearOrder (ULift.{u} W) := IsWellOrder.linearOrder WellOrderingRel
    ((simplicialHomologyOrderFreeULiftIso.{u', v, u} L R n).hom.hom)
        (((simplicialHomologyMapOrderFreeCrossUniverse R n f).hom)
          ((simplicialHomologyOrderFreeULiftIso.{u, v, u'} K R n).inv.hom
            (simplicialHomologyClass R
              (simplicialComplexULift.{u, u'} K) n z))) =
      simplicialHomologyClass R (simplicialComplexULift.{u', u} L) n
        (vertexMapCycle R n (VertexMap.ulift f) z) := by
  letI : LinearOrder (ULift.{u'} V) := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder (ULift.{u} W) := IsWellOrder.linearOrder WellOrderingRel
  let w := vertexMapCycle R n (VertexMap.ulift f) z
  have hchain : vertexChainMap R (VertexMap.ulift f) n
      (z : Chain (simplicialComplexULift.{u, u'} K) R n) =
      (w : Chain (simplicialComplexULift.{u', u} L) R n) := rfl
  let eK := simplicialHomologyOrderFreeULiftIso.{u, v, u'} K R n
  let eL := simplicialHomologyOrderFreeULiftIso.{u', v, u} L R n
  have h :
      eK.inv ≫ simplicialHomologyMapOrderFreeCrossUniverse R n f ≫ eL.hom =
        simplicialHomologyMapOrderFree R n (VertexMap.ulift f) := by
    simp only [simplicialHomologyMapOrderFreeCrossUniverse, eK, eL, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg (fun m => m.hom
    (simplicialHomologyClass R (simplicialComplexULift.{u, u'} K) n z)) h).trans
      (simplicialHomologyMap_class R (VertexMap.ulift f) n z w hchain)

end

end TDA.Simplicial
