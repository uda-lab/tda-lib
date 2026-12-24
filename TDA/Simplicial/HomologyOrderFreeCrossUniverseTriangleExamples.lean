import TDA.Simplicial.HomologyOrderFreeCrossUniverseComposition
import TDA.Simplicial.Cone
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-! A hollow-triangle cycle and its cross-universe image. -/

namespace TDA.Simplicial.CrossUniverseExamples

open CategoryTheory TDA.Simplicial

private def hollowTriangle : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht => ⟨ht, (Finset.card_le_card hts).trans hs.2⟩⟩

private def vertex0 : Face hollowTriangle 0 :=
  ⟨{0}, by change ({0} : Finset (Fin 3)).Nonempty ∧ ({0} : Finset (Fin 3)).card ≤ 2
    <;> decide, by decide⟩

private def vertex1 : Face hollowTriangle 0 :=
  ⟨{1}, by change ({1} : Finset (Fin 3)).Nonempty ∧ ({1} : Finset (Fin 3)).card ≤ 2
    <;> decide, by decide⟩

private def vertex2 : Face hollowTriangle 0 :=
  ⟨{2}, by change ({2} : Finset (Fin 3)).Nonempty ∧ ({2} : Finset (Fin 3)).card ≤ 2
    <;> decide, by decide⟩

private def edge01 : Face hollowTriangle 1 :=
  ⟨{0, 1}, by change ({0, 1} : Finset (Fin 3)).Nonempty ∧
    ({0, 1} : Finset (Fin 3)).card ≤ 2 <;> decide, by decide⟩

private def edge02 : Face hollowTriangle 1 :=
  ⟨{0, 2}, by change ({0, 2} : Finset (Fin 3)).Nonempty ∧
    ({0, 2} : Finset (Fin 3)).card ≤ 2 <;> decide, by decide⟩

private def edge12 : Face hollowTriangle 1 :=
  ⟨{1, 2}, by change ({1, 2} : Finset (Fin 3)).Nonempty ∧
    ({1, 2} : Finset (Fin 3)).card ≤ 2 <;> decide, by decide⟩

private theorem edge12_orderEmb :
    edge12.1.orderEmbOfFin edge12.2.2 = Fin.succAboveOrderEmb (0 : Fin 3) := by
  have hs : edge12.1 = ({(0 : Fin 3)}ᶜ : Finset (Fin 3)) := by
    ext j
    fin_cases j <;> decide
  simp [hs]

private theorem edge02_orderEmb :
    edge02.1.orderEmbOfFin edge02.2.2 = Fin.succAboveOrderEmb (1 : Fin 3) := by
  have hs : edge02.1 = ({(1 : Fin 3)}ᶜ : Finset (Fin 3)) := by
    ext j
    fin_cases j <;> decide
  simp [hs]

private theorem edge01_orderEmb :
    edge01.1.orderEmbOfFin edge01.2.2 = Fin.succAboveOrderEmb (2 : Fin 3) := by
  have hs : edge01.1 = ({(2 : Fin 3)}ᶜ : Finset (Fin 3)) := by
    ext j
    fin_cases j <;> decide
  simp [hs]

private theorem edge01_del0 : deletedFace hollowTriangle 0 edge01 0 = vertex1 := by
  apply Subtype.ext
  change edge01.1.erase (edge01.1.orderEmbOfFin edge01.2.2 0) = vertex1.1
  rw [edge01_orderEmb]
  decide

private theorem edge01_del1 : deletedFace hollowTriangle 0 edge01 1 = vertex0 := by
  apply Subtype.ext
  change edge01.1.erase (edge01.1.orderEmbOfFin edge01.2.2 1) = vertex0.1
  rw [edge01_orderEmb]
  decide

private theorem edge02_del0 : deletedFace hollowTriangle 0 edge02 0 = vertex2 := by
  apply Subtype.ext
  change edge02.1.erase (edge02.1.orderEmbOfFin edge02.2.2 0) = vertex2.1
  rw [edge02_orderEmb]
  decide

private theorem edge02_del1 : deletedFace hollowTriangle 0 edge02 1 = vertex0 := by
  apply Subtype.ext
  change edge02.1.erase (edge02.1.orderEmbOfFin edge02.2.2 1) = vertex0.1
  rw [edge02_orderEmb]
  decide

private theorem edge12_del0 : deletedFace hollowTriangle 0 edge12 0 = vertex2 := by
  apply Subtype.ext
  change edge12.1.erase (edge12.1.orderEmbOfFin edge12.2.2 0) = vertex2.1
  rw [edge12_orderEmb]
  decide

private theorem edge12_del1 : deletedFace hollowTriangle 0 edge12 1 = vertex1 := by
  apply Subtype.ext
  change edge12.1.erase (edge12.1.orderEmbOfFin edge12.2.2 1) = vertex1.1
  rw [edge12_orderEmb]
  decide

private theorem edge01_boundary (R : Type) [Ring R] :
    boundary hollowTriangle R 0 (Finsupp.single edge01 (1 : R)) =
      Finsupp.single vertex1 1 - Finsupp.single vertex0 1 := by
  simp [boundary_single, Fin.sum_univ_two, edge01_del0, edge01_del1,
    Finsupp.single_neg, sub_eq_add_neg]

private theorem edge02_boundary (R : Type) [Ring R] :
    boundary hollowTriangle R 0 (Finsupp.single edge02 (1 : R)) =
      Finsupp.single vertex2 1 - Finsupp.single vertex0 1 := by
  simp [boundary_single, Fin.sum_univ_two, edge02_del0, edge02_del1,
    Finsupp.single_neg, sub_eq_add_neg]

private theorem edge12_boundary (R : Type) [Ring R] :
    boundary hollowTriangle R 0 (Finsupp.single edge12 (1 : R)) =
      Finsupp.single vertex2 1 - Finsupp.single vertex1 1 := by
  simp [boundary_single, Fin.sum_univ_two, edge12_del0, edge12_del1,
    Finsupp.single_neg, sub_eq_add_neg]

private noncomputable def hollowCycleChain (R : Type) [Ring R] : Chain hollowTriangle R 1 :=
  Finsupp.single edge01 1 - Finsupp.single edge02 1 + Finsupp.single edge12 1

private theorem hollowCycleChain_isCycle (R : Type) [Ring R] :
    hollowCycleChain R ∈ simplicialCycles hollowTriangle R 1 := by
  rw [simplicialCycles_succ]
  change boundary hollowTriangle R 0 (hollowCycleChain R) = 0
  rw [hollowCycleChain, map_add, map_sub, edge01_boundary, edge02_boundary,
    edge12_boundary]
  abel

private noncomputable def hollowCycle (R : Type) [Ring R] :
    simplicialCycles hollowTriangle R 1 :=
  ⟨hollowCycleChain R, hollowCycleChain_isCycle R⟩

private theorem hollowCycleChain_ne_zero (R : Type) [Ring R] [Nontrivial R] :
    hollowCycleChain R ≠ 0 := by
  intro h
  have hc := congrArg (fun c : Chain hollowTriangle R 1 => c edge01) h
  have h02 : edge02 ≠ edge01 := fun h =>
    (by decide : edge02.1 ≠ edge01.1) (congrArg Subtype.val h)
  have h12 : edge12 ≠ edge01 := fun h =>
    (by decide : edge12.1 ≠ edge01.1) (congrArg Subtype.val h)
  simp [hollowCycleChain, h02, h12] at hc

private def naturalEmbedding (i : Fin 3) : ULift.{1} ℕ := ULift.up i.val

private abbrev natHollowTriangle : PreAbstractSimplicialComplex (ULift.{1} ℕ) :=
  PreAbstractSimplicialComplex.map hollowTriangle naturalEmbedding

private def naturalEmbeddingVertexMap : VertexMap hollowTriangle natHollowTriangle :=
  VertexMap.ofFaceImage naturalEmbedding fun s hs => ⟨s, hs, rfl⟩

private def naturalRetraction (x : ULift.{1} ℕ) : Fin 3 :=
  ⟨x.down % 3, Nat.mod_lt _ (by decide)⟩

private theorem naturalRetraction_embedding (i : Fin 3) :
    naturalRetraction (naturalEmbedding i) = i := by
  apply Fin.ext
  simp [naturalRetraction, naturalEmbedding, Nat.mod_eq_of_lt i.isLt]

private def naturalRetractionVertexMap : VertexMap natHollowTriangle hollowTriangle :=
  VertexMap.ofFaceImage naturalRetraction (by
    intro s hs
    change ∃ t ∈ hollowTriangle.faces, t.image naturalEmbedding = s at hs
    rcases hs with ⟨t, ht, hts⟩
    have himage : s.image naturalRetraction = t := by
      rw [← hts, Finset.image_image]
      have hcomp : naturalRetraction ∘ naturalEmbedding = id :=
        funext naturalRetraction_embedding
      simp [hcomp]
    rw [himage]
    exact ht)

private theorem naturalEmbedding_retraction_comp :
    VertexMap.comp naturalEmbeddingVertexMap naturalRetractionVertexMap =
      VertexMap.id hollowTriangle := by
  apply VertexMap.ext
  exact naturalRetraction_embedding

private theorem hollowTriangle_noTwoFaces : IsEmpty (Face hollowTriangle 2) := by
  refine ⟨fun s => ?_⟩
  have hcard : s.1.card = 3 := s.2.2
  have hle : s.1.card ≤ 2 := s.2.1.2
  omega

private theorem homologyClass_ne_zero_of_noTwoFaces
    {V : Type} [LinearOrder V] (K : PreAbstractSimplicialComplex V)
    (R : Type) [Ring R] (z : simplicialCycles K R 1)
    (h₂ : IsEmpty (Face K 2)) (hz : (z : Chain K R 1) ≠ 0) :
    simplicialHomologyClass R K 1 z ≠ 0 := by
  intro hclass
  letI : HasQuotient (simplicialCycles K R 1) (Submodule R (simplicialCycles K R 1)) :=
    Submodule.hasQuotient (R := R) (M := simplicialCycles K R 1)
  let q : simplicialHomology K R 1 →ₗ[R]
      (↥(simplicialCycles K R 1) ⧸ simplicialBoundaries K R 1) :=
    (homologyKernelQuotient R (simplicialChainComplex K R) 1).hom.hom
  have hq : (simplicialBoundaries K R 1).mkQ z = 0 := calc
    _ = q (simplicialHomologyClass R K 1 z) :=
      (simplicialHomologyClass_quotient R K 1 z).symm
    _ = q 0 := congrArg q hclass
    _ = 0 := map_zero q
  obtain ⟨c, hc⟩ := (mem_simplicialBoundaries_iff R K 1 _).mp
    ((Submodule.Quotient.mk_eq_zero _).mp hq)
  have hc0 : c = 0 := by
    ext s
    exact False.elim (h₂.false s)
  change boundary K R 1 c = (z : Chain K R 1) at hc
  rw [hc0, map_zero] at hc
  exact hz hc.symm

private theorem hollowCycle_class_ne_zero (R : Type) [Ring R] [Nontrivial R] :
    simplicialHomologyClass R hollowTriangle 1 (hollowCycle R) ≠ 0 :=
  homologyClass_ne_zero_of_noTwoFaces hollowTriangle R (hollowCycle R)
    hollowTriangle_noTwoFaces (hollowCycleChain_ne_zero R)

private abbrev mergedEdge : PreAbstractSimplicialComplex (ULift.{1} (Fin 2)) := ⊤

private def mergedVertex (i : Fin 3) : ULift.{1} (Fin 2) :=
  ULift.up (if i = 2 then 1 else 0)

private def mergedVertexMap : VertexMap hollowTriangle mergedEdge :=
  VertexMap.ofFaceImage mergedVertex (by
    intro s hs
    change (s.image mergedVertex).Nonempty
    exact hs.1.image _)

example : mergedVertex 0 = mergedVertex 1 ∧ mergedVertex 1 ≠ mergedVertex 2 := by
  decide

/-- The nonzero hollow-triangle class remains nonzero after the cross-universe map. -/
theorem hollowTriangle_crossUniverse_class_map_nonzero :
    ((simplicialHomologyMapOrderFreeCrossUniverse (ZMod 3) 1
      naturalEmbeddingVertexMap).hom)
      (ULift.up ((simplicialHomologyOrderFreeIso hollowTriangle (ZMod 3) 1).inv.hom
        (simplicialHomologyClass (ZMod 3) hollowTriangle 1 (hollowCycle (ZMod 3))))) ≠ 0 := by
  let e := simplicialHomologyOrderFreeIso hollowTriangle (ZMod 3) 1
  let z := simplicialHomologyClass (ZMod 3) hollowTriangle 1 (hollowCycle (ZMod 3))
  let y := e.inv.hom z
  let x : ULift.{1} (ULift.{0} (simplicialHomologyOrderFree hollowTriangle (ZMod 3) 1)) :=
    ULift.up (ULift.up y)
  have hz : z ≠ 0 := hollowCycle_class_ne_zero (ZMod 3)
  have hy : y ≠ 0 :=
    fun h => hz ((ModuleCat.mono_iff_injective e.inv).mp inferInstance
      (show e.inv.hom z = e.inv.hom 0 by rw [map_zero]; exact h))
  intro hmap
  have hcomp := simplicialHomologyMapOrderFreeCrossUniverse_comp
    (ZMod 3) 1 naturalEmbeddingVertexMap naturalRetractionVertexMap
  dsimp only at hcomp
  rw [naturalEmbedding_retraction_comp,
    simplicialHomologyMapOrderFreeCrossUniverse_id,
    (ModuleCat.uliftFunctor.{1,0} (ZMod 3)).map_id] at hcomp
  let eFirst := moduleCatULiftSwapIso.{0,1,0,0} (ZMod 3)
    (simplicialHomologyOrderFree hollowTriangle (ZMod 3) 1)
  let eMid := moduleCatULiftSwapIso.{0,0,1,0} (ZMod 3)
    (simplicialHomologyOrderFree natHollowTriangle (ZMod 3) 1)
  let eLast := moduleCatULiftSwapIso.{1,0,0,0} (ZMod 3)
    (simplicialHomologyOrderFree hollowTriangle (ZMod 3) 1)
  let F := ModuleCat.uliftFunctor.{0,1} (ZMod 3)
  let m := F.map (simplicialHomologyMapOrderFreeCrossUniverse (ZMod 3) 1
    naturalEmbeddingVertexMap)
  let r := F.map (simplicialHomologyMapOrderFreeCrossUniverse (ZMod 3) 1
    naturalRetractionVertexMap)
  have hvalue := congrArg (fun q => q.hom x) hcomp
  change x = eLast.hom.hom (r.hom (eMid.hom.hom (m.hom (eFirst.hom.hom x)))) at hvalue
  have hstep : m.hom (eFirst.hom.hom x) = 0 := by
    change ULift.up ((simplicialHomologyMapOrderFreeCrossUniverse (ZMod 3) 1
      naturalEmbeddingVertexMap).hom (ULift.up y)) = _
    rw [hmap]
    rfl
  have hx : x = 0 :=
    hvalue.trans (by simp only [hstep, map_zero] <;> rfl)
  exact hy (congrArg (ULift.down ∘ ULift.down) hx)

/-- Identifying two vertices sends the hollow-triangle class to zero in degree one. -/
theorem mergeTwo_crossUniverse_degreeOne_zero :
    ((simplicialHomologyMapOrderFreeCrossUniverse (ZMod 3) 1
      mergedVertexMap).hom)
      (ULift.up ((simplicialHomologyOrderFreeIso hollowTriangle (ZMod 3) 1).inv.hom
        (simplicialHomologyClass (ZMod 3) hollowTriangle 1 (hollowCycle (ZMod 3))))) = 0 := by
  letI : LinearOrder (ULift.{1} (Fin 2)) := IsWellOrder.linearOrder WellOrderingRel
  have h : CategoryTheory.Limits.IsZero
      (simplicialHomologyOrderFree mergedEdge (ZMod 3) 1) :=
    isZero_simplicialHomology_top_succ (V := ULift.{1} (Fin 2)) (ZMod 3) 0
  letI := ModuleCat.subsingleton_of_isZero h
  exact @Subsingleton.elim
    (ULift.{0} (simplicialHomologyOrderFree mergedEdge (ZMod 3) 1)) inferInstance _ _

end TDA.Simplicial.CrossUniverseExamples
