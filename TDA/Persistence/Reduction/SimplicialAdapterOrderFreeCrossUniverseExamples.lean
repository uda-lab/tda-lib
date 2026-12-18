import TDA.Persistence.Reduction.SimplicialAdapterOrderFreeCrossUniverse
import TDA.Filtration.CompatibleOrderExistence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-! Client checks for the cross-universe order-free simplicial barcode. -/

namespace TDA.Persistence.Reduction.SimplicialAdapterOrderFreeCrossUniverseExamples

open CategoryTheory TDA.Filtration TDA.Persistence.Reduction TDA.Simplicial

private abbrev CrossVertex : Type 1 := ULift.{1} (Fin 2)
private abbrev CrossComplex : PreAbstractSimplicialComplex CrossVertex := ⊤

private noncomputable instance crossTotalFaceFintype : Fintype (TotalFace CrossComplex) :=
  Fintype.ofFinite _

private def crossFilter : FilterFunction CrossComplex ℕ where
  value := fun _ => 0
  mono := by intro s t h; exact le_rfl

private noncomputable def crossOrder : CompatibleOrder crossFilter :=
  Classical.choice (exists_compatibleOrder crossFilter)

example : Type 1 := ULift.{1} (Fin 2)
example : Type 0 := ZMod 2

example :
    Nonempty
      (facePrefixModuleOrderFreeCrossUniverse (K := CrossComplex) (ZMod 2) crossOrder 0 ≅
        barcodeModule (k := ZMod 2)
          (facePivotBarcodeOrderFreeCrossUniverse (K := CrossComplex) (ZMod 2) crossOrder 0) ⋙
          ModuleCat.uliftFunctor.{1, 0} (ZMod 2)) :=
  nonempty_facePrefixModuleOrderFreeCrossUniverseIsoPivotBarcodeOrderFree
    (K := CrossComplex) (f := crossFilter) (ZMod 2) crossOrder 0

example (s t : TotalFace CrossComplex) :
    crossFilter.value s = crossFilter.value t := rfl

example {i j : Fin (faceCount CrossComplex + 1)} (hij : i ≤ j) :
    (facePrefixModuleOrderFreeCrossUniverse (K := CrossComplex) (ZMod 2)
      crossOrder 0).map (homOfLE hij) =
      simplicialHomologyMapOrderFree (ZMod 2) 0
        (inclusionVertexMap
          (crossOrder.prefixComplex_mono (Fin.le_iff_val_le_val.mp hij))) :=
  facePrefixModuleOrderFreeCrossUniverse_map (K := CrossComplex) (ZMod 2)
    crossOrder 0 hij

private abbrev EmptySupportComplex : PreAbstractSimplicialComplex CrossVertex := ⊥

private instance emptySupportNoFaces : IsEmpty (TotalFace EmptySupportComplex) :=
  ⟨fun s => (TDA.Filtration.mem_bot_iff s.val).mp s.property⟩

private noncomputable instance emptySupportTotalFaceFintype :
    Fintype (TotalFace EmptySupportComplex) := Fintype.ofFinite _

private def emptySupportFilter : FilterFunction EmptySupportComplex ℕ where
  value := fun s => isEmptyElim s
  mono := by intro s; exact isEmptyElim s

private noncomputable def emptySupportOrder : CompatibleOrder emptySupportFilter :=
  Classical.choice (exists_compatibleOrder emptySupportFilter)

example :
    Nonempty
      (facePrefixModuleOrderFreeCrossUniverse (K := EmptySupportComplex) (ZMod 2)
          emptySupportOrder 0 ≅
        barcodeModule (k := ZMod 2)
          (facePivotBarcodeOrderFreeCrossUniverse (K := EmptySupportComplex) (ZMod 2)
            emptySupportOrder 0) ⋙ ModuleCat.uliftFunctor.{1, 0} (ZMod 2)) :=
  nonempty_facePrefixModuleOrderFreeCrossUniverseIsoPivotBarcodeOrderFree
    (K := EmptySupportComplex) (f := emptySupportFilter) (ZMod 2) emptySupportOrder 0

private def oddEdge : Face CrossComplex 1 :=
  ⟨Finset.univ, by change Finset.univ.Nonempty; simp, by simp⟩

private def oddEdgeVertex (i : Fin 2) : Face CrossComplex 0 :=
  ⟨{ULift.up i}, by change ({ULift.up i} : Finset CrossVertex).Nonempty; simp, by simp⟩

private def oddEdgeUp : Fin 2 ↪o CrossVertex where
  toFun := ULift.up
  inj' := by intro a b h; exact congrArg ULift.down h
  map_rel_iff' := by intro a b; rfl

private theorem oddEdge_enumeration :
    oddEdge.1.orderEmbOfFin oddEdge.2.2 =
      oddEdgeUp := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_univ (oddEdgeUp i)

private theorem oddEdge_delete_zero :
    deletedFace CrossComplex 0 oddEdge 0 = oddEdgeVertex 1 := by
  apply Subtype.ext
  simp only [deletedFace, oddEdge_enumeration]
  decide

private theorem oddEdge_delete_one :
    deletedFace CrossComplex 0 oddEdge 1 = oddEdgeVertex 0 := by
  apply Subtype.ext
  simp only [deletedFace, oddEdge_enumeration]
  decide

private theorem oddEdge_boundary_zmod3 :
    boundary CrossComplex (ZMod 3) 0
        (Finsupp.single oddEdge (1 : ZMod 3)) =
      Finsupp.single (oddEdgeVertex 1) 1 - Finsupp.single (oddEdgeVertex 0) 1 := by
  rw [boundary_single]
  simp only [Fin.sum_univ_succ, oddEdge_delete_zero]
  have hdel : deletedFace CrossComplex 0 oddEdge
      (Fin.succ 0) = oddEdgeVertex 0 := by simpa using oddEdge_delete_one
  rw [hdel]
  norm_num
  rw [sub_eq_add_neg]

example : Type 1 := ULift.{1} (Fin 2)
example : Type 0 := ZMod 3

example :
    (boundary CrossComplex (ZMod 3) 0
      (Finsupp.single oddEdge (1 : ZMod 3))) (oddEdgeVertex 0) = -1 ∧
    (boundary CrossComplex (ZMod 3) 0
      (Finsupp.single oddEdge (1 : ZMod 3))) (oddEdgeVertex 1) = 1 ∧
    (1 : ZMod 3) ≠ -1 := by
  rw [oddEdge_boundary_zmod3]
  constructor
  · simp [oddEdgeVertex]
  constructor
  · simp [oddEdgeVertex]
  · decide

private noncomputable def oddEdgeVertexCycle (i : Fin 2) :
    simplicialCycles CrossComplex (ZMod 3) 0 :=
  ⟨Finsupp.single (oddEdgeVertex i) 1, by
    rw [simplicialCycles_zero]
    exact Submodule.mem_top
  ⟩

private theorem oddEdge_endpoint_quotient_classes_equal :
    (simplicialBoundaries CrossComplex (ZMod 3) 0).mkQ (oddEdgeVertexCycle 1) =
      (simplicialBoundaries CrossComplex (ZMod 3) 0).mkQ (oddEdgeVertexCycle 0) := by
  apply (Submodule.Quotient.eq _).mpr
  apply (mem_simplicialBoundaries_iff (ZMod 3) CrossComplex 0 _).mpr
  refine ⟨Finsupp.single oddEdge 1, ?_⟩
  change boundary CrossComplex (ZMod 3) 0 (Finsupp.single oddEdge 1) =
    Finsupp.single (oddEdgeVertex 1) 1 - Finsupp.single (oddEdgeVertex 0) 1
  exact oddEdge_boundary_zmod3

private noncomputable def oddEdgeVertexHomologyClass (i : Fin 2) :
    simplicialHomology CrossComplex (ZMod 3) 0 :=
  simplicialHomologyClass (ZMod 3) CrossComplex 0 (oddEdgeVertexCycle i)

private theorem oddEdge_vertexHomologyClasses_equal :
    oddEdgeVertexHomologyClass 1 = oddEdgeVertexHomologyClass 0 := by
  let iso := homologyKernelQuotient.{0, 1, 0} (ZMod 3)
    (simplicialChainComplex CrossComplex (ZMod 3)) 0
  have hq : iso.hom.hom (oddEdgeVertexHomologyClass 1) =
      iso.hom.hom (oddEdgeVertexHomologyClass 0) := by
    have h1 : iso.hom.hom (oddEdgeVertexHomologyClass 1) =
        (simplicialBoundaries CrossComplex (ZMod 3) 0).mkQ
          (oddEdgeVertexCycle 1) := by
      simpa only [iso, oddEdgeVertexHomologyClass] using
        simplicialHomologyClass_quotient (ZMod 3) CrossComplex 0
          (oddEdgeVertexCycle 1)
    have h0 : iso.hom.hom (oddEdgeVertexHomologyClass 0) =
        (simplicialBoundaries CrossComplex (ZMod 3) 0).mkQ
          (oddEdgeVertexCycle 0) := by
      simpa only [iso, oddEdgeVertexHomologyClass] using
        simplicialHomologyClass_quotient (ZMod 3) CrossComplex 0
          (oddEdgeVertexCycle 0)
    exact h1.trans (oddEdge_endpoint_quotient_classes_equal.trans h0.symm)
  exact iso.toLinearEquiv.injective hq

private noncomputable def oddEdgeOrderFreeVertexHomologyClass (i : Fin 2) :
    simplicialHomologyOrderFree CrossComplex (ZMod 3) 0 :=
  (simplicialHomologyOrderFreeIso CrossComplex (ZMod 3) 0).inv.hom
    (oddEdgeVertexHomologyClass i)

private theorem oddEdge_orderFreeVertexHomologyClasses_equal :
    oddEdgeOrderFreeVertexHomologyClass 1 = oddEdgeOrderFreeVertexHomologyClass 0 := by
  exact congrArg
    ((simplicialHomologyOrderFreeIso CrossComplex (ZMod 3) 0).inv.hom)
    oddEdge_vertexHomologyClasses_equal

private noncomputable def crossLastPrefix : Fin (faceCount CrossComplex + 1) :=
  Fin.last (faceCount CrossComplex)

private theorem crossLastPrefix_eq_full :
    crossOrder.prefixComplex crossLastPrefix.val = CrossComplex := by
  simp only [crossLastPrefix, Fin.val_last]
  exact crossOrder.prefixComplex_eq_self_of_card_le (faceCount CrossComplex) (by
    simp [faceCount])

private noncomputable def oddEdgePrefixVertexHomologyClass (i : Fin 2) :
    (facePrefixModuleOrderFreeCrossUniverse (K := CrossComplex) (ZMod 3)
      crossOrder 0).obj crossLastPrefix :=
  cast (congrArg (fun L =>
      (simplicialHomologyOrderFree L (ZMod 3) 0 : Type 1))
    crossLastPrefix_eq_full).symm (oddEdgeOrderFreeVertexHomologyClass i)

private theorem oddEdge_prefixVertexHomologyClasses_equal :
    oddEdgePrefixVertexHomologyClass 1 = oddEdgePrefixVertexHomologyClass 0 := by
  exact congrArg
    (cast (congrArg (fun L =>
      (simplicialHomologyOrderFree L (ZMod 3) 0 : Type 1))
      crossLastPrefix_eq_full).symm)
    oddEdge_orderFreeVertexHomologyClasses_equal

example :
    ∃ iso : facePrefixModuleOrderFreeCrossUniverse (K := CrossComplex) (ZMod 3)
          crossOrder 0 ≅
        barcodeModule (k := ZMod 3)
          (facePivotBarcodeOrderFreeCrossUniverse (K := CrossComplex) (ZMod 3)
            crossOrder 0) ⋙ ModuleCat.uliftFunctor.{1, 0} (ZMod 3),
      (iso.hom.app crossLastPrefix) (oddEdgePrefixVertexHomologyClass 1) =
        (iso.hom.app crossLastPrefix) (oddEdgePrefixVertexHomologyClass 0) := by
  obtain ⟨iso⟩ := nonempty_facePrefixModuleOrderFreeCrossUniverseIsoPivotBarcodeOrderFree
    (K := CrossComplex) (f := crossFilter) (ZMod 3) crossOrder 0
  exact ⟨iso, congrArg (iso.hom.app crossLastPrefix)
    oddEdge_prefixVertexHomologyClasses_equal⟩

end TDA.Persistence.Reduction.SimplicialAdapterOrderFreeCrossUniverseExamples
