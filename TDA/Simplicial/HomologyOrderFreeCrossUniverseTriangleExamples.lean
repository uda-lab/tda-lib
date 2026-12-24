import TDA.Simplicial.HomologyOrderFreeCrossUniverseLaws
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-! A hollow-triangle cycle and its cross-universe image. -/

namespace TDA.Simplicial.HomologyOrderFreeCrossUniverseTriangleExamples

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

private theorem edge01_del0 : deletedFace hollowTriangle 0 edge01 0 = vertex1 := by
  apply Subtype.ext
  change edge01.1.erase (edge01.1.orderEmbOfFin edge01.2.2 0) = vertex1.1
  decide

private theorem edge01_del1 : deletedFace hollowTriangle 0 edge01 1 = vertex0 := by
  apply Subtype.ext
  change edge01.1.erase (edge01.1.orderEmbOfFin edge01.2.2 1) = vertex0.1
  decide

private theorem edge02_del0 : deletedFace hollowTriangle 0 edge02 0 = vertex2 := by
  apply Subtype.ext
  change edge02.1.erase (edge02.1.orderEmbOfFin edge02.2.2 0) = vertex2.1
  decide

private theorem edge02_del1 : deletedFace hollowTriangle 0 edge02 1 = vertex0 := by
  apply Subtype.ext
  change edge02.1.erase (edge02.1.orderEmbOfFin edge02.2.2 1) = vertex0.1
  decide

private theorem edge12_del0 : deletedFace hollowTriangle 0 edge12 0 = vertex2 := by
  apply Subtype.ext
  change edge12.1.erase (edge12.1.orderEmbOfFin edge12.2.2 0) = vertex2.1
  decide

private theorem edge12_del1 : deletedFace hollowTriangle 0 edge12 1 = vertex1 := by
  apply Subtype.ext
  change edge12.1.erase (edge12.1.orderEmbOfFin edge12.2.2 1) = vertex1.1
  decide

private theorem edge01_boundary (R : Type) [Ring R] :
    boundary hollowTriangle R 0 (Finsupp.single edge01 (1 : R)) =
      Finsupp.single vertex1 1 - Finsupp.single vertex0 1 := by
  rw [boundary_single]
  simp only [Fin.sum_univ_succ, edge01_del0]
  have hdel : deletedFace hollowTriangle 0 edge01 (Fin.succ 0) = vertex0 := by
    simpa using edge01_del1
  rw [hdel]
  norm_num
  rw [sub_eq_add_neg]

private theorem edge02_boundary (R : Type) [Ring R] :
    boundary hollowTriangle R 0 (Finsupp.single edge02 (1 : R)) =
      Finsupp.single vertex2 1 - Finsupp.single vertex0 1 := by
  rw [boundary_single]
  simp only [Fin.sum_univ_succ, edge02_del0]
  have hdel : deletedFace hollowTriangle 0 edge02 (Fin.succ 0) = vertex0 := by
    simpa using edge02_del1
  rw [hdel]
  norm_num
  rw [sub_eq_add_neg]

private theorem edge12_boundary (R : Type) [Ring R] :
    boundary hollowTriangle R 0 (Finsupp.single edge12 (1 : R)) =
      Finsupp.single vertex2 1 - Finsupp.single vertex1 1 := by
  rw [boundary_single]
  simp only [Fin.sum_univ_succ, edge12_del0]
  have hdel : deletedFace hollowTriangle 0 edge12 (Fin.succ 0) = vertex1 := by
    simpa using edge12_del1
  rw [hdel]
  norm_num
  rw [sub_eq_add_neg]

private def hollowCycleChain (R : Type) [Ring R] : Chain hollowTriangle R 1 :=
  Finsupp.single edge01 1 - Finsupp.single edge02 1 + Finsupp.single edge12 1

private theorem hollowCycleChain_isCycle (R : Type) [Ring R] :
    hollowCycleChain R ∈ simplicialCycles hollowTriangle R 1 := by
  rw [simplicialCycles_succ]
  change boundary hollowTriangle R 0 (hollowCycleChain R) = 0
  rw [hollowCycleChain, map_sub, map_add, edge01_boundary, edge02_boundary,
    edge12_boundary]
  abel

private noncomputable def hollowCycle (R : Type) [Ring R] :
    simplicialCycles hollowTriangle R 1 :=
  ⟨hollowCycleChain R, hollowCycleChain_isCycle R⟩

private theorem hollowCycleChain_ne_zero (R : Type) [Ring R] [Nontrivial R] :
    hollowCycleChain R ≠ 0 := by
  intro h
  have hc := congrArg (fun c : Chain hollowTriangle R 1 => c edge01) h
  simp [hollowCycleChain, edge01, edge02, edge12] at hc

private def naturalEmbedding (i : Fin 3) : ULift.{1} ℕ := ULift.up i.val

private abbrev natHollowTriangle : PreAbstractSimplicialComplex (ULift.{1} ℕ) :=
  PreAbstractSimplicialComplex.map hollowTriangle naturalEmbedding

private def naturalEmbeddingVertexMap : VertexMap hollowTriangle natHollowTriangle where
  toFun := naturalEmbedding
  map_face s hs := by
    change s.image naturalEmbedding ∈
      PreAbstractSimplicialComplex.map hollowTriangle naturalEmbedding
    exact ⟨s, hs, rfl⟩

private theorem naturalEmbedding_injective : Function.Injective naturalEmbedding := by
  intro i j h
  exact Fin.ext (congrArg ULift.down h)

private def naturalRetraction (x : ULift.{1} ℕ) : Fin 3 :=
  ⟨x.down % 3, Nat.mod_lt _ (by decide)⟩

private theorem naturalRetraction_embedding (i : Fin 3) :
    naturalRetraction (naturalEmbedding i) = i := by
  apply Fin.ext
  simp [naturalRetraction, naturalEmbedding, Nat.mod_eq_of_lt i.isLt]

private def naturalRetractionVertexMap : VertexMap natHollowTriangle hollowTriangle where
  toFun := naturalRetraction
  map_face s hs := by
    change ∃ t ∈ hollowTriangle.faces, t.image naturalEmbedding = s at hs
    rcases hs with ⟨t, ht, hts⟩
    have himage : s.image naturalRetraction = t := by
      rw [← hts, Finset.image_image]
      have hcomp : naturalRetraction ∘ naturalEmbedding = id :=
        funext naturalRetraction_embedding
      simp [hcomp]
    rw [himage]
    exact ht

private theorem naturalEmbedding_retraction_comp :
    VertexMap.comp naturalEmbeddingVertexMap naturalRetractionVertexMap =
      VertexMap.id hollowTriangle := by
  ext i
  exact naturalRetraction_embedding i

private theorem natHollowTriangle_noTwoFaces : IsEmpty (Face natHollowTriangle 2) := by
  refine ⟨fun s => ?_⟩
  change ∃ t ∈ hollowTriangle.faces, t.image naturalEmbedding = s.1 at s.property.1
  rcases s.property.1 with ⟨t, ht, hts⟩
  have hcard : t.card = 3 := by
    calc
      t.card = (t.image naturalEmbedding).card :=
        (Finset.card_image_of_injective _ naturalEmbedding_injective).symm
      _ = 3 := by rw [hts]; exact s.property.2
  change t.Nonempty ∧ t.card ≤ 2 at ht
  omega

private theorem natHollowTriangleLift_noTwoFaces :
    IsEmpty (Face (simplicialComplexULift.{1, 0} natHollowTriangle) 2) := by
  refine ⟨fun s => ?_⟩
  change ∃ t ∈ natHollowTriangle.faces,
    t.image (ULift.up : ULift.{1} ℕ → ULift.{0} (ULift.{1} ℕ)) = s.1 at s.property.1
  rcases s.property.1 with ⟨t, ht, hts⟩
  have hcard : t.card = 3 := by
    calc
      t.card = (t.image (ULift.up : ULift.{1} ℕ → ULift.{0} (ULift.{1} ℕ))).card :=
        (Finset.card_image_of_injective _ (fun _ _ h => congrArg ULift.down h)).symm
      _ = 3 := by rw [hts]; exact s.property.2
  exact natHollowTriangle_noTwoFaces.false ⟨t, ht, hcard⟩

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
  have hq := congrArg
    (fun x => (homologyKernelQuotient R (simplicialChainComplex K R) 1).hom.hom x)
    hclass
  rw [simplicialHomologyClass_quotient, map_zero] at hq
  obtain ⟨c, hc⟩ := (mem_simplicialBoundaries_iff R K 1 _).mp
    ((Submodule.Quotient.mk_eq_zero _).mp hq)
  have hc0 : c = 0 := by
    ext s
    exact isEmptyElim (h₂.false s)
  change boundary K R 1 c = (z : Chain K R 1) at hc
  rw [hc0, map_zero] at hc
  exact hz hc.symm

private theorem hollowCycle_class_ne_zero (R : Type) [Ring R] [Nontrivial R] :
    simplicialHomologyClass R hollowTriangle 1 (hollowCycle R) ≠ 0 :=
  homologyClass_ne_zero_of_noTwoFaces hollowTriangle R (hollowCycle R)
    hollowTriangle_noTwoFaces (hollowCycleChain_ne_zero R)

private def mergedEdge : PreAbstractSimplicialComplex (ULift.{1} (Fin 2)) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht => ⟨ht, (Finset.card_le_card hts).trans hs.2⟩⟩

private def mergedVertex (i : Fin 3) : ULift.{1} (Fin 2) :=
  ULift.up ⟨if i.val = 2 then 1 else 0, by split_ifs <;> omega⟩

private def mergedVertexMap : VertexMap hollowTriangle mergedEdge where
  toFun := mergedVertex
  map_face s hs := by
    classical
    change s.Nonempty ∧ s.card ≤ 2 at hs
    change (s.image mergedVertex).Nonempty ∧ (s.image mergedVertex).card ≤ 2
    constructor
    · rcases hs.1 with ⟨i, hi⟩
      exact ⟨mergedVertex i, Finset.mem_image_of_mem _ hi⟩
    · exact (Finset.card_image_le).trans hs.2

private theorem mergedEdge01_map_zero :
    vertexChainMap (ZMod 3) mergedVertexMap 1 (Finsupp.single edge01 1) = 0 := by
  apply vertexChainMap_single_of_not_injective
  intro hinj
  have himage :
      mergedVertexMap (edge01.1.orderEmbOfFin edge01.2.2 0) =
        mergedVertexMap (edge01.1.orderEmbOfFin edge01.2.2 1) := by
    apply ULift.ext
    simp [mergedVertexMap, mergedVertex, edge01]
  exact (by decide : (0 : Fin 2) ≠ 1) (hinj himage)

private theorem mergedEdge02_map_eq_edge12_map :
    vertexChainMap (ZMod 3) mergedVertexMap 1 (Finsupp.single edge02 1) =
      vertexChainMap (ZMod 3) mergedVertexMap 1 (Finsupp.single edge12 1) := by
  rw [vertexChainMap_single, vertexChainMap_single, one_smul, one_smul]
  congr 1
  funext i
  fin_cases i <;> apply ULift.ext <;>
    simp [mergedVertexMap, mergedVertex, edge02, edge12]

private theorem mergedCycleChain_map_zero :
    vertexChainMap (ZMod 3) mergedVertexMap 1 (hollowCycleChain (ZMod 3)) = 0 := by
  simp only [hollowCycleChain, map_add, map_sub]
  rw [mergedEdge01_map_zero, mergedEdge02_map_eq_edge12_map]
  abel

private theorem homologyClass_eq_zero_of_chain_eq_zero
    {V : Type} [LinearOrder V] (K : PreAbstractSimplicialComplex V)
    (R : Type) [Ring R] (n : ℕ) (z : simplicialCycles K R n)
    (hz : (z : Chain K R n) = 0) :
    simplicialHomologyClass R K n z = 0 := by
  have hz' : z = 0 := Subtype.ext hz
  rw [hz']
  simp [simplicialHomologyClass]

private theorem mergedCycleLift_map_zero
    [LinearOrder (Fin 3)] [LinearOrder (ULift.{1} (Fin 3))]
    [LinearOrder (ULift.{0} (ULift.{1} (Fin 2)))]
    (A : Chain hollowTriangle (ZMod 3) 1 →ₗ[ZMod 3]
      Chain (simplicialComplexULift.{0,1} hollowTriangle) (ZMod 3) 1)
    (hA : ∀ x : Fin 2 → Fin 3, Finset.univ.image x ∈ hollowTriangle →
      A (orientedTuple hollowTriangle (ZMod 3) x) =
        orientedTuple (simplicialComplexULift.{0,1} hollowTriangle) (ZMod 3)
          (ULift.up ∘ x)) :
    vertexChainMap (ZMod 3) (VertexMap.ulift mergedVertexMap) 1
      (A (hollowCycleChain (ZMod 3))) = 0 := by
  let x01 := edge01.1.orderEmbOfFin edge01.2.2
  let x02 := edge02.1.orderEmbOfFin edge02.2.2
  let x12 := edge12.1.orderEmbOfFin edge12.2.2
  have hx01 : Finset.univ.image x01 ∈ hollowTriangle := by
    simpa only [x01, Finset.image_orderEmbOfFin_univ] using edge01.2.1
  have hx02 : Finset.univ.image x02 ∈ hollowTriangle := by
    simpa only [x02, Finset.image_orderEmbOfFin_univ] using edge02.2.1
  have hx12 : Finset.univ.image x12 ∈ hollowTriangle := by
    simpa only [x12, Finset.image_orderEmbOfFin_univ] using edge12.2.1
  have hA01 : A (Finsupp.single edge01 (1 : ZMod 3)) =
      orientedTuple (simplicialComplexULift.{0,1} hollowTriangle) (ZMod 3)
        (ULift.up ∘ x01) := by
    rw [← orientedTuple_face hollowTriangle (ZMod 3) edge01]
    exact hA x01 hx01
  have hA02 : A (Finsupp.single edge02 (1 : ZMod 3)) =
      orientedTuple (simplicialComplexULift.{0,1} hollowTriangle) (ZMod 3)
        (ULift.up ∘ x02) := by
    rw [← orientedTuple_face hollowTriangle (ZMod 3) edge02]
    exact hA x02 hx02
  have hA12 : A (Finsupp.single edge12 (1 : ZMod 3)) =
      orientedTuple (simplicialComplexULift.{0,1} hollowTriangle) (ZMod 3)
        (ULift.up ∘ x12) := by
    rw [← orientedTuple_face hollowTriangle (ZMod 3) edge12]
    exact hA x12 hx12
  have hx01Lift :
      Finset.univ.image (ULift.up ∘ x01) ∈ simplicialComplexULift.{0,1} hollowTriangle :=
    (faceLiftTuple_mem_iff.{0,1} hollowTriangle x01).2 hx01
  have hx02Lift :
      Finset.univ.image (ULift.up ∘ x02) ∈ simplicialComplexULift.{0,1} hollowTriangle :=
    (faceLiftTuple_mem_iff.{0,1} hollowTriangle x02).2 hx02
  have hx12Lift :
      Finset.univ.image (ULift.up ∘ x12) ∈ simplicialComplexULift.{0,1} hollowTriangle :=
    (faceLiftTuple_mem_iff.{0,1} hollowTriangle x12).2 hx12
  have hdup01 : ¬Function.Injective
      (VertexMap.ulift mergedVertexMap ∘ (ULift.up ∘ x01)) := by
    intro hinj
    have heq :
        (VertexMap.ulift mergedVertexMap ∘ (ULift.up ∘ x01)) 0 =
          (VertexMap.ulift mergedVertexMap ∘ (ULift.up ∘ x01)) 1 := by
      apply ULift.ext
      apply ULift.ext
      simp [VertexMap.ulift, VertexMap.uliftTo, mergedVertexMap, mergedVertex, x01, edge01]
    exact (by decide : (0 : Fin 2) ≠ 1) (hinj heq)
  have htuple :
      VertexMap.ulift mergedVertexMap ∘ (ULift.up ∘ x02) =
        VertexMap.ulift mergedVertexMap ∘ (ULift.up ∘ x12) := by
    funext i
    fin_cases i <;> apply ULift.ext <;> apply ULift.ext <;>
      simp [VertexMap.ulift, VertexMap.uliftTo, mergedVertexMap, mergedVertex,
        x02, x12, edge02, edge12]
  have h01 : vertexChainMap (ZMod 3) (VertexMap.ulift mergedVertexMap) 1
      (A (Finsupp.single edge01 (1 : ZMod 3))) = 0 := by
    rw [hA01, vertexChainMap_orientedTuple (ZMod 3) (VertexMap.ulift mergedVertexMap)
      (ULift.up ∘ x01) hx01Lift]
    exact orientedTuple_of_not_injective _ _ _ hdup01
  have h02 : vertexChainMap (ZMod 3) (VertexMap.ulift mergedVertexMap) 1
      (A (Finsupp.single edge02 (1 : ZMod 3))) =
        vertexChainMap (ZMod 3) (VertexMap.ulift mergedVertexMap) 1
          (A (Finsupp.single edge12 (1 : ZMod 3))) := by
    rw [hA02, hA12,
      vertexChainMap_orientedTuple (ZMod 3) (VertexMap.ulift mergedVertexMap)
        (ULift.up ∘ x02) hx02Lift,
      vertexChainMap_orientedTuple (ZMod 3) (VertexMap.ulift mergedVertexMap)
        (ULift.up ∘ x12) hx12Lift]
    exact congrArg (orientedTuple (simplicialComplexULift.{1,0} mergedEdge) (ZMod 3)) htuple
  simp only [hollowCycleChain, map_add, map_sub]
  rw [h01, h02]
  abel

/-- The nonzero hollow-triangle class remains nonzero after the cross-universe map. -/
theorem hollowTriangle_crossUniverse_class_map_nonzero :
    ((simplicialHomologyMapOrderFreeCrossUniverse (ZMod 3) 1
      naturalEmbeddingVertexMap).hom)
      (ULift.up ((simplicialHomologyOrderFreeIso hollowTriangle (ZMod 3) 1).inv.hom
        (simplicialHomologyClass (ZMod 3) hollowTriangle 1 (hollowCycle (ZMod 3))))) ≠ 0 := by
  let e := simplicialHomologyOrderFreeIso hollowTriangle (ZMod 3) 1
  let z := simplicialHomologyClass (ZMod 3) hollowTriangle 1 (hollowCycle (ZMod 3))
  let y := e.inv.hom z
  let x := ULift.up (ULift.up y)
  have hz : z ≠ 0 := hollowCycle_class_ne_zero (ZMod 3)
  have hy : y ≠ 0 := by
    intro h
    have hzero := congrArg e.hom.hom h
    have hz' : z = 0 := by simpa [e] using hzero
    exact hz hz'
  intro hmap
  have hcomp := simplicialHomologyMapOrderFreeCrossUniverse_comp
    (R := ZMod 3) (n := 1) naturalEmbeddingVertexMap naturalRetractionVertexMap
  rw [naturalEmbedding_retraction_comp,
    simplicialHomologyMapOrderFreeCrossUniverse_id] at hcomp
  have hvalue := congrArg (fun q => q.hom x) hcomp
  have hx : x = 0 := by
    simpa [x, moduleCatULiftSwapIso, hmap] using hvalue
  have hyzero : y = 0 := congrArg (ULift.down ∘ ULift.down) hx
  have hz' : z = 0 := by simpa [e, y] using congrArg e.hom.hom hyzero
  exact hz hz'

/-- Identifying two vertices sends the hollow-triangle class to zero in degree one. -/
theorem mergeTwo_crossUniverse_degreeOne_zero :
    ((simplicialHomologyMapOrderFreeCrossUniverse (ZMod 3) 1
      mergedVertexMap).hom)
      (ULift.up ((simplicialHomologyOrderFreeIso hollowTriangle (ZMod 3) 1).inv.hom
        (simplicialHomologyClass (ZMod 3) hollowTriangle 1 (hollowCycle (ZMod 3))))) = 0 := by
  letI : LinearOrder (Fin 3) := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder (ULift.{1} (Fin 3)) := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder (ULift.{0} (ULift.{1} (Fin 2))) := IsWellOrder.linearOrder WellOrderingRel
  let eK := simplicialHomologyOrderFreeULiftIso.{0,0,1} hollowTriangle (ZMod 3) 1
  let eL := simplicialHomologyOrderFreeULiftIso.{1,0,0} mergedEdge (ZMod 3) 1
  let z := simplicialHomologyClass (ZMod 3) hollowTriangle 1 (hollowCycle (ZMod 3))
  obtain ⟨A, hA, hclasses⟩ :=
    simplicialHomologyOrderFreeULiftIso_chain_classes.{0,0,1}
      hollowTriangle (ZMod 3) 1
  obtain ⟨w, hw, hclass⟩ := hclasses (hollowCycle (ZMod 3))
  have hsource : eK.inv.hom (simplicialHomologyClass (ZMod 3)
      (simplicialComplexULift.{0,1} hollowTriangle) 1 w) =
        ULift.up ((simplicialHomologyOrderFreeIso hollowTriangle (ZMod 3) 1).inv.hom z) := by
    have hinjK : Function.Injective eK.hom.hom :=
      (ModuleCat.mono_iff_injective eK.hom).mp inferInstance
    apply hinjK
    rw [hclass]
    simp [eK, z]
  have hformula := simplicialHomologyMapOrderFreeCrossUniverse_apply_simplicialHomologyClass
    (R := ZMod 3) (n := 1) mergedVertexMap w
  have hmapzero : eL.hom.hom
      ((simplicialHomologyMapOrderFreeCrossUniverse (ZMod 3) 1 mergedVertexMap).hom
        (eK.inv.hom (simplicialHomologyClass (ZMod 3)
          (simplicialComplexULift.{0,1} hollowTriangle) 1 w))) = 0 := by
    rw [hformula]
    apply homologyClass_eq_zero_of_chain_eq_zero
    rw [hw]
    exact mergedCycleLift_map_zero A hA
  have hinj : Function.Injective eL.hom.hom :=
    (ModuleCat.mono_iff_injective eL.hom).mp inferInstance
  apply hinj
  rw [hsource] at hmapzero
  simpa using hmapzero

end TDA.Simplicial.HomologyOrderFreeCrossUniverseTriangleExamples
