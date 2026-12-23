import TDA.Mapper.RefinementHomologyOrderFreeCompanions
import TDA.Mapper.RefinementHomologyBarcodeExamples

/-!
# Order-free Mapper companion fixtures

No linear order on a component-index type is an instance in this file.

* **Perturbation.** The identity of `ℝ` and its translate by `1` have order-free Mapper homology
  modules along the centred tower of spacing `1` at real interleaving distance at most `1`, over
  `ZMod 3` in degree one.
* **Two-stage merge.** The order-free degree-zero barcode of the merge tower of
  `TDA.Mapper.RefinementHomologyBarcodeExamples` is `{[0, 2), [0, 1)}` and its degree-one barcode
  is empty; it equals the ordered barcode for the reversed well order on every stage.
* **Connected graph.** The order-free capped centred diagrams of two piecewise-linear heights on
  the single edge are at finite bottleneck distance in every degree, and the degree-zero
  diagram has one essential bar.
* **Empty domain.** The order-free barcode of the empty domain is empty for every chain, cover,
  refinement and degree.
-/

namespace TDA.Mapper.RefinementHomologyOrderFreeCompanionsExamples

open CategoryTheory
open TDA.Topology TDA.Simplicial TDA.Persistence TDA.Persistence.FiniteConstructible
open TDA.Reeb TDA.Reeb.GraphRealization TDA.Reeb.GraphPL
open TDA.Reeb.Examples.GraphRealization (edgeGraph)
open TDA.Mapper.RefinementHomologyExamples (emptyMap)
open TDA.Mapper.RefinementHomologyBarcodeExamples

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

/-! ## Perturbation -/

/-- The translate of the identity of `ℝ` by `1`. -/
def shiftByOne : C(ℝ, ℝ) := ContinuousMap.id ℝ + ContinuousMap.const ℝ 1

/-- The identity of `ℝ` and its translate by `1` have order-free degree-one Mapper homology
modules over `ZMod 3` along the centred tower of spacing `1` at real interleaving distance at
most `1`. -/
theorem id_shiftByOne_interleavingDistance_le :
    realInterleavingDistance
        (mapperHomologyPModuleOrderFree (ZMod 3) (ContinuousMap.id ℝ) (centredCover 1)
          (centredCoverRefinement 1) 1)
        (mapperHomologyPModuleOrderFree (ZMod 3) shiftByOne (centredCover 1)
          (centredCoverRefinement 1) 1) ≤ 1 := by
  have h := realInterleavingDistance_centredMapperHomologyOrderFree_le (ZMod 3) 1
    (f := ContinuousMap.id ℝ) (g := shiftByOne) (δ := 1)
    (fun x => by simp [shiftByOne]) 1
  simpa using h

/-! ## Two-stage merge -/

/-- Every stage of the merge tower has finitely many labels. -/
instance mergeIndex_finite (q : Fin 2) : Finite (mergeIndex q) := by
  fin_cases q <;> dsimp [mergeIndex] <;> infer_instance

/-- The reversed well order on the component indices of every stage of the merge tower. -/
abbrev mergeReversedOrder (q : Fin 2) :
    LinearOrder (ComponentIndex (plHeight edgeGraph h01) (mergeCover q)) :=
  letI : LinearOrder (ComponentIndex (plHeight edgeGraph h01) (mergeCover q)) :=
    IsWellOrder.linearOrder WellOrderingRel
  inferInstanceAs (LinearOrder (ComponentIndex (plHeight edgeGraph h01) (mergeCover q))ᵒᵈ)

/-- The order-free barcodes of the merge tower over `ℚ` equal its ordered barcodes for the
reversed well order on every stage. -/
theorem merge_mapperBarcodeOrderFree_eq_reversed (n : ℕ) :
    mapperBarcodeOrderFree ℚ (plHeight edgeGraph h01) mergeCover mergeRefinement n =
      letI := mergeReversedOrder
      mapperBarcode ℚ (plHeight edgeGraph h01) mergeCover mergeRefinement n := by
  let := mergeReversedOrder
  exact mapperBarcodeOrderFree_eq ℚ _ _ _ n

/-- The order-free degree-zero barcode of the merge over `ℚ` is `{[0, 2), [0, 1)}`, and its
degree-one barcode is empty. -/
theorem merge_mapperBarcodeOrderFree :
    mapperBarcodeOrderFree ℚ (plHeight edgeGraph h01) mergeCover mergeRefinement 0 =
        {mergeBar02, mergeBar01} ∧
      mapperBarcodeOrderFree ℚ (plHeight edgeGraph h01) mergeCover mergeRefinement 1 = 0 := by
  let : ∀ q, LinearOrder (ComponentIndex (plHeight edgeGraph h01) (mergeCover q)) :=
    fun _ => by
      classical
      exact linearOrderOfSTO WellOrderingRel
  rw [mapperBarcodeOrderFree_eq, mapperBarcodeOrderFree_eq]
  exact merge_mapperBarcode

/-- For the reversed well order on every stage, the ordered degree-zero barcode of the merge
over `ℚ` is also `{[0, 2), [0, 1)}`. -/
theorem merge_mapperBarcode_reversed :
    (letI := mergeReversedOrder;
      mapperBarcode ℚ (plHeight edgeGraph h01) mergeCover mergeRefinement 0) =
      {mergeBar02, mergeBar01} :=
  (merge_mapperBarcodeOrderFree_eq_reversed 0).symm.trans merge_mapperBarcodeOrderFree.1

/-! ## Connected graph -/

/-- Heights `3` and `-1` on the two vertices of the single edge. -/
def h31 : Bool → ℝ
  | false => 3
  | true => -1

/-- The uniform grid of nine radii of spacing `1 / 4` from `0`. -/
abbrev quarterGrid9 : Fin 9 ↪o ℝ := uniformGrid 0 (1 / 4) (by norm_num) 9

/-- The order-free capped centred diagrams of the two piecewise-linear heights on the single
edge are at finite bottleneck distance in every degree. -/
theorem edge_bottleneck_cappedCentredDiagramOrderFree_lt_top (k : Type) [Field k] (n : ℕ) :
    bottleneck
        (cappedCentredDiagramOrderFree k (plHeight edgeGraph h01) 0 1
          (fun w : Fin 2 => (w : ℤ)) quarterGrid9 n)
        (cappedCentredDiagramOrderFree k (plHeight edgeGraph h31) 0 1
          (fun w : Fin 2 => (w : ℤ)) quarterGrid9 n) < ⊤ := by
  have : PathConnectedSpace (Realization edgeGraph) :=
    (connected_iff_pathConnectedSpace edgeGraph).mp SimpleGraph.connected_top
  exact bottleneck_cappedCentredDiagramOrderFree_lt_top k _ 0 1 _ quarterGrid9 _ 0 1 _
    quarterGrid9 n

/-- The order-free degree-zero capped centred diagram of the single edge has one essential
bar. -/
theorem edge_essential_zero_orderFree (k : Type) [Field k] :
    (essentialPart (cappedCentredDiagramOrderFree k (plHeight edgeGraph h01) 0 1
      (fun w : Fin 2 => (w : ℤ)) quarterGrid9 0).points).card = 1 :=
  card_essentialPart_cappedCentredDiagramOrderFree_plHeight edgeGraph h01 k 0 1 _ quarterGrid9
    SimpleGraph.connected_top 0

/-! ## Empty domain -/

/-- The empty domain has no component indices. -/
instance emptyMap_componentIndex_isEmpty {I : Type} (U : I → Set Unit) :
    IsEmpty (ComponentIndex emptyMap U) :=
  ⟨fun a => by
    induction a.2 using ZerothHomotopy.rec with
    | mk x => exact x.1.elim⟩

/-- The Mapper complex of the empty domain has no faces. -/
instance emptyMap_face_isEmpty {I : Type} (U : I → Set Unit) (n : ℕ) :
    IsEmpty (Face (mapper emptyMap U) n) :=
  ⟨fun σ => by
    obtain ⟨a, _⟩ := ((mem_mapper_iff emptyMap U σ.1).1 σ.2.1).1
    exact isEmptyElim a⟩

/-- The empty domain gives the empty order-free barcode on every chain, for all covers,
refinements and degrees. -/
theorem emptyDomain_mapperBarcodeOrderFree {N : ℕ} {Index : Fin N → Type}
    (cover : (q : Fin N) → Index q → Set Unit)
    (r : ∀ {q t : Fin N}, q ≤ t → Refinement (cover q) (cover t)) (k : Type) [Field k]
    (n : ℕ) :
    mapperBarcodeOrderFree k emptyMap cover r n = 0 := by
  let : ∀ q, LinearOrder (ComponentIndex emptyMap (cover q)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  rw [mapperBarcodeOrderFree_eq]
  exact emptyDomain_mapperBarcode cover r k n

end

end TDA.Mapper.RefinementHomologyOrderFreeCompanionsExamples
