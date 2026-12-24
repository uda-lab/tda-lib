import TDA.Persistence.UniverseDescentStability
import TDA.Persistence.Simplicial
import TDA.Simplicial.GraphComponentH0Inclusion

/-!
# Universe descent fixtures

* `edgeH0` is the degree-zero simplicial homology module over `ZMod 3`, indexed by `Fin 2`, of
  the graph filtration on two vertices with labels in `Type 1` whose edge enters at stage `1`.
  Its ranks are component counts, and the canonical barcode of its descent is the barcode with
  these ranks: an essential bar `[0, 2)` and a bar `[0, 1)`.
* `zeroModule` is the zero module over `ZMod 2` with carriers in `Type 1`; its descent has the
  empty barcode. The real zero module `zeroReal` with carriers in `Type 1` is constructible on
  the empty grid, and the cross-universe isometry gives bottleneck distance zero.
* `liftedBar` is the one-bar module `[1, 2)` over `ZMod 2`, lifted to carriers in `Type 1`; its
  stage `0` is zero-dimensional, and so is the stage `0` of its descent, whose barcode is the
  bar `[1, 2)`.
-/

set_option autoImplicit false

namespace TDA.Persistence.UniverseDescentExamples

open CategoryTheory TDA.Simplicial TDA.Persistence.FiniteConstructible
open scoped NNReal ENNReal

noncomputable section

/-! ### A graph filtration with vertex labels in `Type 1` -/

/-- Two vertices with labels in `Type 1`. -/
abbrev TwoVertex : Type 1 := ULift.{1} (Fin 2)

/-- The graph stages on `TwoVertex`: no edge at stage `0`, the edge at stage `1`. -/
def edgeStage : Fin 2 →o SimpleGraph TwoVertex where
  toFun i := if i = 0 then ⊥ else ⊤
  monotone' := by
    intro i j h
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := fun hj => hi (Fin.le_zero_iff.mp (hj ▸ h))
      simp [hi, hj]

/-- The simplicial filtration of the graph complexes of `edgeStage`. -/
def edgeFiltration : Filtration.SimplicialFiltration (Fin 2) TwoVertex where
  toFun i := Graph.complex (edgeStage i)
  monotone' _ _ h := Graph.complex_mono (edgeStage.monotone h)

/-- Degree-zero homology over `ZMod 3` of `edgeFiltration`, with carriers in `Type 1`. -/
abbrev edgeH0 : PModule.{0,0,1} (ZMod 3) (Fin 2) :=
  simplicialHomologyPModule (ZMod 3) edgeFiltration 0

instance edgeH0_finiteDimensional (i : Fin 2) : FiniteDimensional (ZMod 3) (edgeH0.obj i) := by
  change FiniteDimensional (ZMod 3) (simplicialHomology (Graph.complex (edgeStage i)) (ZMod 3) 0)
  infer_instance

private theorem natCard_bot :
    Nat.card (⊥ : SimpleGraph TwoVertex).ConnectedComponent = 2 := by
  let f : TwoVertex → (⊥ : SimpleGraph TwoVertex).ConnectedComponent :=
    fun v => (⊥ : SimpleGraph TwoVertex).connectedComponentMk v
  have hbij : Function.Bijective f := by
    constructor
    · intro u v huv
      exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp huv)
    · intro c
      refine SimpleGraph.ConnectedComponent.ind (G := (⊥ : SimpleGraph TwoVertex)) ?_ c
      intro v
      exact ⟨v, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  simp

private theorem natCard_top :
    Nat.card (⊤ : SimpleGraph TwoVertex).ConnectedComponent = 1 := by
  have hsub : Subsingleton (⊤ : SimpleGraph TwoVertex).ConnectedComponent :=
    SimpleGraph.Preconnected.subsingleton_connectedComponent SimpleGraph.preconnected_top
  have : Nonempty (⊤ : SimpleGraph TwoVertex).ConnectedComponent :=
    ⟨(⊤ : SimpleGraph TwoVertex).connectedComponentMk (ULift.up 0)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, this⟩

/-- The ranks of the structure maps of `edgeH0`: two at stage `0`, one into stage `1`. -/
theorem edgeH0_rank (i j : Fin 2) (hij : i ≤ j) :
    Module.finrank (ZMod 3) (LinearMap.range (structureMapLinear edgeH0 hij)) =
      if j = 0 then 2 else 1 := by
  have h := Graph.finrank_homologyIncl_range_eq_card_connectedComponent (ZMod 3)
    (edgeStage.monotone hij)
  rw [Fintype.card_eq_nat_card] at h
  change Module.finrank (ZMod 3) (LinearMap.range
    (simplicialHomologyIncl (ZMod 3) (Graph.complex_mono (edgeStage.monotone hij)) 0).hom) = _
  rw [h]
  by_cases hj : j = 0
  · have hs : edgeStage j = ⊥ := by
      change (if j = 0 then ⊥ else ⊤ : SimpleGraph TwoVertex) = ⊥
      simp only [hj, ↓reduceIte]
    rw [hs, natCard_bot]
    simp only [hj, ↓reduceIte]
  · have hs : edgeStage j = ⊤ := by
      change (if j = 0 then ⊥ else ⊤ : SimpleGraph TwoVertex) = ⊤
      simp only [hj, ↓reduceIte]
    rw [hs, natCard_top]
    simp only [hj, ↓reduceIte]

/-- The essential bar `[0, 2)` on `Fin 2`. -/
def essentialBar : FiniteInterval 2 := ⟨0, 2, by decide, le_rfl⟩

/-- The bar `[0, 1)` on `Fin 2`. -/
def shortBar : FiniteInterval 2 := ⟨0, 1, by decide, by decide⟩

/-- The canonical barcode of the descent of `edgeH0` is the barcode with the ranks of
`edgeH0`: the essential bar `[0, 2)` and the bar `[0, 1)`. -/
theorem edgeH0_rankBarcode_descend :
    rankBarcode (PModule.descend edgeH0) = {essentialBar, shortBar} := by
  apply (rankBarcode_descend_eq_iff edgeH0 _).mpr
  intro i j hij
  rw [edgeH0_rank]
  fin_cases i <;> fin_cases j
  · decide
  · decide
  · exact absurd hij (by decide)
  · decide

/-! ### The zero module -/

/-- The zero module over `ZMod 2` on `Fin 2`, with carriers in `Type 1`. -/
abbrev zeroModule : PModule.{0,0,1} (ZMod 2) (Fin 2) :=
  (Functor.const (Fin 2)).obj (ModuleCat.of (ZMod 2) PUnit.{2})

instance zeroModule_finiteDimensional (i : Fin 2) :
    FiniteDimensional (ZMod 2) (zeroModule.obj i) :=
  inferInstanceAs (FiniteDimensional (ZMod 2) PUnit.{2})

/-- The descent of the zero module has the empty barcode. -/
theorem zeroModule_rankBarcode_descend : rankBarcode (PModule.descend zeroModule) = 0 := by
  apply (rankBarcode_descend_eq_iff zeroModule 0).mpr
  intro i j hij
  have : Subsingleton (zeroModule.obj j) := inferInstanceAs (Subsingleton PUnit.{2})
  have h0 : Module.finrank (ZMod 2) (zeroModule.obj j) = 0 := Module.finrank_zero_of_subsingleton
  rw [Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans h0.le)]
  simp

/-- The real zero module over `ZMod 2`, with carriers in `Type 1`. -/
abbrev zeroReal : PModule.{0,0,1} (ZMod 2) ℝ :=
  (Functor.const ℝ).obj (ModuleCat.of (ZMod 2) PUnit.{2})

instance zeroReal_finiteDimensional (t : ℝ) : FiniteDimensional (ZMod 2) (zeroReal.obj t) :=
  inferInstanceAs (FiniteDimensional (ZMod 2) PUnit.{2})

/-- The empty grid. -/
def emptyGrid : Fin 0 ↪o ℝ := OrderEmbedding.ofIsEmpty

/-- The real zero module is constructible on the empty grid. -/
theorem zeroReal_isConstructible : IsConstructible emptyGrid zeroReal :=
  (isConstructible_empty_iff emptyGrid zeroReal).mpr fun _ =>
    ModuleCat.isZero_of_subsingleton (ModuleCat.of (ZMod 2) PUnit.{2})

/-- The cross-universe isometry for the real zero module with carriers in `Type 1`: the module
diagram of its descent is at bottleneck distance zero from itself. -/
theorem zeroReal_bottleneck_descend :
    bottleneck (moduleDiagram emptyGrid (PModule.descend zeroReal) (fun _ => inferInstance))
      (moduleDiagram emptyGrid (PModule.descend zeroReal) (fun _ => inferInstance)) = 0 := by
  rw [bottleneck_eq_distance_descend zeroReal_isConstructible zeroReal_isConstructible]
  exact realInterleavingDistance_self zeroReal

/-! ### A module with a zero-dimensional stage -/

/-- The bar `[1, 2)` on `Fin 2`. -/
def lateBar : FiniteInterval 2 := ⟨1, 2, by decide, le_rfl⟩

/-- The one-bar module `[1, 2)` over `ZMod 2`, lifted to carriers in `Type 1`. -/
abbrev liftedBar : PModule.{0,0,1} (ZMod 2) (Fin 2) :=
  barcodeModule (k := ZMod 2) {lateBar} ⋙ ModuleCat.uliftFunctor.{1, 0} (ZMod 2)

/-- The descent of `liftedBar` has the barcode `{[1, 2)}`. -/
theorem liftedBar_rankBarcode_descend :
    rankBarcode (PModule.descend liftedBar) = {lateBar} :=
  (rankBarcode_descend_uliftFunctor _).trans (rankBarcode_barcodeModule _)

/-- The stage `0` of the descent of `liftedBar` is zero-dimensional. -/
theorem liftedBar_descend_finrank_zero :
    Module.finrank (ZMod 2) ((PModule.descend liftedBar).obj 0) = 0 := by
  have h := (rankBarcode_eq_iff (PModule.descend liftedBar)
    (barcodeModule (k := ZMod 2) {lateBar})).mp
    (liftedBar_rankBarcode_descend.trans (rankBarcode_barcodeModule _).symm) 0 0 le_rfl
  rw [rank_barcodeMap] at h
  have hid : structureMapRank (PModule.descend liftedBar) 0 0 le_rfl =
      Module.finrank (ZMod 2) ((PModule.descend liftedBar).obj 0) := by
    unfold structureMapRank
    rw [structureMapLinear_self, LinearMap.range_id, finrank_top]
  rw [← hid, h]
  decide

end

end TDA.Persistence.UniverseDescentExamples
