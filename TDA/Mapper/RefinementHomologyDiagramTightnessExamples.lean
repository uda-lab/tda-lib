import Init.Classical
import Init.Core
import Init.Data.Fin.Basic
import Init.Data.Fin.Lemmas
import Init.Data.Int.Basic
import Init.Data.Nat.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.NeZero
import Init.Data.Order.Lemmas
import Init.Data.Rat.Basic
import Init.Data.Zero
import Init.Prelude
import Init.SimpLemmas
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.FunLike.Basic
import Mathlib.Basic.IsEmpty.Defs
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Defs.Lattice
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Unbundled
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.TypeTags
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Linarith.Preprocessing
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Defs
import TDA.Mapper.Basic
import TDA.Mapper.PullbackCover
import TDA.Mapper.RefinementHomology
import TDA.Mapper.RefinementHomologyBarcode
import TDA.Mapper.RefinementHomologyBarcodeExamples
import TDA.Mapper.RefinementHomologyDiagram
import TDA.Mapper.RefinementHomologyDiagramTightness
import TDA.Mapper.RefinementHomologyExamples
import TDA.Mapper.RefinementHomologyLowerBound
import TDA.Mapper.TowerExamples
import TDA.Persistence.Basic
import TDA.Persistence.Constructible
import TDA.Persistence.ConstructibleRefinement
import TDA.Persistence.Diagram
import TDA.Persistence.DiagramBottleneck
import TDA.Persistence.DiagramBottleneckLaws
import TDA.Persistence.DiagramLaws
import TDA.Persistence.IndexDiagram
import TDA.Persistence.Interval
import TDA.Persistence.LogScaleDiagram
import TDA.Persistence.RealInterleaving
import TDA.Persistence.RealInterleavingDistance
import TDA.Reeb.CriticalValues
import TDA.Reeb.GraphPLComponentsExamples
import TDA.Reeb.GraphPLHeight
import TDA.Reeb.GraphRealization
import TDA.Reeb.GraphRealizationExamples
import TDA.Reeb.Interval
import TDA.Simplicial.Bridge
import TDA.Simplicial.Homology
import TDA.Topology.IndexedCover
import TDA.Mapper.RefinementHomologyDiagramExamples

/-!
# Tightness fixtures for step-tower diagrams

* **Merge, exact `1/2`.** The degree-zero step diagrams of the two-stage merge at the radii
  `0, 1` and `1/2, 3/2` are at bottleneck distance exactly `1/2`: the second grid translated by
  `1/2` is the first, and stage `1` has two vertices.
* **One-member tower, exact `1`.** Over the one-point space, the step towers with stages the
  empty family and the full space on the grids `{1}` and `shiftGrid 1 {1} = {0}` have
  degree-zero diagrams at bottleneck distance exactly `1`. The members are right-continuous
  steps, in contrast to the left-open members of the late and early towers.
* **Zero shift.** Translating the grid by `0` is the identity, and the merge diagram is at
  distance `0` from itself, in agreement with the exact distance at the shift `0`.
* **Negative control: the survival hypothesis.** On the 4-cycle with heights `0, 1, 2, 1`, the
  stages empty, three-member cover and one-member cover on the grid `0, 1` have the degree-one
  diagram `{(0, 1)}`, and its translate by `1` is `{(-1, 0)}`. Every double-shift structure map
  of the two modules at the parameter `1/2` vanishes, so the zero maps form a `1/2`-interleaving,
  the bottleneck distance is at most `1/2 < 1`, and the homology map from the three-member stage
  to the last stage is zero.
* **Negative control: infinite distance.** The empty-grid diagram has no essential bar and the
  merge diagram has one, so their bottleneck distance is infinite.
-/

namespace TDA.Mapper.RefinementHomologyDiagramTightnessExamples

open CategoryTheory CategoryTheory.Limits Set SimpleGraph
open TDA.Topology TDA.Simplicial TDA.Persistence TDA.Persistence.FiniteConstructible
open TDA.Reeb TDA.Reeb.OpenInterval TDA.Reeb.GraphPL TDA.Reeb.GraphRealization
open TDA.Reeb.Examples.GraphPL
open TDA.Reeb.Examples.GraphRealization (edgeGraph)
open TDA.Mapper.TowerExamples
open TDA.Mapper.RefinementHomologyExamples
open TDA.Mapper.RefinementHomologyBarcodeExamples
open TDA.Mapper.RefinementHomologyDiagramExamples
open TDA.Persistence.RealShift
open scoped NNReal ENNReal

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

/-! ## Rank obstruction -/

example
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (F : C(X, Y))
    {k : Type} [Field k] (n : ℕ) {m m' : ℕ} {c : Fin m ↪o ℝ} {d : Fin m' ↪o ℝ}
    {J : Fin (m + 1) → Type} {J' : Fin (m' + 1) → Type}
    {U : (i : Fin (m + 1)) → J i → Set Y} {V : (i : Fin (m' + 1)) → J' i → Set Y}
    [∀ i, LinearOrder (ComponentIndex F (U i))]
    [∀ i, LinearOrder (ComponentIndex F (V i))]
    [∀ i, Finite (Face (mapper F (U i)) n)] [∀ i, Finite (Face (mapper F (V i)) n)]
    [IsEmpty (J 0)] [IsEmpty (J' 0)]
    (r : ∀ {i j : Fin (m + 1)}, i ≤ j → Refinement (U i) (U j))
    (r' : ∀ {i j : Fin (m' + 1)}, i ≤ j → Refinement (V i) (V j))
    {ρ : ℝ≥0∞}
    (hρ : ∀ ε : ℝ≥0, (ε : ℝ≥0∞) < ρ → ∃ (t : ℝ) (h : t ≤ t + ((ε + ε : ℝ≥0) : ℝ)),
      Module.finrank k (simplicialHomology (mapper F (V (cellIndex d (t + ε)))) k n) <
        Module.finrank k (LinearMap.range
          (mapperHomologyMap k F (r ((cellIndex c).monotone h)) n).hom)) :
    ρ ≤ bottleneck (stepMapperDiagram k F c U r n) (stepMapperDiagram k F d V r' n) :=
  le_bottleneck_stepMapperDiagram_of_finrank_lt k F n r r' hρ

/-! ## Zero interleavings -/

section Zero

universe u w

variable {R : Type u} [Ring R] {M N : PModule.{u,0,w} R ℝ}

/-- Deprecated compatibility name for
`TDA.Mapper.nonempty_realInterleaving_of_structureMap_eq_zero`. -/
@[deprecated TDA.Mapper.nonempty_realInterleaving_of_structureMap_eq_zero
  (since := "2026-10-31")]
theorem nonempty_realInterleaving_of_structureMap_eq_zero (ε : ℝ≥0)
    (hM : ∀ (t : ℝ) (h : t ≤ t + ((ε + ε : ℝ≥0) : ℝ)), structureMap M h = 0)
    (hN : ∀ (t : ℝ) (h : t ≤ t + ((ε + ε : ℝ≥0) : ℝ)), structureMap N h = 0) :
    Nonempty (RealInterleaving ε M N) :=
  TDA.Mapper.nonempty_realInterleaving_of_structureMap_eq_zero ε hM hN

end Zero

/-! ## The merge -/

section Merge

local instance (q : Fin 2) :
    LinearOrder (ComponentIndex (plHeight edgeGraph h01) (mergeCover q)) := by
  classical
  exact linearOrderOfSTO WellOrderingRel

/-- A vertex of the first padded merge stage. -/
private def mergeVertex :
    ComponentIndex (plHeight edgeGraph h01) (padCover mergeCover (0 : Fin 2).succ) :=
  ⟨(0 : Fin 2), ZerothHomotopy.mk ⟨vertex edgeGraph false,
    show h01 false ∈ (mergeIntervals 0 (0 : Fin 2) : Set ℝ) by
      norm_num [h01, mergeIntervals, mergeFine, mem_ioo]⟩⟩

/-- The degree-zero step diagrams of the merge on the grids `0, 1` and `1/2, 3/2` are at
bottleneck distance exactly `1/2`. -/
theorem merge_bottleneck_eq :
    bottleneck (mergeDiagram grid01) (mergeDiagram gridHalf) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [bottleneck_comm, grid01_eq_shiftGrid]
  exact bottleneck_stepMapperDiagram_shiftGrid_eq_zero_degree ℚ _ gridHalf _ (1 / 2) mergeVertex

/-- The zero translate of a grid is the grid, and the merge diagram on a grid is at bottleneck
distance exactly `0` from the diagram on its zero translate. -/
theorem merge_shiftGrid_zero :
    shiftGrid 0 gridHalf = gridHalf ∧
      bottleneck (mergeDiagram gridHalf) (mergeDiagram (shiftGrid 0 gridHalf)) = 0 := by
  refine ⟨shiftGrid_zero gridHalf, ?_⟩
  simpa using bottleneck_stepMapperDiagram_shiftGrid_eq_zero_degree ℚ _ gridHalf _ 0 mergeVertex

end Merge

/-! ## A one-member tower over a point -/

section Point

local instance {ι : Type} [LinearOrder ι] (U : ι → Set Unit) :
    LinearOrder (ComponentIndex threeStageMap U) :=
  componentIndexLinearOrder threeStageMap U

/-- The single stage: the full space as the only member. -/
def fullStage (_ : Fin 1) : Unit → Set Unit := fun _ => Set.univ

/-- The refinements of the single full stage. -/
def fullStageRefinement {i j : Fin 1} (_ : i ≤ j) : Refinement (fullStage i) (fullStage j) :=
  Refinement.id _

/-- The grid with the single radius `1`. -/
def oneGrid : Fin 1 ↪o ℝ :=
  OrderEmbedding.ofStrictMono (fun _ => 1) (fun i j h => absurd h (by
    rw [Subsingleton.elim i j]
    exact lt_irrefl _))

/-- The degree-zero step diagram of the empty stage followed by the full stage on the grid `c`. -/
abbrev fullDiagram (c : Fin 1 ↪o ℝ) : Diagram ℝ :=
  stepMapperDiagram ℚ threeStageMap c (padCover fullStage)
    (padRefinement fullStage fullStageRefinement) 0

/-- The step diagrams on the grid `{1}` and on its translate by `1`, the grid `{0}`, are at
bottleneck distance exactly `1`. -/
theorem full_bottleneck_eq :
    shiftGrid 1 oneGrid 0 = 0 ∧
      bottleneck (fullDiagram oneGrid) (fullDiagram (shiftGrid 1 oneGrid)) = ((1 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨by simp [oneGrid], ?_⟩
  exact bottleneck_stepMapperDiagram_shiftGrid_eq_zero_degree ℚ _ oneGrid _ 1
    ⟨(), ZerothHomotopy.mk ⟨(), Set.mem_univ _⟩⟩

end Point

/-! ## The loop -/

section Loop

local instance (q : Fin 2) :
    LinearOrder (ComponentIndex (plHeight C4 h4) (loopCover q)) := by
  classical
  exact linearOrderOfSTO WellOrderingRel

/-- The degree-one step diagram of the empty, three-member and one-member stages of the
4-cycle on the grid `c`. -/
abbrev loopDiagram (c : Fin 2 ↪o ℝ) : Diagram ℝ :=
  stepMapperDiagram ℚ (plHeight C4 h4) c (padCover loopCover)
    (padRefinement loopCover loopRefinement) 1

/-- The degree-one Mapper homology module of the loop step tower on the grid `c`. -/
abbrev loopModule (c : Fin 2 ↪o ℝ) : PModule.{0,0,0} ℚ ℝ :=
  mapperHomologyPModule ℚ (plHeight C4 h4) (stepTower c (padCover loopCover))
    (stepRefinement c _ (padRefinement loopCover loopRefinement)) 1

/-- The degree-one diagram of the loop on the grid `c` is the single bar from `c 0` to `c 1`. -/
theorem loopDiagram_points (c : Fin 2 ↪o ℝ) :
    (loopDiagram c).points = {(c 0, ((c 1 : ℝ) : WithTop ℝ))} := by
  rw [loopDiagram, stepMapperDiagram_pad, loop_mapperBarcode]
  rfl

/-- The degree-one homology of the loop vanishes outside the three-member stage. -/
private theorem isZero_loopModule {c : Fin 2 ↪o ℝ} {t : ℝ} (ht : cellIndex c t ≠ 1) :
    IsZero ((loopModule c).obj t) := by
  change IsZero (simplicialHomology
    (mapper (plHeight C4 h4) (padCover loopCover (cellIndex c t))) ℚ 1)
  generalize cellIndex c t = i at ht ⊢
  match i, ht with
  | 0, _ => exact isZero_simplicialHomology_mapper_of_isEmpty ℚ _ _ 1
  | 1, ht => exact absurd rfl ht
  | 2, _ =>
    exact isZero_simplicialHomology_of_isEmpty_face (K := mapper (plHeight C4 h4) (loopCover 1)) ℚ 1

/-- If the bars of the loop diagram on `c` have length at most `1`, every double-shift
structure map at the parameter `1/2` is zero. -/
private theorem loopModule_structureMap_eq_zero {c : Fin 2 ↪o ℝ} (hc : c 1 ≤ c 0 + 1) {t : ℝ}
    (h : t ≤ t + (((1 / 2 : ℝ≥0) + 1 / 2 : ℝ≥0) : ℝ)) : structureMap (loopModule c) h = 0 := by
  by_cases ht : cellIndex c t = 1
  · refine (isZero_loopModule (t := t + (((1 / 2 : ℝ≥0) + 1 / 2 : ℝ≥0) : ℝ)) ?_).eq_of_tgt _ _
    have h0 := ((cellIndex_eq_succ_iff c 0 t).1 ht).1
    have : cellIndex c (t + (((1 / 2 : ℝ≥0) + 1 / 2 : ℝ≥0) : ℝ)) = Fin.last 2 :=
      cellIndex_of_last_le c _ (by push_cast; linarith [c.monotone (Fin.zero_le (Fin.last 1))])
    rw [this]
    decide
  · exact (isZero_loopModule ht).eq_of_src _ _

/-- The loop modules on the grid `0, 1` and on its translate by `1` are `1/2`-interleaved by the
zero maps. -/
theorem loop_shift_interleaving :
    Nonempty (RealInterleaving (1 / 2) (loopModule grid01) (loopModule (shiftGrid 1 grid01))) :=
  TDA.Mapper.nonempty_realInterleaving_of_structureMap_eq_zero _
    (fun _ h => loopModule_structureMap_eq_zero (by simp [grid01]) h)
    (fun _ h => loopModule_structureMap_eq_zero (by simp [grid01]) h)

/-- The homology map from the three-member stage to the last stage vanishes in degree one. -/
theorem loop_not_survivesToLast :
    ¬ SurvivesToLast ℚ (plHeight C4 h4) 1 (padRefinement loopCover loopRefinement) := fun h =>
  h ((isZero_simplicialHomology_of_isEmpty_face
    (K := mapper (plHeight C4 h4) (loopCover 1)) ℚ 1).eq_of_tgt _ _)

/-- The loop diagrams on the grid `0, 1` and on its translate by `1` are the single bars `(0, 1)`
and `(-1, 0)`; they are at bottleneck distance at most `1/2`, hence less than the shift `1`; and
the survival hypothesis fails. -/
theorem loop_shift_control :
    (loopDiagram grid01).points = {((0 : ℝ), ((1 : ℝ) : WithTop ℝ))} ∧
      (loopDiagram (shiftGrid 1 grid01)).points = {((-1 : ℝ), ((0 : ℝ) : WithTop ℝ))} ∧
      bottleneck (loopDiagram grid01) (loopDiagram (shiftGrid 1 grid01)) ≤
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      bottleneck (loopDiagram grid01) (loopDiagram (shiftGrid 1 grid01)) < ((1 : ℝ≥0) : ℝ≥0∞) ∧
      ¬ SurvivesToLast ℚ (plHeight C4 h4) 1 (padRefinement loopCover loopRefinement) := by
  have hle : bottleneck (loopDiagram grid01) (loopDiagram (shiftGrid 1 grid01)) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    obtain ⟨i⟩ := loop_shift_interleaving
    rw [bottleneck_stepMapperDiagram_eq]
    exact i.distance_le
  refine ⟨?_, ?_, hle, hle.trans_lt ?_, loop_not_survivesToLast⟩
  · rw [loopDiagram_points]
    simp [grid01]
  · rw [loopDiagram_points]
    simp [grid01]
  · rw [ENNReal.coe_lt_coe]
    norm_num

end Loop

/-! ## Infinite distance -/

section Infinite

local instance (i : Fin 1) :
    LinearOrder (ComponentIndex (plHeight edgeGraph h01) (emptyStage i)) :=
  @LinearOrder.lift' _ (Fin 0) _ (fun a => a.1) (fun a => Fin.elim0 a.1)

local instance (q : Fin 2) :
    LinearOrder (ComponentIndex (plHeight edgeGraph h01) (mergeCover q)) := by
  classical
  exact linearOrderOfSTO WellOrderingRel

/-- The empty-grid diagram has no essential bar, the merge diagram has one, and the bottleneck
distance between them is infinite. -/
theorem emptyGrid_merge_bottleneck_eq_top :
    (essentialPart (stepMapperDiagram ℚ (plHeight edgeGraph h01) emptyGrid emptyStage
        emptyStageRefinement 0).points).card = 0 ∧
      (essentialPart (mergeDiagram grid01).points).card = 1 ∧
      bottleneck (stepMapperDiagram ℚ (plHeight edgeGraph h01) emptyGrid emptyStage
        emptyStageRefinement 0) (mergeDiagram grid01) = ⊤ := by
  have h0 : (stepMapperDiagram ℚ (plHeight edgeGraph h01) emptyGrid emptyStage
      emptyStageRefinement 0).points = 0 := (emptyGrid_stepMapperDiagram ℚ _ 0).2.1
  have h1 : essentialPart (mergeDiagram grid01).points = {(0 : ℝ)} := merge_stepMapperDiagram.2.2
  have c0 : (essentialPart (stepMapperDiagram ℚ (plHeight edgeGraph h01) emptyGrid emptyStage
      emptyStageRefinement 0).points).card = 0 := by
    rw [h0]
    rfl
  have c1 : (essentialPart (mergeDiagram grid01).points).card = 1 := by
    rw [h1]
    rfl
  exact ⟨c0, c1, (bottleneck_stepMapperDiagram_eq_top_iff ℚ _ 0 _ _).2 (by rw [c0, c1]; simp)⟩

end Infinite

end

end TDA.Mapper.RefinementHomologyDiagramTightnessExamples
