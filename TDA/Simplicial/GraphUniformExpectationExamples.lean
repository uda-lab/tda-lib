import TDA.Simplicial.GraphComponentCountExamples
import Batteries.Classes.RatCast
import Init.Core
import Init.Data.Fin.Basic
import Init.Data.Nat.Basic
import Init.Data.Rat.Basic
import Init.Data.Zero
import Init.Prelude
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Sym.Sym2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Notation
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Result
import TDA.Filtration.GraphEdgeWeight
import TDA.Persistence.SublevelDiagram
import TDA.Persistence.TotalPersistence
import TDA.Simplicial.Bridge
import TDA.Simplicial.GraphComponentCountPolynomial
import TDA.Simplicial.GraphH0
import TDA.Simplicial.GraphKruskal
import TDA.Simplicial.GraphKruskalMST
import TDA.Simplicial.GraphUniformExpectation
import TDA.Simplicial.UniformThresholdPattern

set_option autoImplicit false

namespace TDA.Simplicial.Graph.Examples

open MeasureTheory TDA.Filtration TDA.Persistence

/-- On an empty index type, `uniformWeightMeasure` has total mass one. -/
example {E : Type*} [Fintype E] [IsEmpty E] : uniformWeightMeasure E Set.univ = 1 :=
  measure_univ

/-- On an empty index type, the cube `[0,1]^E` has mass one under `uniformWeightMeasure`. -/
example {E : Type*} [Fintype E] [IsEmpty E] :
    uniformWeightMeasure E (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) = 1 :=
  uniformWeightMeasure_cube

/-- On an empty index type, the empty threshold pattern has probability one at every threshold
`p ∈ [0,1]`, as an extended nonnegative real. -/
example {E : Type*} [Fintype E] [IsEmpty E] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    uniformWeightMeasure E {ω | thresholdEdgePattern ω p = ∅} = 1 := by
  rw [uniformWeightMeasure_thresholdEdgePattern ∅ hp]
  simp

/-- On an empty index type, the empty threshold pattern has probability one at every threshold
`p ∈ [0,1]`, as a real number. -/
example {E : Type*} [Fintype E] [IsEmpty E] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (uniformWeightMeasure E).real {ω | thresholdEdgePattern ω p = ∅} = 1 := by
  rw [uniformWeightMeasure_real_thresholdEdgePattern ∅ hp]
  simp

/-- The complete graph on one vertex has no edges, so its empty threshold edge pattern has
probability one at every threshold `p ∈ [0,1]`. -/
example [Fintype (⊤ : SimpleGraph (Fin 1)).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    uniformWeightMeasure (⊤ : SimpleGraph (Fin 1)).edgeSet
      {ω | thresholdEdgePattern ω p = ∅} = 1 := by
  have hempty : IsEmpty (⊤ : SimpleGraph (Fin 1)).edgeSet := by
    refine ⟨fun e => ?_⟩
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b => exact ((SimpleGraph.mem_edgeSet _).mp he).ne (Subsingleton.elim a b)
  rw [uniformWeightMeasure_thresholdEdgePattern ∅ hp]
  simp

/-- On the complete graph on one vertex, which has no edges, the expected weight of Kruskal's
minimum spanning tree under independent uniform `[0,1]` edge weights is `0`. -/
theorem integral_mst_weight_completeGraph_fin_one
    [Fintype (⊤ : SimpleGraph (Fin 1)).edgeSet] :
    (∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin 1)) ω (kruskalGraph ⊤ ω)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 1)).edgeSet) = 0 := by
  rw [integral_mst_weight_eq_componentCountOracle _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_one]
  norm_num

/-- On the complete graph on two vertices, the expected weight of Kruskal's minimum spanning
tree under independent uniform `[0,1]` edge weights is `1 / 2`. -/
theorem integral_mst_weight_completeGraph_fin_two
    [Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet] :
    (∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin 2)) ω (kruskalGraph ⊤ ω)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet) = 1 / 2 := by
  rw [integral_mst_weight_eq_componentCountOracle _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_two]
  norm_num

/-- On the complete graph on three vertices, the expected weight of Kruskal's minimum
spanning tree under independent uniform `[0,1]` edge weights is `3 / 4`. -/
theorem integral_mst_weight_completeGraph_fin_three
    [Fintype (⊤ : SimpleGraph (Fin 3)).edgeSet] :
    (∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin 3)) ω (kruskalGraph ⊤ ω)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 3)).edgeSet) = 3 / 4 := by
  rw [integral_mst_weight_eq_componentCountOracle _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_three]
  norm_num

/-- On the complete graph on one vertex, the expected sum of the finite degree-zero lifetimes
over a field, under independent uniform `[0,1]` edge weights clamped to `[0,1]`, is `0`. -/
theorem integral_totalPersistence_one_completeGraph_fin_one (k : Type) [Field k]
    [Fintype (⊤ : SimpleGraph (Fin 1)).edgeSet]
    [Fintype (TDA.Simplicial.TotalFace (complex (⊤ : SimpleGraph (Fin 1))))] :
    (∫ ω, Diagram.totalPersistence 1
        (dgm k (edgeSetWeightFilter (⊤ : SimpleGraph (Fin 1)) (clampUnitWeight ω)
          (clampUnitWeight_nonneg ω)) 0)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 1)).edgeSet) = 0 := by
  rw [integral_totalPersistence_one_eq_componentCountOracle k _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_one]
  norm_num

/-- On the complete graph on two vertices, the expected sum of the finite degree-zero
lifetimes over a field, under independent uniform `[0,1]` edge weights clamped to `[0,1]`,
is `1 / 2`. -/
theorem integral_totalPersistence_one_completeGraph_fin_two (k : Type) [Field k]
    [Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet]
    [Fintype (TDA.Simplicial.TotalFace (complex (⊤ : SimpleGraph (Fin 2))))] :
    (∫ ω, Diagram.totalPersistence 1
        (dgm k (edgeSetWeightFilter (⊤ : SimpleGraph (Fin 2)) (clampUnitWeight ω)
          (clampUnitWeight_nonneg ω)) 0)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet) = 1 / 2 := by
  rw [integral_totalPersistence_one_eq_componentCountOracle k _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_two]
  norm_num

/-- On the complete graph on three vertices, the expected sum of the finite degree-zero
lifetimes over a field, under independent uniform `[0,1]` edge weights clamped to `[0,1]`,
is `3 / 4`. -/
theorem integral_totalPersistence_one_completeGraph_fin_three (k : Type) [Field k]
    [Fintype (⊤ : SimpleGraph (Fin 3)).edgeSet]
    [Fintype (TDA.Simplicial.TotalFace (complex (⊤ : SimpleGraph (Fin 3))))] :
    (∫ ω, Diagram.totalPersistence 1
        (dgm k (edgeSetWeightFilter (⊤ : SimpleGraph (Fin 3)) (clampUnitWeight ω)
          (clampUnitWeight_nonneg ω)) 0)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 3)).edgeSet) = 3 / 4 := by
  rw [integral_totalPersistence_one_eq_componentCountOracle k _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_three]
  norm_num

section Connected

universe u

variable {V : Type u} [Fintype V]

example (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.Connected) :
    let _ : Nonempty V := hG.nonempty
    (∫ ω, spanningTreeWeight G ω (kruskalGraph G ω) ∂uniformWeightMeasure G.edgeSet) =
      (componentCountOracle G : ℝ) :=
  integral_mst_weight_eq_componentCountOracle G hG

example [LinearOrder V] (k : Type u) [Field k] (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype (TotalFace (complex G))] (hG : G.Connected) :
    let _ : Nonempty V := hG.nonempty
    (∫ ω, Diagram.totalPersistence 1
        (dgm k (edgeSetWeightFilter G (clampUnitWeight ω) (clampUnitWeight_nonneg ω)) 0)
      ∂uniformWeightMeasure G.edgeSet) = (componentCountOracle G : ℝ) :=
  integral_totalPersistence_one_eq_componentCountOracle k G hG

example (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.Connected) :
    let _ : Nonempty V := hG.nonempty
    (∫ ω, spanningTreeWeight G ω (kruskalGraph G ω) ∂uniformWeightMeasure G.edgeSet) =
      ∫ p : ℝ in 0..1, ∑ A ∈ (Finset.univ : Finset G.edgeSet).powerset,
        (componentCountContribution G A : ℝ) *
          (p ^ A.card * (1 - p) ^ (Nat.card G.edgeSet - A.card)) := by
  dsimp only
  let _ : Nonempty V := hG.nonempty
  rw [integral_mst_weight_eq_integral_thresholdComponentExcess G hG]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [Set.uIcc_of_le zero_le_one] at hp
  rw [integral_thresholdComponentExcess_eq_eval_componentCountPolynomial G hp,
    componentCountPolynomial_eval_of_fintype]

end Connected

example :
    let G : SimpleGraph (Fin 3) := ⊤
    letI : Fintype (TotalFace (complex G)) := Fintype.ofFinite _
    (∫ ω, Diagram.totalPersistence 1
        (dgm ℚ (edgeSetWeightFilter G (clampUnitWeight ω) (clampUnitWeight_nonneg ω)) 0)
      ∂uniformWeightMeasure G.edgeSet) = 3 / 4 :=
  let G : SimpleGraph (Fin 3) := ⊤
  letI : Fintype (TotalFace (complex G)) := Fintype.ofFinite _
  integral_totalPersistence_one_completeGraph_fin_three ℚ

end TDA.Simplicial.Graph.Examples
