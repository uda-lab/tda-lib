import TDA.Persistence.DecoratedOccurrenceMatchingDatum
import TDA.Persistence.RealInterleavingDistance
import TDA.Persistence.IntervalMatchingSums

/-!
# Interleavings and distance bounds from left-bounded decorated diagrams

An occurrence matching of cost strictly below a finite radius gives an interleaving
of the original left-bounded pointwise finite-dimensional modules. Taking the infimum
over all occurrence matchings bounds their interleaving distance by the diagram bottleneck.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence

open RealIntervalDecomposition
open scoped NNReal ENNReal

/-- An occurrence matching of cost strictly below `ε` between the canonical decorated
diagrams of left-bounded pointwise finite-dimensional real modules gives an `ε`-interleaving
of those modules. -/
noncomputable def realInterleaving_of_occurrenceMatching
    {k : Type u} [Field k] (M N : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] [∀ t, FiniteDimensional k (N.obj t)]
    (hLM : M.IsLeftBounded) (hLN : N.IsLeftBounded) (ε : ℝ≥0)
    (μ : OccurrenceMatching
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finiteOccurrences
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional N (fun _ => inferInstance))).finiteOccurrences
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).essentialOccurrences
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional N (fun _ => inferInstance))).essentialOccurrences)
    (hcost : LocallyFiniteDecoratedDiagram.matchingCost μ < (ε : ℝ≥0∞)) :
    RealInterleaving ε M N := by
  let hdata := matchingDatum_of_occurrenceMatching M N hLM hLN ε μ hcost
  let i := IntervalMatching.realInterleaving_of_matchingDatum (k := k) ε
    (fun j => scalarSupport_ordConnected M j)
    (fun j => scalarSupport_ordConnected N j) hdata
  simpa only [scalarFamily, cutIntervalModule, scalarSupport] using
    i.congr (scalarIso M) (scalarIso N)

/-- The interleaving distance of left-bounded pointwise finite-dimensional real modules
is at most the bottleneck distance of their canonical decorated diagrams. -/
theorem realInterleavingDistance_le_bottleneck_of_leftBounded_pfd
    {k : Type u} [Field k] (M N : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] [∀ t, FiniteDimensional k (N.obj t)]
    (hLM : M.IsLeftBounded) (hLN : N.IsLeftBounded) :
    realInterleavingDistance M N ≤
      LocallyFiniteDecoratedDiagram.bottleneck
        (LocallyFiniteDecoratedDiagram.ofQModule
          (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)))
        (LocallyFiniteDecoratedDiagram.ofQModule
          (PModule.qTame_of_finiteDimensional N (fun _ => inferInstance))) := by
  change realInterleavingDistance M N ≤
    ⨅ μ : OccurrenceMatching
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finiteOccurrences
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional N (fun _ => inferInstance))).finiteOccurrences
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).essentialOccurrences
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional N (fun _ => inferInstance))).essentialOccurrences,
      LocallyFiniteDecoratedDiagram.matchingCost μ
  apply le_iInf
  intro μ
  let c := LocallyFiniteDecoratedDiagram.matchingCost μ
  by_cases htop : c = ⊤
  · simp [c, htop]
  · apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ hcTop
    have hcNe : c ≠ ⊤ := ne_of_lt hcTop
    have hcost : c < ((c.toNNReal + δ : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hcNe, ENNReal.coe_add]
      exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ hδ)
    have hdist :=
      (realInterleaving_of_occurrenceMatching M N hLM hLN (c.toNNReal + δ) μ hcost).distance_le
    calc
      realInterleavingDistance M N ≤ (c.toNNReal + δ : ℝ≥0∞) := hdist
      _ = c + δ := by
        have hc : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hcNe
        rw [hc]

end TDA.Persistence
