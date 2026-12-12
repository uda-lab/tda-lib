import TDA.Simplicial.GraphKruskalMST
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

/-!
# Integral of the threshold component count

For a finite simple graph `G` with real edge weights `w`, `thresholdComponentExcess G w p` is
the number of connected components of the weight-threshold graph (all vertices of `G`, edges
of weight `≤ p`) minus one; it is at most `|V| - 1` and, when the vertex type is nonempty,
nonnegative. For a connected graph whose edge weights all lie in `[0,1]`, its interval integral
over the threshold `p ∈ [0,1]` equals the weight of Kruskal's minimum spanning tree: by the
Kruskal counting theorem the excess at `p` is the number of accepted edges of weight `> p`,
and each strict indicator `p ↦ 1_{p < w e}` integrates to `w e`.
-/

universe u

namespace TDA.Simplicial.Graph

variable {V : Type u}

/-- For `a ∈ [0,1]` (endpoints included), the interval integral over `[0,1]` of the strict
indicator `p ↦ 1_{p < a}` equals `a`. -/
theorem intervalIntegral_zero_one_ite_lt {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∫ p in (0 : ℝ)..1, (if p < a then (1 : ℝ) else 0)) = a := by
  obtain ⟨ha0, ha1⟩ := ha
  have hfun : (fun p : ℝ => if p < a then (1 : ℝ) else 0) =
      (Set.Iio a).indicator (fun _ => (1 : ℝ)) := by
    funext p
    simp [Set.indicator_apply]
  have hset : Set.Ioc (0 : ℝ) 1 ∩ Set.Iio a = Set.Ioo 0 a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h0, _⟩, h1⟩
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, (h1.trans_le ha1).le⟩, h1⟩
  rw [intervalIntegral.integral_of_le zero_le_one, hfun,
    MeasureTheory.setIntegral_indicator measurableSet_Iio, hset]
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  simpa using Real.volume_real_Ioo_of_le ha0

/-- The number of connected components of the threshold graph `weightThresholdGraph G w p`
(all vertices of `G`, edges of weight `≤ p`), minus one, as a real number. -/
noncomputable def thresholdComponentExcess (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (p : ℝ) : ℝ :=
  (Nat.card (weightThresholdGraph G w p).ConnectedComponent : ℝ) - 1

/-- The threshold component excess is nonnegative: a graph on a nonempty finite vertex type
has at least one connected component. -/
theorem thresholdComponentExcess_nonneg [Finite V] [Nonempty V] (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (p : ℝ) : 0 ≤ thresholdComponentExcess G w p := by
  have hpos : 0 < Nat.card (weightThresholdGraph G w p).ConnectedComponent := Nat.card_pos
  rw [thresholdComponentExcess, sub_nonneg]
  exact_mod_cast hpos

/-- The threshold component excess is at most `|V| - 1`: a graph on a finite vertex type has
at most as many connected components as vertices. -/
theorem thresholdComponentExcess_le [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (p : ℝ) : thresholdComponentExcess G w p ≤ (Nat.card V : ℝ) - 1 := by
  have hle : Nat.card (weightThresholdGraph G w p).ConnectedComponent ≤ Nat.card V :=
    Nat.card_le_card_of_surjective (weightThresholdGraph G w p).connectedComponentMk
      fun c => Quot.exists_rep c
  rw [thresholdComponentExcess, sub_le_sub_iff_right]
  exact_mod_cast hle

/-- For a connected finite graph with all edge weights in `[0,1]`, the interval integral over
the threshold `p ∈ [0,1]` of the number of connected components of the threshold graph
(edges of weight `≤ p`) minus one is the weight of Kruskal's minimum spanning tree. Tied
weights and the weights `0` and `1` are allowed. -/
theorem intervalIntegral_thresholdComponentExcess_eq_mst_weight [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (hG : G.Connected)
    (hw : ∀ e, w e ∈ Set.Icc (0 : ℝ) 1) :
    (∫ p in (0 : ℝ)..1, thresholdComponentExcess G w p) =
      spanningTreeWeight G w (kruskalGraph G w) := by
  have hpoint : ∀ p : ℝ, thresholdComponentExcess G w p =
      ∑ e ∈ kruskalAccepted G w, (if p < w e then (1 : ℝ) else 0) := by
    intro p
    rw [thresholdComponentExcess, kruskalThreshold_component_count G w hG p, Finset.sum_boole]
    push_cast
    ring
  have hanti : ∀ a : ℝ, Antitone (fun p : ℝ => if p < a then (1 : ℝ) else 0) := by
    intro a p q hpq
    by_cases hq : q < a
    · simp [hq, hpq.trans_lt hq]
    · simp only [hq, ite_false]
      split_ifs <;> norm_num
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun e _ => (hanti (w e)).intervalIntegrable),
    Finset.sum_congr rfl (fun e _ => intervalIntegral_zero_one_ite_lt (hw e)),
    kruskalGraph_weight_eq_accepted_sum, Finset.sum_eq_multiset_sum]

end TDA.Simplicial.Graph
