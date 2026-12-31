import TDA.Persistence.CechStability
import TDA.Persistence.CechHausdorff
import TDA.Persistence.CechSamplingMeasure
import TDA.Persistence.SublevelDiagramMonotone
import TDA.Simplicial.H0Augmentation
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Client examples for finite Čech diagrams

These examples use public library and Mathlib modules.

* Noise: a labelled cloud on `Fin m` whose points move by at most `ε`, the threshold form, the
  event inclusion for an outcome-dependent cloud and the tail transfer by measure monotonicity.
* Resampling: two samples of different sizes compared through the Hausdorff distance of their
  ranges, and the threshold form.
* Finite subsets of a space with no order, with a classically chosen label order; the diagram
  does not depend on that choice.
* Labels lifted to the coefficient field's universe with `ULift`.
* The Borel law of a two-point sample that is coincident or separated according to a fair coin.
-/

universe u w

namespace TDA.Persistence.CechClientExamples

set_option linter.unusedVariables false in
/-- Moving every point of a cloud by at most `ε` moves its Čech diagrams by at most `ε`. -/
theorem noise_bottleneck_le {Z : Type w} [PseudoMetricSpace Z] {m : ℕ} (k : Type) [Field k]
    (p q : Fin m → Z) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, dist (p i) (q i) ≤ ε) (n : ℕ) :
    TDA.Persistence.bottleneck
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter p) n)
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter q) n) ≤ ENNReal.ofReal ε :=
  TDA.Persistence.Cech.bottleneck_dgm_le_of_dist_le k p q h n

/-- The threshold form, for every real `ε`. -/
theorem exists_moved_of_lt_bottleneck {Z : Type w} [PseudoMetricSpace Z] {m : ℕ}
    (k : Type) [Field k] (p q : Fin m → Z) {ε : ℝ} (n : ℕ)
    (h : ENNReal.ofReal ε <
      TDA.Persistence.bottleneck
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter p) n)
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter q) n)) :
    ∃ i, ε < dist (p i) (q i) :=
  TDA.Persistence.Cech.exists_lt_dist_of_ofReal_lt_bottleneck_dgm k p q n h

/-- The diagram error event of an outcome-dependent cloud lies inside the event that some
point is far from its target. No measurability is used. -/
theorem diagramErrorEvent_subset {Ω : Type*} {Z : Type w} [PseudoMetricSpace Z] {m : ℕ}
    (k : Type) [Field k] (p : Ω → Fin m → Z) (q : Fin m → Z) (ε : ℝ) (n : ℕ) :
    {ω | ENNReal.ofReal ε <
        TDA.Persistence.bottleneck
          (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter (p ω)) n)
          (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter q) n)} ⊆
      {ω | ∃ i, ε < dist (p ω i) (q i)} :=
  fun _ h => TDA.Persistence.Cech.exists_lt_dist_of_ofReal_lt_bottleneck_dgm k _ q n h

/-- A tail estimate for the point error transfers to the diagrams, for any measure. -/
theorem measure_diagramErrorEvent_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {Z : Type w} [PseudoMetricSpace Z] {m : ℕ}
    (k : Type) [Field k] (p : Ω → Fin m → Z) (q : Fin m → Z) (ε : ℝ) (n : ℕ) {δ : ENNReal}
    (h : μ {ω | ∃ i, ε < dist (p ω i) (q i)} ≤ δ) :
    μ {ω | ENNReal.ofReal ε <
        TDA.Persistence.bottleneck
          (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter (p ω)) n)
          (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter q) n)} ≤ δ :=
  (MeasureTheory.measure_mono (diagramErrorEvent_subset k p q ε n)).trans h

/-- Two samples of different sizes: the diagrams differ by at most the Hausdorff distance of
the two ranges. -/
theorem resample_bottleneck_le {Z : Type w} [MetricSpace Z] {m l : ℕ} [NeZero m] [NeZero l]
    (k : Type) [Field k] (p : Fin m → Z) (q : Fin l → Z) (n : ℕ) :
    TDA.Persistence.bottleneck
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter p) n)
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter q) n) ≤
      ENNReal.ofReal (Metric.hausdorffDist (Set.range p) (Set.range q)) :=
  TDA.Persistence.Cech.bottleneck_dgm_le_hausdorffDist k p q n

private def firstCloud (i : Fin 2) : ℝ := i

private def shiftedCloud (i : Fin 2) : ℝ := (i : ℝ) + 3

/-- The direct Hausdorff theorem on two named two-point clouds in the real line. -/
example :
    TDA.Persistence.bottleneck
        (TDA.Persistence.dgm (ZMod 2)
          (TDA.Filtration.Cech.filter firstCloud) 0)
        (TDA.Persistence.dgm (ZMod 2)
          (TDA.Filtration.Cech.filter shiftedCloud) 0) ≤
      ENNReal.ofReal (Metric.hausdorffDist
        (Set.range firstCloud) (Set.range shiftedCloud)) := by
  exact TDA.Persistence.Cech.bottleneck_dgm_le_hausdorffDist (ZMod 2)
    firstCloud shiftedCloud 0

/-- The threshold form of the resampling bound, for every real `ε`. -/
theorem lt_hausdorffDist_of_lt_bottleneck {Z : Type w} [MetricSpace Z] {m l : ℕ}
    [NeZero m] [NeZero l] (k : Type) [Field k] (p : Fin m → Z) (q : Fin l → Z) {ε : ℝ} (n : ℕ)
    (h : ENNReal.ofReal ε <
      TDA.Persistence.bottleneck
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter p) n)
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter q) n)) :
    ε < Metric.hausdorffDist (Set.range p) (Set.range q) :=
  TDA.Persistence.Cech.lt_hausdorffDist_of_ofReal_lt_bottleneck_dgm k p q n h

/-- Finite nonempty subsets of a space that carries no order, labelled by themselves with a
classically chosen order. -/
theorem finset_bottleneck_le_hausdorffDist {Z : Type} [MetricSpace Z] (k : Type) [Field k]
    (P Q : Finset Z) (hP : P.Nonempty) (hQ : Q.Nonempty) (n : ℕ) :
    letI : LinearOrder P := IsWellOrder.linearOrder WellOrderingRel
    letI : LinearOrder Q := IsWellOrder.linearOrder WellOrderingRel
    TDA.Persistence.bottleneck
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter (fun x : P => (x : Z))) n)
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter (fun x : Q => (x : Z))) n) ≤
      ENNReal.ofReal (Metric.hausdorffDist (P : Set Z) (Q : Set Z)) := by
  let _ : LinearOrder P := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder Q := IsWellOrder.linearOrder WellOrderingRel
  have := hP.to_subtype
  have := hQ.to_subtype
  simpa using TDA.Persistence.Cech.bottleneck_dgm_le_hausdorffDist k
    (fun x : P => (x : Z)) (fun x : Q => (x : Z)) n

/-- The diagram of a finite subset does not depend on the order chosen for its labels. -/
theorem finset_dgm_eq_of_linearOrder {Z : Type} [MetricSpace Z] (k : Type) [Field k]
    (P : Finset Z) (o₁ o₂ : LinearOrder P) (n : ℕ) :
    (letI := o₁; TDA.Persistence.dgm k (TDA.Filtration.Cech.filter (fun x : P => (x : Z))) n) =
      (letI := o₂;
        TDA.Persistence.dgm k (TDA.Filtration.Cech.filter (fun x : P => (x : Z))) n) :=
  TDA.Persistence.Cech.dgm_eq_of_linearOrder o₁ o₂ k _ n

/-- Reversing the labels of a cloud on `Fin m` does not change its diagrams. -/
theorem dgm_comp_rev {Z : Type w} [MetricSpace Z] {m : ℕ} (k : Type) [Field k]
    (p : Fin m → Z) (n : ℕ) :
    TDA.Persistence.dgm k (TDA.Filtration.Cech.filter (p ∘ Fin.revPerm)) n =
      TDA.Persistence.dgm k (TDA.Filtration.Cech.filter p) n :=
  TDA.Persistence.Cech.dgm_eq_of_range_eq k _ p (Fin.revPerm.surjective.range_comp p) n

set_option linter.unusedVariables false in
/-- Coefficients in any universe: the labels are lifted to the field's universe. -/
theorem noise_bottleneck_le_ulift {Z : Type w} [PseudoMetricSpace Z] {m : ℕ}
    (k : Type u) [Field k] (p q : ULift.{u} (Fin m) → Z) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, dist (p i) (q i) ≤ ε) (n : ℕ) :
    TDA.Persistence.bottleneck
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter p) n)
        (TDA.Persistence.dgm k (TDA.Filtration.Cech.filter q) n) ≤ ENNReal.ofReal ε :=
  TDA.Persistence.Cech.bottleneck_dgm_le_of_dist_le k p q h n

section SampleLaw

open TDA.Filtration TDA.Simplicial MeasureTheory ProbabilityTheory

example :
    bottleneck (dgm ℚ (Cech.filter (![0, 2] : Fin 2 → ℝ)) 0)
      (dgm ℚ (Cech.filter (![0, 3] : Fin 2 → ℝ)) 0) ≤ ENNReal.ofReal 1 := by
  apply TDA.Persistence.Cech.bottleneck_dgm_le_of_dist_le
  intro i
  fin_cases i <;> norm_num [Real.dist_eq]

example (p q : Fin 0 → ℝ) (n : ℕ) :
    bottleneck (dgm ℚ (Cech.filter p) n) (dgm ℚ (Cech.filter q) n) = 0 := by
  apply le_antisymm _ zero_le
  simpa only [ENNReal.ofReal_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] using
    TDA.Persistence.Cech.bottleneck_dgm_le_of_dist_le ℚ p q (ε := -1) (fun i => Fin.elim0 i) n

/-- A real Hausdorff tail bound gives bottleneck confidence for the Borel diagram of the sample. -/
example {Ω : Type*} [MeasurableSpace Ω] {m l : ℕ} [NeZero m] [NeZero l]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → Fin m → ℝ)
    (hP : ∀ i, Measurable (fun ω => P ω i)) (q : Fin l → ℝ) (n : ℕ)
    (r : ℝ) (δ : ENNReal)
    (htail : μ {ω | r < Metric.hausdorffDist (Set.range (P ω)) (Set.range q)} ≤ δ) :
    let E := {ω | ENNReal.ofReal r <
      bottleneck (TDA.Persistence.Cech.diagram ℚ (P ω) n)
        (TDA.Persistence.Cech.diagram ℚ q n)}
    MeasurableSet E ∧ 1 - δ ≤ μ Eᶜ := by
  let D := TDA.Persistence.Cech.diagram ℚ q n
  intro E
  have hE : MeasurableSet E :=
    (TDA.Persistence.Cech.measurableSet_bottleneck_sampleDiagram_gt
      ℚ n D (ENNReal.ofReal r)).preimage (Measurable.of_eval hP)
  have hsub : E ⊆ {ω | r < Metric.hausdorffDist (Set.range (P ω)) (Set.range q)} := by
    intro ω hω
    change ENNReal.ofReal r < bottleneck (TDA.Persistence.Cech.diagram ℚ (P ω) n) D at hω
    dsimp only [D] at hω
    rw [TDA.Persistence.Cech.diagram_eq_dgm, TDA.Persistence.Cech.diagram_eq_dgm] at hω
    exact lt_hausdorffDist_of_lt_bottleneck ℚ (P ω) q n hω
  refine ⟨hE, ?_⟩
  rw [measure_compl hE (measure_ne_top μ E), measure_univ]
  exact tsub_le_tsub_left ((measure_mono hsub).trans htail) _

private theorem rank_zero_sublevel_eq_diagram_count (p : Fin 2 → ℝ) :
    Module.finrank ℚ (simplicialHomology ((Cech.filter p).sublevel 0) ℚ 0) =
      (TDA.Persistence.Cech.diagram ℚ p 0).points.countP
        (fun x => x.1 ≤ 0 ∧ (0 : WithTop ℝ) < x.2) := by
  rw [TDA.Persistence.Cech.diagram_eq_dgm]
  exact finrank_sublevelHomology_eq_countP ℚ (Cech.filter p) 0 0

private theorem diagram_const_ne_separated :
    TDA.Persistence.Cech.diagram ℚ (fun _ : Fin 2 => (0 : ℝ)) 0 ≠
      TDA.Persistence.Cech.diagram ℚ (![0, 2] : Fin 2 → ℝ) 0 := by
  let p : Fin 2 → ℝ := ![0, 2]
  have hc : (Cech.filter (fun _ : Fin 2 => (0 : ℝ))).sublevel 0 = ⊤ := by
    rw [Cech.sublevel_eq_complex]
    apply top_unique
    intro s hs
    exact (Cech.mem_complex_iff _ _ _).2 ⟨hs, 0, by simp⟩
  have he : IsEmpty (Face (Cech.complex p 0) 1) := by
    refine ⟨fun s => ?_⟩
    have hs : s.val = Finset.univ :=
      s.val.eq_univ_of_card (by simpa using s.property.2)
    have hdist := Cech.dist_le_two_mul_of_mem_complex p s.property.1
      (v := 0) (w := 1) (by simp [hs]) (by simp [hs])
    norm_num [p, Real.dist_eq] at hdist
  let vertex (i : Fin 2) : Face (Cech.complex p 0) 0 :=
    ⟨{i}, (Cech.singleton_mem_complex_iff p 0 i).2 le_rfl, by simp⟩
  have hv : Function.Bijective vertex := by
    constructor
    · intro i j h
      simpa [vertex] using congrArg Subtype.val h
    · intro s
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property.2
      exact ⟨i, Subtype.ext hi.symm⟩
  let e := Equiv.ofBijective vertex hv
  let faceFintype := Fintype.ofEquiv (Fin 2) e
  have hp : Module.finrank ℚ (simplicialHomology ((Cech.filter p).sublevel 0) ℚ 0) = 2 := by
    rw [Cech.sublevel_eq_complex, finrank_zeroHomology_of_no_edges (Cech.complex p 0) ℚ]
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin 2)
  intro h
  have hr := rank_zero_sublevel_eq_diagram_count (fun _ => 0)
  rw [hc, finrank_simplicialHomology_top_zero, h, ← rank_zero_sublevel_eq_diagram_count, hp] at hr
  omega

/-- A fair coin chooses between the labelled samples `(0, 0)` and `(0, 2)`.
Their degree-zero Čech diagrams are distinct, and the pushforward probability law
is the fair Bernoulli measure on those two diagrams. -/
theorem fairCoin_sampleDiagram_law :
    let sample : Bool → Fin 2 → ℝ := fun b => if b then ![0, 2] else fun _ => 0
    let draw : Bool → Diagram ℝ := fun b => TDA.Persistence.Cech.diagram ℚ (sample b) 0
    let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
    let coin : ProbabilityMeasure Bool := ⟨bernoulliMeasure false true half, inferInstance⟩
    draw false ≠ draw true ∧
      (coin.map draw : Measure (Diagram ℝ)) = bernoulliMeasure (draw false) (draw true) half := by
  intro sample draw half coin
  refine ⟨by simpa [draw, sample] using diagram_const_ne_separated, ?_⟩
  have hdraw : Measurable draw :=
    (TDA.Persistence.Cech.measurable_sampleDiagram ℚ 0).comp (measurable_of_finite sample)
  exact map_bernoulliMeasure' false true hdraw half

end SampleLaw

end TDA.Persistence.CechClientExamples
