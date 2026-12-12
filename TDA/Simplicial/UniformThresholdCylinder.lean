import TDA.Simplicial.UniformThresholdPattern
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

/-!
# Cylinder probabilities and expectations of threshold patterns

Throughout, `E` is a finite index type, `uniformWeightMeasure E` is the law of independent uniform
`[0,1]` weights `(ω e)_{e : E}`, and `thresholdEdgePattern ω p` is the finset of coordinates `e`
with `ω e ≤ p`.

Every set of patterns gives a measurable event `{ω | thresholdEdgePattern ω p ∈ s}`, because it is
a finite union of the events `{ω | thresholdEdgePattern ω p = A}`. For `p ∈ [0,1]` and disjoint
finsets `F₁` and `F₀`, the cylinder event "`ω e ≤ p` for every `e ∈ F₁` and `ω e > p` for every
`e ∈ F₀`", with no condition on the remaining coordinates, has probability
`p ^ |F₁| * (1 - p) ^ |F₀|`. This includes the endpoints `p = 0` and `p = 1`, empty `F₁` or `F₀`,
and the empty index type.

Every function of the pattern takes finitely many values on measurable events, so it is
integrable, and its expectation at `p ∈ [0,1]` is the sum over patterns `A` of its value at `A`
times `p ^ |A| * (1 - p) ^ (|E| - |A|)`. Consequently the expectation of the number of indices
`i` in a finite set whose pattern satisfies a predicate `Q i` is the sum of the probabilities of
the events `Q i (thresholdEdgePattern ω p)`.
-/

namespace TDA.Simplicial.Graph

open MeasureTheory

variable {E : Type*} [Fintype E]

/-- For every real threshold `p` and every set `s` of patterns, the event that the `≤`-threshold
pattern at `p` lies in `s` is measurable in `E → ℝ`. -/
theorem measurableSet_thresholdEdgePattern_mem (s : Set (Finset E)) (p : ℝ) :
    MeasurableSet {ω : E → ℝ | thresholdEdgePattern ω p ∈ s} := by
  have h : {ω : E → ℝ | thresholdEdgePattern ω p ∈ s} =
      ⋃ A ∈ s, {ω : E → ℝ | thresholdEdgePattern ω p = A} := by
    ext ω
    simp
  rw [h]
  exact (Set.toFinite s).measurableSet_biUnion fun A _ => measurableSet_thresholdEdgePattern A p

/-- Inside the cube `[0,1]^E`, for `p ∈ [0,1]` and disjoint `F₁`, `F₀`, the cylinder event
"`ω e ≤ p` on `F₁` and `ω e > p` on `F₀`" is the box with side `[0,p]` on `F₁`, `(p,1]` on `F₀`
and `[0,1]` elsewhere. -/
private theorem cylinder_inter_cube [DecidableEq E] {F₁ F₀ : Finset E} (hF : Disjoint F₁ F₀)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    {ω : E → ℝ | F₁ ⊆ thresholdEdgePattern ω p ∧ Disjoint F₀ (thresholdEdgePattern ω p)} ∩
        Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) =
      Set.pi Set.univ fun e =>
        if e ∈ F₁ then Set.Icc 0 p else if e ∈ F₀ then Set.Ioc p 1 else Set.Icc 0 1 := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
    Finset.subset_iff, Finset.disjoint_left, mem_thresholdEdgePattern, not_le]
  constructor
  · rintro ⟨⟨h1, h0⟩, hc⟩ e
    by_cases he1 : e ∈ F₁
    · simpa [he1] using ⟨(hc e).1, h1 he1⟩
    · by_cases he0 : e ∈ F₀
      · simpa [he1, he0] using ⟨h0 he0, (hc e).2⟩
      · simpa [he1, he0] using hc e
  · intro h
    have hc : ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1 := by
      intro e
      have h0 := h e
      by_cases he1 : e ∈ F₁
      · simp only [he1, ite_true, Set.mem_Icc] at h0
        exact ⟨h0.1, h0.2.trans hp.2⟩
      · by_cases he0 : e ∈ F₀
        · simp only [he1, he0, ite_true, ite_false, Set.mem_Ioc] at h0
          exact ⟨hp.1.trans h0.1.le, h0.2⟩
        · simpa [he1, he0] using h0
    refine ⟨⟨fun e he1 => ?_, fun e he0 => ?_⟩, hc⟩
    · have h0 := h e
      simp only [he1, ite_true, Set.mem_Icc] at h0
      exact h0.2
    · have he1 : e ∉ F₁ := fun he1 => Finset.disjoint_left.1 hF he1 he0
      have h0 := h e
      simp only [he1, he0, ite_true, ite_false, Set.mem_Ioc] at h0
      exact h0.1

/-- For `p ∈ [0,1]` and disjoint finsets `F₁`, `F₀`, the probability under
`uniformWeightMeasure E` of the cylinder event "`ω e ≤ p` for every `e ∈ F₁` and `ω e > p` for
every `e ∈ F₀`", with no condition on the other coordinates, is `p ^ |F₁| * (1 - p) ^ |F₀|`, as an
extended nonnegative real. -/
private theorem uniformWeightMeasure_thresholdEdgePattern_cylinder (F₁ F₀ : Finset E)
    (hF : Disjoint F₁ F₀) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    uniformWeightMeasure E
        {ω | F₁ ⊆ thresholdEdgePattern ω p ∧ Disjoint F₀ (thresholdEdgePattern ω p)} =
      ENNReal.ofReal p ^ F₁.card * ENNReal.ofReal (1 - p) ^ F₀.card := by
  classical
  have hnull : uniformWeightMeasure E (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).2
      uniformWeightMeasure_cube
  have hside : ∀ e : E, volume ((if e ∈ F₁ then Set.Icc (0 : ℝ) p
      else if e ∈ F₀ then Set.Ioc p 1 else Set.Icc 0 1) ∩ Set.Icc (0 : ℝ) 1) =
      if e ∈ F₁ then ENNReal.ofReal p else if e ∈ F₀ then ENNReal.ofReal (1 - p) else 1 := by
    intro e
    split_ifs
    · rw [Set.inter_eq_left.2 (Set.Icc_subset_Icc_right hp.2)]
      simp
    · rw [Set.inter_eq_left.2 (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hp.1))]
      simp
    · simp
  rw [← measure_inter_conull hnull, cylinder_inter_cube hF hp, uniformWeightMeasure_pi,
    Finset.prod_congr rfl fun e _ => hside e]
  have hsub : F₁ ∪ F₀ ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub fun e _ he => by
      simp only [Finset.mem_union, not_or] at he
      simp [he.1, he.2],
    Finset.prod_union hF]
  congr 1
  · calc _ = ∏ _e ∈ F₁, ENNReal.ofReal p :=
          Finset.prod_congr rfl fun e he => by simp only [he, ite_true]
      _ = _ := Finset.prod_const _
  · calc _ = ∏ _e ∈ F₀, ENNReal.ofReal (1 - p) :=
          Finset.prod_congr rfl fun e he => by
            simp only [Finset.disjoint_right.1 hF he, he, ite_true, ite_false]
      _ = _ := Finset.prod_const _

/-- For `p ∈ [0,1]` and disjoint finsets `F₁`, `F₀`, the probability under
`uniformWeightMeasure E` that `ω e ≤ p` for every `e ∈ F₁` and `ω e > p` for every `e ∈ F₀`
(equivalently `F₁ ⊆ thresholdEdgePattern ω p` and `F₀` is disjoint from it), with no condition on
the other coordinates, is `p ^ |F₁| * (1 - p) ^ |F₀|`. This holds for every finite `E`, including
the empty type, for empty `F₁` or `F₀`, and for the endpoints `p = 0` and `p = 1`. -/
theorem uniformWeightMeasure_real_thresholdEdgePattern_cylinder (F₁ F₀ : Finset E)
    (hF : Disjoint F₁ F₀) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (uniformWeightMeasure E).real
        {ω | F₁ ⊆ thresholdEdgePattern ω p ∧ Disjoint F₀ (thresholdEdgePattern ω p)} =
      p ^ F₁.card * (1 - p) ^ F₀.card := by
  rw [measureReal_def, uniformWeightMeasure_thresholdEdgePattern_cylinder F₁ F₀ hF hp,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp.2)]

/-- A function of the `≤`-threshold pattern at `p` is the finite sum over patterns `A` of its value
at `A` times the indicator of the event that the pattern equals `A`. -/
private theorem comp_thresholdEdgePattern_eq_sum (c : Finset E → ℝ) (p : ℝ) :
    (fun ω : E → ℝ => c (thresholdEdgePattern ω p)) = fun ω =>
      ∑ A : Finset E, c A * Set.indicator {ω | thresholdEdgePattern ω p = A} 1 ω := by
  classical
  funext ω
  simp [Set.indicator_apply]

/-- For every real `p`, every function `c` of the `≤`-threshold pattern at `p` is integrable under
`uniformWeightMeasure E`: it is a finite sum of constant multiples of indicators of measurable
events. -/
theorem integrable_comp_thresholdEdgePattern (c : Finset E → ℝ) (p : ℝ) :
    Integrable (fun ω : E → ℝ => c (thresholdEdgePattern ω p)) (uniformWeightMeasure E) := by
  rw [comp_thresholdEdgePattern_eq_sum]
  refine integrable_finsetSum _ fun A _ => ?_
  exact ((integrable_const (1 : ℝ)).indicator
    (measurableSet_thresholdEdgePattern A p)).const_mul _

/-- For `p ∈ [0,1]` (endpoints included) and a real function `c` of finsets of `E`, the
expectation of `c (thresholdEdgePattern ω p)` under `uniformWeightMeasure E` is the sum over
finsets `A` of `c A * (p ^ |A| * (1 - p) ^ (|E| - |A|))`. -/
theorem integral_comp_thresholdEdgePattern (c : Finset E → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, c (thresholdEdgePattern ω p) ∂uniformWeightMeasure E =
      ∑ A : Finset E, c A * (p ^ A.card * (1 - p) ^ (Fintype.card E - A.card)) := by
  rw [comp_thresholdEdgePattern_eq_sum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_const_mul, integral_indicator_one (measurableSet_thresholdEdgePattern A p),
      uniformWeightMeasure_real_thresholdEdgePattern A hp]
  · intro A _
    exact ((integrable_const (1 : ℝ)).indicator
      (measurableSet_thresholdEdgePattern A p)).const_mul _

/-- For every real `p`, a finite index set `s` and a decidable predicate `Q i` on patterns, the
expectation under `uniformWeightMeasure E` of the number of indices `i ∈ s` whose `≤`-threshold
pattern at `p` satisfies `Q i` is the sum over `i ∈ s` of the probability of the event
`Q i (thresholdEdgePattern ω p)`. -/
theorem integral_card_filter_thresholdEdgePattern {ι : Type*} (s : Finset ι)
    (Q : ι → Finset E → Prop) [∀ i A, Decidable (Q i A)] (p : ℝ) :
    ∫ ω, ((s.filter fun i => Q i (thresholdEdgePattern ω p)).card : ℝ)
        ∂uniformWeightMeasure E =
      ∑ i ∈ s, (uniformWeightMeasure E).real {ω | Q i (thresholdEdgePattern ω p)} := by
  have hmeas : ∀ i, MeasurableSet {ω : E → ℝ | Q i (thresholdEdgePattern ω p)} := fun i =>
    measurableSet_thresholdEdgePattern_mem {A | Q i A} p
  have hsum : (fun ω : E → ℝ => ((s.filter fun i => Q i (thresholdEdgePattern ω p)).card : ℝ)) =
      fun ω => ∑ i ∈ s, Set.indicator {ω | Q i (thresholdEdgePattern ω p)} 1 ω := by
    funext ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Q i (thresholdEdgePattern ω p) <;> simp [h]
  rw [hsum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hmeas i)
  · intro i _
    exact (integrable_const (1 : ℝ)).indicator (hmeas i)

end TDA.Simplicial.Graph
