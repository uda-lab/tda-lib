import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false

/-!
# Threshold edge patterns under independent uniform weights

For a finite index type `E`, `uniformWeightMeasure E` is the law of independent uniform `[0,1]`
weights `(ω e)_{e : E}`, namely the product over `E` of Lebesgue measure restricted to
`Set.Icc 0 1`, on `E → ℝ`. It is a probability measure for every finite `E`, including the empty
type, and it is carried by the cube `[0,1]^E`.

`thresholdEdgePattern ω p` is the finset of coordinates `e` with `ω e ≤ p`. The event
`{ω | thresholdEdgePattern ω p = A}` is measurable, jointly in `(ω, p)`, and for `p ∈ [0,1]` its
probability is `p ^ |A| * (1 - p) ^ (|E| - |A|)`, including the endpoints `p = 0` and `p = 1`.
-/

namespace TDA.Simplicial.Graph

open MeasureTheory

/-- The law of independent uniform `[0,1]` weights indexed by the finite type `E`: the product
over `E` of Lebesgue measure restricted to `Set.Icc 0 1`, on `E → ℝ`. -/
noncomputable def uniformWeightMeasure (E : Type*) [Fintype E] : Measure (E → ℝ) :=
  Measure.pi fun _ : E => (volume : Measure ℝ).restrict (Set.Icc 0 1)

variable {E : Type*} [Fintype E]

/-- `uniformWeightMeasure E` is a probability measure for every finite index type `E`,
including the empty type: each factor, Lebesgue measure restricted to `[0,1]`, has mass `1`. -/
instance uniformWeightMeasure_isProbabilityMeasure :
    IsProbabilityMeasure (uniformWeightMeasure E) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  unfold uniformWeightMeasure
  infer_instance

/-- The mass that `uniformWeightMeasure E` gives to a box `∏ e, s e` is the product over `e` of
the Lebesgue measure of `s e ∩ [0,1]`. -/
theorem uniformWeightMeasure_pi (s : E → Set ℝ) :
    uniformWeightMeasure E (Set.pi Set.univ s) = ∏ e, volume (s e ∩ Set.Icc (0 : ℝ) 1) := by
  unfold uniformWeightMeasure
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun e _ => Measure.restrict_apply' measurableSet_Icc

/-- The cube `[0,1]^E` has mass `1` under `uniformWeightMeasure E`, including for the empty
index type. -/
theorem uniformWeightMeasure_cube :
    uniformWeightMeasure E (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) = 1 := by
  rw [uniformWeightMeasure_pi]
  simp

/-- Almost every weight vector under `uniformWeightMeasure E` has all coordinates in `[0,1]`. -/
theorem ae_uniformWeightMeasure_mem_Icc :
    ∀ᵐ ω ∂uniformWeightMeasure E, ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : MeasurableSet (Set.pi Set.univ fun _ : E => Set.Icc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  filter_upwards [(mem_ae_iff_prob_eq_one hm).2 uniformWeightMeasure_cube] with ω hω e
    using hω e (Set.mem_univ e)

/-- The coordinates whose weight is at most the threshold `p` (the `≤` convention). -/
noncomputable def thresholdEdgePattern (ω : E → ℝ) (p : ℝ) : Finset E :=
  Finset.univ.filter fun e => ω e ≤ p

/-- A coordinate `e` belongs to the threshold pattern of `ω` at `p` exactly when `ω e ≤ p`. -/
@[simp] theorem mem_thresholdEdgePattern (ω : E → ℝ) (p : ℝ) (e : E) :
    e ∈ thresholdEdgePattern ω p ↔ ω e ≤ p := by
  simp [thresholdEdgePattern]

/-- For a fixed finset `A`, the set of pairs `(ω, p)` whose `≤`-threshold pattern is `A` is
measurable in the product `(E → ℝ) × ℝ`. -/
theorem measurableSet_thresholdEdgePattern_prod (A : Finset E) :
    MeasurableSet {z : (E → ℝ) × ℝ | thresholdEdgePattern z.1 z.2 = A} := by
  have hset : {z : (E → ℝ) × ℝ | thresholdEdgePattern z.1 z.2 = A} =
      ⋂ e : E, {z : (E → ℝ) × ℝ | z.1 e ≤ z.2 ↔ e ∈ A} := by
    ext z
    simp [Finset.ext_iff]
  rw [hset]
  refine MeasurableSet.iInter fun e => ?_
  have hle : MeasurableSet {z : (E → ℝ) × ℝ | z.1 e ≤ z.2} :=
    measurableSet_le ((measurable_pi_apply e).comp measurable_fst) measurable_snd
  by_cases he : e ∈ A
  · simpa [he] using hle
  · have hcompl : {z : (E → ℝ) × ℝ | z.1 e ≤ z.2 ↔ e ∈ A} =
        {z : (E → ℝ) × ℝ | z.1 e ≤ z.2}ᶜ := by
      ext z
      simp [he]
    rw [hcompl]
    exact hle.compl

/-- For fixed `A` and `p`, the set of weight vectors whose `≤`-threshold pattern at `p` is `A`
is measurable. -/
theorem measurableSet_thresholdEdgePattern (A : Finset E) (p : ℝ) :
    MeasurableSet {ω : E → ℝ | thresholdEdgePattern ω p = A} :=
  (measurableSet_thresholdEdgePattern_prod A).preimage
    (measurable_id.prodMk (measurable_const (a := p)))

/-- Inside the cube `[0,1]^E`, for `p ∈ [0,1]`, the event `thresholdEdgePattern ω p = A` is
exactly the rectangle whose side is `[0,p]` at the coordinates in `A` and `(p,1]` at the
coordinates outside `A`. -/
theorem thresholdEdgePattern_eq_inter_cube [DecidableEq E] (A : Finset E) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    {ω : E → ℝ | thresholdEdgePattern ω p = A} ∩ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) =
      Set.pi Set.univ fun e => if e ∈ A then Set.Icc 0 p else Set.Ioc p 1 := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
    Finset.ext_iff, mem_thresholdEdgePattern]
  constructor
  · rintro ⟨h1, h2⟩ e
    by_cases he : e ∈ A
    · simp only [he, ite_true, Set.mem_Icc]
      exact ⟨(h2 e).1, (h1 e).2 he⟩
    · simp only [he, ite_false, Set.mem_Ioc]
      exact ⟨not_le.1 fun h => he ((h1 e).1 h), (h2 e).2⟩
  · intro h
    have h' : ∀ e, (ω e ≤ p ↔ e ∈ A) ∧ ω e ∈ Set.Icc (0 : ℝ) 1 := by
      intro e
      have h0 := h e
      by_cases he : e ∈ A
      · simp only [he, ite_true, Set.mem_Icc] at h0
        exact ⟨iff_of_true h0.2 he, h0.1, h0.2.trans hp.2⟩
      · simp only [he, ite_false, Set.mem_Ioc] at h0
        exact ⟨iff_of_false (not_le.2 h0.1) he, hp.1.trans h0.1.le, h0.2⟩
    exact ⟨fun e => (h' e).1, fun e => (h' e).2⟩

/-- For `p ∈ [0,1]` and a finset `A`, the probability under `uniformWeightMeasure E` that the
`≤`-threshold pattern at `p` equals `A` is `p ^ |A| * (1 - p) ^ (|E| - |A|)`, as an extended
nonnegative real. This holds for every finite `E`, including the empty type, and for the endpoints
`p = 0` and `p = 1`. -/
theorem uniformWeightMeasure_thresholdEdgePattern (A : Finset E) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    uniformWeightMeasure E {ω | thresholdEdgePattern ω p = A} =
      ENNReal.ofReal p ^ A.card * ENNReal.ofReal (1 - p) ^ (Fintype.card E - A.card) := by
  classical
  have hnull : uniformWeightMeasure E (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).2
      uniformWeightMeasure_cube
  have hside : ∀ e : E, volume ((if e ∈ A then Set.Icc (0 : ℝ) p else Set.Ioc p 1) ∩
      Set.Icc (0 : ℝ) 1) = if e ∈ A then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
    intro e
    split_ifs
    · rw [Set.inter_eq_left.2 (Set.Icc_subset_Icc_right hp.2)]
      simp
    · rw [Set.inter_eq_left.2 (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hp.1))]
      simp
  rw [← measure_inter_conull hnull, thresholdEdgePattern_eq_inter_cube A hp,
    uniformWeightMeasure_pi, Finset.prod_congr rfl fun e _ => hside e, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  have hA : (Finset.univ.filter fun e => e ∈ A).card = A.card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hAc : (Finset.univ.filter fun e => e ∉ A).card = Fintype.card E - A.card := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  rw [hA, hAc]

/-- The real-valued form of `uniformWeightMeasure_thresholdEdgePattern`: for `p ∈ [0,1]`, the
probability that the `≤`-threshold pattern at `p` equals `A` is `p ^ |A| * (1 - p) ^ (|E| - |A|)`,
including the empty index type and the endpoints. -/
theorem uniformWeightMeasure_real_thresholdEdgePattern (A : Finset E) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (uniformWeightMeasure E).real {ω | thresholdEdgePattern ω p = A} =
      p ^ A.card * (1 - p) ^ (Fintype.card E - A.card) := by
  rw [measureReal_def, uniformWeightMeasure_thresholdEdgePattern A hp, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp.2)]

end TDA.Simplicial.Graph
