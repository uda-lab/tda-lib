import TDA.Persistence.ThresholdMatching.RationalSpecification

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

open TDA.Persistence
open TDA.Persistence.RationalBottleneck
open scoped ENNReal

private def rationalFiniteCoordinates (D : RationalDiagram) :
    Fin D.offDiagonalBars.length → ℝ × ℝ := fun i =>
  ((D.offDiagonalBars.get i).1, (D.offDiagonalBars.get i).2)

private def rationalEssentialCoordinates (D : RationalDiagram) :
    Fin D.essentialBirths.length → ℝ := fun i => D.essentialBirths.get i

private theorem rationalPresentationBottleneck_eq (D E : RationalDiagram) :
    bottleneck D.toRealDiagram E.toRealDiagram =
      presentationBottleneck (rationalFiniteCoordinates D)
        (rationalFiniteCoordinates E) (rationalEssentialCoordinates D)
        (rationalEssentialCoordinates E) := by
  apply bottleneck_eq_presentation
  · rw [Fin.univ_val_map]
    change (Multiset.ofList (List.ofFn
      ((fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) ∘ D.offDiagonalBars.get))) = _
    rw [← List.map_ofFn, List.ofFn_get]
    simp [RationalDiagram.toRealDiagram, finitePart]
  · rw [Fin.univ_val_map]
    change (Multiset.ofList (List.ofFn
      ((fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) ∘ E.offDiagonalBars.get))) = _
    rw [← List.map_ofFn, List.ofFn_get]
    simp [RationalDiagram.toRealDiagram, finitePart]
  · rw [Fin.univ_val_map]
    change (Multiset.ofList (List.ofFn
      ((fun b : ℚ => (b : ℝ)) ∘ D.essentialBirths.get))) = _
    rw [← List.map_ofFn, List.ofFn_get]
    simp [RationalDiagram.toRealDiagram, essentialPart]
  · rw [Fin.univ_val_map]
    change (Multiset.ofList (List.ofFn
      ((fun b : ℚ => (b : ℝ)) ∘ E.essentialBirths.get))) = _
    rw [← List.map_ofFn, List.ofFn_get]
    simp [RationalDiagram.toRealDiagram, essentialPart]

private theorem rationalDeletionCost_cast (D : RationalDiagram)
    (i : Fin D.offDiagonalBars.length) :
    (rationalDeletionCost D i : ℝ) =
      |((D.offDiagonalBars.get i).2 : ℝ) - (D.offDiagonalBars.get i).1| / 2 := by
  simp [rationalDeletionCost]

private theorem rationalPairCost_cast (D E : RationalDiagram)
    (i : Fin D.offDiagonalBars.length) (j : Fin E.offDiagonalBars.length) :
    (((rationalFiniteCostTable D E).pairCost i j : ℚ) : ℝ) =
      max |((D.offDiagonalBars.get i).1 : ℝ) - (E.offDiagonalBars.get j).1|
        |((D.offDiagonalBars.get i).2 : ℝ) - (E.offDiagonalBars.get j).2| := by
  simp [rationalFiniteCostTable]

private theorem rationalEssentialCost_cast (D E : RationalDiagram)
    (i : Fin D.essentialBirths.length) (j : Fin E.essentialBirths.length) :
    (rationalEssentialCost D E i j : ℝ) =
      |(D.essentialBirths.get i : ℝ) - E.essentialBirths.get j| := by
  simp [rationalEssentialCost]

private theorem ofReal_rational_le (a b : ℚ) (h : a ≤ b) :
    ENNReal.ofReal (a : ℝ) ≤ ENNReal.ofReal (b : ℝ) := by
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

private theorem ofReal_rational_le_iff (a b : ℚ) (hb : 0 ≤ b) :
    ENNReal.ofReal (a : ℝ) ≤ ENNReal.ofReal (b : ℝ) ↔ a ≤ b := by
  constructor
  · intro h
    have hr := (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hb)).mp h
    exact_mod_cast hr
  · intro h
    exact ofReal_rational_le a b h

private theorem exactBottleneck_nonneg (D E : RationalDiagram) :
    (0 : WithTop ℚ) ≤ exactBottleneck D E := by
  unfold exactBottleneck
  cases h : (run D E).twiceDistance using WithTop.recTopCoe with
  | top => simp [h]
  | coe n =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe]
      have hN : (0 : ℚ) < (commonDenominator D E : ℚ) := by
        exact_mod_cast commonDenominator_pos D E
      have hden : (0 : ℚ) < 2 * (commonDenominator D E : ℚ) :=
        mul_pos (by norm_num) hN
      exact_mod_cast (div_nonneg (Nat.cast_nonneg n) hden.le)

private theorem presentationCost_le_of_partial (D E : RationalDiagram) {t : ℚ}
    (ht : 0 ≤ t) (M : PartialMatching (rationalFiniteCostTable D E) t)
    (e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length)
    (he : ∀ i, rationalEssentialCost D E i (e i) ≤ t) :
    (let N : OccurrenceMatching (Fin D.offDiagonalBars.length)
        (Fin E.offDiagonalBars.length) (Fin D.essentialBirths.length)
        (Fin E.essentialBirths.length) := ⟨M.pair, M.injective, e⟩
     N.cost (rationalFiniteCoordinates D) (rationalFiniteCoordinates E)
        (rationalEssentialCoordinates D) (rationalEssentialCoordinates E)) ≤
      ENNReal.ofReal (t : ℝ) := by
  classical
  let N : OccurrenceMatching (Fin D.offDiagonalBars.length)
      (Fin E.offDiagonalBars.length) (Fin D.essentialBirths.length)
      (Fin E.essentialBirths.length) := ⟨M.pair, M.injective, e⟩
  change N.cost _ _ _ _ ≤ _
  unfold OccurrenceMatching.cost
  simp only [N]
  apply max_le_iff.mpr
  constructor
  · apply Finset.sup_le
    intro i hi
    cases hp : M.pair i with
    | none =>
        simp only [hp]
        change ENNReal.ofReal
          (|((D.offDiagonalBars.get i).2 : ℝ) - (D.offDiagonalBars.get i).1| / 2) ≤ _
        rw [← rationalDeletionCost_cast D i]
        exact ofReal_rational_le _ _ (M.leftDeletion_le i hp)
    | some j =>
        simp only [hp]
        change ENNReal.ofReal
          (max |((D.offDiagonalBars.get i).1 : ℝ) - (E.offDiagonalBars.get j).1|
            |((D.offDiagonalBars.get i).2 : ℝ) - (E.offDiagonalBars.get j).2|) ≤ _
        rw [← rationalPairCost_cast D E i j]
        exact ofReal_rational_le _ _ (M.pair_le i j hp)
  · apply max_le_iff.mpr
    constructor
    · apply Finset.sup_le
      intro j hj
      by_cases hm : ∃ i, M.pair i = some j
      · simp [hm, ht]
      · simp only [hm, ↓reduceIte]
        change ENNReal.ofReal
          (|((E.offDiagonalBars.get j).2 : ℝ) - (E.offDiagonalBars.get j).1| / 2) ≤ _
        rw [← rationalDeletionCost_cast E j]
        exact ofReal_rational_le _ _ (M.rightDeletion_le j fun i hi => hm ⟨i, hi⟩)
    · apply Finset.sup_le
      intro i hi
      change ENNReal.ofReal
        (|(D.essentialBirths.get i : ℝ) - E.essentialBirths.get (e i)|) ≤ _
      rw [← rationalEssentialCost_cast D E i (e i)]
      exact ofReal_rational_le _ _ (he i)

private noncomputable def partial_of_presentationCost_le (D E : RationalDiagram) {t : ℚ}
    (ht : 0 ≤ t)
    (M : OccurrenceMatching (Fin D.offDiagonalBars.length)
      (Fin E.offDiagonalBars.length) (Fin D.essentialBirths.length)
      (Fin E.essentialBirths.length))
    (hcost : M.cost (rationalFiniteCoordinates D) (rationalFiniteCoordinates E)
      (rationalEssentialCoordinates D) (rationalEssentialCoordinates E) ≤
        ENNReal.ofReal (t : ℝ)) :
    PartialMatching (rationalFiniteCostTable D E) t := by
  classical
  unfold OccurrenceMatching.cost at hcost
  simp only [max_le_iff, Finset.sup_le_iff, Finset.mem_univ, forall_const,
    true_implies] at hcost
  rcases hcost with ⟨hleft, hright, hessential⟩
  refine ⟨M.finite, M.finite_injective, ?_, ?_, ?_⟩
  · intro i j hp
    have hi := hleft i
    rw [hp] at hi
    change ENNReal.ofReal
      (max |((D.offDiagonalBars.get i).1 : ℝ) - (E.offDiagonalBars.get j).1|
        |((D.offDiagonalBars.get i).2 : ℝ) - (E.offDiagonalBars.get j).2|) ≤ _ at hi
    rw [← rationalPairCost_cast D E i j] at hi
    exact (ofReal_rational_le_iff _ _ ht).mp hi
  · intro i hp
    have hi := hleft i
    rw [hp] at hi
    change ENNReal.ofReal
      (|((D.offDiagonalBars.get i).2 : ℝ) - (D.offDiagonalBars.get i).1| / 2) ≤ _ at hi
    rw [← rationalDeletionCost_cast D i] at hi
    exact (ofReal_rational_le_iff _ _ ht).mp hi
  · intro j hmiss
    have hj := hright j
    have hnomatch : ¬ ∃ i, M.finite i = some j := by
      rintro ⟨i, hi⟩
      exact hmiss i hi
    rw [if_neg hnomatch] at hj
    change ENNReal.ofReal
      (|((E.offDiagonalBars.get j).2 : ℝ) - (E.offDiagonalBars.get j).1| / 2) ≤ _ at hj
    rw [← rationalDeletionCost_cast E j] at hj
    exact (ofReal_rational_le_iff _ _ ht).mp hj

theorem feasibleAt_iff_exactBottleneck_le (D E : RationalDiagram) (u : ℚ) :
    feasibleAt D E u ↔ exactBottleneck D E ≤ (u : WithTop ℚ) := by
  constructor
  · rintro ⟨hu, ⟨P⟩, e, he⟩
    let M := P.toPartial
    let N : OccurrenceMatching (Fin D.offDiagonalBars.length)
        (Fin E.offDiagonalBars.length) (Fin D.essentialBirths.length)
        (Fin E.essentialBirths.length) := ⟨M.pair, M.injective, e⟩
    have hcost := presentationCost_le_of_partial D E hu M e he
    have hbp := rationalPresentationBottleneck_eq D E
    have hbottleneck : bottleneck D.toRealDiagram E.toRealDiagram ≤
        ENNReal.ofReal (u : ℝ) := by
      rw [hbp]
      exact (presentationBottleneck_le_cost _ _ _ _ N).trans
        (by simpa [N] using hcost)
    have heq := exactBottleneck_correct D E
    have hEmbed : embedValue (exactBottleneck D E) ≤ ENNReal.ofReal (u : ℝ) := by
      rw [heq]
      exact hbottleneck
    cases hv : exactBottleneck D E using WithTop.recTopCoe with
    | top => simp [embedValue, hv] at hEmbed
    | coe q =>
        have hq : (q : ℚ) ≤ u := by
          have hqEmbed : embedValue (q : WithTop ℚ) ≤ ENNReal.ofReal (u : ℝ) := by
            simpa [embedValue, hv] using hEmbed
          exact (ofReal_rational_le_iff q u hu).mp hqEmbed
        exact_mod_cast hq
  · intro hExact
    have hfinite : exactBottleneck D E ≠ ⊤ := by
      intro htop
      simp [htop] at hExact
    have hlength : D.essentialBirths.length = E.essentialBirths.length := by
      by_contra hneq
      exact hfinite ((exactBottleneck_top_iff D E).2 hneq)
    cases hv : exactBottleneck D E using WithTop.recTopCoe with
    | top => exact (hfinite hv).elim
    | coe q =>
        have hExact' : (q : WithTop ℚ) ≤ (u : WithTop ℚ) := by
          simpa [hv] using hExact
        have hqu : q ≤ u := WithTop.coe_le_coe.mp hExact'
        have hqnonneg : 0 ≤ q := by
          simpa [hv] using exactBottleneck_nonneg D E
        have hunonneg : 0 ≤ u := hqnonneg.trans hqu
        have hEmbed : embedValue (exactBottleneck D E) ≤ ENNReal.ofReal (u : ℝ) := by
          rw [hv, embedValue]
          exact ofReal_rational_le q u hqu
        have hbottleneck : bottleneck D.toRealDiagram E.toRealDiagram ≤
            ENNReal.ofReal (u : ℝ) := by
          rw [← exactBottleneck_correct D E]
          exact hEmbed
        have hbp := rationalPresentationBottleneck_eq D E
        have hpresentation :
            presentationBottleneck (rationalFiniteCoordinates D)
              (rationalFiniteCoordinates E) (rationalEssentialCoordinates D)
              (rationalEssentialCoordinates E) ≤ ENNReal.ofReal (u : ℝ) := by
          rw [← hbp]
          exact hbottleneck
        have hopt : Fintype.card (Fin D.essentialBirths.length) =
            Fintype.card (Fin E.essentialBirths.length) := by
          simp [hlength]
        obtain ⟨N, hcost⟩ :=
          (presentationBottleneck_optimal_iff (rationalFiniteCoordinates D)
            (rationalFiniteCoordinates E) (rationalEssentialCoordinates D)
            (rationalEssentialCoordinates E)).2 hopt
        have hcostle : N.cost (rationalFiniteCoordinates D) (rationalFiniteCoordinates E)
            (rationalEssentialCoordinates D) (rationalEssentialCoordinates E) ≤
              ENNReal.ofReal (u : ℝ) := by
          rw [hcost]
          exact hpresentation
        let M := partial_of_presentationCost_le D E hunonneg N hcostle
        have hperfect : Nonempty (PerfectMatching (rationalFiniteCostTable D E) u) :=
          ⟨M.toPerfect⟩
        have hess : ∀ i, rationalEssentialCost D E i (N.essential i) ≤ u := by
          intro i
          have hi := hcostle
          unfold OccurrenceMatching.cost at hi
          simp only [max_le_iff] at hi
          rcases hi with ⟨_, _, hessSup⟩
          have hsup : essentialPairCost (rationalEssentialCoordinates D i)
              (rationalEssentialCoordinates E (N.essential i)) ≤
                (Finset.univ : Finset (Fin D.essentialBirths.length)).sup
                  (fun k => essentialPairCost (rationalEssentialCoordinates D k)
                    (rationalEssentialCoordinates E (N.essential k))) :=
            Finset.le_sup (s := Finset.univ)
              (f := fun k => essentialPairCost (rationalEssentialCoordinates D k)
                (rationalEssentialCoordinates E (N.essential k)))
              (Finset.mem_univ i)
          have hsup' := hsup
          change ENNReal.ofReal
            (|(D.essentialBirths.get i : ℝ) -
              E.essentialBirths.get (N.essential i)|) ≤ _ at hsup'
          have hi' := le_trans hsup' hessSup
          change ENNReal.ofReal
            (|(D.essentialBirths.get i : ℝ) - E.essentialBirths.get (N.essential i)|) ≤ _ at hi'
          rw [← rationalEssentialCost_cast D E i (N.essential i)] at hi'
          exact (ofReal_rational_le_iff _ _ hunonneg).mp hi'
        exact ⟨hunonneg, hperfect, N.essential, hess⟩

private noncomputable def rationalFeasibleThresholds (D E : RationalDiagram) : List ℚ := by
  classical
  exact (rationalThresholdList D E).filter fun t => decide (feasibleAt D E t)

/-- The least listed threshold feasible for two rational persistence diagrams. -/
noncomputable def leastFeasibleThreshold (D E : RationalDiagram) : WithTop ℚ :=
  match (rationalFeasibleThresholds D E).argmin id with
  | none => ⊤
  | some t => t

theorem leastFeasibleThreshold_spec (D E : RationalDiagram) {t : ℚ}
    (h : leastFeasibleThreshold D E = (t : WithTop ℚ)) :
    t ∈ rationalThresholdList D E ∧ feasibleAt D E t ∧
      ∀ u ∈ rationalThresholdList D E, feasibleAt D E u → t ≤ u := by
  classical
  unfold leastFeasibleThreshold at h
  cases harg : (rationalFeasibleThresholds D E).argmin id with
  | none => simp [harg] at h
  | some v =>
      have hvt : v = t := WithTop.coe_injective (by simpa [harg] using h)
      subst v
      have hmin := (List.argmin_eq_some_iff).mp harg
      rcases List.mem_filter.mp hmin.1 with ⟨ht, hdec⟩
      have hfeasible : feasibleAt D E t := of_decide_eq_true hdec
      refine ⟨ht, hfeasible, ?_⟩
      intro u hu huf
      have hmem : u ∈ rationalFeasibleThresholds D E := by
        unfold rationalFeasibleThresholds
        exact List.mem_filter.mpr ⟨hu, decide_eq_true huf⟩
      exact hmin.2.1 u hmem

/-- A feasible listed threshold ensures the least-threshold value is finite. -/
theorem leastFeasibleThreshold_exists_of_feasible (D E : RationalDiagram)
    (h : ∃ u ∈ rationalThresholdList D E, feasibleAt D E u) :
    ∃ t : ℚ, leastFeasibleThreshold D E = (t : WithTop ℚ) := by
  classical
  rcases h with ⟨u, hu, hfeasible⟩
  have hmem : u ∈ rationalFeasibleThresholds D E := by
    unfold rationalFeasibleThresholds
    exact List.mem_filter.mpr ⟨hu, decide_eq_true hfeasible⟩
  have hargne : (rationalFeasibleThresholds D E).argmin id ≠ none := by
    intro hnone
    have hnil : rationalFeasibleThresholds D E = [] := by
      simpa only [List.argmin_eq_none] using hnone
    exact (List.ne_nil_of_mem hmem) hnil
  cases harg : (rationalFeasibleThresholds D E).argmin id with
  | none => exact (hargne harg).elim
  | some t => exact ⟨t, by simp [leastFeasibleThreshold, harg]⟩

private theorem exists_feasible_threshold_le_exact (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length) :
    ∃ u ∈ rationalThresholdList D E, feasibleAt D E u ∧
      ∃ q : ℚ, exactBottleneck D E = q ∧ u ≤ q := by
  have hnotTop : exactBottleneck D E ≠ ⊤ := by
    intro ht
    exact ((exactBottleneck_top_iff D E).mp ht) hlen
  cases hv : exactBottleneck D E using WithTop.recTopCoe with
  | top => exact (hnotTop hv).elim
  | coe q =>
      have hqnonneg : 0 ≤ q := by
        simpa [hv] using exactBottleneck_nonneg D E
      have hfq : feasibleAt D E q := by
        apply (feasibleAt_iff_exactBottleneck_le D E q).2
        simpa [hv]
      rcases hfq with ⟨hq, ⟨P⟩, e, he⟩
      let M := P.toPartial
      obtain ⟨v, hvlist, hvq, ⟨Mv⟩⟩ :=
        PartialMatching.exists_threshold_below_partial_matching hq M
      let vals := 0 :: v ::
        ((List.finRange D.essentialBirths.length).map fun i =>
          rationalEssentialCost D E i (e i))
      have hargmax : vals.argmax id ≠ none := by
        intro hnone
        have hnil : vals = [] := by
          simpa only [List.argmax_eq_none] using hnone
        simp [vals] at hnil
      cases hmax : vals.argmax id with
      | none => exact (hargmax hmax).elim
      | some u =>
          have hu := (List.argmax_eq_some_iff).mp hmax
          have huMem : u ∈ vals := hu.1
          have huMax : ∀ a ∈ vals, a ≤ u := hu.2.1
          have hzero : 0 ≤ u := huMax 0 (by simp [vals])
          have hvu : v ≤ u := huMax v (by simp [vals])
          have huq : u ≤ q := by
            rcases List.mem_cons.mp huMem with hzero' | hrest
            · subst u
              exact hqnonneg
            · rcases List.mem_cons.mp hrest with hv' | hcost
              · subst u
                exact hvq
              · rcases List.mem_map.mp hcost with ⟨i, _, hi⟩
                rw [← hi]
                exact he i
          have huList : u ∈ rationalThresholdList D E := by
            rcases List.mem_cons.mp huMem with hzero' | hrest
            · subst u
              exact zero_mem_rationalThresholdList D E
            · rcases List.mem_cons.mp hrest with hv' | hcost
              · subst u
                unfold rationalThresholdList
                rw [List.mem_insertionSort]
                exact List.mem_append.mpr (Or.inl hvlist)
              · rcases List.mem_map.mp hcost with ⟨i, _, hi⟩
                rw [← hi]
                exact essentialCost_mem_rationalThresholdList D E i (e i)
          have heU : ∀ i, rationalEssentialCost D E i (e i) ≤ u := by
            intro i
            apply huMax
            simp [vals]
          have hfeasibleU : feasibleAt D E u := by
            exact ⟨hzero, ⟨(Mv.mono hvu).toPerfect⟩, e, heU⟩
          exact ⟨u, huList, hfeasibleU, q, rfl, huq⟩

theorem leastFeasibleThreshold_eq_exactBottleneck (D E : RationalDiagram) :
    leastFeasibleThreshold D E = exactBottleneck D E := by
  classical
  by_cases hlen : D.essentialBirths.length = E.essentialBirths.length
  · obtain ⟨u, huList, hufeasible, q, hq, huq⟩ :=
      exists_feasible_threshold_le_exact D E hlen
    have hargmem : u ∈ rationalFeasibleThresholds D E := by
      unfold rationalFeasibleThresholds
      exact List.mem_filter.mpr ⟨huList, decide_eq_true hufeasible⟩
    have hargne : (rationalFeasibleThresholds D E).argmin id ≠ none := by
      intro hnone
      have hnil : rationalFeasibleThresholds D E = [] := by
        simpa only [List.argmin_eq_none] using hnone
      exact (List.ne_nil_of_mem hargmem) hnil
    cases harg : (rationalFeasibleThresholds D E).argmin id with
    | none => exact (hargne harg).elim
    | some t =>
        have htEq : leastFeasibleThreshold D E = (t : WithTop ℚ) := by
          simp [leastFeasibleThreshold, harg]
        obtain ⟨htList, htfeasible, hleast⟩ := leastFeasibleThreshold_spec D E htEq
        have hExactLe : exactBottleneck D E ≤ (t : WithTop ℚ) :=
          (feasibleAt_iff_exactBottleneck_le D E t).1 htfeasible
        have htq : t ≤ q := hleast u huList hufeasible |>.trans huq
        have hright : (t : WithTop ℚ) ≤ exactBottleneck D E := by
          rw [hq]
          exact_mod_cast htq
        have hEq : exactBottleneck D E = (t : WithTop ℚ) :=
          le_antisymm hExactLe hright
        exact htEq.trans hEq.symm
  · have harg : (rationalFeasibleThresholds D E).argmin id = none := by
      cases hm : (rationalFeasibleThresholds D E).argmin id with
      | none => rfl
      | some t =>
          have hmem := (List.argmin_eq_some_iff.mp hm).1
          rcases List.mem_filter.mp hmem with ⟨_, hdec⟩
          exact (not_feasibleAt_of_unequal_essential_lengths D E t hlen
            (of_decide_eq_true hdec)).elim
    have hexact : exactBottleneck D E = ⊤ :=
      (exactBottleneck_top_iff D E).2 hlen
    simp [leastFeasibleThreshold, harg, hexact]

/-- The least rational threshold is infinite exactly when essential counts differ. -/
theorem leastFeasibleThreshold_eq_top_iff (D E : RationalDiagram) :
    leastFeasibleThreshold D E = ⊤ ↔
      D.essentialBirths.length ≠ E.essentialBirths.length := by
  rw [leastFeasibleThreshold_eq_exactBottleneck]
  exact exactBottleneck_top_iff D E

end TDA.Persistence.ThresholdMatching
