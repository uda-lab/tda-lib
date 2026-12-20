import TDA.Persistence.ThresholdMatching.TreeGrowth

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

universe u v

private theorem growRoot_value {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (threshold : Option κ)
    (rights : List (Fin q ⊕ Fin p)) (root : Fin p ⊕ Fin q)
    (matching : MatchingState p q) :
    (growRoot C threshold rights root matching).1.down =
      (growSteps C threshold rights (p + q)
        (initializeGrowthTree C root matching).1).1.down := by
  simp [growRoot, tickM_fst_bind, tickM_fst_pure]

private theorem growRoot_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] {C : CostTable p q κ}
    (threshold : Option κ) (limit : κ) (hperfect : Nonempty (PerfectMatching C limit))
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q)
    (hmatching : MatchingInvariant C
      ((threshold.getD limit : κ) : WithBot κ) matching)
    (hroot : leftMate matching root = none) :
    GrowthOutcomeSpec C ((threshold.getD limit : κ) : WithBot κ)
      threshold (initializeGrowthTree C root matching).1
      (growRoot C threshold (rightVertices p q) root matching).1.down := by
  have hInv := initializeGrowthTree_invariant root matching hmatching hroot
  have hright : rightMaskSet (p := p) (q := q)
      (initializeGrowthTree C root matching).1.reachedRight = ∅ := by
    simp [initializeGrowthTree, rightMaskSet, maskAt, rightIndex_lt]
  have hfuel : p + q +
      (rightMaskSet (p := p) (q := q)
        (initializeGrowthTree C root matching).1.reachedRight).card = p + q := by
    simp [hright]
  have hspec := growSteps_spec threshold limit hperfect (p + q)
    (initializeGrowthTree C root matching).1 hInv hfuel
  simpa [growRoot_value] using hspec

/-- Every listed left vertex has a partner in the matching. -/
def AllMatched {p q : ℕ} (M : MatchingState p q)
    (vertices : List (Fin p ⊕ Fin q)) : Prop :=
  ∀ l, l ∈ vertices → leftMatched M l

/-- Correctness specification for finishing root augmentation or returning a Hall certificate. -/
def GrowthCompletionSpec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] (C : CostTable p q κ)
    (bound : WithBot κ) (threshold : Option κ)
    (processed todo : List (Fin p ⊕ Fin q)) :
    GrowthCompletion p q → Prop
  | .finished M =>
      MatchingInvariant C bound M ∧ AllMatched M (processed ++ todo)
  | .hall M H =>
      MatchingInvariant C bound M ∧ AllMatched M processed ∧
        ∃ t, threshold = some t ∧ HallCertificateValid C t H
  | .stalled _ => False

private theorem augmentAll_cons_value {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (threshold : Option κ)
    (lefts : List (Fin p ⊕ Fin q)) (rights : List (Fin q ⊕ Fin p))
    (root : Fin p ⊕ Fin q) (roots : List (Fin p ⊕ Fin q))
    (matching : MatchingState p q) :
    (augmentAll C threshold lefts rights (root :: roots) matching).1.down =
      match leftMate matching root with
      | some _ => (augmentAll C threshold lefts rights roots matching).1.down
      | none =>
        match (growRoot C threshold rights root matching).1.down with
        | .augmented matching' =>
            (augmentAll C threshold lefts rights roots matching').1.down
        | .hall certificate => .hall matching certificate
        | .stalled matching' => .stalled matching' := by
  cases hpartner : leftMate matching root with
  | none =>
      change (matching.left[leftIndex root]?).getD none = none at hpartner
      cases htree : (growRoot C threshold rights root matching).1.down <;>
        simp [augmentAll, hpartner, htree, readLeftPartner,
          tickM_fst_bind, tickM_fst_pure]
  | some r =>
      change (matching.left[leftIndex root]?).getD none = some r at hpartner
      simp [augmentAll, hpartner, readLeftPartner,
        tickM_fst_bind, tickM_fst_pure]

private theorem GrowthCompletionSpec.dropProcessed {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] {C : CostTable p q κ}
    {bound : WithBot κ} {threshold : Option κ}
    {processed : List (Fin p ⊕ Fin q)} {root : Fin p ⊕ Fin q}
    {roots : List (Fin p ⊕ Fin q)} {outcome : GrowthCompletion p q}
    (h : GrowthCompletionSpec C bound threshold (processed ++ [root]) roots outcome) :
    GrowthCompletionSpec C bound threshold processed (root :: roots) outcome := by
  cases outcome with
  | finished M =>
      rcases h with ⟨hmatching, hmatched⟩
      exact ⟨hmatching, by simpa [List.append_assoc] using hmatched⟩
  | hall M H =>
      rcases h with ⟨hmatching, hmatched, hcertificate⟩
      refine ⟨hmatching, ?_, hcertificate⟩
      intro l hl
      exact hmatched l (List.mem_append.mpr (Or.inl hl))
  | stalled M => exact h.elim

/-- Root augmentation preserves the matching invariant and returns a Hall certificate
when the threshold is infeasible. -/
theorem augmentAll_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] {C : CostTable p q κ}
    (threshold : Option κ) (limit : κ)
    (hperfect : Nonempty (PerfectMatching C limit)) :
    ∀ (todo processed : List (Fin p ⊕ Fin q)) (matching : MatchingState p q),
      MatchingInvariant C ((threshold.getD limit : κ) : WithBot κ) matching →
      AllMatched matching processed →
      GrowthCompletionSpec C ((threshold.getD limit : κ) : WithBot κ)
        threshold processed todo
        (augmentAll C threshold (leftVertices p q) (rightVertices p q)
          todo matching).1.down := by
  classical
  intro todo
  induction todo with
  | nil =>
      intro processed matching hmatching hprocessed
      simp only [augmentAll, tickM_fst_pure, GrowthCompletionSpec]
      exact ⟨hmatching, by simpa using hprocessed⟩
  | cons root roots ih =>
      intro processed matching hmatching hprocessed
      rw [augmentAll_cons_value]
      cases hpartner : leftMate matching root with
      | some r =>
          have hroot : leftMatched matching root := by
            simp [leftMatched, hpartner]
          have hprocessed' : AllMatched matching (processed ++ [root]) := by
            intro x hx
            rcases List.mem_append.mp hx with hmem | hmem
            · exact hprocessed x hmem
            · simp only [List.mem_singleton] at hmem
              subst x
              exact hroot
          have hrec := ih (processed ++ [root]) matching hmatching hprocessed'
          exact GrowthCompletionSpec.dropProcessed hrec
      | none =>
          have hrootFree : leftMate matching root = none := hpartner
          have hgrowth := growRoot_spec threshold limit hperfect root matching
            hmatching hrootFree
          cases hout : (growRoot C threshold (rightVertices p q)
              root matching).1.down with
          | augmented matching' =>
              have haug := hgrowth
              rw [hout] at haug
              rcases haug with ⟨hmatching', hpreserves, _⟩
              have hrootMatched : leftMatched matching' root := by
                have h := hpreserves root
                simpa [leftMatched] using h.mpr (Or.inr rfl)
              have hprocessed' : AllMatched matching' (processed ++ [root]) := by
                intro x hx
                rcases List.mem_append.mp hx with hmem | hmem
                · exact (hpreserves x).mpr (Or.inl (hprocessed x hmem))
                · simp only [List.mem_singleton] at hmem
                  subst x
                  exact hrootMatched
              have hrec := ih (processed ++ [root]) matching'
                hmatching' hprocessed'
              exact GrowthCompletionSpec.dropProcessed hrec
          | hall certificate =>
              have hhall := hgrowth
              rw [hout] at hhall
              rcases hhall with ⟨t, hthreshold, hvalid⟩
              exact ⟨by simpa [hthreshold] using hmatching, hprocessed,
                ⟨t, hthreshold, hvalid⟩⟩
          | stalled matching' =>
              have hstalled := hgrowth
              rw [hout] at hstalled
              exact hstalled.elim

noncomputable def matchingPartner {p q : ℕ}
    (matching : MatchingState p q)
    (hall : ∀ l, leftMate matching l ≠ none)
    (x : Fin p ⊕ Fin q) : Fin q ⊕ Fin p :=
  Classical.choose (show ∃ y, leftMate matching x = some y from by
    cases h : leftMate matching x with
    | none => exact (hall x h).elim
    | some y => exact ⟨y, rfl⟩)

/-- The selected perfect partner is the right vertex stored for each left vertex. -/
theorem matchingPartner_spec {p q : ℕ}
    {matching : MatchingState p q}
    (hall : ∀ l, leftMate matching l ≠ none)
    (x : Fin p ⊕ Fin q) :
    leftMate matching x = some (matchingPartner matching hall x) :=
  Classical.choose_spec (show ∃ y, leftMate matching x = some y from by
    cases h : leftMate matching x with
    | none => exact (hall x h).elim
    | some y => exact ⟨y, rfl⟩)

noncomputable def MatchingInvariant.toPerfect {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {t : κ}
    {matching : MatchingState p q}
    (hinvariant : MatchingInvariant C (t : WithBot κ) matching)
    (hall : ∀ l, leftMate matching l ≠ none) : PerfectMatching C t := by
  classical
  let partner : (Fin p ⊕ Fin q) → (Fin q ⊕ Fin p) :=
    matchingPartner matching hall
  have hpartner (x : Fin p ⊕ Fin q) :
      leftMate matching x = some (partner x) := matchingPartner_spec hall x
  have hinjective : Function.Injective partner := by
    intro x y hxy
    have hx := (hinvariant.2.2.1 x (partner x)).mp (hpartner x)
    have hy := (hinvariant.2.2.1 y (partner y)).mp (hpartner y)
    have hsame : some x = some y := by
      calc
        some x = rightMate matching (partner x) := hx.symm
        _ = rightMate matching (partner y) := by rw [hxy]
        _ = some y := hy
    exact Option.some.inj hsame
  have hcard : Fintype.card (Fin p ⊕ Fin q) =
      Fintype.card (Fin q ⊕ Fin p) := by simp [Nat.add_comm]
  have hbijective : Function.Bijective partner :=
    (Fintype.bijective_iff_injective_and_card partner).2 ⟨hinjective, hcard⟩
  refine ⟨Equiv.ofBijective partner hbijective, ?_⟩
  intro x
  rcases hinvariant.2.2.2 x (partner x) (hpartner x) with ⟨cost, hcost, hle⟩
  exact (edgeAt_iff_edgeCostSpec C t x (partner x)).2 ⟨cost, hcost, hle⟩

/-- Unrestricted root augmentation returns a full matching under a feasible threshold. -/
theorem augmentAll_full_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] {C : CostTable p q κ} (limit : κ)
    (hperfect : Nonempty (PerfectMatching C limit)) :
    ∃ matching,
      (augmentAll C none (leftVertices p q) (rightVertices p q)
        (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down =
          .finished matching ∧
      MatchingInvariant C (limit : WithBot κ) matching ∧
      ∀ l, leftMate matching l ≠ none := by
  have hspec := augmentAll_spec (C := C) none limit hperfect
    (leftVertices p q) [] (emptyMatching (p := p) (q := q))
    (emptyMatching_invariant C (limit : WithBot κ)) (by simp [AllMatched])
  cases hrun : (augmentAll C none (leftVertices p q) (rightVertices p q)
      (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down with
  | finished matching =>
      have hfinished : MatchingInvariant C (limit : WithBot κ) matching ∧
          AllMatched matching (leftVertices p q) := by
        simpa [hrun, GrowthCompletionSpec] using hspec
      refine ⟨matching, rfl, hfinished.1, ?_⟩
      intro l
      exact hfinished.2 l (leftVertices_complete l)
  | hall matching certificate =>
      have hfalse : False := by simpa [hrun, GrowthCompletionSpec] using hspec
      exact hfalse.elim
  | stalled matching =>
      have hfalse : False := by simpa [hrun, GrowthCompletionSpec] using hspec
      exact hfalse.elim

private theorem matchingValueLoop_fst {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (matching : MatchingState p q)
    (vertices : List (Fin p ⊕ Fin q)) (current : Option κ) :
    (matchingValueLoop C matching vertices current).1 =
      matchingValueFold C matching vertices current := by
  induction vertices generalizing current with
  | nil => simp [matchingValueLoop, matchingValueFold]
  | cons l rest ih =>
      cases hpartner : (matching.left[leftIndex l]?).getD none with
      | none =>
          cases current <;>
            simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
              leftMate, hpartner, ih, mergeValue]
      | some r =>
          cases hcost : (readEdgeCost C l r).1 with
          | none =>
              cases current <;>
                simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                  leftMate, hpartner, hcost, ih, mergeValue]
          | some cost =>
              cases cost with
              | bot =>
                  cases current <;>
                    simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                      leftMate, hpartner, hcost, ih, mergeValue]
              | coe cost =>
                  cases current with
                  | none =>
                      simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                        leftMate, hpartner, hcost, ih, mergeValue]
                  | some old =>
                      by_cases hlt : old < cost
                      · simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                          leftMate, hpartner, hcost, hlt, ih, mergeValue]
                      · simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                          leftMate, hpartner, hcost, hlt, ih, mergeValue]

private theorem mergeValue_left_bound {κ : Type u} [LinearOrder κ]
    {current next : Option κ} {cost : κ} (hcurrent : current = some cost) :
    ∃ value, mergeValue current next = some value ∧ cost ≤ value := by
  rw [hcurrent]
  cases next with
  | none => exact ⟨cost, by simp [mergeValue], le_rfl⟩
  | some nextCost =>
      by_cases hlt : cost < nextCost
      · exact ⟨nextCost, by simp [mergeValue, hlt], le_of_lt hlt⟩
      · exact ⟨cost, by simp [mergeValue, hlt], le_rfl⟩

private theorem mergeValue_right_bound {κ : Type u} [LinearOrder κ]
    {current next : Option κ} {cost : κ} (hnext : next = some cost) :
    ∃ value, mergeValue current next = some value ∧ cost ≤ value := by
  rw [hnext]
  cases current with
  | none => exact ⟨cost, by simp [mergeValue], le_rfl⟩
  | some old =>
      by_cases hlt : old < cost
      · exact ⟨cost, by simp [mergeValue, hlt], le_rfl⟩
      · exact ⟨old, by simp [mergeValue, hlt], le_of_not_gt hlt⟩

private theorem mergeValue_source {κ : Type u} [LinearOrder κ]
    {current next : Option κ} {value : κ}
    (h : mergeValue current next = some value) :
    current = some value ∨ next = some value := by
  cases current with
  | none =>
      cases next with
      | none => simp [mergeValue] at h
      | some nextCost =>
          simp only [mergeValue] at h
          have hv := Option.some.inj h
          subst value
          exact Or.inr rfl
  | some old =>
      cases next with
      | none =>
          simp only [mergeValue] at h
          have hv := Option.some.inj h
          subst value
          exact Or.inl rfl
      | some nextCost =>
          by_cases hlt : old < nextCost
          · simp only [mergeValue, if_pos hlt] at h
            have hv := Option.some.inj h
            subst value
            exact Or.inr rfl
          · simp only [mergeValue, if_neg hlt] at h
            have hv := Option.some.inj h
            subst value
            exact Or.inl rfl

private theorem matchingValueFold_summary {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (matching : MatchingState p q)
    (vertices : List (Fin p ⊕ Fin q)) (current : Option κ) :
    (∀ cost, current = some cost →
      ∃ value, matchingValueFold C matching vertices current = some value ∧
        cost ≤ value) ∧
    (∀ l, l ∈ vertices → ∀ cost, costedEdgeValue C matching l = some cost →
      ∃ value, matchingValueFold C matching vertices current = some value ∧
        cost ≤ value) ∧
    (∀ value, matchingValueFold C matching vertices current = some value →
      current = some value ∨
        ∃ l, l ∈ vertices ∧ costedEdgeValue C matching l = some value) := by
  induction vertices generalizing current with
  | nil =>
      simp only [matchingValueFold]
      refine ⟨?_, ?_, ?_⟩
      · intro cost hcost
        exact ⟨cost, hcost, le_rfl⟩
      · intro l hl cost hcost
        simp at hl
      · intro value hvalue
        exact Or.inl hvalue
  | cons l rest ih =>
      simp only [matchingValueFold]
      have hrec := ih (current :=
        mergeValue current (costedEdgeValue C matching l))
      rcases hrec with ⟨hcurrent, hrest, hsource⟩
      refine ⟨?_, ?_, ?_⟩
      · intro cost hcost
        obtain ⟨middle, hmerge, hle⟩ := mergeValue_left_bound hcost
        obtain ⟨value, hvalue, hmiddle⟩ := hcurrent middle hmerge
        exact ⟨value, hvalue, hle.trans hmiddle⟩
      · intro x hx cost hcost
        rcases List.mem_cons.mp hx with hhead | htail
        · cases hhead
          obtain ⟨middle, hmerge, hle⟩ :=
            mergeValue_right_bound hcost
          obtain ⟨value, hvalue, hmiddle⟩ := hcurrent middle hmerge
          exact ⟨value, hvalue, hle.trans hmiddle⟩
        · exact hrest x htail cost hcost
      · intro value hvalue
        rcases hsource value hvalue with hmerge | ⟨x, hx, hcost⟩
        · rcases mergeValue_source hmerge with hcurrent | hhead
          · exact Or.inl hcurrent
          · exact Or.inr ⟨l, List.mem_cons_self, hhead⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem l hx, hcost⟩

private theorem matchingValue_fst_eq_fold {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ)
    (vertices : List (Fin p ⊕ Fin q)) (matching : MatchingState p q) :
    (matchingValue C vertices matching).1 =
      (matchingValueFold C matching vertices none).getD 0 := by
  simp [matchingValue, matchingValueLoop_fst, tickM_fst_bind, tickM_fst_pure]

private theorem costedEdgeValue_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (matching : MatchingState p q)
    {l : Fin p ⊕ Fin q} {cost : κ}
    (h : costedEdgeValue C matching l = some cost) :
    ∃ r, leftMate matching l = some r ∧
      edgeCostSpec C l r = some (cost : WithBot κ) := by
  unfold costedEdgeValue at h
  cases hpartner : leftMate matching l with
  | none => simp [hpartner] at h
  | some r =>
      simp only [hpartner, readEdgeCost_fst] at h
      cases hcost : edgeCostSpec C l r with
      | none => simp [hcost] at h
      | some value =>
          cases value with
          | bot => simp [hcost] at h
          | coe actual =>
              have hactual : actual = cost := by
                simpa [hcost] using h
              subst cost
              exact ⟨r, rfl, hcost⟩

private theorem costedEdgeValue_mem_thresholdList {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ)
    (matching : MatchingState p q)
    {l : Fin p ⊕ Fin q} {cost : κ}
    (h : costedEdgeValue C matching l = some cost) : cost ∈ C.thresholdList := by
  obtain ⟨r, _, hedge⟩ := costedEdgeValue_spec C matching h
  cases l with
  | inl i =>
      cases r with
      | inl j =>
          have hcost : C.pairCost i j = cost := by
            exact WithBot.coe_injective (Option.some.inj hedge)
          subst cost
          exact CostTable.pairCost_mem_thresholdList C i j
      | inr i' =>
          have hindex : i = i' := by
            by_contra hne
            simp [edgeCostSpec, hne] at hedge
          subst i'
          have hcost : C.leftDeletionCost i = cost := by
            exact WithBot.coe_injective (Option.some.inj (by simpa [edgeCostSpec] using hedge))
          subst cost
          exact CostTable.leftDeletionCost_mem_thresholdList C i
  | inr j =>
      cases r with
      | inl j' =>
          have hindex : j = j' := by
            by_contra hne
            simp [edgeCostSpec, hne] at hedge
          subst j'
          have hcost : C.rightDeletionCost j = cost := by
            exact WithBot.coe_injective (Option.some.inj (by simpa [edgeCostSpec] using hedge))
          subst cost
          exact CostTable.rightDeletionCost_mem_thresholdList C j
      | inr i => simp [edgeCostSpec] at hedge

private theorem mergeValue_le_bound {κ : Type u} [LinearOrder κ]
    {current next : Option κ} {bound : κ}
    (hcurrent : ∀ c, current = some c → c ≤ bound)
    (hnext : ∀ c, next = some c → c ≤ bound)
    {value : κ} (hmerge : mergeValue current next = some value) :
    value ≤ bound := by
  cases hcurrent' : current with
  | none =>
      cases hnext' : next with
      | none => simp [mergeValue, hcurrent', hnext'] at hmerge
      | some c =>
          have hvalue : c = value := by
            simpa [mergeValue, hcurrent', hnext'] using hmerge
          subst value
          exact hnext c hnext'
  | some old =>
      cases hnext' : next with
      | none =>
          have hvalue : old = value := by
            simpa [mergeValue, hcurrent', hnext'] using hmerge
          subst value
          exact hcurrent old hcurrent'
      | some cost =>
          by_cases hlt : old < cost
          · have hvalue : cost = value := by
              simpa [mergeValue, hcurrent', hnext', hlt] using hmerge
            subst value
            exact hnext cost hnext'
          · have hvalue : old = value := by
              simpa [mergeValue, hcurrent', hnext', hlt] using hmerge
            subst value
            exact hcurrent old hcurrent'

private theorem matchingValueFold_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (matching : MatchingState p q)
    (vertices : List (Fin p ⊕ Fin q)) (current : Option κ) (bound : κ)
    (hcurrent : ∀ cost, current = some cost → cost ≤ bound)
    (hedge : ∀ l, l ∈ vertices → ∀ cost,
      costedEdgeValue C matching l = some cost → cost ≤ bound) :
    ∀ value, matchingValueFold C matching vertices current = some value →
      value ≤ bound := by
  induction vertices generalizing current with
  | nil =>
      intro value hvalue
      simpa [matchingValueFold] using hcurrent value hvalue
  | cons l rest ih =>
      intro value hvalue
      apply ih (current := mergeValue current (costedEdgeValue C matching l))
      · intro cost hcost
        exact mergeValue_le_bound hcurrent
          (hedge l List.mem_cons_self) hcost
      · intro x hx cost hcost
        exact hedge x (List.mem_cons_of_mem l hx) cost hcost
      · simpa [matchingValueFold] using hvalue

private theorem MatchingInvariant.exists_costedEdgeValue {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {matching : MatchingState p q}
    (hinvariant : MatchingInvariant C bound matching)
    (hall : ∀ l, leftMate matching l ≠ none) (hnonempty : p + q ≠ 0) :
    ∃ l cost, l ∈ leftVertices p q ∧
      costedEdgeValue C matching l = some cost := by
  by_cases hp : p = 0
  · have hq : q ≠ 0 := by omega
    let j : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
    let l : Fin p ⊕ Fin q := .inr j
    have hl : l ∈ leftVertices p q := leftVertices_complete l
    cases hmate : leftMate matching l with
    | none => exact (hall l hmate).elim
    | some r =>
        cases r with
        | inl j' =>
            have hvalid := hinvariant.2.2.2 l (.inl j') hmate
            rcases hvalid with ⟨edgeCost, hedge, _⟩
            have hindex : j = j' := by
              by_contra hne
              change (if j = j' then some (C.rightDeletionCost j : WithBot κ)
                else none) = some edgeCost at hedge
              simp [hne] at hedge
            subst j'
            refine ⟨l, C.rightDeletionCost j, hl, ?_⟩
            simp [costedEdgeValue, hmate, readEdgeCost_fst, edgeCostSpec, l]
        | inr i => exact Fin.elim0 (hp ▸ i)
  · have hpPos : 0 < p := Nat.pos_of_ne_zero hp
    let i : Fin p := ⟨0, hpPos⟩
    let l : Fin p ⊕ Fin q := .inl i
    have hl : l ∈ leftVertices p q := leftVertices_complete l
    cases hmate : leftMate matching l with
    | none => exact (hall l hmate).elim
    | some r =>
        cases r with
        | inl j =>
            refine ⟨l, C.pairCost i j, hl, ?_⟩
            simp [costedEdgeValue, hmate, readEdgeCost_fst, edgeCostSpec, l]
        | inr i' =>
            have hvalid := hinvariant.2.2.2 l (.inr i') hmate
            rcases hvalid with ⟨edgeCost, hedge, _⟩
            have hindex : i = i' := by
              by_contra hne
              change (if i = i' then some (C.leftDeletionCost i : WithBot κ)
                else none) = some edgeCost at hedge
              simp [hne] at hedge
            subst i'
            refine ⟨l, C.leftDeletionCost i, hl, ?_⟩
            simp [costedEdgeValue, hmate, readEdgeCost_fst, edgeCostSpec, l]

/-- The maximum cost of a matching that covers every left vertex is bounded by its
invariant's threshold. -/
theorem MatchingInvariant.matchingValue_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {bound : κ}
    {matching : MatchingState p q}
    (hinvariant : MatchingInvariant C (bound : WithBot κ) matching)
    (hall : ∀ l, leftMate matching l ≠ none) (hnonempty : p + q ≠ 0) :
    (matchingValue C (leftVertices p q) matching).1 ≤ bound := by
  obtain ⟨l, cost, hl, hcosted⟩ :=
    MatchingInvariant.exists_costedEdgeValue hinvariant hall hnonempty
  obtain ⟨value, hfold, _⟩ :=
    (matchingValueFold_summary C matching (leftVertices p q) none).2.1
      l hl cost hcosted
  have hedgeBound : ∀ x, x ∈ leftVertices p q → ∀ c,
      costedEdgeValue C matching x = some c → c ≤ bound := by
    intro x hx c hcost
    obtain ⟨r, hleft, hedge⟩ := costedEdgeValue_spec C matching hcost
    obtain ⟨edgeCost, hedge', hle⟩ := hinvariant.2.2.2 x r hleft
    have hsame : edgeCost = (c : WithBot κ) :=
      Option.some.inj (hedge'.symm.trans hedge)
    rw [hsame] at hle
    exact WithBot.coe_le_coe.mp hle
  have hvalueBound := matchingValueFold_le C matching (leftVertices p q)
    none bound (by intro c hc; cases hc) hedgeBound value hfold
  have hvalue : (matchingValue C (leftVertices p q) matching).1 = value := by
    rw [matchingValue_fst_eq_fold, hfold]
    rfl
  rw [hvalue]
  exact hvalueBound

private theorem MatchingInvariant.at_matchingValue {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {limit : κ}
    {matching : MatchingState p q}
    (hinvariant : MatchingInvariant C (limit : WithBot κ) matching)
    :
    MatchingInvariant C ((matchingValue C (leftVertices p q) matching).1 : WithBot κ)
      matching := by
  refine ⟨hinvariant.1, hinvariant.2.1, hinvariant.2.2.1, ?_⟩
  intro l r hleft
  rcases hinvariant.2.2.2 l r hleft with ⟨edgeCost, hedge, _⟩
  cases edgeCost with
  | bot =>
      exact ⟨⊥, hedge, bot_le⟩
  | coe cost =>
      have hcosted : costedEdgeValue C matching l = some cost := by
        unfold costedEdgeValue
        simp only [hleft, readEdgeCost_fst, hedge]
      obtain ⟨value, hfold, hle⟩ :=
        (matchingValueFold_summary C matching (leftVertices p q) none).2.1
          l (leftVertices_complete l) cost hcosted
      have hvalue : (matchingValue C (leftVertices p q) matching).1 = value := by
        rw [matchingValue_fst_eq_fold, hfold]
        rfl
      refine ⟨cost, hedge, ?_⟩
      change (cost : WithBot κ) ≤
        ((matchingValue C (leftVertices p q) matching).1 : WithBot κ)
      rw [hvalue]
      exact WithBot.coe_le_coe.mpr hle

private theorem treeGrowth_full_state {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] [DecidableLE κ] (C : CostTable p q κ) :
    ∃ limit matching,
      C.leastFeasibleThreshold = some limit ∧
      treeGrowth C =
        ({ partner := matching.left,
           value := (matchingValue C (leftVertices p q) matching).1 } :
          TreeGrowthResult p q κ) ∧
      MatchingInvariant C (limit : WithBot κ) matching ∧
      ∀ l, leftMate matching l ≠ none := by
  obtain ⟨limit, hlimit⟩ := C.leastFeasibleThreshold_exists
  rcases C.leastFeasibleThreshold_spec hlimit with ⟨_, hperfect, _⟩
  obtain ⟨matching, hrun, hinvariant, hall⟩ :=
    augmentAll_full_spec limit hperfect
  have hrun' := hrun
  simp only [emptyMatching] at hrun'
  refine ⟨limit, matching, hlimit, ?_, hinvariant, hall⟩
  simp [treeGrowth, treeGrowthCounted, packageOutput,
    emptyMatching, hrun', tickM_fst_bind, tickM_fst_pure] <;> rfl

/-- The returned partner array passes the perfect-matching checker at its reported value. -/
theorem treeGrowth_correct {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] [DecidableLE κ] (C : CostTable p q κ) :
    treeGrowthMatchingCheck C (treeGrowth C).value (treeGrowth C) = true := by
  obtain ⟨_, matching, _, hresult, hinvariant, hall⟩ := treeGrowth_full_state C
  rw [hresult]
  let valueInvariant := hinvariant.at_matchingValue
  let perfect := valueInvariant.toPerfect hall
  have hpartner : ∀ x, leftMate matching x = some (perfect.partner x) := by
    intro x
    change leftMate matching x = some (matchingPartner matching hall x)
    exact matchingPartner_spec hall x
  apply (treeGrowthMatchingCheck_eq_true_iff C _ _).2
  refine ⟨perfect, ?_⟩
  intro x
  simpa [TreeGrowthResult.candidate, leftMate] using hpartner x

/-- The tree-growth value is the least threshold admitting a perfect dummy matching. -/
theorem treeGrowth_value_eq_leastFeasibleThreshold {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) :
    C.leastFeasibleThreshold = some (treeGrowth C).value := by
  classical
  obtain ⟨limit, matching, hlimit, hresult, hinvariant, hall⟩ :=
    treeGrowth_full_state C
  have hvalueDef : (treeGrowth C).value =
      (matchingValue C (leftVertices p q) matching).1 := by
    rw [hresult]
  by_cases hempty : p + q = 0
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    have hvalueZero : (treeGrowth C).value = 0 := by
      rw [hresult, matchingValue_fst_eq_fold]
      subst p
      subst q
      rfl
    have hlist : C.thresholdList = [0] := by
      subst p
      subst q
      rfl
    have hlimitZero : limit = 0 := by
      have hmem := (C.leastFeasibleThreshold_spec hlimit).1
      rw [hlist] at hmem
      simpa using hmem
    rw [hlimit, hvalueZero]
    exact congrArg some hlimitZero
  · have hupper : (treeGrowth C).value ≤ limit := by
      rw [hvalueDef]
      exact hinvariant.matchingValue_le hall hempty
    obtain ⟨l, cost, hl, hcosted⟩ :=
      MatchingInvariant.exists_costedEdgeValue hinvariant hall hempty
    obtain ⟨foldValue, hfold, _⟩ :=
      (matchingValueFold_summary C matching (leftVertices p q) none).2.1
        l hl cost hcosted
    have hvalueFold :
        (matchingValue C (leftVertices p q) matching).1 = foldValue := by
      rw [matchingValue_fst_eq_fold, hfold]
      rfl
    have hfoldCosted :=
      (matchingValueFold_summary C matching (leftVertices p q) none).2.2
        foldValue hfold
    have hfoldMem : foldValue ∈ C.thresholdList := by
      rcases hfoldCosted with hnone | ⟨x, hx, hcost⟩
      · cases hnone
      · exact costedEdgeValue_mem_thresholdList C matching hcost
    have hmemMatching :
        (matchingValue C (leftVertices p q) matching).1 ∈ C.thresholdList := by
      rw [hvalueFold]
      exact hfoldMem
    let valueInvariant := hinvariant.at_matchingValue
    let perfect := valueInvariant.toPerfect hall
    have hperfect :
        Nonempty (PerfectMatching C ((matchingValue C (leftVertices p q) matching).1)) :=
      ⟨perfect⟩
    have hlower : limit ≤ (treeGrowth C).value := by
      rw [hvalueDef]
      exact (C.leastFeasibleThreshold_spec hlimit).2.2 _ hmemMatching hperfect
    have hvalueEq : (treeGrowth C).value = limit := le_antisymm hupper hlower
    rw [hlimit, hvalueEq]

end TDA.Persistence.ThresholdMatching
