import TDA.Persistence.ThresholdMatching.TreeGrowth.Correctness

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

universe u v

/-- A checked reached-set Hall obstruction rules out a perfect matching at that threshold. -/
theorem hallCertificateCheck_sound {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] (C : CostTable p q κ) (t : κ)
    (H : HallCertificate p q) :
    hallCertificateCheck C t H = true → ¬ Nonempty (PerfectMatching C t) := by
  classical
  intro hcheck
  unfold hallCertificateCheck at hcheck
  rw [decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨_, _, hcard, hneighbors⟩
  let S : Finset (Fin p ⊕ Fin q) :=
    (leftVertices p q).toFinset.filter fun l => hallReachedLeft H l = true
  let Rset : Finset (Fin q ⊕ Fin p) :=
    (rightVertices p q).toFinset.filter fun r => hallReachedRight H r = true
  have hScard : S.card =
      (leftVertices p q).countP (fun l => hallReachedLeft H l = true) := by
    dsimp [S]
    exact (leftVertices_nodup p q).card_eq_countP
  have hRcard : Rset.card =
      (rightVertices p q).countP (fun r => hallReachedRight H r = true) := by
    dsimp [Rset]
    exact (rightVertices_nodup p q).card_eq_countP
  have hsmall : Rset.card < S.card := by
    rw [hRcard, hScard]
    exact hcard
  have hneighborSet : ∀ l ∈ S, ∀ r, C.edgeAt t l r → r ∈ Rset := by
    intro l hl r hedge
    have hlReached : hallReachedLeft H l = true := (Finset.mem_filter.mp hl).2
    have hrReached := hneighbors l hlReached r
      ((edgeAtBool_eq_true_iff C t l r).2 hedge)
    have hrMem : r ∈ (rightVertices p q).toFinset := by
      cases r with
      | inl j => simp [rightVertices]
      | inr i => simp [rightVertices]
    exact Finset.mem_filter.mpr ⟨hrMem, hrReached⟩
  intro hperfect
  rcases hperfect with ⟨P⟩
  exact noPerfectMatching_of_small_neighborSet (C.edgeAt t) S Rset hsmall
    hneighborSet ⟨P.partner, P.edge⟩

private theorem hallCertificateCheck_of_valid {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] (C : CostTable p q κ) (t : κ)
    (H : HallCertificate p q)
    (hvalid : HallCertificateValid C t H) :
    hallCertificateCheck C t H = true := by
  unfold hallCertificateCheck
  exact decide_eq_true hvalid

/-- Every threshold run returns a checked matching or a checked Hall obstruction.

At the zero-size table the required value is zero, while the empty graph is perfect at
negative thresholds; the matching branch therefore allows `p + q = 0` when its value
exceeds the supplied threshold.
-/
theorem treeGrowthDecision_correct {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] [DecidableLE κ]
    (C : CostTable p q κ) (t : κ) :
    match treeGrowthDecision C t with
    | .perfect M =>
        treeGrowthMatchingCheck C t M = true ∧
          (M.value ≤ t ∨ p + q = 0)
    | .hall H =>
        hallCertificateCheck C t H = true ∧
          ¬ Nonempty (PerfectMatching C t) := by
  classical
  obtain ⟨limit, hlimit⟩ := C.leastFeasibleThreshold_exists
  rcases C.leastFeasibleThreshold_spec hlimit with ⟨_, hperfect, _⟩
  let completion : GrowthCompletion p q :=
    (augmentAll C (some t) (leftVertices p q) (rightVertices p q)
      (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down
  have hspec := augmentAll_spec (C := C) (some t) limit hperfect
    (leftVertices p q) [] (emptyMatching (p := p) (q := q))
    (emptyMatching_invariant C (t : WithBot κ)) (by simp [AllMatched])
  cases hcompletion : completion with
  | finished matching =>
      have hcompletionRun :
          (augmentAll C (some t) (leftVertices p q) (rightVertices p q)
            (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down =
              .finished matching := by
        simpa [completion] using hcompletion
      have hcompletionRun' := hcompletionRun
      simp only [emptyMatching] at hcompletionRun'
      have hfinished :
          MatchingInvariant C (t : WithBot κ) matching ∧
            AllMatched matching (leftVertices p q) := by
        simpa [completion, hcompletion, GrowthCompletionSpec] using hspec
      have hall : ∀ l, leftMate matching l ≠ none := by
        intro l
        have hmatched := hfinished.2 l (leftVertices_complete l)
        simpa [leftMatched] using hmatched
      let result : TreeGrowthResult p q κ :=
        ⟨matching.left, (matchingValue C (leftVertices p q) matching).1⟩
      let perfect := hfinished.1.toPerfect hall
      have hpartner : ∀ x, leftMate matching x = some (perfect.partner x) := by
        intro x
        change leftMate matching x = some (matchingPartner matching hall x)
        exact matchingPartner_spec hall x
      have hcheck : treeGrowthMatchingCheck C t result = true := by
        apply (treeGrowthMatchingCheck_eq_true_iff C t result).2
        refine ⟨perfect, ?_⟩
        intro x
        simpa [TreeGrowthResult.candidate, leftMate, result] using hpartner x
      have hvalue : result.value ≤ t ∨ p + q = 0 := by
        by_cases hempty : p + q = 0
        · exact Or.inr hempty
        · exact Or.inl (by simpa [result] using
            hfinished.1.matchingValue_le hall hempty)
      have hdecision : treeGrowthDecision C t = .perfect result := by
        simp [treeGrowthDecision, treeGrowthCounted, runTreeGrowthM,
          packageOutput, emptyMatching, hcompletionRun', result,
          tickM_fst_bind, tickM_fst_pure] <;> rfl
      rw [hdecision]
      exact ⟨hcheck, hvalue⟩
  | hall matching certificate =>
      have hcompletionRun :
          (augmentAll C (some t) (leftVertices p q) (rightVertices p q)
            (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down =
              .hall matching certificate := by
        simpa [completion] using hcompletion
      have hcompletionRun' := hcompletionRun
      simp only [emptyMatching] at hcompletionRun'
      have hhall :
          MatchingInvariant C (t : WithBot κ) matching ∧
            AllMatched matching [] ∧
            ∃ threshold, some t = some threshold ∧
              HallCertificateValid C threshold certificate := by
        simpa [completion, hcompletion, GrowthCompletionSpec] using hspec
      rcases hhall with ⟨_, _, ⟨threshold, hthreshold, hvalid⟩⟩
      have hthreshold' : threshold = t := (Option.some.inj hthreshold).symm
      subst threshold
      have hcheck := hallCertificateCheck_of_valid C t certificate hvalid
      have hno := hallCertificateCheck_sound C t certificate hcheck
      have hdecision : treeGrowthDecision C t = .hall certificate := by
        simp [treeGrowthDecision, treeGrowthCounted, runTreeGrowthM,
          packageOutput, emptyMatching, hcompletionRun',
          tickM_fst_bind, tickM_fst_pure] <;> rfl
      rw [hdecision]
      exact ⟨hcheck, hno⟩
  | stalled matching =>
      have hfalse : False := by
        simpa [completion, hcompletion, GrowthCompletionSpec] using hspec
      exact hfalse.elim


end TDA.Persistence.ThresholdMatching
