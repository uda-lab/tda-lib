import TDA.Persistence.Morse.Optimal.Checker
import TDA.Persistence.Morse.Optimal.PortGraphExamples
import TDA.Persistence.Morse.Optimal.ThresholdExamples

set_option autoImplicit false
set_option maxRecDepth 10000

open TDA.Simplicial TDA.Persistence.Morse

namespace TDA.Persistence.Morse.Optimal.CheckerExamples

open TDA.Persistence.Morse.Optimal
open TDA.Persistence.Morse.Optimal.PortGraphExamples
open TDA.Persistence.Morse.Optimal.ThresholdExamples

/-- The empty graph's rooted finite input has eleven positions, including the pad and root. -/
theorem empty_graph_input_length : (input emptyGraph).length = 11 := by
  decide

/-- The one-edge graph's rooted finite input has 590 positions. -/
theorem single_edge_input_length : (input singleEdgeGraph).length = 590 := by
  decide

private def k2RootPosition : Fin (input singleEdgeGraph).length :=
  ⟨78, by rw [single_edge_input_length]; omega⟩

private def k2SpokePosition : Fin (input singleEdgeGraph).length :=
  ⟨337, by rw [single_edge_input_length]; omega⟩

private theorem k2RootPosition_cast :
    (Fin.cast single_edge_input_length.symm (⟨78, by omega⟩ : Fin 590)) =
      k2RootPosition := by
  apply Fin.ext
  rfl

private theorem k2SpokePosition_cast :
    (Fin.cast single_edge_input_length.symm (⟨337, by omega⟩ : Fin 590)) =
      k2SpokePosition := by
  apply Fin.ext
  rfl

private def k2SpokePairs : MatchingInput.Pairs (input singleEdgeGraph) :=
  [(k2RootPosition, k2SpokePosition)]

private def k2GoodRank (i : Fin (input singleEdgeGraph).length) : ℕ :=
  if i.val = 78 then 2 else if i.val = 337 then 3 else
    if ((input singleEdgeGraph).get i).1.card = 1 then 4 else
      if ((input singleEdgeGraph).get i).1.card = 2 then 1 else 0

private def k2BadRank (i : Fin (input singleEdgeGraph).length) : ℕ :=
  if i.val = 337 then 2 else k2GoodRank i

private theorem k2RootPosition_face :
    ((input singleEdgeGraph).get k2RootPosition).1 = {78} := by
  decide

private theorem k2SpokePosition_face :
    ((input singleEdgeGraph).get k2SpokePosition).1 = {0, 78} := by
  decide

private theorem k2Pos_eq_root (i : Fin (input singleEdgeGraph).length)
    (h : i.val = 78) : i = k2RootPosition := by
  apply Fin.ext
  simpa [k2RootPosition] using h

private theorem k2Pos_eq_spoke (i : Fin (input singleEdgeGraph).length)
    (h : i.val = 337) : i = k2SpokePosition := by
  apply Fin.ext
  simpa [k2SpokePosition] using h

private theorem k2_not_root_of_card_two (i : Fin (input singleEdgeGraph).length)
    (hcard : ((input singleEdgeGraph).get i).1.card = 2) : i.val ≠ 78 := by
  intro h
  have hi := k2Pos_eq_root i h
  rw [hi, k2RootPosition_face] at hcard
  norm_num at hcard

private theorem k2_not_root_of_card_three (i : Fin (input singleEdgeGraph).length)
    (hcard : ((input singleEdgeGraph).get i).1.card = 3) : i.val ≠ 78 := by
  intro h
  have hi := k2Pos_eq_root i h
  rw [hi, k2RootPosition_face] at hcard
  norm_num at hcard

private theorem k2_not_spoke_of_card_one (i : Fin (input singleEdgeGraph).length)
    (hcard : ((input singleEdgeGraph).get i).1.card = 1) : i.val ≠ 337 := by
  intro h
  have hi := k2Pos_eq_spoke i h
  rw [hi, k2SpokePosition_face] at hcard
  norm_num at hcard

private theorem k2_not_spoke_of_card_three (i : Fin (input singleEdgeGraph).length)
    (hcard : ((input singleEdgeGraph).get i).1.card = 3) : i.val ≠ 337 := by
  intro h
  have hi := k2Pos_eq_spoke i h
  rw [hi, k2SpokePosition_face] at hcard
  norm_num at hcard

private theorem k2GoodRank_singleton (i : Fin (input singleEdgeGraph).length)
    (hi : ((input singleEdgeGraph).get i).1.card = 1)
    (hroot : i.val ≠ 78) (hspoke : i.val ≠ 337) :
    k2GoodRank i = 4 := by
  simp only [k2GoodRank, ite_eq_right hroot, ite_eq_right hspoke, ite_eq_left hi]

private theorem k2GoodRank_edge (i : Fin (input singleEdgeGraph).length)
    (hi : ((input singleEdgeGraph).get i).1.card = 2)
    (hroot : i.val ≠ 78) (hspoke : i.val ≠ 337) :
    k2GoodRank i = 1 := by
  have hnotone : ((input singleEdgeGraph).get i).1.card ≠ 1 := by omega
  simp only [k2GoodRank, ite_eq_right hroot, ite_eq_right hspoke, ite_eq_right hnotone,
    ite_eq_left hi]

private theorem k2GoodRank_triangle (i : Fin (input singleEdgeGraph).length)
    (hi : ((input singleEdgeGraph).get i).1.card = 3)
    (hroot : i.val ≠ 78) (hspoke : i.val ≠ 337) :
    k2GoodRank i = 0 := by
  have hnotone : ((input singleEdgeGraph).get i).1.card ≠ 1 := by omega
  have hnottwo : ((input singleEdgeGraph).get i).1.card ≠ 2 := by omega
  simp only [k2GoodRank, ite_eq_right hroot, ite_eq_right hspoke, ite_eq_right hnotone,
    ite_eq_right hnottwo]

private theorem k2Spoke_isCover :
    MatchingInput.IsCover (input singleEdgeGraph) k2RootPosition k2SpokePosition := by
  unfold MatchingInput.IsCover
  rw [k2RootPosition_face, k2SpokePosition_face]
  constructor
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    simp
  · norm_num

private theorem k2Spoke_isMatching : MatchingInput.IsMatching
    (input singleEdgeGraph) k2SpokePairs := by
  refine ⟨?_, ?_, ?_⟩
  · simp [MatchingInput.endpoints, k2SpokePairs, k2RootPosition, k2SpokePosition]
  · intro p hp
    have hp' := List.mem_singleton.mp hp
    subst p
    exact k2Spoke_isCover
  · intro p hp
    have hp' := List.mem_singleton.mp hp
    subst p
    have hrootGrade : ((input singleEdgeGraph).get k2RootPosition).2 = 0 := by decide
    have hspokeGrade : ((input singleEdgeGraph).get k2SpokePosition).2 = 0 := by decide
    rw [hrootGrade, hspokeGrade]

private theorem k2Spoke_isTopologicalRank :
    MatchingInput.IsTopologicalRank (input singleEdgeGraph) k2SpokePairs k2GoodRank := by
  intro u v huv
  rcases huv with ⟨hcover, hnot⟩ | hmatched
  · have hcard : ((input singleEdgeGraph).get u).1.card =
        ((input singleEdgeGraph).get v).1.card + 1 := hcover.2
    have huBounds := input_face_card_bounds singleEdgeGraph u
    have hvBounds := input_face_card_bounds singleEdgeGraph v
    rcases (show ((input singleEdgeGraph).get v).1.card = 1 ∨
        ((input singleEdgeGraph).get v).1.card = 2 by omega) with hvOne | hvTwo
    · have huTwo : ((input singleEdgeGraph).get u).1.card = 2 := by omega
      by_cases huSpoke : u.val = 337
      · have hvNotRoot : v.val ≠ 78 := by
          intro hvRoot
          have hpair : (v, u) = (k2RootPosition, k2SpokePosition) := by
            rw [k2Pos_eq_root v hvRoot, k2Pos_eq_spoke u huSpoke]
          apply hnot
          rw [hpair]
          simp [k2SpokePairs]
        have huNotRoot := k2_not_root_of_card_two u huTwo
        have hvNotSpoke := k2_not_spoke_of_card_one v hvOne
        have hru : k2GoodRank u = 3 := by simp [k2GoodRank, huSpoke]
        have hrv := k2GoodRank_singleton v hvOne hvNotRoot hvNotSpoke
        rw [hru, hrv]
        omega
      · by_cases hvRoot : v.val = 78
        · have huNotRoot := k2_not_root_of_card_two u huTwo
          have hru := k2GoodRank_edge u huTwo huNotRoot huSpoke
          have hrv : k2GoodRank v = 2 := by simp [k2GoodRank, hvRoot]
          rw [hru, hrv]
          omega
        · have hvNotSpoke := k2_not_spoke_of_card_one v hvOne
          have huNotRoot := k2_not_root_of_card_two u huTwo
          have hru := k2GoodRank_edge u huTwo huNotRoot huSpoke
          have hrv := k2GoodRank_singleton v hvOne hvRoot hvNotSpoke
          rw [hru, hrv]
          omega
    · have huThree : ((input singleEdgeGraph).get u).1.card = 3 := by omega
      have huNotRoot := k2_not_root_of_card_three u huThree
      have huNotSpoke := k2_not_spoke_of_card_three u huThree
      have hru := k2GoodRank_triangle u huThree huNotRoot huNotSpoke
      by_cases hvSpoke : v.val = 337
      · have hvNotRoot : v.val ≠ 78 := by omega
        have hrv : k2GoodRank v = 3 := by simp [k2GoodRank, hvSpoke]
        rw [hru, hrv]
        omega
      · have hvNotRoot := k2_not_root_of_card_two v hvTwo
        have hrv := k2GoodRank_edge v hvTwo hvNotRoot hvSpoke
        rw [hru, hrv]
        omega
  · simp only [k2SpokePairs, List.mem_singleton, Prod.mk.injEq] at hmatched
    rcases hmatched with ⟨rfl, rfl⟩
    have hroot : k2GoodRank k2RootPosition = 2 := by
      simp [k2GoodRank, k2RootPosition]
    have hspoke : k2GoodRank k2SpokePosition = 3 := by
      simp [k2GoodRank, k2SpokePosition]
    rw [hroot, hspoke]
    omega

private theorem k2Spoke_equal_rank_not_topological
    (rank : Fin (input singleEdgeGraph).length → ℕ)
    (htie : rank k2RootPosition = rank k2SpokePosition) :
    ¬ MatchingInput.IsTopologicalRank (input singleEdgeGraph) k2SpokePairs rank := by
  intro hrank
  have harrow : MatchingInput.arrow (input singleEdgeGraph) k2SpokePairs
      k2RootPosition k2SpokePosition := Or.inr (by simp [k2SpokePairs])
  have hlt := hrank k2RootPosition k2SpokePosition harrow
  omega

private theorem k2Spoke_check_false_of_not_matching
    (ps : MatchingInput.Pairs (input singleEdgeGraph))
    (rank : Fin (input singleEdgeGraph).length → ℕ)
    (hnot : ¬ MatchingInput.IsMatching (input singleEdgeGraph) ps) :
    MatchingInput.check (input singleEdgeGraph) ps rank = false := by
  cases hcheck : MatchingInput.check (input singleEdgeGraph) ps rank with
  | false => rfl
  | true => exact False.elim (hnot
      ((MatchingInput.check_eq_true_iff (input singleEdgeGraph) ps rank).mp hcheck).1)

/-- The one-pair spoke at zero-based positions 78 and 337 is accepted and has 588 critical
positions in the 590-position K₂ input. -/
theorem single_edge_one_spoke_certificate :
    ∃ c : MatchingInput.CertifiedMatching (input singleEdgeGraph),
      c.pairs.length = 1 ∧ c.critical.length = 588 ∧
        c.critical.length + 2 * c.pairs.length = (input singleEdgeGraph).length ∧
        MatchingInput.check (input singleEdgeGraph) c.pairs c.rank = true := by
  let c : MatchingInput.CertifiedMatching (input singleEdgeGraph) :=
    ⟨k2SpokePairs, k2GoodRank, k2Spoke_isMatching, k2Spoke_isTopologicalRank⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · simp [c, k2SpokePairs]
  · have hpairs : c.pairs.length = 1 := by simp [c, k2SpokePairs]
    have hsum : c.critical.length + 2 = 590 := by
      calc
        c.critical.length + 2 = c.critical.length + 2 * c.pairs.length := by rw [hpairs]
        _ = (input singleEdgeGraph).length :=
          MatchingInput.CertifiedMatching.critical_length_add c
        _ = 590 := single_edge_input_length
    omega
  · exact MatchingInput.CertifiedMatching.critical_length_add c
  · exact (MatchingInput.check_eq_true_iff
      (input singleEdgeGraph) c.pairs c.rank).mpr ⟨c.isMatching, c.isTopologicalRank⟩

/-- Reversing the one-pair spoke fails the lower-to-upper cover test. -/
theorem single_edge_reversed_pair_rejected :
    ∀ rank : Fin (input singleEdgeGraph).length → ℕ,
      MatchingInput.check (input singleEdgeGraph)
        [(Fin.cast single_edge_input_length.symm (⟨337, by omega⟩ : Fin 590),
          Fin.cast single_edge_input_length.symm (⟨78, by omega⟩ : Fin 590))] rank = false := by
  intro rank
  rw [k2SpokePosition_cast, k2RootPosition_cast]
  apply k2Spoke_check_false_of_not_matching
  intro hmatching
  have hcover := hmatching.2.1 (k2SpokePosition, k2RootPosition) (by simp)
  have h0 : 0 ∈ ((input singleEdgeGraph).get k2SpokePosition).1 := by
    rw [k2SpokePosition_face]
    simp
  have hcontradiction := hcover.1 h0
  rw [k2RootPosition_face] at hcontradiction
  norm_num at hcontradiction

/-- Repeating the spoke pair reuses both endpoints and fails the matching check. -/
theorem single_edge_duplicate_endpoint_rejected :
    ∀ rank : Fin (input singleEdgeGraph).length → ℕ,
      MatchingInput.check (input singleEdgeGraph)
        [(Fin.cast single_edge_input_length.symm (⟨78, by omega⟩ : Fin 590),
          Fin.cast single_edge_input_length.symm (⟨337, by omega⟩ : Fin 590)),
         (Fin.cast single_edge_input_length.symm (⟨78, by omega⟩ : Fin 590),
          Fin.cast single_edge_input_length.symm (⟨337, by omega⟩ : Fin 590))] rank = false := by
  intro rank
  simp only [k2RootPosition_cast, k2SpokePosition_cast]
  apply k2Spoke_check_false_of_not_matching
  intro hmatching
  have hne : k2RootPosition ≠ k2SpokePosition := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [k2RootPosition, k2SpokePosition] at hval
  have hnodup := hmatching.1
  simp [MatchingInput.endpoints, hne] at hnodup

/-- Lowering the spoke rank to two violates the strict inequality on its matched arrow. -/
theorem single_edge_bad_spoke_rank_rejected :
    ∃ rank : Fin (input singleEdgeGraph).length → ℕ,
      rank (Fin.cast single_edge_input_length.symm (⟨78, by omega⟩ : Fin 590)) =
        rank (Fin.cast single_edge_input_length.symm (⟨337, by omega⟩ : Fin 590)) ∧
      MatchingInput.check (input singleEdgeGraph)
        [(Fin.cast single_edge_input_length.symm (⟨78, by omega⟩ : Fin 590),
          Fin.cast single_edge_input_length.symm (⟨337, by omega⟩ : Fin 590))] rank = false := by
  refine ⟨k2BadRank, ?_, ?_⟩
  · rw [k2RootPosition_cast, k2SpokePosition_cast]
    simp [k2BadRank, k2GoodRank, k2RootPosition, k2SpokePosition]
  · rw [k2RootPosition_cast, k2SpokePosition_cast]
    change MatchingInput.check (input singleEdgeGraph) k2SpokePairs k2BadRank = false
    cases hcheck : MatchingInput.check (input singleEdgeGraph) k2SpokePairs k2BadRank with
    | false => rfl
    | true =>
      exact False.elim (k2Spoke_equal_rank_not_topological k2BadRank
        (by simp [k2BadRank, k2GoodRank, k2RootPosition, k2SpokePosition])
        ((MatchingInput.check_eq_true_iff
          (input singleEdgeGraph) k2SpokePairs k2BadRank).mp hcheck).2)

/-- The one-edge graph's checker accepts the sharp threshold of 252 pairs. -/
theorem single_edge_checker_accepts_252 :
    ∃ ps : MatchingInput.Pairs (input singleEdgeGraph), 252 ≤ ps.length ∧
      ∃ rank : Fin (input singleEdgeGraph).length → ℕ,
        MatchingInput.check (input singleEdgeGraph) ps rank = true := by
  have hreach : reaches (target singleEdgeGraph) 252 := by
    simpa [accepted_graph_capacities.2.1] using single_edge_threshold_one
  exact (reaches_iff_checked singleEdgeGraph 252).mp hreach

/-- The one-edge graph's checker cannot certify 253 pairs. -/
theorem single_edge_checker_rejects_253 :
    ¬ (∃ ps : MatchingInput.Pairs (input singleEdgeGraph), 253 ≤ ps.length ∧
      ∃ rank : Fin (input singleEdgeGraph).length → ℕ,
        MatchingInput.check (input singleEdgeGraph) ps rank = true) := by
  have hno : ¬ reaches (target singleEdgeGraph) 253 := by
    simpa [accepted_graph_capacities.2.1] using single_edge_threshold_zero
  intro hcheck
  exact hno ((reaches_iff_checked singleEdgeGraph 253).mpr hcheck)

/-- The empty graph's checker accepts threshold zero. -/
theorem empty_graph_checker_accepts_zero :
    ∃ ps : MatchingInput.Pairs (input emptyGraph), 0 ≤ ps.length ∧
      ∃ rank : Fin (input emptyGraph).length → ℕ,
        MatchingInput.check (input emptyGraph) ps rank = true := by
  obtain ⟨R, hR, hcount⟩ := empty_graph_optimal_pair_count
  exact (reaches_iff_checked emptyGraph 0).mp ⟨R, hR, by omega⟩

/-- The empty graph's checker accepts its optimum threshold of four pairs. -/
theorem empty_graph_checker_accepts_four :
    ∃ ps : MatchingInput.Pairs (input emptyGraph), 4 ≤ ps.length ∧
      ∃ rank : Fin (input emptyGraph).length → ℕ,
        MatchingInput.check (input emptyGraph) ps rank = true := by
  obtain ⟨R, hR, hcount⟩ := empty_graph_optimal_pair_count
  exact (reaches_iff_checked emptyGraph 4).mp ⟨R, hR, by omega⟩

private theorem empty_graph_not_reaches_five : ¬ reaches (target emptyGraph) 5 := by
  obtain ⟨R, hR, hbest⟩ := exists_optimal_matching emptyGraph
  obtain ⟨S, _hcover, hcount, _hminimum⟩ :=
    optimal_pair_count emptyGraph R hR hbest
  have hSempty : S = ∅ := by
    ext v
    exact Fin.elim0 v
  have hRcount : pairs (target emptyGraph) R = 4 := by
    rw [hSempty] at hcount
    simpa [accepted_graph_capacities.1] using hcount
  rintro ⟨Q, hQ, hfive⟩
  have hQle := hbest Q hQ
  rw [hRcount] at hQle
  omega

/-- The empty graph's checker cannot certify five pairs. -/
theorem empty_graph_checker_rejects_five :
    ¬ (∃ ps : MatchingInput.Pairs (input emptyGraph), 5 ≤ ps.length ∧
      ∃ rank : Fin (input emptyGraph).length → ℕ,
        MatchingInput.check (input emptyGraph) ps rank = true) := by
  intro hcheck
  exact empty_graph_not_reaches_five
    ((reaches_iff_checked emptyGraph 5).mpr hcheck)

end TDA.Persistence.Morse.Optimal.CheckerExamples
