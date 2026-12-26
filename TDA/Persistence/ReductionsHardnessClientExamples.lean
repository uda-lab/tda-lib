import TDA.Persistence.InterleavingComplexity.OneTest
import TDA.Persistence.InterleavingComplexity.Corner
import TDA.Persistence.InterleavingComplexity.Gap
import TDA.Persistence.Morse.Optimal.Threshold
import TDA.Persistence.Morse.Optimal.Checker
import TDA.Persistence.Morse.Optimal.Count

set_option autoImplicit false

open TDA.Persistence.InterleavingComplexity
open TDA.Persistence.Morse
open TDA.Persistence.Morse.Optimal
open scoped ENNReal

private def clientFormula : Formula 3 2 := fun c j =>
  if c = 0 then
    if j = 0 then (0, true) else if j = 1 then (1, false) else (2, true)
  else
    if j = 0 then (2, false) else if j = 1 then (1, true) else (0, false)

example {n m : ℕ} (φ : Formula n m) :
    Sat φ ↔ AtRadius (corner (tests φ)) 1 := by
  have hn := dim_pos (n + 2) (2 * n + 1) (1 + 3 * n + m)
  calc
    Sat φ ↔ Feasible (tests φ) := (tests_iff φ).symm
    _ ↔ InverseOK (corner (tests φ)) := (corner_iff (tests φ)).symm
    _ ↔ AtRadius (corner (tests φ)) 1 := by
      simpa using (atRadius_iff (corner (tests φ)) hn 1).symm

example : Sat clientFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c
  fin_cases c
  · refine ⟨0, ?_⟩
    simp [clientFormula]
  · refine ⟨1, ?_⟩
    simp [clientFormula]

example {n m : ℕ} (φ : Formula n m) (c y : ℝ≥0∞) (hc₁ : 1 ≤ c)
    (hc₃ : c < 3) (hlo : dist (corner (tests φ)) ≤ y)
    (hhi : y ≤ c * dist (corner (tests φ))) :
    y < 3 ↔ Sat φ := by
  calc
    y < 3 ↔ InverseOK (corner (tests φ)) :=
      estimate_lt_three_iff (corner (tests φ))
        (dim_pos (n + 2) (2 * n + 1) (1 + 3 * n + m)) c y hc₁ hc₃ hlo hhi
    _ ↔ Sat φ := (corner_iff (tests φ)).trans (tests_iff φ)

example (c y : ℝ≥0∞) (hc₁ : 1 ≤ c) (hc₃ : c < 3)
    (hlo : dist (corner (tests clientFormula)) ≤ y)
    (hhi : y ≤ c * dist (corner (tests clientFormula))) :
    y < 3 ↔ Sat clientFormula := by
  calc
    y < 3 ↔ InverseOK (corner (tests clientFormula)) :=
      estimate_lt_three_iff (corner (tests clientFormula)) (dim_pos 5 7 12)
        c y hc₁ hc₃ hlo hhi
    _ ↔ Sat clientFormula :=
      (corner_iff (tests clientFormula)).trans (tests_iff clientFormula)

private def clientCycle : Graph where
  n := 5
  edges := [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]
  lt := by decide
  unique := by decide

private def clientCycleCover : Finset (Fin 5) := {0, 2, 4}

private theorem clientCycle_covered : covers clientCycle clientCycleCover := by
  unfold clientCycle
  intro e he
  change e ∈ [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [clientCycleCover]

example :
    ∃ ps : TDA.Persistence.Morse.MatchingInput.Pairs (input clientCycle),
      capacity clientCycle - 3 ≤ ps.length ∧
        ∃ rank : Fin (input clientCycle).length → ℕ,
          TDA.Persistence.Morse.MatchingInput.check (input clientCycle) ps rank = true := by
  apply (TDA.Persistence.Morse.Optimal.reaches_iff_checked clientCycle
    (capacity clientCycle - 3)).mp
  apply (cover_iff_reaches clientCycle 3).mp
  exact ⟨clientCycleCover, clientCycle_covered, by
    change ({0, 2, 4} : Finset (Fin 5)).card ≤ 3
    decide⟩

example :
    ∃ c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching (input clientCycle),
      c.critical.length + 2 * (capacity clientCycle - 3) ≤ (input clientCycle).length := by
  apply (reaches_iff_critical_bound clientCycle (capacity clientCycle - 3)).mp
  apply (cover_iff_reaches clientCycle 3).mp
  exact ⟨clientCycleCover, clientCycle_covered, by
    change ({0, 2, 4} : Finset (Fin 5)).card ≤ 3
    decide⟩

example (R : Rel (target clientCycle)) (hR : IsAcyclicMatching R)
    (hthreshold : capacity clientCycle - 3 ≤ pairs (target clientCycle) R) :
    Nat.card {σ : FaceOf (target clientCycle) //
        (¬ ∃ τ, R σ τ) ∧ ¬ ∃ τ, R τ σ} + 2 * (capacity clientCycle - 3) ≤
      Nat.card (FaceOf (target clientCycle)) := by
  have hcount := critical_add_two_mul_pairs (target clientCycle) R hR.1
  omega

private def isolatedClientGraph : Graph where
  n := 2
  edges := []
  lt := by simp
  unique := by simp

private theorem isolatedClient_covered : covers isolatedClientGraph ∅ := by
  intro e he
  change e ∈ [] at he
  simp at he

example :
    ∃ ps : TDA.Persistence.Morse.MatchingInput.Pairs (input isolatedClientGraph),
      0 ≤ ps.length ∧
        ∃ rank : Fin (input isolatedClientGraph).length → ℕ,
          TDA.Persistence.Morse.MatchingInput.check (input isolatedClientGraph) ps rank = true := by
  have hreach := (cover_iff_reaches isolatedClientGraph (capacity isolatedClientGraph)).mp
    ⟨∅, isolatedClient_covered, Nat.zero_le _⟩
  have hsub : capacity isolatedClientGraph - capacity isolatedClientGraph = 0 :=
    Nat.sub_self _
  rw [hsub] at hreach
  exact (TDA.Persistence.Morse.Optimal.reaches_iff_checked isolatedClientGraph 0).mp hreach

private def isolatedClientRank : Fin (input isolatedClientGraph).length → ℕ :=
  fun i => (input isolatedClientGraph).length - i.val

-- The same empty pair list is accepted with the reverse position rank and rejected with a
-- constant rank on this fresh nontrivial input.
#eval TDA.Persistence.Morse.MatchingInput.check (input isolatedClientGraph)
  ([] : TDA.Persistence.Morse.MatchingInput.Pairs (input isolatedClientGraph))
  isolatedClientRank

#eval TDA.Persistence.Morse.MatchingInput.check (input isolatedClientGraph)
  ([] : TDA.Persistence.Morse.MatchingInput.Pairs (input isolatedClientGraph)) (fun _ => 0)
