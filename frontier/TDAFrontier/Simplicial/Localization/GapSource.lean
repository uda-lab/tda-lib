import TDAFrontier.Simplicial.Localization.ParityWire
import TDA.Simplicial.Localization.Wire
import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Simplicial.Localization

open Cslib.Complexity Turing.MultiTapeTM

/-- The parity-system gap with completeness `1 - 1 / (8 * a)` and soundness `3 / 4` for every
natural `a`; at `a = 0` the completeness cutoff is `1`. -/
noncomputable def parityGap (a : ℕ) : PromiseProblem XORSAT.System :=
  GapLin (1 - 1 / (8 * (a : ℝ))) (1 / 2 + 1 / 4)

private theorem delta_le_one_eighth (a : ℕ) (ha : 0 < a) :
    (1 : ℝ) / (8 * (a : ℝ)) ≤ 1 / 8 := by
  have ha' : 1 ≤ a := by omega
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha'
  have hden : (0 : ℝ) < 8 * (a : ℝ) := by positivity
  apply (div_le_iff₀ hden).2
  nlinarith

private theorem gap_thresholds_separated (a : ℕ) (ha : 0 < a) :
    (1 : ℝ) / 2 + 1 / 4 < 1 - 1 / (8 * (a : ℝ)) := by
  have hδ := delta_le_one_eighth a ha
  calc
    (1 : ℝ) / 2 + 1 / 4 = 3 / 4 := by norm_num
    _ < 7 / 8 := by norm_num
    _ ≤ 1 - 1 / (8 * (a : ℝ)) := by linarith

private theorem countSat_le_length (S : XORSAT.System) (σ : ℕ → Bool) :
    S.countSat σ ≤ S.length := by
  unfold Cslib.Logic.PL.AffineSystem.countSat
  exact List.countP_le_length

private theorem yes_residual_bound {a m q : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hq : q ≤ m) (hyes : 1 - 1 / (8 * (a : ℝ)) ≤ (q : ℝ) / (m : ℝ)) :
    8 * a * (m - q) ≤ m := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden : (0 : ℝ) < 8 * (a : ℝ) := by positivity
  have hfrac : (1 - 1 / (8 * (a : ℝ))) * (m : ℝ) ≤ (q : ℝ) :=
    (le_div_iff₀ hmR).mp hyes
  have hsub : ((m - q : ℕ) : ℝ) = (m : ℝ) - (q : ℝ) := by
    exact Nat.cast_sub hq
  have hfrac' : (m : ℝ) - (m : ℝ) / (8 * (a : ℝ)) ≤ (q : ℝ) := by
    have heq : (1 - 1 / (8 * (a : ℝ))) * (m : ℝ) =
        (m : ℝ) - (m : ℝ) / (8 * (a : ℝ)) := by ring
    rw [heq] at hfrac
    exact hfrac
  have hres : (m : ℝ) - (q : ℝ) ≤ (m : ℝ) / (8 * (a : ℝ)) := by
    linarith [hfrac']
  have hscaled := (le_div_iff₀ hden).mp hres
  have hscaled' : 8 * (a : ℝ) * ((m - q : ℕ) : ℝ) ≤ (m : ℝ) := by
    rw [hsub]
    nlinarith [hscaled]
  exact_mod_cast hscaled'

private theorem no_residual_bound {m q : ℕ} (hm : 0 < m) (hq : q ≤ m)
    (hno : (q : ℝ) / (m : ℝ) < 1 / 2 + 1 / 4) : m < 4 * (m - q) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfrac : (q : ℝ) < (1 / 2 + 1 / 4) * (m : ℝ) :=
    (div_lt_iff₀ hmR).mp hno
  have hsub : ((m - q : ℕ) : ℝ) = (m : ℝ) - (q : ℝ) := by
    exact Nat.cast_sub hq
  have hstrict : (m : ℝ) < 4 * ((m - q : ℕ) : ℝ) := by
    rw [hsub]
    nlinarith [hfrac]
  exact_mod_cast hstrict

private theorem empty_source_not_yes (a : ℕ) (ha : 0 < a) :
    ([] : XORSAT.System) ∉ (parityGap a).yes := by
  have hδ := delta_le_one_eighth a ha
  have hL : (0 : ℝ) < 1 - 1 / (8 * (a : ℝ)) := by linarith
  intro h
  change ([] : XORSAT.System) ∈
    (GapLin (1 - 1 / (8 * (a : ℝ))) (1 / 2 + 1 / 4)).yes at h
  have hsource := (Cslib.Complexity.mem_yes_GapLin
    (L := 1 - 1 / (8 * (a : ℝ))) (s := 1 / 2 + 1 / 4)
    (F := ([] : XORSAT.System))).mp h
  rcases hsource with ⟨σ, hsource⟩
  have hzero : 1 - 1 / (8 * (a : ℝ)) ≤ 0 := by
    simpa [Cslib.Logic.PL.AffineSystem.countSat] using hsource
  linarith

private theorem empty_source_no (a : ℕ) (ha : 0 < a) :
    ([] : XORSAT.System) ∈ (parityGap a).no := by
  have hsep := gap_thresholds_separated a ha
  change ([] : XORSAT.System) ∈
    (GapLin (1 - 1 / (8 * (a : ℝ))) (1 / 2 + 1 / 4)).no
  rw [Cslib.Complexity.mem_no_GapLin]
  constructor
  · exact le_of_lt hsep
  · intro σ
    norm_num [Cslib.Logic.PL.AffineSystem.countSat]

/-- The typed XORSAT promise reduction uses the total parity wire `parityWire a`, which repeats
each nonempty-system equation occurrence `8 * a` times and uses the override of `parityWire` for
the empty system. -/
theorem parity_reduction (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    PromiseProblem.PolyTimeReducible XORSAT.encoding encEq
      (parityGap a) (equationGap a d hd ha) := by
  have haPos : 0 < a := lt_of_lt_of_le hd ha
  have yesMap : Set.MapsTo (parityWire a) (parityGap a).yes
      (equationGap a d hd ha).yes := by
    intro S hS
    change parityWire a S ∈ equationYes
    by_cases hm : 0 < S.length
    · have hsource : S ∈
        (GapLin (1 - 1 / (8 * (a : ℝ))) (1 / 2 + 1 / 4)).yes := hS
      have hyes := (Cslib.Complexity.mem_yes_GapLin
        (L := 1 - 1 / (8 * (a : ℝ))) (s := 1 / 2 + 1 / 4) (F := S)).mp hsource
      rcases hyes with ⟨σ, hyes⟩
      have hcount : S.countSat σ ≤ S.length := countSat_le_length S σ
      have hbound : 8 * a * (S.length - S.countSat σ) ≤ S.length :=
        yes_residual_bound haPos hm hcount hyes
      have hthreshold : withEqBound (parityWire a S) S.length ∈ equationYes := by
        rw [parityWire_iff (a := a) haPos S hm S.length]
        exact ⟨σ, hbound⟩
      have hself : withEqBound (parityWire a S) S.length = parityWire a S := by
        rw [← parityWire_bound a S]
        rfl
      rw [← hself]
      exact hthreshold
    · have hzero : S.length = 0 := Nat.eq_zero_of_not_pos hm
      have hnil : S = [] := List.eq_nil_of_length_eq_zero hzero
      subst S
      exact (empty_source_not_yes a haPos hS).elim
  have noMap : Set.MapsTo (parityWire a) (parityGap a).no
      (equationGap a d hd ha).no := by
    intro S hS
    change parityWire a S ∈ equationNo a d
    by_cases hm : 0 < S.length
    · have hsource : S ∈
        (GapLin (1 - 1 / (8 * (a : ℝ))) (1 / 2 + 1 / 4)).no := hS
      have hno := (Cslib.Complexity.mem_no_GapLin
        (L := 1 - 1 / (8 * (a : ℝ))) (s := 1 / 2 + 1 / 4) (F := S)).mp hsource
      refine ⟨parityWire_valid a S, ?_⟩
      intro t ht
      obtain ⟨σ, hbound⟩ :=
        (parityWire_iff (a := a) haPos S hm t).mp ht
      have hcount : S.countSat σ ≤ S.length := countSat_le_length S σ
      have hstrict : S.length < 4 * (S.length - S.countSat σ) :=
        no_residual_bound hm hcount (hno.2 σ)
      have hdOne : 1 ≤ d := by omega
      calc
        a * (parityWire a S).2.2.2 = a * S.length := by rw [parityWire_bound]
        _ < 4 * a * (S.length - S.countSat σ) := by nlinarith [hstrict]
        _ ≤ 8 * a * (S.length - S.countSat σ) := by nlinarith
        _ ≤ t := hbound
        _ ≤ d * t := by
          have hmul := Nat.mul_le_mul_right t hdOne
          simpa using hmul
    · have hzero : S.length = 0 := Nat.eq_zero_of_not_pos hm
      have hnil : S = [] := List.eq_nil_of_length_eq_zero hzero
      subst S
      have htarget : parityWire a [] ∈ equationNo a d := by
        refine ⟨parityWire_valid a [], ?_⟩
        intro t ht
        have htOne := (parityWire_empty_iff a t).mp ht
        have htPos : 0 < t := by omega
        have hstored : (parityWire a []).2.2.2 = 0 := by rw [parityWire_empty]
        rw [hstored]
        simpa using Nat.mul_pos hd htPos
      exact htarget
  exact ⟨parityWire a, parityWire_poly a, yesMap, noMap⟩

/-- Every fixed factor `a / d` with `0 < d ≤ a` is hard for the residual equation gap. -/
theorem residual_gap_hard (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    PromiseProblem.NPHard encEq (equationGap a d hd ha) := by
  have haPos : 0 < a := lt_of_lt_of_le hd ha
  have hδ : 0 < 1 / (8 * (a : ℝ)) := by positivity
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have hsep := gap_thresholds_separated a haPos
  have hsource : PromiseProblem.NPHard XORSAT.encoding (parityGap a) := by
    simpa [parityGap] using
      (GapLin_npHard_of_lt (δ := 1 / (8 * (a : ℝ))) (ε := 1 / 4) hδ hε hsep)
  exact PromiseProblem.NPHard.trans hsource (parity_reduction a d hd ha)

/-- Every fixed factor `a / d` with `0 < d ≤ a` is hard for unit-weight cycle localization. -/
theorem cycle_gap_hard (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    PromiseProblem.NPHard encCycle (cycleGap a d hd ha) :=
  transfer_gap a d hd ha (residual_gap_hard a d hd ha)

end TDA.Simplicial.Localization
