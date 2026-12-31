import TDAFrontier.Simplicial.Localization.ExactHardnessExamples
import TDA.Simplicial.Localization.Wire
import TDA.Simplicial.Localization.WireExamples
import TDAFrontier.Simplicial.Localization.Gap
import TDAFrontier.Simplicial.Localization.ParityWire
import TDAFrontier.Simplicial.Localization.GapSource
import TDAFrontier.Simplicial.Localization.Approximation
import CslibFrontier.Computability.Complexity.Reduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Batteries.Tactic.OpenPrivate

namespace TDA.Simplicial.Localization

open Cslib.Complexity Turing.MultiTapeTM

/-- The polynomial-time reduction on the equation-wire problem is reflexive. -/
theorem equationYes_polyTimeReducible_refl (enc : EquationWire ↪ List Bool) :
    Cslib.Complexity.PolyTimeReducible enc enc equationYes equationYes :=
  Cslib.Complexity.PolyTimeReducible.refl enc equationYes

example : PromiseProblem.NPHard encEq (equationGap 2 1 (by norm_num) (by norm_num)) :=
  residual_gap_hard 2 1 (by norm_num) (by norm_num)

example : PromiseProblem.NPHard encCycle (cycleGap 2 1 (by norm_num) (by norm_num)) :=
  cycle_gap_hard 2 1 (by norm_num) (by norm_num)

/-! ### Gap promise fixtures -/

open scoped Matrix

private abbrev gapTriple (k : ℕ) : EquationWire := (3, [], [true, true, true], k)
private abbrev gapEmpty : EquationWire := (0, [], [], 0)
private abbrev gapRepeated : EquationWire := (1, [[0, 0]], [true], 0)
private abbrev gapMalformed : EquationWire := (0, [], [true], 0)

/-- A valid wire whose residual has weight `m` for every assignment is YES exactly from `m`. -/
private theorem yes_iff_of_weight (s : EquationWire) (hs : equationValid s) (m : ℕ)
    (h : ∀ x, wt (decodeTarget s hs + Patch.mat (decodePorts s hs) *ᵥ x) = m) (u : ℕ) :
    withEqBound s u ∈ equationYes ↔ m ≤ u := by
  rw [mem_equationYes_iff]
  constructor
  · rintro ⟨_, x, hx⟩
    exact (h x).symm.trans_le hx
  · intro hu
    exact ⟨hs, 0, (h 0).trans_le hu⟩

private theorem emitted_iff_of_weight (s : EquationWire) (hs : equationValid s) (m : ℕ)
    (h : ∀ x, wt (decodeTarget s hs + Patch.mat (decodePorts s hs) *ᵥ x) = m) (t : ℕ) :
    withCycleBound (emitUnit s) t ∈ cycleYes ↔ 3 * m ≤ t := by
  rw [emitUnit_bound_iff s hs]
  constructor
  · rintro ⟨u, hu, hut⟩
    have := (yes_iff_of_weight s hs m h u).mp hu
    omega
  · intro ht
    exact ⟨m, (yes_iff_of_weight s hs m h m).mpr le_rfl, ht⟩

private theorem source_no_iff_of_weight (s : EquationWire) (hs : equationValid s) (m : ℕ)
    (h : ∀ x, wt (decodeTarget s hs + Patch.mat (decodePorts s hs) *ᵥ x) = m) (a d : ℕ) :
    s ∈ equationNo a d ↔ ∀ t, m ≤ t → a * s.2.2.2 < d * t := by
  change (equationValid s ∧ ∀ t, withEqBound s t ∈ equationYes → a * s.2.2.2 < d * t) ↔ _
  simp only [yes_iff_of_weight s hs m h]
  exact ⟨fun hno => hno.2, fun hno => ⟨hs, hno⟩⟩

private theorem emitted_no_iff_of_weight (s : EquationWire) (hs : equationValid s) (m : ℕ)
    (h : ∀ x, wt (decodeTarget s hs + Patch.mat (decodePorts s hs) *ᵥ x) = m) (a d : ℕ) :
    emitUnit s ∈ cycleNo a d ↔ ∀ t, 3 * m ≤ t → a * (3 * s.2.2.2) < d * t := by
  obtain ⟨hv, hk, -⟩ := emitUnit_decode s hs
  change (cycleValid (emitUnit s) ∧
    ∀ t, withCycleBound (emitUnit s) t ∈ cycleYes → a * (emitUnit s).2.2 < d * t) ↔ _
  rw [hk]
  simp only [emitted_iff_of_weight s hs m h]
  exact ⟨fun hno => hno.2, fun hno => ⟨hv, hno⟩⟩

private theorem gapTriple_valid (k : ℕ) : equationValid (gapTriple k) := by rfl

private theorem gapTriple_weight (k : ℕ) (x : Fin (gapTriple k).2.1.length → F) :
    wt (decodeTarget (gapTriple k) (gapTriple_valid k) +
      Patch.mat (decodePorts (gapTriple k) (gapTriple_valid k)) *ᵥ x) = 3 := by
  have h0 : Patch.mat (decodePorts (gapTriple k) (gapTriple_valid k)) *ᵥ x = 0 :=
    Matrix.mulVec_empty _ _
  have hb : decodeTarget (gapTriple k) (gapTriple_valid k) = fun _ => 1 := by
    funext i
    change Fin 3 at i
    fin_cases i <;> rfl
  rw [h0, add_zero, hb]
  change wt (fun _ : Fin 3 => (1 : F)) = 3
  norm_num [wt, hammingNorm]

private theorem gapEmpty_valid : equationValid gapEmpty := by rfl

private theorem gapEmpty_weight (x : Fin gapEmpty.2.1.length → F) :
    wt (decodeTarget gapEmpty gapEmpty_valid +
      Patch.mat (decodePorts gapEmpty gapEmpty_valid) *ᵥ x) = 0 := by
  change hammingNorm (_ : Fin 0 → F) = 0
  exact hammingNorm_eq_zero.mpr (funext fun i => Fin.elim0 i)

private theorem gapRepeated_valid : equationValid gapRepeated := by rfl

/-- The two occurrences of row `0` cancel over `ZMod 2`. -/
private theorem gapRepeated_matrix :
    Patch.mat (decodePorts gapRepeated gapRepeated_valid) = 0 := by
  ext i j
  rw [mat_decodePorts_apply, Matrix.zero_apply]
  change Fin 1 at i
  change Fin 1 at j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  decide

private theorem gapRepeated_weight (x : Fin gapRepeated.2.1.length → F) :
    wt (decodeTarget gapRepeated gapRepeated_valid +
      Patch.mat (decodePorts gapRepeated gapRepeated_valid) *ᵥ x) = 1 := by
  rw [gapRepeated_matrix, Matrix.zero_mulVec, add_zero]
  have hb : decodeTarget gapRepeated gapRepeated_valid = fun _ => 1 := by
    funext i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  rw [hb]
  change wt (fun _ : Fin 1 => (1 : F)) = 1
  norm_num [wt, hammingNorm]

private theorem gapMalformed_invalid : ¬ equationValid gapMalformed := by decide

private theorem sentinel_invalid : ¬ cycleValid ([[]], [], 0) := by
  intro h
  have hlen := (h.1.1 [] (by simp)).1
  simp at hlen

/-! Fixture 0: three unsupported rows at threshold `2`, factor `3 / 2`. The optima are `3` and
`9` and the thresholds `2` and `6`; both wires are off-promise at the equality `2 * 3 = 3 * 2`
and `2 * 9 = 3 * 6`. -/

example : (emitUnit (gapTriple 2)).2.2 = 6 :=
  (emitUnit_decode (gapTriple 2) (gapTriple_valid 2)).2.1

example (u : ℕ) : withEqBound (gapTriple 2) u ∈ equationYes ↔ 3 ≤ u :=
  yes_iff_of_weight _ _ 3 (gapTriple_weight 2) u

example (t : ℕ) : withCycleBound (emitUnit (gapTriple 2)) t ∈ cycleYes ↔ 9 ≤ t :=
  emitted_iff_of_weight _ _ 3 (gapTriple_weight 2) t

example : gapTriple 2 ∉ (equationGap 3 2 (by norm_num) (by norm_num)).yes := fun h =>
  absurd ((yes_iff_of_weight _ _ 3 (gapTriple_weight 2) 2).mp h) (by decide)

example : gapTriple 2 ∉ (equationGap 3 2 (by norm_num) (by norm_num)).no := fun h =>
  absurd ((source_no_iff_of_weight _ _ 3 (gapTriple_weight 2) 3 2).mp h 3 le_rfl) (by decide)

example : emitUnit (gapTriple 2) ∉ (cycleGap 3 2 (by norm_num) (by norm_num)).yes := fun h =>
  absurd ((emitUnit_iff (gapTriple 2)).mpr h) fun hs =>
    absurd ((yes_iff_of_weight _ _ 3 (gapTriple_weight 2) 2).mp hs) (by decide)

example : emitUnit (gapTriple 2) ∉ (cycleGap 3 2 (by norm_num) (by norm_num)).no := fun h =>
  absurd ((emitted_no_iff_of_weight _ _ 3 (gapTriple_weight 2) 3 2).mp h 9 le_rfl) (by decide)

/-! Fixture 1: the same rows at threshold `3`, factor `1`: YES and not NO on both sides. -/

example : (emitUnit (gapTriple 3)).2.2 = 9 :=
  (emitUnit_decode (gapTriple 3) (gapTriple_valid 3)).2.1

private theorem gapTriple_yes : gapTriple 3 ∈ (equationGap 1 1 (by norm_num) le_rfl).yes :=
  (yes_iff_of_weight _ _ 3 (gapTriple_weight 3) 3).mpr le_rfl

private theorem gapTriple_emitted_yes :
    emitUnit (gapTriple 3) ∈ (cycleGap 1 1 (by norm_num) le_rfl).yes :=
  (emitUnit_iff (gapTriple 3)).mp gapTriple_yes

example : gapTriple 3 ∉ (equationGap 1 1 (by norm_num) le_rfl).no :=
  Set.disjoint_left.mp (equationGap 1 1 (by norm_num) le_rfl).disjoint gapTriple_yes

example : emitUnit (gapTriple 3) ∉ (cycleGap 1 1 (by norm_num) le_rfl).no :=
  Set.disjoint_left.mp (cycleGap 1 1 (by norm_num) le_rfl).disjoint gapTriple_emitted_yes

/-! Fixture 2: the empty system at threshold `0`, factor `1`: both optima are zero and both
wires are YES and not NO. -/

example : (emitUnit gapEmpty).2.2 = 0 :=
  (emitUnit_decode gapEmpty gapEmpty_valid).2.1

private theorem gapEmpty_yes : gapEmpty ∈ (equationGap 1 1 (by norm_num) le_rfl).yes :=
  (yes_iff_of_weight _ _ 0 gapEmpty_weight 0).mpr le_rfl

private theorem gapEmpty_emitted_yes :
    emitUnit gapEmpty ∈ (cycleGap 1 1 (by norm_num) le_rfl).yes :=
  (emitUnit_iff gapEmpty).mp gapEmpty_yes

example : gapEmpty ∉ (equationGap 1 1 (by norm_num) le_rfl).no :=
  Set.disjoint_left.mp (equationGap 1 1 (by norm_num) le_rfl).disjoint gapEmpty_yes

example : emitUnit gapEmpty ∉ (cycleGap 1 1 (by norm_num) le_rfl).no :=
  Set.disjoint_left.mp (cycleGap 1 1 (by norm_num) le_rfl).disjoint gapEmpty_emitted_yes

/-! Fixture 3: one row with a repeated occurrence in one column, threshold `0`, factor `3 / 2`.
The occurrences cancel, the optima are `1` and `3`, and both wires are strict NO instances.
The emitted wire is infeasible at the replacement threshold `2` and feasible at `4`. -/

example : (emitUnit gapRepeated).2.2 = 0 :=
  (emitUnit_decode gapRepeated gapRepeated_valid).2.1

example (u : ℕ) : withEqBound gapRepeated u ∈ equationYes ↔ 1 ≤ u :=
  yes_iff_of_weight _ _ 1 gapRepeated_weight u

example (t : ℕ) : withCycleBound (emitUnit gapRepeated) t ∈ cycleYes ↔ 3 ≤ t :=
  emitted_iff_of_weight _ _ 1 gapRepeated_weight t

example : gapRepeated ∈ (equationGap 3 2 (by norm_num) (by norm_num)).no :=
  (source_no_iff_of_weight _ _ 1 gapRepeated_weight 3 2).mpr fun t ht => by
    change 3 * 0 < 2 * t
    omega

example : emitUnit gapRepeated ∈ (cycleGap 3 2 (by norm_num) (by norm_num)).no :=
  (emitted_no_iff_of_weight _ _ 1 gapRepeated_weight 3 2).mpr fun t ht => by
    change 3 * (3 * 0) < 2 * t
    omega

example : gapRepeated ∉ (equationGap 3 2 (by norm_num) (by norm_num)).yes := fun h =>
  absurd ((yes_iff_of_weight _ _ 1 gapRepeated_weight 0).mp h) (by decide)

example : emitUnit gapRepeated ∉ (cycleGap 3 2 (by norm_num) (by norm_num)).yes := fun h =>
  absurd ((emitUnit_iff gapRepeated).mpr h) fun hs =>
    absurd ((yes_iff_of_weight _ _ 1 gapRepeated_weight 0).mp hs) (by decide)

example : withCycleBound (emitUnit gapRepeated) 2 ∉ cycleYes ∧
    withCycleBound (emitUnit gapRepeated) 4 ∈ cycleYes :=
  ⟨fun h => absurd ((emitted_iff_of_weight _ _ 1 gapRepeated_weight 2).mp h) (by decide),
    (emitted_iff_of_weight _ _ 1 gapRepeated_weight 4).mpr (by decide)⟩

/-! Fixture 4: zero rows with one target bit. The source is invalid, its emitted wire is the
empty-face sentinel, and both lie in neither promise set, for factor `3 / 2` and for every
other allowed factor. -/

example : emitUnit gapMalformed = ([[]], [], 0) :=
  emitUnit_of_not_valid _ gapMalformed_invalid

private theorem gapMalformed_off_promise (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    gapMalformed ∉ (equationGap a d hd ha).yes ∧ gapMalformed ∉ (equationGap a d hd ha).no ∧
      emitUnit gapMalformed ∉ (cycleGap a d hd ha).yes ∧
      emitUnit gapMalformed ∉ (cycleGap a d hd ha).no := by
  rw [emitUnit_of_not_valid _ gapMalformed_invalid]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hv, -⟩
    exact gapMalformed_invalid hv
  · rintro ⟨hv, -⟩
    exact gapMalformed_invalid hv
  · rintro ⟨hv, -⟩
    exact sentinel_invalid hv
  · rintro ⟨hv, -⟩
    exact sentinel_invalid hv

example :
    gapMalformed ∉ (equationGap 3 2 (by norm_num) (by norm_num)).yes ∧
      gapMalformed ∉ (equationGap 3 2 (by norm_num) (by norm_num)).no ∧
      emitUnit gapMalformed ∉ (cycleGap 3 2 (by norm_num) (by norm_num)).yes ∧
      emitUnit gapMalformed ∉ (cycleGap 3 2 (by norm_num) (by norm_num)).no :=
  gapMalformed_off_promise 3 2 (by norm_num) (by norm_num)

/-! ### Semantic parity-wire fixtures -/

private abbrev parityOneBad : Cslib.Complexity.XORSAT.System := [⟨[], true⟩]
private abbrev parityTwoBad : Cslib.Complexity.XORSAT.System := [⟨[], true⟩, ⟨[], true⟩]
private abbrev parityCancelled : Cslib.Complexity.XORSAT.System := [⟨[7, 7], true⟩]
private abbrev parityHugeLabel : Cslib.Complexity.XORSAT.System := [⟨[2 ^ 100], true⟩]
private abbrev parityEncounterOrder : Cslib.Complexity.XORSAT.System :=
  [⟨[9], true⟩, ⟨[2], false⟩]
private abbrev parityZeroFactor : Cslib.Complexity.XORSAT.System := [⟨[3], true⟩]

example : parityWire 2 parityOneBad = (16, [], List.replicate 16 true, 1) := rfl

example : parityWire 2 parityTwoBad = (32, [], List.replicate 32 true, 2) := rfl

example : parityWire 2 parityCancelled = (16, [[]], List.replicate 16 true, 1) := rfl

example : parityWire 2 parityHugeLabel = (16, [List.range 16], List.replicate 16 true, 1) := rfl

example : parityWire 2 [] = (1, [], [true], 0) := parityWire_empty 2

example : parityWire 2 parityEncounterOrder =
    (32, [List.range 16, (List.range 16).map (16 + ·)],
      List.replicate 16 true ++ List.replicate 16 false, 2) := rfl

example : parityWire 0 parityZeroFactor = (0, [[]], [], 1) := rfl

private theorem parityOneBad_min (a : ℕ) (ha : 0 < a) (t : ℕ) :
    withEqBound (parityWire a parityOneBad) t ∈ equationYes ↔ 8 * a ≤ t := by
  rw [parityWire_iff (a := a) ha parityOneBad (by simp [parityOneBad]) t]
  constructor
  · rintro ⟨σ, hσ⟩
    simpa [parityOneBad, Cslib.Logic.PL.AffineSystem.countSat,
      Cslib.Logic.PL.AffineEquation.Holds] using hσ
  · intro ht
    refine ⟨fun _ => false, ?_⟩
    simpa [parityOneBad, Cslib.Logic.PL.AffineSystem.countSat,
      Cslib.Logic.PL.AffineEquation.Holds] using ht

private theorem parityTwoBad_min (t : ℕ) :
    withEqBound (parityWire 2 parityTwoBad) t ∈ equationYes ↔ 32 ≤ t := by
  rw [parityWire_iff (a := 2) (by norm_num) parityTwoBad (by simp [parityTwoBad]) t]
  constructor
  · rintro ⟨σ, hσ⟩
    simpa [parityTwoBad, Cslib.Logic.PL.AffineSystem.countSat,
      Cslib.Logic.PL.AffineEquation.Holds] using hσ
  · intro ht
    refine ⟨fun _ => false, ?_⟩
    simpa [parityTwoBad, Cslib.Logic.PL.AffineSystem.countSat,
      Cslib.Logic.PL.AffineEquation.Holds] using ht

private theorem parityCancelled_min (t : ℕ) :
    withEqBound (parityWire 2 parityCancelled) t ∈ equationYes ↔ 16 ≤ t := by
  rw [parityWire_iff (a := 2) (by norm_num) parityCancelled (by simp [parityCancelled]) t]
  constructor
  · rintro ⟨σ, hσ⟩
    simpa [parityCancelled, Cslib.Logic.PL.AffineSystem.countSat,
      Cslib.Logic.PL.AffineEquation.Holds, Bool.add_eq_xor] using hσ
  · intro ht
    refine ⟨fun _ => false, ?_⟩
    have hcount : Cslib.Logic.PL.AffineSystem.countSat parityCancelled
        (fun _ => false) = 0 := by decide
    simpa [hcount] using ht

private theorem parityHugeLabel_min :
    withEqBound (parityWire 2 parityHugeLabel) 0 ∈ equationYes := by
  rw [parityWire_iff (a := 2) (by norm_num) parityHugeLabel (by simp [parityHugeLabel]) 0]
  refine ⟨fun _ => true, ?_⟩
  simp [parityHugeLabel, Cslib.Logic.PL.AffineSystem.countSat,
    Cslib.Logic.PL.AffineEquation.Holds]

private theorem parityEncounterOrder_min :
    withEqBound (parityWire 2 parityEncounterOrder) 0 ∈ equationYes := by
  rw [parityWire_iff (a := 2) (by norm_num) parityEncounterOrder
    (by simp [parityEncounterOrder]) 0]
  refine ⟨fun v => if v = 9 then true else false, ?_⟩
  simp [parityEncounterOrder, Cslib.Logic.PL.AffineSystem.countSat,
    Cslib.Logic.PL.AffineEquation.Holds]

example (t : ℕ) : withEqBound (parityWire 2 parityOneBad) t ∈ equationYes ↔ 16 ≤ t :=
  parityOneBad_min 2 (by norm_num) t

example : withEqBound (parityWire 2 parityTwoBad) 32 ∈ equationYes :=
  (parityTwoBad_min 32).2 le_rfl

example (t : ℕ) : withEqBound (parityWire 2 parityCancelled) t ∈ equationYes ↔ 16 ≤ t :=
  parityCancelled_min t

example : withEqBound (parityWire 2 parityHugeLabel) 0 ∈ equationYes := parityHugeLabel_min

example (t : ℕ) : withEqBound (parityWire 2 []) t ∈ equationYes ↔ 1 ≤ t :=
  parityWire_empty_iff 2 t

example : withEqBound (parityWire 2 parityEncounterOrder) 0 ∈ equationYes :=
  parityEncounterOrder_min

example : withEqBound (parityWire 0 parityZeroFactor) 0 ∈ equationYes := by
  rw [mem_equationYes_iff]
  have hvalid : equationValid (withEqBound (parityWire 0 parityZeroFactor) 0) := by
    change equationValid (0, [[]], [], 0)
    decide
  refine ⟨hvalid, ?_⟩
  refine ⟨fun _ => 0, ?_⟩
  have hz : decodeTarget (withEqBound (parityWire 0 parityZeroFactor) 0)
      hvalid +
        Patch.mat (decodePorts (withEqBound (parityWire 0 parityZeroFactor) 0)
          hvalid) *ᵥ
          (fun _ => 0) = 0 := by
    funext i
    exact Fin.elim0 i
  rw [hz]
  simp [wt, hammingNorm]

example : withEqBound (parityWire 2 parityOneBad) 15 ∉ equationYes := by
  intro h
  have hmin := (parityOneBad_min 2 (by norm_num) 15).mp h
  omega

example : withEqBound (parityWire 2 parityOneBad) 16 ∈ equationYes :=
  (parityOneBad_min 2 (by norm_num) 16).2 le_rfl

example : withEqBound (parityWire 2 []) 0 ∉ equationYes := by
  intro h
  have hmin := (parityWire_empty_iff 2 0).mp h
  omega

example : withEqBound (parityWire 2 []) 1 ∈ equationYes :=
  (parityWire_empty_iff 2 1).2 le_rfl

/-! ### Fixed-factor GapLin fixtures -/

private abbrev gapTautology : Cslib.Logic.PL.AffineEquation ℕ := ⟨[], false⟩
private abbrev gapContradiction : Cslib.Logic.PL.AffineEquation ℕ := ⟨[], true⟩

private def exactYesSystem (a : ℕ) : XORSAT.System :=
  List.replicate (8 * a - 1) gapTautology ++ [gapContradiction]

private theorem exactYesSystem_count (a : ℕ) (σ : ℕ → Bool) :
    (exactYesSystem a).countSat σ = 8 * a - 1 := by
  have hgood : decide (gapTautology.Holds σ) = true := by rfl
  have hbad : decide (gapContradiction.Holds σ) = false := by rfl
  simp [Cslib.Logic.PL.AffineSystem.countSat, exactYesSystem, List.countP_append,
    List.countP_replicate, hgood, hbad]

private theorem exactYesSystem_length (a : ℕ) (ha : 0 < a) :
    (exactYesSystem a).length = 8 * a := by
  simp only [exactYesSystem, List.length_append, List.length_replicate, List.length_singleton]
  exact Nat.sub_add_cancel (by omega : 1 ≤ 8 * a)

private theorem gapThresholdsSeparatedExample (a : ℕ) (ha : 0 < a) :
    1 / 2 + 1 / 4 ≤ 1 - 1 / (8 * (a : ℝ)) := by
  have ha' : 1 ≤ a := by omega
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha'
  have hden : (0 : ℝ) < 8 * (a : ℝ) := by positivity
  have hδ : (1 : ℝ) / (8 * (a : ℝ)) ≤ 1 / 8 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  linarith

private theorem exactYesSystem_mem (a : ℕ) (ha : 0 < a) :
    exactYesSystem a ∈ (parityGap a).yes := by
  change exactYesSystem a ∈
    (GapLin (1 - 1 / (8 * (a : ℝ))) (1 / 2 + 1 / 4)).yes
  rw [Cslib.Complexity.mem_yes_GapLin]
  refine ⟨fun _ => false, ?_⟩
  rw [exactYesSystem_count, exactYesSystem_length a ha]
  push_cast
  have hden : (0 : ℝ) < 8 * (a : ℝ) := by positivity
  have hcast : ((8 * a - 1 : ℕ) : ℝ) = 8 * (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 8 * a)]
    push_cast
    rfl
  have hboundary : ((8 * a - 1 : ℕ) : ℝ) / (8 * (a : ℝ)) =
      1 - 1 / (8 * (a : ℝ)) := by
    rw [hcast]
    field_simp [ne_of_gt hden]
  rw [hboundary]

private theorem exactYesWire_mem (a : ℕ) (ha : 0 < a) :
    parityWire a (exactYesSystem a) ∈ equationYes := by
  have hm : 0 < (exactYesSystem a).length := by
    rw [exactYesSystem_length a ha]
    omega
  have hyes : withEqBound (parityWire a (exactYesSystem a))
      (exactYesSystem a).length ∈ equationYes := by
    rw [parityWire_iff (a := a) ha (exactYesSystem a) hm
      (exactYesSystem a).length]
    refine ⟨fun _ => false, ?_⟩
    rw [exactYesSystem_length a ha, exactYesSystem_count]
    have hdiff : 8 * a - (8 * a - 1) = 1 := by omega
    rw [hdiff]
    omega
  have hself : withEqBound (parityWire a (exactYesSystem a))
      (exactYesSystem a).length = parityWire a (exactYesSystem a) := by
    rw [← parityWire_bound a (exactYesSystem a)]
    rfl
  rw [← hself]
  exact hyes

private theorem exactYesWire_min (a : ℕ) (ha : 0 < a) (t : ℕ) :
    withEqBound (parityWire a (exactYesSystem a)) t ∈ equationYes ↔ 8 * a ≤ t := by
  rw [parityWire_iff (a := a) ha (exactYesSystem a)
    (by rw [exactYesSystem_length a ha]; omega) t]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [exactYesSystem_length a ha, exactYesSystem_count] at hσ
    have hdiff : 8 * a - (8 * a - 1) = 1 := by omega
    simpa [hdiff] using hσ
  · intro ht
    refine ⟨fun _ => false, ?_⟩
    rw [exactYesSystem_length a ha, exactYesSystem_count]
    have hdiff : 8 * a - (8 * a - 1) = 1 := by omega
    simpa [hdiff] using ht

private abbrev oneInconsistent : XORSAT.System := [gapContradiction]

private theorem oneInconsistent_min (a : ℕ) (ha : 0 < a) (t : ℕ) :
    withEqBound (parityWire a oneInconsistent) t ∈ equationYes ↔ 8 * a ≤ t := by
  simpa [oneInconsistent, parityOneBad] using parityOneBad_min a ha t

private theorem emitUnit_min {s : EquationWire} (hs : equationValid s) (k : ℕ)
    (hmin : ∀ u, withEqBound s u ∈ equationYes ↔ k ≤ u) (t : ℕ) :
    withCycleBound (emitUnit s) t ∈ cycleYes ↔ 3 * k ≤ t := by
  rw [emitUnit_bound_iff s hs t]
  constructor
  · rintro ⟨u, hu, hut⟩
    have hku := (hmin u).mp hu
    omega
  · intro ht
    refine ⟨k, (hmin k).mpr le_rfl, ?_⟩
    omega

private theorem oneInconsistent_source_no (a : ℕ) (ha : 0 < a) :
    oneInconsistent ∈ (parityGap a).no := by
  change oneInconsistent ∈
    (GapLin (1 - 1 / (8 * (a : ℝ))) (1 / 2 + 1 / 4)).no
  rw [Cslib.Complexity.mem_no_GapLin]
  constructor
  · exact gapThresholdsSeparatedExample a ha
  · intro σ
    norm_num [oneInconsistent, Cslib.Logic.PL.AffineSystem.countSat,
      Cslib.Logic.PL.AffineEquation.Holds, gapContradiction]

private theorem oneInconsistent_wire_no (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    parityWire a oneInconsistent ∈ equationNo a d := by
  have haPos : 0 < a := lt_of_lt_of_le hd ha
  refine ⟨parityWire_valid a oneInconsistent, ?_⟩
  intro t ht
  have hmin := (oneInconsistent_min a haPos t).mp ht
  have hstored : (parityWire a oneInconsistent).2.2.2 = 1 := by
    simpa [oneInconsistent] using parityWire_bound a oneInconsistent
  have hdOne : 1 ≤ d := by omega
  have hdt : t ≤ d * t := by
    calc
      t = 1 * t := by simp
      _ ≤ d * t := Nat.mul_le_mul_right t hdOne
  calc
    a * (parityWire a oneInconsistent).2.2.2 = a * 1 := by rw [hstored]
    _ = a := by simp
    _ < 8 * a := by omega
    _ ≤ t := hmin
    _ ≤ d * t := hdt

private abbrev threeTautologiesOneInconsistent : XORSAT.System :=
  [gapTautology, gapTautology, gapTautology, gapContradiction]

private theorem threeTautologiesOneInconsistent_count (σ : ℕ → Bool) :
    threeTautologiesOneInconsistent.countSat σ = 3 := by
  change List.countP (fun e => decide (e.Holds σ))
    [gapTautology, gapTautology, gapTautology, gapContradiction] = 3
  simp only [List.countP_cons]
  have hgood : decide (gapTautology.Holds σ) = true := by rfl
  have hbad : decide (gapContradiction.Holds σ) = false := by rfl
  simp [hgood, hbad]

example : PromiseProblem.PolyTimeReducible XORSAT.encoding encEq (parityGap 1)
    (equationGap 1 1 (by norm_num) (by norm_num)) :=
  parity_reduction 1 1 (by norm_num) (by norm_num)

example : PromiseProblem.PolyTimeReducible XORSAT.encoding encEq (parityGap 3)
    (equationGap 3 2 (by norm_num) (by norm_num)) :=
  parity_reduction 3 2 (by norm_num) (by norm_num)

example : PromiseProblem.PolyTimeReducible XORSAT.encoding encEq (parityGap 10)
    (equationGap 10 1 (by norm_num) (by norm_num)) :=
  parity_reduction 10 1 (by norm_num) (by norm_num)

example : exactYesSystem 1 ∈ (parityGap 1).yes := exactYesSystem_mem 1 (by norm_num)
example : exactYesSystem 3 ∈ (parityGap 3).yes := exactYesSystem_mem 3 (by norm_num)
example : exactYesSystem 10 ∈ (parityGap 10).yes := exactYesSystem_mem 10 (by norm_num)

example : parityWire 1 (exactYesSystem 1) ∈ equationYes := exactYesWire_mem 1 (by norm_num)
example : parityWire 3 (exactYesSystem 3) ∈ equationYes := exactYesWire_mem 3 (by norm_num)
example : parityWire 10 (exactYesSystem 10) ∈ equationYes := exactYesWire_mem 10 (by norm_num)

example (t : ℕ) : withEqBound (parityWire 1 (exactYesSystem 1)) t ∈ equationYes ↔ 8 ≤ t := by
  simpa using exactYesWire_min 1 (by norm_num) t
example (t : ℕ) : withEqBound (parityWire 3 (exactYesSystem 3)) t ∈ equationYes ↔ 24 ≤ t := by
  simpa using exactYesWire_min 3 (by norm_num) t
example (t : ℕ) : withEqBound (parityWire 10 (exactYesSystem 10)) t ∈ equationYes ↔ 80 ≤ t := by
  simpa using exactYesWire_min 10 (by norm_num) t

example : oneInconsistent ∈ (parityGap 1).no := oneInconsistent_source_no 1 (by norm_num)
example : oneInconsistent ∈ (parityGap 3).no := oneInconsistent_source_no 3 (by norm_num)
example : oneInconsistent ∈ (parityGap 10).no := oneInconsistent_source_no 10 (by norm_num)
example : parityWire 1 oneInconsistent ∈ (equationGap 1 1 (by norm_num) (by norm_num)).no :=
  oneInconsistent_wire_no 1 1 (by norm_num) (by norm_num)
example : parityWire 3 oneInconsistent ∈ (equationGap 3 2 (by norm_num) (by norm_num)).no :=
  oneInconsistent_wire_no 3 2 (by norm_num) (by norm_num)
example : parityWire 10 oneInconsistent ∈ (equationGap 10 1 (by norm_num) (by norm_num)).no :=
  oneInconsistent_wire_no 10 1 (by norm_num) (by norm_num)

example (t : ℕ) :
    withCycleBound (emitUnit (parityWire 1 (exactYesSystem 1))) t ∈ cycleYes ↔ 24 ≤ t := by
  simpa using emitUnit_min (s := parityWire 1 (exactYesSystem 1))
    (parityWire_valid 1 (exactYesSystem 1)) 8 (exactYesWire_min 1 (by norm_num)) t
example (t : ℕ) :
    withCycleBound (emitUnit (parityWire 3 (exactYesSystem 3))) t ∈ cycleYes ↔ 72 ≤ t := by
  simpa using emitUnit_min (s := parityWire 3 (exactYesSystem 3))
    (parityWire_valid 3 (exactYesSystem 3)) 24 (exactYesWire_min 3 (by norm_num)) t
example (t : ℕ) :
    withCycleBound (emitUnit (parityWire 10 (exactYesSystem 10))) t ∈ cycleYes ↔ 240 ≤ t := by
  simpa using emitUnit_min (s := parityWire 10 (exactYesSystem 10))
    (parityWire_valid 10 (exactYesSystem 10)) 80 (exactYesWire_min 10 (by norm_num)) t

example (t : ℕ) :
    withCycleBound (emitUnit (parityWire 1 oneInconsistent)) t ∈ cycleYes ↔ 24 ≤ t := by
  simpa using emitUnit_min (s := parityWire 1 oneInconsistent)
    (parityWire_valid 1 oneInconsistent) 8 (oneInconsistent_min 1 (by norm_num)) t
example (t : ℕ) :
    withCycleBound (emitUnit (parityWire 3 oneInconsistent)) t ∈ cycleYes ↔ 72 ≤ t := by
  simpa using emitUnit_min (s := parityWire 3 oneInconsistent)
    (parityWire_valid 3 oneInconsistent) 24 (oneInconsistent_min 3 (by norm_num)) t
example (t : ℕ) :
    withCycleBound (emitUnit (parityWire 10 oneInconsistent)) t ∈ cycleYes ↔ 240 ≤ t := by
  simpa using emitUnit_min (s := parityWire 10 oneInconsistent)
    (parityWire_valid 10 oneInconsistent) 80 (oneInconsistent_min 10 (by norm_num)) t

example (t : ℕ) : withEqBound (parityWire 1 oneInconsistent) t ∈ equationYes ↔ 8 ≤ t :=
  oneInconsistent_min 1 (by norm_num) t
example (t : ℕ) : withEqBound (parityWire 3 oneInconsistent) t ∈ equationYes ↔ 24 ≤ t := by
  simpa using oneInconsistent_min 3 (by norm_num) t
example (t : ℕ) : withEqBound (parityWire 10 oneInconsistent) t ∈ equationYes ↔ 80 ≤ t := by
  simpa using oneInconsistent_min 10 (by norm_num) t

example (σ : ℕ → Bool) : threeTautologiesOneInconsistent.countSat σ = 3 :=
  threeTautologiesOneInconsistent_count σ

example : threeTautologiesOneInconsistent ∉ (parityGap 1).yes := by
  intro h
  change threeTautologiesOneInconsistent ∈
    (GapLin (1 - 1 / (8 * (1 : ℝ))) (1 / 2 + 1 / 4)).yes at h
  rw [Cslib.Complexity.mem_yes_GapLin] at h
  rcases h with ⟨σ, hσ⟩
  norm_num [threeTautologiesOneInconsistent_count] at hσ

example : threeTautologiesOneInconsistent ∉ (parityGap 1).no := by
  intro h
  change threeTautologiesOneInconsistent ∈
    (GapLin (1 - 1 / (8 * (1 : ℝ))) (1 / 2 + 1 / 4)).no at h
  rw [Cslib.Complexity.mem_no_GapLin] at h
  rcases h with ⟨_, hno⟩
  have h := hno (fun _ => false)
  norm_num [threeTautologiesOneInconsistent_count] at h

example : ([] : XORSAT.System) ∉ (parityGap 1).yes := by
  intro h
  change ([] : XORSAT.System) ∈
    (GapLin (1 - 1 / (8 * (1 : ℝ))) (1 / 2 + 1 / 4)).yes at h
  rw [Cslib.Complexity.mem_yes_GapLin] at h
  rcases h with ⟨σ, hσ⟩
  norm_num [Cslib.Logic.PL.AffineSystem.countSat] at hσ

example : ([] : XORSAT.System) ∈ (parityGap 1).no := by
  change ([] : XORSAT.System) ∈
    (GapLin (1 - 1 / (8 * (1 : ℝ))) (1 / 2 + 1 / 4)).no
  rw [Cslib.Complexity.mem_no_GapLin]
  constructor <;> norm_num [Cslib.Logic.PL.AffineSystem.countSat]

example : ([] : XORSAT.System) ∉ (parityGap 10).yes := by
  intro h
  change ([] : XORSAT.System) ∈
    (GapLin (1 - 1 / (8 * (10 : ℝ))) (1 / 2 + 1 / 4)).yes at h
  rw [Cslib.Complexity.mem_yes_GapLin] at h
  rcases h with ⟨σ, hσ⟩
  norm_num [Cslib.Logic.PL.AffineSystem.countSat] at hσ

example : ([] : XORSAT.System) ∈ (parityGap 10).no := by
  change ([] : XORSAT.System) ∈
    (GapLin (1 - 1 / (8 * (10 : ℝ))) (1 / 2 + 1 / 4)).no
  rw [Cslib.Complexity.mem_no_GapLin]
  constructor <;> norm_num [Cslib.Logic.PL.AffineSystem.countSat]

example : parityWire 10 [] = (1, [], [true], 0) := parityWire_empty 10

example : (parityWire 10 []).2.2.2 = 0 := by rw [parityWire_empty]

example : parityWire 10 [] ∈ (equationGap 10 1 (by norm_num) (by norm_num)).no := by
  refine ⟨parityWire_valid 10 [], ?_⟩
  intro t ht
  have htOne := (parityWire_empty_iff 10 t).mp ht
  have htPos : 0 < t := by omega
  rw [parityWire_empty]
  simpa using htPos

example (t : ℕ) : withEqBound (parityWire 10 []) t ∈ equationYes ↔ 1 ≤ t :=
  parityWire_empty_iff 10 t

example (t : ℕ) : withCycleBound (emitUnit (parityWire 10 [])) t ∈ cycleYes ↔ 3 ≤ t :=
  emitUnit_min (s := parityWire 10 []) (parityWire_valid 10 []) 1
    (fun u => parityWire_empty_iff 10 u) t

/-! ### Fixed-factor approximation fixtures -/

open private wireSyntax wireComplex wireEdgeEquiv wireChain wireChain_at decodedCycle castCycle
  cycleValid_retarget from TDA.Simplicial.Localization.Wire
open private emptyTarget_yes emptyFace_rejected filledTriangleFaces filledTriangleTrue
  filledTriangleTrue_valid from TDA.Simplicial.Localization.WireExamples

private abbrev approximationEmpty : CycleWire := ([], [], 0)
private abbrev approximationMalformed : CycleWire := ([[]], [], 0)

example : withCycleBound approximationEmpty 0 ∈ cycleYes :=
  emptyTarget_yes

example (a d : ℕ) (hd : 0 < d) (v : CycleWire → ℕ) (hv : Approximates a d v) :
    v approximationEmpty = 0 := by
  have h := (hv approximationEmpty ⟨0, emptyTarget_yes⟩).2 0 emptyTarget_yes
  rw [Nat.mul_zero] at h
  by_contra hne
  exact (Nat.not_lt_of_ge h) (Nat.mul_pos hd (Nat.pos_of_ne_zero hne))

example : withCycleBound filledTriangleTrue 0 ∈ cycleYes :=
  filledTriangle_zero_support_feasible

private abbrev triangleBoundaryFaces : List (List ℕ) :=
  [[0], [1], [2], [0, 1], [0, 2], [1, 2]]

private abbrev unfilledTriangleWire (t : ℕ) : CycleWire :=
  (triangleBoundaryFaces, [true, true, true], t)

private theorem triangleBoundary_mem_filled {q : List ℕ} (h : q ∈ triangleBoundaryFaces) :
    q ∈ filledTriangleFaces := by
  simp [triangleBoundaryFaces] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem triangleBoundary_card_le {q : List ℕ} (h : q ∈ triangleBoundaryFaces) :
    q.toFinset.card ≤ 2 := by
  simp [triangleBoundaryFaces] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem unfilledTriangleWire_valid : cycleValid (unfilledTriangleWire 0) := by
  have hfilled := filledTriangleTrue_valid.1
  refine ⟨⟨?_, ?_, ?_, rfl⟩, ?_⟩
  · intro q hq
    exact hfilled.1 q (triangleBoundary_mem_filled hq)
  · change triangleBoundaryFaces.Nodup
    decide
  · intro q hq u hu
    have huSub := Finset.mem_powerset.mp (Finset.mem_erase.mp hu).2
    have hcard := (Finset.card_le_card huSub).trans (triangleBoundary_card_le hq)
    obtain ⟨p, hp, hpu⟩ := hfilled.2.2.1 q (triangleBoundary_mem_filled hq) u hu
    have hnot : p ≠ [0, 1, 2] := by
      intro hp'
      subst p
      have hc : u.card = 3 :=
        (congrArg Finset.card hpu).symm.trans (by decide)
      omega
    exact ⟨p, by simpa [filledTriangleTrue, filledTriangleFaces, hnot] using hp, hpu⟩
  · intro v hv
    obtain ⟨q, hq, hqv⟩ := List.mem_flatten.mp hv
    exact filledTriangleTrue_valid.2 v
      (List.mem_flatten.mpr ⟨q, triangleBoundary_mem_filled hq, hqv⟩)

private theorem unfilledTriangle_complex_eq :
    wireComplex (unfilledTriangleWire 0) unfilledTriangleWire_valid.1 =
      InternalLocalizationFixtures.unfilled := by
  let C : FiniteComplex 3 := wireComplex (unfilledTriangleWire 0) unfilledTriangleWire_valid.1
  change C = InternalLocalizationFixtures.unfilled
  have hfaces : C.faces = InternalLocalizationFixtures.unfilled.faces := by
    dsimp only [C]
    decide +kernel
  cases hC : C with
  | mk faces hnonempty hdownClosed =>
    cases hU : InternalLocalizationFixtures.unfilled with
    | mk triangleFaces htriangleNonempty htriangleDownClosed =>
      have hfaces' : faces = triangleFaces := by simpa [hC, hU] using hfaces
      subst triangleFaces
      rfl

private theorem unfilledTriangle_cycle_eq
    (h : wireComplex (unfilledTriangleWire 0) unfilledTriangleWire_valid.1 =
      InternalLocalizationFixtures.unfilled) :
    castCycle h (decodedCycle (unfilledTriangleWire 0) unfilledTriangleWire_valid) =
      InternalLocalizationFixtures.onesCycle InternalLocalizationFixtures.unfilled
        InternalLocalizationFixtures.unfilled_skel := by
  cases h
  apply Subtype.ext
  funext e
  let edges := wireEdgeEquiv (unfilledTriangleWire 0) unfilledTriangleWire_valid.1
  obtain ⟨i, rfl⟩ := edges.surjective e
  change wireChain (unfilledTriangleWire 0) unfilledTriangleWire_valid.1 (edges i) = 1
  exact (wireChain_at (unfilledTriangleWire 0) unfilledTriangleWire_valid.1 i).trans
    (by fin_cases i <;> rfl)

private theorem attainable_cast {n : ℕ} {C D : FiniteComplex n} (h : C = D)
    (z : Cycle1 C) (t : ℕ) :
    attainable C (fun _ => 1) z t ↔ attainable D (fun _ => 1) (castCycle h z) t := by
  cases h
  rfl

private theorem unfilledTriangleWire_yes_iff (t : ℕ) :
    withCycleBound (unfilledTriangleWire 0) t ∈ cycleYes ↔ 3 ≤ t := by
  have hretarget : withCycleBound (unfilledTriangleWire 0) t ∈ cycleYes ↔
      attainable _ (fun _ => 1)
        (decodedCycle (unfilledTriangleWire 0) unfilledTriangleWire_valid) t :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨unfilledTriangleWire_valid, h⟩⟩
  refine hretarget.trans ((attainable_cast unfilledTriangle_complex_eq _ t).trans ?_)
  rw [unfilledTriangle_cycle_eq]
  constructor
  · intro ht
    by_contra h
    exact InternalLocalizationFixtures.unfilled_not_two
      (attainable_mono _ _ (show t ≤ 2 by omega) ht)
  · intro ht
    exact attainable_mono _ _ ht InternalLocalizationFixtures.unfilled_three

example (a d : ℕ) (hd : 0 < d) : unfilledTriangleWire 0 ∈ cycleNo a d := by
  refine ⟨unfilledTriangleWire_valid, fun t ht => ?_⟩
  have ht' := (unfilledTriangleWire_yes_iff t).mp ht
  change a * 0 < d * t
  rw [Nat.mul_zero]
  exact Nat.mul_pos hd (by omega)

example (a : ℕ) (x : CycleWire) : x ∉ cycleNo a 0 := by
  intro h
  obtain ⟨t, ht⟩ := cycleNo_has_feasible a 0 x h
  have hlt := h.2 t ht
  rw [Nat.zero_mul] at hlt
  exact Nat.not_lt_zero _ hlt

private def boundaryEstimate (_ : CycleWire) : ℕ := 6

example :
    withCycleBound (unfilledTriangleWire 3) 3 ∈ cycleYes ∧
      withCycleBound (unfilledTriangleWire 3) (boundaryEstimate (unfilledTriangleWire 3))
        ∈ cycleYes ∧
      decide (1 * boundaryEstimate (unfilledTriangleWire 3) ≤
        2 * (unfilledTriangleWire 3).2.2) = true :=
  ⟨(unfilledTriangleWire_yes_iff 3).mpr le_rfl,
    (unfilledTriangleWire_yes_iff 6).mpr (by decide), by decide⟩

private theorem approximationMalformed_no_threshold :
    ¬ ∃ t, withCycleBound approximationMalformed t ∈ cycleYes := by
  rintro ⟨t, hv, _⟩
  exact emptyFace_rejected ((cycleValid_retarget approximationMalformed t).mp hv)

example (a d : ℕ) (v : CycleWire → ℕ) :
    (∃ t, withCycleBound approximationMalformed t ∈ cycleYes) →
      withCycleBound approximationMalformed (v approximationMalformed) ∈ cycleYes ∧
      ∀ t, withCycleBound approximationMalformed t ∈ cycleYes →
        d * v approximationMalformed ≤ a * t :=
  fun h => (approximationMalformed_no_threshold h).elim

private def filledTriangleEmitter (_ : CycleWire) : List Bool := [false, false, false]

example :
    cycleHomologous filledTriangleTrue
      (filledTriangleTrue.1, filledTriangleEmitter filledTriangleTrue, 0) ∧
      (filledTriangleEmitter filledTriangleTrue).length = 3 ∧
      (filledTriangleEmitter filledTriangleTrue).count true = 0 :=
  ⟨filledTriangle_homologous_zero, rfl, rfl⟩

end TDA.Simplicial.Localization
