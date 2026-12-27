import TDAFrontier.Simplicial.Localization.ExactHardnessExamples
import TDA.Simplicial.Localization.Wire
import TDAFrontier.Simplicial.Localization.Gap
import CslibFrontier.Computability.Complexity.Reduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Batteries.Tactic.OpenPrivate

namespace TDA.Simplicial.Localization

/-- The polynomial-time reduction on the equation-wire problem is reflexive. -/
theorem equationYes_polyTimeReducible_refl (enc : EquationWire ↪ List Bool) :
    Cslib.Complexity.PolyTimeReducible enc enc equationYes equationYes :=
  Cslib.Complexity.PolyTimeReducible.refl enc equationYes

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

end TDA.Simplicial.Localization
