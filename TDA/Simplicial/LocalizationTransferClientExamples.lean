import TDA.Simplicial.Localization.ExactSource
import TDA.Simplicial.Localization.Rounding
import TDA.Simplicial.Localization.Wire

/-!
# Rounding and unit-support transfer from the outside

Client file for the lift to the unit-edge subdivision, the rounding of a fine filling, and the
transfer of residual bounds to unit supports and to wires. It uses only public imports and its own
data.

* Two triangles share an edge of weight two. A filling of the subdivided complex, disturbed at one
  innermost triangle, rounds to a base filling whose value at each triangle is read off.
* Three equations in two unknowns, one of them listed twice in a column, are decided through the
  unit support, and the same system through the emitted cycle wire. Two invalid wires are
  rejected.
* Two lists of triples, with and without a perfect matching, are told apart by the unit support,
  also under the factor `4 / 3`.
-/

set_option autoImplicit false

open scoped Matrix

namespace TDA.Simplicial.LocalizationTransferClientExamples

open TDA.Simplicial TDA.Simplicial.Localization

/-! ### Rounding a fine filling -/

/-- Two triangles of a square, with the diagonal `{0, 2}`. -/
private def square : FiniteComplex 4 where
  faces := {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {0, 2}, {2, 3}, {0, 3}, {0, 1, 2}, {0, 2, 3}}
  nonempty := by decide
  downClosed := by decide +revert

/-- The diagonal has weight `2` and every collar has four rings. -/
private def plan : Plan 4 where
  base := square
  dim := by decide
  weight e := if e.1 = {0, 2} then 2 else 1
  positive e := by split <;> decide
  depth := 4
  depth_pos := by decide

private def lower : Face plan.base.toPre 2 := ⟨{0, 1, 2}, by decide, by decide⟩

private def upper : Face plan.base.toPre 2 := ⟨{0, 2, 3}, by decide, by decide⟩

/-- The chain with value `1` on the lower triangle only. -/
private def lowerChain (t : Face plan.base.toPre 2) : F := if t.1 = {0, 1, 2} then 1 else 0

/-- The boundary of the lower triangle. -/
private noncomputable def outline : Cycle1 plan.base :=
  coordinateBoundaryToCycles plan.base.toPre F 1 lowerChain

/-- One innermost triangle in the collar of the upper triangle. -/
private noncomputable def tip : Face (mesh plan).toPre 2 :=
  triEquiv plan ⟨upper, .cap ⟨0, by have := three_le_perimeter plan upper; omega⟩⟩

/-- The lift of `lowerChain`, disturbed at `tip`. -/
private noncomputable def fine (σ : Face (mesh plan).toPre 2) : F :=
  liftFaces plan lowerChain σ + if σ = tip then 1 else 0

private noncomputable abbrev residue : Cycle1 (mesh plan) :=
  liftCycle plan outline + coordinateBoundaryToCycles (mesh plan).toPre F 1 fine

/-- What is left is the boundary of `tip`. -/
private theorem residue_apply (e : EdgeOf (mesh plan)) :
    residue.val e = if e.1 ⊆ tip.1 then 1 else 0 := by
  classical
  have h : fine = liftFaces plan lowerChain + fun σ => if σ = tip then 1 else 0 := rfl
  have h2 : ∀ w : Cycle1 (mesh plan), w + w = 0 := fun w =>
    Subtype.ext (funext fun e => CharTwo.add_self_eq_zero (w.val e))
  rw [residue, outline, lift_boundary, h, map_add, ← add_assoc, h2, zero_add,
    boundary_apply_binary, Finset.sum_eq_single tip]
  · simp
  · intro σ _ hσ
    simp [hσ]
  · simp

private theorem residue_cost : cost (mesh plan) (fun _ => 1) residue.val < plan.depth := by
  classical
  rw [cost_one]
  refine lt_of_le_of_lt (b := 3) ?_ (by decide)
  have h : (Finset.univ.filter fun e => residue.val e ≠ 0).card ≤ (tip.1.powersetCard 2).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun e he => ?_) Subtype.val_injective.injOn
    have he' := (Finset.mem_filter.mp he).2
    rw [residue_apply] at he'
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨by_contra fun hn => he' (ite_eq_right hn), e.2.2⟩)
  rwa [Finset.card_powersetCard, tip.2.2] at h

private theorem fine_band (t : Face plan.base.toPre 2) (j : Fin plan.depth) (inner : Bool)
    (i : Fin (perimeter plan t)) : fine (triEquiv plan ⟨t, .band j inner i⟩) = lowerChain t := by
  classical
  have h : triEquiv plan ⟨t, .band j inner i⟩ ≠ tip := fun h => by
    obtain ⟨ht, h'⟩ := Sigma.mk.inj ((triEquiv plan).injective h)
    subst ht
    cases eq_of_heq h'
  rw [fine, liftFaces_apply, ite_eq_right h, add_zero]

/-- The rounded filling exists within the same cost, and its value at each triangle of the base is
read off the fine filling: it is `lowerChain`. -/
private theorem rounded : ∃ x : Face plan.base.toPre 2 → F, x lower = 1 ∧ x upper = 0 ∧
    cost plan.base plan.weight (outline + coordinateBoundaryToCycles plan.base.toPre F 1 x).val ≤
      cost (mesh plan) (fun _ => 1) residue.val := by
  obtain ⟨x, hx, hc⟩ := exists_band_round_cost plan outline fine residue_cost
  have h : x = lowerChain := by
    funext t
    obtain ⟨j, hj⟩ := hx t
    rw [← hj false ⟨0, by have := three_le_perimeter plan t; omega⟩, fine_band]
  subst h
  exact ⟨lowerChain, ite_eq_left rfl, ite_eq_right (by decide), hc⟩

/-- The two decisions agree below the depth `4`. -/
private theorem below_depth (z : Cycle1 plan.base) {k : ℕ} (hk : k ≤ 3) :
    attainable (mesh plan) (fun _ => 1) (liftCycle plan z) k ↔
      attainable plan.base plan.weight z k :=
  collar_iff plan z k (Nat.lt_succ_of_le hk)

/-- At the depth itself a base witness still lifts; `collar_iff` and `round_cost` do not apply. -/
private theorem at_depth (z : Cycle1 plan.base) (h : attainable plan.base plan.weight z 4) :
    attainable (mesh plan) (fun _ => 1) (liftCycle plan z) 4 :=
  lift_attainable plan z 4 h

private theorem outline_zero : attainable plan.base plan.weight outline 0 := by
  refine (attainable_iff_filling _ _ _ _).mpr ⟨lowerChain, ?_⟩
  have h : outline.val + boundaryMatrix plan.base.toPre F 1 *ᵥ lowerChain = 0 := by
    rw [outline, coordinateBoundaryToCycles_coe]
    exact funext fun e => CharTwo.add_self_eq_zero _
  rw [h, cost_zero]

private theorem lifted_zero : attainable (mesh plan) (fun _ => 1) (liftCycle plan outline) 0 :=
  (below_depth outline (Nat.zero_le _)).mpr outline_zero

/-! ### Residual bounds as unit supports, and the wire -/

/-- Three equations in two unknowns; the second column lists row `1` twice. -/
private def ports : Patch.Ports 3 2 := ⟨![[0, 1], [1, 1, 2]]⟩

private def target : Fin 3 → F := ![1, 0, 1]

private theorem mat_ports : Patch.mat ports = !![1, 0; 1, 0; 0, 1] := by
  ext i j
  rw [Patch.mat_apply]
  fin_cases i <;> fin_cases j <;> rfl

private theorem residual_one : residualLE ports target 1 :=
  (residualLE_iff ports target 1).mpr ⟨![1, 1], by rw [mat_ports]; decide⟩

private theorem residual_zero : ¬ residualLE ports target 0 := by
  rw [residualLE_iff, mat_ports]
  rintro ⟨x, hx⟩
  revert x
  decide

/-- One equation has to fail, so the unit support is exactly three. -/
private theorem unit_three : unitLE ports target 3 ∧ ¬ unitLE ports target 2 := by
  refine ⟨(threshold_iff ports target 1).mpr residual_one, fun h => residual_zero ?_⟩
  obtain ⟨x, hx⟩ := (unit_iff ports target 2).mp h
  exact (residualLE_iff ports target 0).mpr ⟨x, by omega⟩

/-- The same system as a wire, with threshold `k`. -/
private def wire (k : ℕ) : EquationWire := (3, [[0, 1], [1, 1, 2]], [true, false, true], k)

private theorem wire_valid (k : ℕ) : equationValid (wire k) :=
  (equationValid_iff _).mpr
    ⟨rfl, (by decide : ∀ col ∈ [[0, 1], [1, 1, 2]], ∀ row ∈ col, row < 3)⟩

private theorem wire_mat (k : ℕ) (hs : equationValid (wire k)) :
    Patch.mat (decodePorts (wire k) hs) = Patch.mat ports := by
  rw [mat_ports]
  ext i j
  rw [mat_decodePorts_apply]
  fin_cases i <;> fin_cases j <;> first | rfl | exact (by decide : ((2 : ℕ) : ZMod 2) = 0)

private theorem wire_target (k : ℕ) (hs : equationValid (wire k)) :
    decodeTarget (wire k) hs = target := by
  funext i
  rw [decodeTarget_apply]
  fin_cases i <;> rfl

private theorem wire_yes_iff (k : ℕ) : wire k ∈ equationYes ↔ residualLE ports target k := by
  rw [mem_equationYes_iff, exists_prop_of_true (wire_valid k), residualLE_iff, residualLE_iff,
    wire_mat, wire_target]
  exact Iff.rfl

/-- The emitted cycle wire carries the decision. -/
private theorem emitted : emitUnit (wire 1) ∈ cycleYes ∧ emitUnit (wire 0) ∉ cycleYes :=
  ⟨(emitUnit_iff _).mp ((wire_yes_iff 1).mpr residual_one),
    fun h => residual_zero ((wire_yes_iff 0).mp ((emitUnit_iff _).mpr h))⟩

/-- The emitted wire is a valid cycle wire with threshold `3`. -/
private theorem emitted_valid : cycleValid (emitUnit (wire 1)) ∧ (emitUnit (wire 1)).2.2 = 3 :=
  ⟨(emitUnit_decode _ (wire_valid 1)).1, (emitUnit_decode _ (wire_valid 1)).2.1⟩

/-- Row `3` is out of range. -/
private def badRow : EquationWire := (3, [[0, 3]], [true, false, true], 9)

/-- One target bit for three rows. -/
private def badLength : EquationWire := (3, [[0, 1]], [true], 9)

private theorem invalid : ¬ equationValid badRow ∧ ¬ equationValid badLength := by decide

/-- An invalid wire is a no-instance on both sides, whatever its threshold. -/
private theorem rejected {s : EquationWire} (hs : ¬ equationValid s) :
    s ∉ equationYes ∧ emitUnit s = ([[]], [], 0) ∧ emitUnit s ∉ cycleYes := by
  have h : s ∉ equationYes := fun hy => hs ((mem_equationYes_iff s).mp hy).fst
  exact ⟨h, emitUnit_of_not_valid s hs, fun hy => h ((emitUnit_iff s).mpr hy)⟩

example : emitUnit badRow ∉ cycleYes ∧ emitUnit badLength ∉ cycleYes :=
  ⟨(rejected invalid.1).2.2, (rejected invalid.2).2.2⟩

/-! The serializer runs on valid and invalid wires. The equation `x = 1` gives a cycle wire with
`6254` faces and three selected edges among `3126`; both invalid wires give the sentinel. -/

private def tiny : EquationWire := (1, [[0]], [true], 0)

private theorem tiny_valid : equationValid tiny := by decide

#guard (emitUnit tiny).1.length = 6254
#guard ((emitUnit tiny).2.1.length, (emitUnit tiny).2.1.count true, (emitUnit tiny).2.2) =
  (3126, 3, 0)
#guard emitUnit badRow = ([[]], [], 0)
#guard emitUnit badLength = ([[]], [], 0)

/-! ### Exact matchings and a rational factor -/

/-- The first two triples cover every value of each coordinate once. -/
private def triples : List (Fin 2 × Fin 2 × Fin 2) := [(0, 1, 0), (1, 0, 1), (0, 0, 1)]

private theorem triples_perfect : Perfect 2 triples :=
  ⟨({0, 1} : Finset (Fin 3)), by decide, by decide, by decide⟩

/-- No triple has second coordinate `1`. -/
private def lacking : List (Fin 2 × Fin 2 × Fin 2) := [(0, 0, 0), (1, 0, 1), (0, 0, 1)]

private theorem lacking_not_perfect : ¬ Perfect 2 lacking := by
  rintro ⟨S, -, h, -⟩
  have h1 := h 1
  have hne : ∀ j : Fin lacking.length, ¬ (lacking.get j).2.1 = 1 := by decide
  rw [Finset.filter_false_of_mem fun j _ => hne j] at h1
  simp at h1

private theorem triples_unit : unitLE (system 2 triples) (rhs 2 triples.length) 6 :=
  (perfect_iff 2 triples).mp triples_perfect

/-- The unit threshold gives an assignment leaving at most two equations unsatisfied. -/
private theorem triples_witness : ∃ x : Fin triples.length → F,
    wt (rhs 2 triples.length + Patch.mat (system 2 triples) *ᵥ x) ≤ 2 :=
  (residualLE_iff _ _ 2).mp ((threshold_iff _ _ 2).mp triples_unit)

private theorem lacking_unit : ¬ unitLE (system 2 lacking) (rhs 2 lacking.length) 8 :=
  strict_no 2 lacking lacking_not_perfect

/-- With the factor `4 / 3`, written `a = 4` and `d = 3`, the integer inequality `3 * t ≤ 4 * 6`
allows the unit supports up to `8`, so the two lists are still told apart. -/
private theorem gap_factor :
    (∃ t, unitLE (system 2 triples) (rhs 2 triples.length) t ∧ 3 * t ≤ 4 * (3 * 2)) ∧
      ¬ ∃ x : Fin lacking.length → F,
        3 * wt (rhs 2 lacking.length + Patch.mat (system 2 lacking) *ᵥ x) ≤ 4 * 2 := by
  refine ⟨⟨6, triples_unit, by decide⟩, fun h => ?_⟩
  obtain ⟨t, ht, hle⟩ := (gap_iff _ _ 4 3 2 (by decide)).mpr h
  obtain ⟨x, hx⟩ := (unit_iff _ _ t).mp ht
  exact lacking_unit ((unit_iff _ _ 8).mpr ⟨x, by omega⟩)

end TDA.Simplicial.LocalizationTransferClientExamples
