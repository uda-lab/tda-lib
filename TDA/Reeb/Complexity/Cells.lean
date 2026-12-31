import TDA.Reeb.Complexity.CellEnumeration
import TDA.Reeb.Complexity.CellShifts

open TDA.Reeb OpenInterval

namespace TDA.Reeb.Complexity

variable {n m : ℕ}

/-- Read a grid endpoint height, returning `none` at the bottom and top sentinels. -/
def heightAt (t : Grid m) : Fin (m + 3) → Option ℚ :=
  Fin.cases none (Fin.lastCases none (some ∘ t.q))

@[simp] private theorem heightAt_zero (t : Grid m) : heightAt t 0 = none := by
  simp [heightAt]

@[simp] private theorem heightAt_last (t : Grid m) :
    heightAt t (Fin.last (m + 2)) = none := by
  change heightAt t (Fin.last (m + 1)).succ = none
  simp only [heightAt, Fin.cases_succ, Fin.lastCases_last]

@[simp] private theorem heightAt_level (t : Grid m) (i : Fin (m + 1)) :
    heightAt t i.castSucc.succ = some (t.q i) := by
  simp [heightAt]

/-- Round a lower rational bound down to its grid endpoint, using bottom for no bound. -/
def lowerPosition (g : Grid n) : Option ℚ → Fin (n + 3)
  | none => 0
  | some a =>
    letI : SemilatticeSup (Fin (n + 3)) := Fin.instLattice.toSemilatticeSup
    letI : OrderBot (Fin (n + 3)) := Fin.instBoundedOrder.toOrderBot
    (Finset.univ.filter fun i => g.q i ≤ a).sup fun i => i.castSucc.succ

/-- Round an upper rational bound up to its grid endpoint, using top for no bound. -/
def upperPosition (g : Grid n) : Option ℚ → Fin (n + 3)
  | none => Fin.last (n + 2)
  | some b => (Finset.univ.filter fun i => b ≤ g.q i).inf fun i => i.castSucc.succ

/-- Thicken a source cell by a nonnegative rational radius and round its bounds outward
on the target grid. An absent source cell returns the target bottom code. -/
def roundCell (g : Grid n) (t : Grid m) (r : Radius) : Cell m → Cell n
  | none => none
  | some p =>
    let lo := lowerPosition g ((heightAt t p.1.1).map fun a => a - r.val)
    let hi := upperPosition g ((heightAt t p.1.2).map fun b => b + r.val)
    if h : lo < hi then some ⟨(lo, hi), h⟩ else none

private noncomputable def lowerReal : Option ℚ → EReal
  | none => ⊥
  | some a => ((a : ℝ) : EReal)

private noncomputable def upperReal : Option ℚ → EReal
  | none => ⊤
  | some b => ((b : ℝ) : EReal)

private theorem ofEReal_bot_top : ofEReal ⊥ ⊤ = ⊤ := by
  ext x
  simp [mem_ofEReal, show x ∈ (⊤ : OpenInterval) from Set.mem_univ x]

private theorem ofEReal_bot_coe (b : ℝ) : ofEReal ⊥ b = iio b := by
  ext x
  change (_ ∧ _) ↔ x < b
  simp

private theorem ofEReal_coe_top (a : ℝ) : ofEReal a ⊤ = ioi a := by
  ext x
  change (_ ∧ _) ↔ a < x
  simp

private theorem ofEReal_coe_coe (a b : ℝ) : ofEReal a b = ioo a b := by
  ext x
  change (_ ∧ _) ↔ a < x ∧ x < b
  simp

private theorem thicken_cell_bounds (t : Grid m) (r : Radius)
    (p : {p : Fin (m + 3) × Fin (m + 3) // p.1 < p.2}) :
    thicken (eps r) (view t.real (some p)) =
      ofEReal (lowerReal ((heightAt t p.1.1).map fun a => a - r.val))
        (upperReal ((heightAt t p.1.2).map fun b => b + r.val)) := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  change thicken (eps r) (ofEReal (cellEndpoint t.real a) (cellEndpoint t.real b)) = _
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact (lt_irrefl _ hab).elim
    | succ b =>
      cases b using Fin.lastCases with
      | last =>
        change thicken (eps r) (ofEReal (cellEndpoint t.real 0)
          (cellEndpoint t.real (Fin.last (m + 2)))) = _
        simp [lowerReal, upperReal, ofEReal_bot_top]
      | cast j =>
        rw [cellEndpoint_zero, cellEndpoint_level, ofEReal_bot_coe, thicken_iio]
        simp only [heightAt_zero, heightAt_level, Option.map_none, Option.map_some,
          lowerReal, upperReal, Rat.cast_add, ofEReal_bot_coe]
        rfl
  | succ a =>
    cases b using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hab).elim
    | succ b =>
      cases a using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last b.succ) hab).elim
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          change thicken (eps r) (ofEReal (cellEndpoint t.real i.castSucc.succ)
            (cellEndpoint t.real (Fin.last (m + 2)))) = _
          rw [cellEndpoint_level, cellEndpoint_last, ofEReal_coe_top, thicken_ioi]
          simp only [heightAt_level, Fin.succ_last, heightAt_last, Option.map_some,
            Option.map_none, lowerReal, upperReal, Rat.cast_sub, ofEReal_coe_top]
          rfl
        | cast j =>
          have hij : t.real.value i < t.real.value j :=
            t.real.strictMono (by
              simpa only [Fin.succ_lt_succ_iff, Fin.castSucc_lt_castSucc_iff] using hab)
          rw [cellEndpoint_level, cellEndpoint_level, ofEReal_coe_coe, thicken_ioo hij]
          simp only [heightAt_level, Option.map_some, lowerReal, upperReal,
            Rat.cast_sub, Rat.cast_add, ofEReal_coe_coe]
          rfl

private theorem below_ofEReal {a b : EReal} (hab : a < b) (v : ℝ) :
    (∀ x ∈ ofEReal a b, v < x) ↔ (v : EReal) ≤ a := by
  refine ⟨fun h => ?_, fun h _ hx => EReal.coe_lt_coe_iff.1 (h.trans_lt hx.1)⟩
  by_contra hv
  obtain ⟨x, hax, hx⟩ := EReal.exists_between_coe_real (lt_min hab (lt_of_not_ge hv))
  have hxI : x ∈ ofEReal a b := ⟨hax, hx.trans_le (min_le_left _ _)⟩
  exact (not_lt_of_ge (hx.le.trans (min_le_right _ _))) (EReal.coe_lt_coe_iff.2 (h x hxI))

private theorem above_ofEReal {a b : EReal} (hab : a < b) (v : ℝ) :
    (∀ x ∈ ofEReal a b, x < v) ↔ b ≤ (v : EReal) := by
  refine ⟨fun h => ?_, fun h _ hx => EReal.coe_lt_coe_iff.1 (hx.2.trans_le h)⟩
  by_contra hv
  obtain ⟨x, hx, hxb⟩ := EReal.exists_between_coe_real (max_lt hab (lt_of_not_ge hv))
  have hxI : x ∈ ofEReal a b := ⟨(le_max_left _ _).trans_lt hx, hxb⟩
  exact (not_lt_of_ge ((le_max_right _ _).trans hx.le)) (EReal.coe_lt_coe_iff.2 (h x hxI))

private theorem lowerPosition_spec (g : Grid n) {a : Option ℚ} {b : EReal}
    (hab : lowerReal a < b) :
    cellEndpoint g.real (lowerPosition g a) = g.real.envLower (ofEReal (lowerReal a) b) := by
  classical
  simp only [CriticalValues.envLower, below_ofEReal hab]
  cases a with
  | none => simp [lowerPosition, lowerReal, le_bot_iff]
  | some a =>
    unfold lowerPosition
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder (cellEndpoint g.real)
      (cellEndpoint_strictMono g.real).monotone (cellEndpoint_zero g.real)]
    simp [Function.comp_def, lowerReal, Grid.real, Rat.cast_le]

private theorem upperPosition_spec (g : Grid n) {a : EReal} {b : Option ℚ}
    (hab : a < upperReal b) :
    cellEndpoint g.real (upperPosition g b) = g.real.envUpper (ofEReal a (upperReal b)) := by
  classical
  simp only [CriticalValues.envUpper, above_ofEReal hab]
  cases b with
  | none => simp [upperPosition, upperReal, top_le_iff]
  | some b =>
    unfold upperPosition
    rw [Finset.apply_inf_eq_inf_comp_of_linearOrder (cellEndpoint g.real)
      (cellEndpoint_strictMono g.real).monotone (cellEndpoint_last g.real)]
    simp [Function.comp_def, upperReal, Grid.real, Rat.cast_le]

/-- Rational rounding represents the target envelope of the thickened source interval. -/
theorem roundCell_spec (g : Grid n) (t : Grid m) (r : Radius) (c : Cell m) :
    view g.real (roundCell g t r c) =
      g.real.envelope (thicken (eps r) (view t.real c)) := by
  cases c with
  | none => simp [roundCell, view]
  | some p =>
    let a := (heightAt t p.1.1).map fun a => a - r.val
    let b := (heightAt t p.1.2).map fun b => b + r.val
    have hth : thicken (eps r) (view t.real (some p)) =
        ofEReal (lowerReal a) (upperReal b) := thicken_cell_bounds t r p
    obtain ⟨x, hx₁, hx₂⟩ :=
      EReal.exists_between_coe_real (cellEndpoint_strictMono t.real p.2)
    have hx : x ∈ ofEReal (lowerReal a) (upperReal b) :=
      hth ▸ le_thicken (eps r) (view t.real (some p)) ⟨hx₁, hx₂⟩
    have hab : lowerReal a < upperReal b := hx.1.trans hx.2
    have ha := lowerPosition_spec g hab
    have hb := upperPosition_spec g hab
    have hx' : x ∈ g.real.envelope (ofEReal (lowerReal a) (upperReal b)) :=
      g.real.le_envelope _ hx
    have hp : lowerPosition g a < upperPosition g b := by
      apply (cellEndpoint_strictMono g.real).lt_iff_lt.mp
      rw [ha, hb]
      exact hx'.1.trans hx'.2
    rw [hth]
    change view g.real (if h : lowerPosition g a < upperPosition g b then
      some ⟨(lowerPosition g a, upperPosition g b), h⟩ else none) = _
    rw [dite_eq_left hp]
    exact congrArg₂ ofEReal ha hb

end TDA.Reeb.Complexity
