import TDA.Reeb.CriticalValues

open TDA.Reeb OpenInterval

namespace TDA.Reeb.Complexity

/-- Bottom or two strictly ordered endpoint positions among the levels and the sentinels. -/
abbrev Cell (n : ℕ) := Option {p : Fin (n + 3) × Fin (n + 3) // p.1 < p.2}

variable {n : ℕ}

/-- Endpoint position 0 is negative infinity, position `i+1` is level `i`, and the
last position is positive infinity. -/
noncomputable def cellEndpoint (S : CriticalValues n) : Fin (n + 3) → EReal :=
  Fin.cases ⊥ (Fin.lastCases ⊤ fun i => (S.value i : EReal))

@[simp] theorem cellEndpoint_zero (S : CriticalValues n) : cellEndpoint S 0 = ⊥ := by
  simp [cellEndpoint]

@[simp] theorem cellEndpoint_last (S : CriticalValues n) :
    cellEndpoint S (Fin.last (n + 2)) = ⊤ := by
  change cellEndpoint S (Fin.last (n + 1)).succ = ⊤
  simp only [cellEndpoint, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem cellEndpoint_level (S : CriticalValues n) (i : Fin (n + 1)) :
    cellEndpoint S i.castSucc.succ = (S.value i : EReal) := by
  simp [cellEndpoint]

/-- The extended-real endpoints strictly increase in position order. -/
theorem cellEndpoint_strictMono (S : CriticalValues n) : StrictMono (cellEndpoint S) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact (lt_irrefl _ hab).elim
    | succ b =>
      cases b using Fin.lastCases with
      | last =>
        change cellEndpoint S 0 < cellEndpoint S (Fin.last (n + 2))
        simp
      | cast i => simp
  | succ a =>
    cases b using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hab).elim
    | succ b =>
      cases a using Fin.lastCases with
      | last =>
        change Fin.last (n + 2) < b.succ at hab
        exact (not_lt_of_ge (Fin.le_last _) hab).elim
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          change cellEndpoint S i.castSucc.succ < cellEndpoint S (Fin.last (n + 2))
          simp
        | cast j =>
          have hij : i < j := by
            simpa only [Fin.succ_lt_succ_iff, Fin.castSucc_lt_castSucc_iff] using hab
          simpa using S.strictMono hij

/-- The open real interval represented by a cell on the given semantic grid. -/
noncomputable def view (S : CriticalValues n) : Cell n → OpenInterval
  | none => ⊥
  | some p => ofEReal (cellEndpoint S p.1.1) (cellEndpoint S p.1.2)

/-- The cell between the positions of levels `i < j` represents the open interval between the
two level heights. -/
theorem view_level (S : CriticalValues n) {i j : Fin (n + 1)} (h : i < j) :
    view S (some ⟨(i.castSucc.succ, j.castSucc.succ),
      Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.2 h)⟩) =
      ioo (S.value i) (S.value j) := by
  ext x
  simp [view, mem_ofEReal, mem_ioo]

private theorem left_endpoint (S : CriticalValues n) {p q : Fin (n + 3)} (h : p < q) :
    cellEndpoint S p = ⊥ ∨ ∃ i, cellEndpoint S p = S.value i := by
  cases p using Fin.cases with
  | zero => exact Or.inl (cellEndpoint_zero S)
  | succ p =>
    cases p using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last q) h).elim
    | cast i => exact Or.inr ⟨i, cellEndpoint_level S i⟩

private theorem right_endpoint (S : CriticalValues n) {p q : Fin (n + 3)} (h : p < q) :
    cellEndpoint S q = ⊤ ∨ ∃ i, cellEndpoint S q = S.value i := by
  cases q using Fin.cases with
  | zero => exact (not_lt_of_ge (Fin.zero_le p) h).elim
  | succ q =>
    cases q using Fin.lastCases with
    | last => exact Or.inl (cellEndpoint_last S)
    | cast i => exact Or.inr ⟨i, cellEndpoint_level S i⟩

variable {S : CriticalValues n}

/-- Every cell represents an interval fixed by the envelope on its grid. -/
theorem view_normal (c : Cell n) : S.envelope (view S c) = view S c := by
  cases c with
  | none => exact S.envelope_bot
  | some p =>
    exact le_antisymm
      (S.envelope_ofEReal_le (left_endpoint S p.2) (right_endpoint S p.2)) (S.le_envelope _)

/-- Every envelope has a cell representative, with bottom representing the empty interval. -/
theorem envelope_cell (I : OpenInterval) : ∃ c : Cell n, view S c = S.envelope I := by
  classical
  by_cases hI : (I : Set ℝ).Nonempty
  · obtain ⟨x, hx⟩ := hI
    let lo := Finset.univ.filter fun i => ∀ y ∈ I, S.value i < y
    let hi := Finset.univ.filter fun i => ∀ y ∈ I, y < S.value i
    let pos (i : Fin (n + 1)) := i.castSucc.succ
    let a := lo.sup pos
    let b := hi.inf pos
    have ha : cellEndpoint S a = S.envLower I := by
      unfold a CriticalValues.envLower
      rw [Finset.apply_sup_eq_sup_comp_of_linearOrder (cellEndpoint S)
        (cellEndpoint_strictMono S).monotone (cellEndpoint_zero S)]
      simp [lo, pos, Function.comp_def]
    have hb : cellEndpoint S b = S.envUpper I := by
      unfold b CriticalValues.envUpper
      rw [Finset.apply_inf_eq_inf_comp_of_linearOrder (cellEndpoint S)
        (cellEndpoint_strictMono S).monotone (cellEndpoint_last S)]
      simp [hi, pos, Function.comp_def]
    have hx' : S.envLower I < (x : EReal) ∧ (x : EReal) < S.envUpper I :=
      S.le_envelope I hx
    have hab : a < b := (cellEndpoint_strictMono S).lt_iff_lt.mp
      (ha.trans_lt (hx'.1.trans (hx'.2.trans_le hb.symm.le)))
    exact ⟨some ⟨(a, b), hab⟩, congrArg₂ ofEReal ha hb⟩
  · exact ⟨none, (S.envelope_eq_bot hI).symm⟩

private theorem ofEReal_le_ofEReal {a b c d : EReal} (hab : a < b) :
    ofEReal a b ≤ ofEReal c d ↔ c ≤ a ∧ b ≤ d := by
  constructor
  · intro h
    constructor
    · by_contra hc
      obtain ⟨x, hax, hx⟩ := EReal.exists_between_coe_real (lt_min hab (lt_of_not_ge hc))
      have hx' : x ∈ ofEReal c d := h ⟨hax, hx.trans_le (min_le_left _ _)⟩
      exact (not_lt_of_ge (hx.le.trans (min_le_right _ _))) hx'.1
    · by_contra hd
      obtain ⟨x, hx, hxb⟩ := EReal.exists_between_coe_real (max_lt hab (lt_of_not_ge hd))
      have hx' : x ∈ ofEReal c d := h ⟨(le_max_left _ _).trans_lt hx, hxb⟩
      exact (not_lt_of_ge ((le_max_right _ _).trans hx.le)) hx'.2
  · rintro ⟨hca, hbd⟩ x ⟨hax, hxb⟩
    exact ⟨hca.trans_lt hax, hxb.trans_le hbd⟩

/-- Test inclusion of two cells on the same grid by comparing their endpoint positions. -/
def cellLE : Cell n → Cell n → Bool
  | none, _ => true
  | some _, none => false
  | some p, some q => decide (q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2)

/-- Boolean inclusion agrees with inclusion of the represented open intervals. -/
theorem cellLE_spec (c d : Cell n) : cellLE c d = true ↔ view S c ≤ view S d := by
  cases c with
  | none => simp [cellLE, view]
  | some p =>
    cases d with
    | none =>
      simp only [cellLE, view, Bool.false_eq_true, false_iff]
      intro h
      obtain ⟨x, hx⟩ := EReal.exists_between_coe_real (cellEndpoint_strictMono S p.2)
      exact h hx
    | some q =>
      simp only [cellLE, view, decide_eq_true_eq,
        ofEReal_le_ofEReal (cellEndpoint_strictMono S p.2),
        (cellEndpoint_strictMono S).le_iff_le]

/-- A semantic interval determines its cell code on a fixed grid. -/
theorem view_injective (S : CriticalValues n) : Function.Injective (view S) := by
  intro c d h
  have hcd := (cellLE_spec (S := S) c d).2 h.le
  have hdc := (cellLE_spec (S := S) d c).2 h.ge
  cases c <;> cases d
  · rfl
  · simp [cellLE] at hdc
  · simp [cellLE] at hcd
  · simp only [cellLE, decide_eq_true_eq] at hcd hdc
    exact congrArg some (Subtype.ext (Prod.ext
      (le_antisymm hdc.1 hcd.1) (le_antisymm hcd.2 hdc.2)))

end TDA.Reeb.Complexity
