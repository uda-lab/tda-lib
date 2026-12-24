import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Prod.Lex.Basic
import TDA.Persistence.Reduction.FilteredNormalForm.NormalMatrix
import TDA.Persistence.Reduction.TraceCertificate
import TDA.Persistence.Reduction.StoredRows

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

universe u

variable {g r : ℕ}

/-- A generator or relation occurrence in a rectangular presentation; the occurrence label type
`Label g r` of the stored reducer. -/
abbrev Event (g r : ℕ) := Label g r

/-- The rational height of an event occurrence. -/
def eventHeight (hg : Fin g → ℚ) (hr : Fin r → ℚ) : Event g r → ℚ :=
  Sum.elim hg hr

/-- The event key puts the height first, then generators before relations and
preserves the original occurrence order within each family. -/
def eventKey (hg : Fin g → ℚ) (hr : Fin r → ℚ) (e : Event g r) :
    ℚ ×ₗ Fin (g + r) :=
  toLex (eventHeight hg hr e, finSumFinEquiv e)

private def eventKeyIndex (hg : Fin g → ℚ) (hr : Fin r → ℚ) (p : Fin (g + r)) :
    ℚ ×ₗ Fin (g + r) :=
  toLex (eventHeight hg hr (finSumFinEquiv.symm p), p)

private def eventKeyOrder (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    List (ℚ ×ₗ Fin (g + r)) :=
  ((List.finRange (g + r)).map (eventKeyIndex hg hr)).insertionSort (· ≤ ·)

private theorem eventKeyOrder_length (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (eventKeyOrder hg hr).length = g + r := by
  simp [eventKeyOrder, List.length_insertionSort]

private theorem eventKeyOrder_mem (hg : Fin g → ℚ) (hr : Fin r → ℚ) (e : Event g r) :
    eventKey hg hr e ∈ eventKeyOrder hg hr := by
  apply (List.mem_insertionSort _).2
  apply List.mem_map.mpr
  refine ⟨finSumFinEquiv e, List.mem_finRange _, ?_⟩
  simp [eventKey, eventKeyIndex, eventHeight]

private theorem eventKeyIndex_injective (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    Function.Injective (eventKeyIndex hg hr) := by
  intro p q hpq
  exact congrArg Prod.snd (congrArg ofLex hpq)

private theorem eventKeyOrder_nodup (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (eventKeyOrder hg hr).Nodup := by
  unfold eventKeyOrder
  apply (List.perm_insertionSort _ _).nodup_iff.mpr
  exact List.Nodup.map (eventKeyIndex_injective hg hr) (List.nodup_finRange _)

private theorem eventKey_decode (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (q : ℚ ×ₗ Fin (g + r)) (hq : q ∈ eventKeyOrder hg hr) :
    eventKey hg hr (finSumFinEquiv.symm (ofLex q).2) = q := by
  have hraw : q ∈ (List.finRange (g + r)).map (eventKeyIndex hg hr) :=
    (List.mem_insertionSort _).mp hq
  obtain ⟨p, -, hp⟩ := List.mem_map.mp hraw
  rw [← hp]
  simp [eventKey, eventKeyIndex, eventHeight]

/-- Assign each event its position in the computable height-sorted event list. -/
def eventPositionEquiv (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    Event g r ≃ Fin (g + r) where
  toFun e := ⟨(eventKeyOrder hg hr).idxOf (eventKey hg hr e), by
    exact Nat.lt_of_lt_of_eq
      (List.idxOf_lt_length_of_mem (eventKeyOrder_mem hg hr e))
      (eventKeyOrder_length hg hr)
  ⟩
  invFun p := finSumFinEquiv.symm (ofLex ((eventKeyOrder hg hr).get ⟨p.val, by
    simpa only [eventKeyOrder_length] using p.isLt
  ⟩)).2
  left_inv e := by
    apply finSumFinEquiv.injective
    have hbound := List.idxOf_lt_length_of_mem (eventKeyOrder_mem hg hr e)
    have hget : (eventKeyOrder hg hr).get
        ⟨(eventKeyOrder hg hr).idxOf (eventKey hg hr e), hbound⟩ =
      eventKey hg hr e := List.idxOf_get hbound
    dsimp only
    rw [hget]
    simp [eventKey]
  right_inv p := by
    apply Fin.ext
    let i : Fin (eventKeyOrder hg hr).length :=
      ⟨p.val, by rw [eventKeyOrder_length]; exact p.isLt⟩
    have hi := List.get_idxOf (eventKeyOrder_nodup hg hr) i
    have hmem : (eventKeyOrder hg hr).get i ∈ eventKeyOrder hg hr := List.get_mem _ i
    have hdecode := eventKey_decode hg hr ((eventKeyOrder hg hr).get i) hmem
    change (eventKeyOrder hg hr).idxOf
      (eventKey hg hr (finSumFinEquiv.symm
        (ofLex ((eventKeyOrder hg hr).get i)).2)) = p.val
    rw [hdecode]
    simpa [i] using hi

private theorem eventKey_injective (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    Function.Injective (eventKey hg hr) := by
  intro e f hef
  have hindex : finSumFinEquiv e = finSumFinEquiv f := by
    have h := congrArg ofLex hef
    exact congrArg Prod.snd h
  exact finSumFinEquiv.injective hindex

private theorem eventOrder_key_le (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    {e f : Event g r} (hpos : eventPositionEquiv hg hr e < eventPositionEquiv hg hr f) :
    eventKey hg hr e ≤ eventKey hg hr f := by
  let i : Fin (eventKeyOrder hg hr).length :=
    ⟨(eventKeyOrder hg hr).idxOf (eventKey hg hr e),
      List.idxOf_lt_length_of_mem (eventKeyOrder_mem hg hr e)⟩
  let j : Fin (eventKeyOrder hg hr).length :=
    ⟨(eventKeyOrder hg hr).idxOf (eventKey hg hr f),
      List.idxOf_lt_length_of_mem (eventKeyOrder_mem hg hr f)⟩
  have hij : i < j := by
    have hidx := Fin.lt_def.mp hpos
    change (eventKeyOrder hg hr).idxOf (eventKey hg hr e) <
      (eventKeyOrder hg hr).idxOf (eventKey hg hr f) at hidx
    simpa [i, j] using hidx
  have hsorted :=
    (List.pairwise_iff_getElem.mp (List.pairwise_insertionSort (· ≤ ·)
      ((List.finRange (g + r)).map (eventKeyIndex hg hr)))) i j i.isLt j.isLt hij
  have hi : (eventKeyOrder hg hr).get i = eventKey hg hr e := List.idxOf_get _
  have hj : (eventKeyOrder hg hr).get j = eventKey hg hr f := List.idxOf_get _
  change (eventKeyOrder hg hr).get i ≤ (eventKeyOrder hg hr).get j at hsorted
  rw [hi, hj] at hsorted
  exact hsorted

/-- Event positions compare exactly by the lexicographic event keys. -/
theorem eventPositionEquiv_lt_iff (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (e f : Event g r) :
    eventPositionEquiv hg hr e < eventPositionEquiv hg hr f ↔
      eventKey hg hr e < eventKey hg hr f := by
  constructor
  · intro h
    have hle := eventOrder_key_le hg hr h
    have hne : eventKey hg hr e ≠ eventKey hg hr f := by
      intro heq
      have : e = f := eventKey_injective hg hr heq
      subst f
      exact (lt_irrefl _) h
    exact lt_of_le_of_ne hle hne
  · intro h
    by_contra hpos
    have hrev : eventPositionEquiv hg hr f ≤ eventPositionEquiv hg hr e :=
      le_of_not_gt hpos
    rcases lt_or_eq_of_le hrev with hlt | heq
    · have hkey := eventOrder_key_le hg hr hlt
      exact (not_lt_of_ge hkey) h
    · have hEq := (eventPositionEquiv hg hr).injective heq.symm
      subst f
      exact (lt_irrefl _) h

/-- The positions compare exactly by the height and stable tie key. -/
theorem eventPositionEquiv_le_iff (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (e f : Event g r) :
    eventPositionEquiv hg hr e ≤ eventPositionEquiv hg hr f ↔
      eventKey hg hr e ≤ eventKey hg hr f := by
  constructor
  · intro h
    by_contra hkey
    have hlt : eventKey hg hr f < eventKey hg hr e := lt_of_not_ge hkey
    exact (not_lt_of_ge h) ((eventPositionEquiv_lt_iff hg hr f e).2 hlt)
  · intro hkey
    by_contra hpos
    have hlt : eventPositionEquiv hg hr f < eventPositionEquiv hg hr e :=
      lt_of_not_ge hpos
    exact (not_lt_of_ge hkey) ((eventPositionEquiv_lt_iff hg hr f e).mp hlt)

/-- The event order, listed from the first reducer position to the last. -/
def eventOrder (hg : Fin g → ℚ) (hr : Fin r → ℚ) : List (Event g r) :=
  List.ofFn fun p : Fin (g + r) => (eventPositionEquiv hg hr).symm p

/-- The event at each listed position is the inverse image of that reducer position. -/
theorem eventOrder_get (hg : Fin g → ℚ) (hr : Fin r → ℚ) (p : Fin (g + r)) :
    (eventOrder hg hr).get ⟨p.val, by simp [eventOrder]⟩ =
      (eventPositionEquiv hg hr).symm p := by
  simp [eventOrder]

/-- The event order is nondecreasing by rational height and the stable tie refinement. -/
theorem eventOrder_sorted (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (eventOrder hg hr).Pairwise (fun e f => eventKey hg hr e ≤ eventKey hg hr f) := by
  rw [eventOrder, List.pairwise_ofFn]
  intro i j hij
  apply (eventPositionEquiv_le_iff hg hr _ _).mp
  simpa using (le_of_lt hij)

/-- A generator is placed before a relation at the same rational height. -/
theorem eventPosition_generator_lt_relation (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (j : Fin g) (i : Fin r) (h : hg j = hr i) :
    eventPositionEquiv hg hr (Sum.inl j) < eventPositionEquiv hg hr (Sum.inr i) := by
  rw [eventPositionEquiv_lt_iff]
  apply Prod.Lex.toLex_lt_toLex.mpr
  right
  refine ⟨h, ?_⟩
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- The degree is zero on generators and one on relations. -/
def eventDegree (hg : Fin g → ℚ) (hr : Fin r → ℚ) : Fin (g + r) → ℕ :=
  fun p => match (eventPositionEquiv hg hr).symm p with
  | .inl _ => 0
  | .inr _ => 1

variable {k : Type u} [Field k]

/-- The differential has the presentation matrix in its generator-row,
relation-column block and is zero elsewhere. -/
def blockDifferential (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    Matrix (Fin (g + r)) (Fin (g + r)) k := fun p q =>
  match (eventPositionEquiv hg hr).symm p, (eventPositionEquiv hg hr).symm q with
  | .inl j, .inr i => A i j
  | _, _ => 0

/-- The block differential squares to zero. -/
theorem blockDifferential_sq_zero (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    blockDifferential A hg hr * blockDifferential A hg hr = 0 := by
  classical
  ext p q
  simp only [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t ht
  cases hp : (eventPositionEquiv hg hr).symm p <;>
    cases ht' : (eventPositionEquiv hg hr).symm t <;>
    cases hq : (eventPositionEquiv hg hr).symm q <;>
    simp [blockDifferential, hp, ht', hq]

/-- Every nonzero differential entry raises the event degree by one. -/
theorem blockDifferential_lowersDegree (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    LowersDegree (eventDegree hg hr) (blockDifferential A hg hr) := by
  intro p q hpq
  cases hp : (eventPositionEquiv hg hr).symm p <;>
    cases hq : (eventPositionEquiv hg hr).symm q <;>
    simp [blockDifferential, eventDegree, hp, hq] at hpq ⊢

/-- Support-compatible labels make the differential strictly upper triangular. -/
theorem blockDifferential_strictBoundary (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, A i j ≠ 0 → hg j ≤ hr i) :
    StrictBoundary (blockDifferential A hg hr) := by
  intro p q hpq
  cases hp : (eventPositionEquiv hg hr).symm p with
  | inl j =>
    cases hq : (eventPositionEquiv hg hr).symm q with
    | inl j' => simp [blockDifferential, hp, hq] at hpq
    | inr i =>
      have hA : A i j ≠ 0 := by simpa [blockDifferential, hp, hq] using hpq
      have hkey : eventKey hg hr (Sum.inl j) < eventKey hg hr (Sum.inr i) := by
        change toLex (hg j, finSumFinEquiv (Sum.inl j)) <
          toLex (hr i, finSumFinEquiv (Sum.inr i))
        rw [Prod.Lex.toLex_lt_toLex]
        by_cases hlt : hg j < hr i
        · exact Or.inl hlt
        · right
          refine ⟨le_antisymm (hsupport i j hA) (le_of_not_gt hlt), ?_⟩
          rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
          change j.val < g + i.val
          omega
      have hpos : eventPositionEquiv hg hr (Sum.inl j) <
          eventPositionEquiv hg hr (Sum.inr i) :=
        eventPositionEquiv_lt_iff hg hr _ _ |>.mpr hkey
      have hp' : p = eventPositionEquiv hg hr (Sum.inl j) := by
        have := congrArg (eventPositionEquiv hg hr) hp
        simpa using this
      have hq' : q = eventPositionEquiv hg hr (Sum.inr i) := by
        have := congrArg (eventPositionEquiv hg hr) hq
        simpa using this
      simpa [hp', hq'] using hpos
  | inr i => simp [blockDifferential, hp] at hpq

end TDA.Persistence.Reduction.PresentationBarcode
