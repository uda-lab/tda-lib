import TDA.Persistence.RealIntervalObservation
import TDA.Persistence.DecoratedMeasureCuts

/-!
# Positive-width occurrences in the selected scalar decomposition

Each exact decorated fibre is finite by finite activity at one support time.
The positive-width family is countable because each support in it contains a rational.
The occurrences whose support contains two given parameters form a finite crossing set.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence

open RealIntervalDecomposition
open TDA.Persistence.Cut
open TDA.Persistence.CutDecomposition

/-- Mapping a finite set `s` by `f` to a multiset and filtering it by `P` leaves as many
elements as there are elements of `s` whose image satisfies `P`. -/
theorem multiset_filter_map_card_eq_ncard {α β : Type*} {s : Set α} (hs : s.Finite)
    (f : α → β) (P : β → Prop) [DecidablePred P] :
    ((hs.toFinset.val.map f).filter P).card = {x : α | x ∈ s ∧ P (f x)}.ncard := by
  have hT : {x : α | x ∈ s ∧ P (f x)}.Finite := hs.subset fun _ hx => hx.1
  have hTtoFinset : hT.toFinset = hs.toFinset.filter (fun x => P (f x)) := by
    ext x
    simp
  rw [Set.ncard_eq_toFinset_card _ hT, hTtoFinset]
  simp only [Multiset.filter_map, Function.comp_apply, Multiset.card_map,
    Finset.card_def, Finset.filter_val]

variable {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)

/-- The crossing set of two parameters `s` and `t`: the occurrences of the selected scalar
decomposition whose support contains both `s` and `t`. -/
def scalarCrossing (s t : ℝ) : Set (ScalarIndex M) :=
  {j | s ∈ scalarSupport M j ∧ t ∈ scalarSupport M j}

@[simp]
theorem mem_scalarCrossing {s t : ℝ} {j : ScalarIndex M} :
    j ∈ scalarCrossing M s t ↔ s ∈ scalarSupport M j ∧ t ∈ scalarSupport M j :=
  Iff.rfl

/-- A selected scalar occurrence has positive width if its support contains times `s < t`. -/
def PositiveScalarWidth (j : ScalarIndex M) : Prop :=
  ∃ s t : ℝ, s < t ∧ s ∈ scalarSupport M j ∧ t ∈ scalarSupport M j

/-- The positive-width occurrences at an exact decorated cut pair, with their basis indices. -/
def PositiveScalarOccurrence (p : Cut ℝ × Cut ℝ) :=
  {j : ScalarIndex M // j.1.val = p ∧ PositiveScalarWidth M j}

/-- An occurrence supported at a single time has no positive width. -/
theorem not_positiveScalarWidth_of_subsingleton_support (j : ScalarIndex M)
    (h : (scalarSupport M j).Subsingleton) : ¬ PositiveScalarWidth M j := by
  rintro ⟨s, t, hst, hs, ht⟩
  exact (ne_of_lt hst) (h hs ht)

section

variable [∀ t, FiniteDimensional k (M.obj t)]

/-- Every exact decorated positive-width fibre of the selected decomposition is finite. -/
theorem positiveScalarOccurrence_finite (p : Cut ℝ × Cut ℝ) :
    Set.Finite {j : ScalarIndex M | j.1.val = p ∧ PositiveScalarWidth M j} := by
  classical
  let fibre : Set (ScalarIndex M) := {j | j.1.val = p ∧ PositiveScalarWidth M j}
  change fibre.Finite
  by_cases h : fibre.Nonempty
  · obtain ⟨i, hi⟩ := h
    obtain ⟨s, hs⟩ := scalarSupport_nonempty M i
    refine (scalar_finite_active M s).subset fun j hj => ?_
    have hp : j.1.val = i.1.val := hj.1.trans hi.1.symm
    change s ∈ support j.1.val.1 j.1.val.2
    rw [hp]
    exact hs
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty

/-- Each exact decorated positive-width fibre of the selected scalar decomposition is a
finite type. -/
instance PositiveScalarOccurrence.finite (p : Cut ℝ × Cut ℝ) :
    Finite (PositiveScalarOccurrence M p) :=
  (positiveScalarOccurrence_finite M p).to_subtype

/-- The crossing set of any two parameters is finite. -/
theorem scalarCrossing_finite (s t : ℝ) : (scalarCrossing M s t).Finite :=
  scalar_crossing_finite M s t

/-- The set of all positive-width occurrences in the selected decomposition is countable. -/
theorem positiveScalarOccurrences_countable :
    Set.Countable {j : ScalarIndex M | PositiveScalarWidth M j} := by
  have hrat : {j : ScalarIndex M | PositiveScalarWidth M j} ⊆
      ⋃ q : ℚ, {j : ScalarIndex M | (q : ℝ) ∈ scalarSupport M j} := by
    intro j hj
    rcases hj with ⟨s, t, hst, hs, ht⟩
    obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    exact (scalarSupport_ordConnected M j).out hs ht ⟨hsq.le, hqt.le⟩
  exact (Set.countable_iUnion fun q : ℚ => (scalar_finite_active M (q : ℝ)).countable).mono hrat

end

open RectangleMeasure in
example (a : ℝ) (o : PositiveScalarOccurrence M (minusCut a, plusCut a)) : False := by
  apply not_positiveScalarWidth_of_subsingleton_support M o.val _ o.property.2
  simp [scalarSupport, o.property.1, support, minusCut, plusCut, Set.Ici_inter_Iic, Set.Icc_self]

open RectangleMeasure in
example (a b : ℝ) (hab : a < b)
    (x : PositiveScalarOccurrence M (minusCut a, minusCut b))
    (y : PositiveScalarOccurrence M (plusCut a, minusCut b)) :
    x.val ≠ y.val := by
  have hx : a ∈ scalarSupport M x.val := by
    simp [scalarSupport, x.property.1, support, minusCut, hab]
  have hy : a ∉ scalarSupport M y.val := by
    simp [scalarSupport, y.property.1, support, minusCut, plusCut]
  intro h
  exact hy (h ▸ hx)

end TDA.Persistence
