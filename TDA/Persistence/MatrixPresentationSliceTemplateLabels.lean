import TDA.Persistence.MatrixPresentationSliceTemplateBase
import TDA.Persistence.DiagramLaws
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

universe u

namespace TDA.Persistence.MatrixPresentation.SliceBarcodeTemplate

variable {k : Type u} [Field k] {g r : ℕ}

private theorem filterMap_dite_eq_map {α β : Type*} (s : Multiset α)
    (p : α → Prop) [DecidablePred p] (f : α → β)
    (hp : ∀ x ∈ s, p x) :
    s.filterMap (fun x => if _h : p x then some (f x) else none) = s.map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
      have hx : p x := hp x (by simp)
      have hs : ∀ y ∈ s, p y := fun y hy => hp y (by simp [hy])
      have hfx : (if _h : p x then some (f x) else none) = some (f x) := by
        simp [hx]
      rw [Multiset.filterMap_cons_some
        (fun y => if h : p y then some (f y) else none) x s hfx]
      rw [Multiset.map_cons, ih hs]

/-- When every finite token is strictly ordered on the line, the finite part of
the evaluated diagram is the multiset of the tokens' generator and relation
entrance heights. -/
theorem finitePart_toDiagram (T : SliceBarcodeTemplate g r)
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) (L : PositiveAffineLine 2)
    (hstrict : ∀ e ∈ T.finiteTokens,
      L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)) :
    finitePart (T.toDiagram X L).points =
      T.finiteTokens.map (fun e =>
        (L.entrance (X.generatorGrade e.1), L.entrance (X.relationGrade e.2))) := by
  have hfinite : T.finiteTokens.filterMap (fun e =>
      if _h : L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)
      then some (L.entrance (X.generatorGrade e.1),
        (L.entrance (X.relationGrade e.2) : WithTop ℝ)) else none) =
      T.finiteTokens.map (fun e => (L.entrance (X.generatorGrade e.1),
        (L.entrance (X.relationGrade e.2) : WithTop ℝ))) :=
    filterMap_dite_eq_map T.finiteTokens _ _ hstrict
  change finitePart (T.finiteTokens.filterMap (fun e =>
      if _h : L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)
      then some (L.entrance (X.generatorGrade e.1),
        (L.entrance (X.relationGrade e.2) : WithTop ℝ)) else none) +
      T.essentialLabels.map (fun j => (L.entrance (X.generatorGrade j), ⊤))) = _
  rw [hfinite, Internal.finitePart_add]
  have h1 : finitePart (T.finiteTokens.map (fun e => (L.entrance (X.generatorGrade e.1),
      (L.entrance (X.relationGrade e.2) : WithTop ℝ)))) =
      T.finiteTokens.map (fun e =>
        (L.entrance (X.generatorGrade e.1), L.entrance (X.relationGrade e.2))) := by
    unfold finitePart
    rw [Multiset.filterMap_map]
    exact congrFun (Multiset.filterMap_eq_map _) T.finiteTokens
  have h2 : finitePart (T.essentialLabels.map
      (fun j => (L.entrance (X.generatorGrade j), (⊤ : WithTop ℝ)))) = 0 := by
    unfold finitePart
    rw [Multiset.filterMap_map]
    generalize T.essentialLabels = s
    induction s using Multiset.induction_on with
    | empty => rfl
    | @cons j s ih =>
        rw [Multiset.filterMap_cons_none _ _ rfl]
        exact ih
  rw [h1, h2, add_zero]

/-- The finite tokens of a template are determined by the finite part of its
evaluated diagram when the endpoint map is injective on strictly ordered label
pairs. A client occurrence type `A` whose strictly ordered labels have the same
endpoint multiset has exactly the template's finite token multiset. -/
theorem finiteTokens_eq_of_finitePart (T : SliceBarcodeTemplate g r)
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) (L : PositiveAffineLine 2)
    (hstrict : ∀ e ∈ T.finiteTokens,
      L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2))
    {A : Type*} [Fintype A] (label : A → Fin g × Fin r)
    (hlabel : ∀ a, L.entrance (X.generatorGrade (label a).1) <
      L.entrance (X.relationGrade (label a).2))
    (hinj : Set.InjOn (fun e : Fin g × Fin r =>
        (L.entrance (X.generatorGrade e.1), L.entrance (X.relationGrade e.2)))
      {e | L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)})
    (hfinite : finitePart (T.toDiagram X L).points =
      (Finset.univ : Finset A).val.map (fun a =>
        (L.entrance (X.generatorGrade (label a).1),
          L.entrance (X.relationGrade (label a).2)))) :
    (Finset.univ : Finset A).val.map label = T.finiteTokens := by
  let S : Set (Fin g × Fin r) :=
    {e | L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)}
  let f : Fin g × Fin r → ℝ × ℝ := fun e =>
    (L.entrance (X.generatorGrade e.1), L.entrance (X.relationGrade e.2))
  have hmap : T.finiteTokens.map f = ((Finset.univ : Finset A).val.map label).map f := by
    rw [← finitePart_toDiagram T X L hstrict, hfinite, Multiset.map_map]
    rfl
  by_cases hne : Nonempty (Fin g × Fin r)
  · let h := Function.invFunOn f S
    have hleft : Set.LeftInvOn h f S := hinj.leftInvOn_invFunOn
    have hT : T.finiteTokens.map (h ∘ f) = T.finiteTokens := by
      conv_rhs => rw [← Multiset.map_id T.finiteTokens]
      exact Multiset.map_congr rfl (fun e he => hleft (hstrict e he))
    have hA : ((Finset.univ : Finset A).val.map label).map (h ∘ f) =
        (Finset.univ : Finset A).val.map label := by
      conv_rhs => rw [← Multiset.map_id ((Finset.univ : Finset A).val.map label)]
      refine Multiset.map_congr rfl (fun e he => ?_)
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp he
      exact hleft (hlabel a)
    rw [← hA, ← hT, ← Multiset.map_map, ← Multiset.map_map, hmap]
  · have hempty : IsEmpty (Fin g × Fin r) := not_nonempty_iff.mp hne
    rw [Multiset.eq_zero_of_forall_notMem (s := T.finiteTokens) (fun e _ => hempty.elim e),
      Multiset.eq_zero_of_forall_notMem (s := (Finset.univ : Finset A).val.map label)
        (fun e _ => hempty.elim e)]

private theorem card_fiber_eq_count {A : Type*} [Fintype A] {β : Type*} [DecidableEq β]
    (f : A → β) (c : β) :
    Fintype.card {a // f a = c} = ((Finset.univ : Finset A).val.map f).count c := by
  rw [Fintype.card_subtype, Multiset.count_map, Finset.card_def, Finset.filter_val]
  simp only [eq_comm]

/-- A client occurrence type whose labels list the template's finite tokens with
multiplicity is equivalent to the template's finite occurrence type. -/
noncomputable def finiteTokenEquiv (T : SliceBarcodeTemplate g r)
    {A : Type*} [Fintype A] (label : A → Fin g × Fin r)
    (h : (Finset.univ : Finset A).val.map label = T.finiteTokens) :
    A ≃ T.finiteTokens :=
  Equiv.ofFiberEquiv (f := label) (g := fun i : T.finiteTokens => (i : Fin g × Fin r))
    (fun c => Fintype.equivOfCardEq (by
      rw [card_fiber_eq_count, card_fiber_eq_count, Multiset.map_univ_coe, h]))

/-- The equivalence `finiteTokenEquiv` preserves each client occurrence's label. -/
theorem finiteTokenEquiv_label (T : SliceBarcodeTemplate g r)
    {A : Type*} [Fintype A] (label : A → Fin g × Fin r)
    (h : (Finset.univ : Finset A).val.map label = T.finiteTokens) (a : A) :
    (T.finiteTokenEquiv label h a).1 = label a :=
  Equiv.ofFiberEquiv_map _ a

end TDA.Persistence.MatrixPresentation.SliceBarcodeTemplate
