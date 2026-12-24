module

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import TDA.Simplicial.Patch.Strip

set_option autoImplicit false

namespace TDA.Simplicial.Patch

private def stripFixtureOuter {m : ℕ} (i : Fin m) : Bool × Fin m := (false, i)

private def stripFixtureInner {m : ℕ} (i : Fin m) : Bool × Fin m := (true, i)

private theorem stripFixtureOuter_injective {m : ℕ} :
    Function.Injective (stripFixtureOuter : Fin m → Bool × Fin m) := by
  intro i j h
  exact congrArg Prod.snd h

private theorem stripFixtureInner_injective {m : ℕ} :
    Function.Injective (stripFixtureInner : Fin m → Bool × Fin m) := by
  intro i j h
  exact congrArg Prod.snd h

private theorem stripFixture_disjoint {m : ℕ} :
    Disjoint (Set.range (stripFixtureOuter : Fin m → Bool × Fin m))
      (Set.range (stripFixtureInner : Fin m → Bool × Fin m)) := by
  apply Set.disjoint_left.mpr
  intro v hvOuter hvInner
  rcases hvOuter with ⟨i, rfl⟩
  rcases hvInner with ⟨j, h⟩
  have hbool : false = true := by
    simpa [stripFixtureOuter, stripFixtureInner] using (congrArg Prod.fst h).symm
  exact Bool.false_ne_true hbool

example : Fintype.card (Set.range
    (stripTri (stripFixtureOuter : Fin 3 → Bool × Fin 3) stripFixtureInner)) = 6 := by
  let f : Bool × Fin 3 → Finset (Bool × Fin 3) :=
    stripTri stripFixtureOuter stripFixtureInner
  have hf : Function.Injective f := stripTri_injective stripFixtureOuter stripFixtureInner
    (by norm_num) stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
  calc
    Fintype.card (Set.range f) = Fintype.card (Bool × Fin 3) :=
      Fintype.card_congr (Equiv.ofInjective f hf).symm
    _ = 6 := by norm_num

example : Fintype.card (Set.range
    (stripEdge (stripFixtureOuter : Fin 3 → Bool × Fin 3) stripFixtureInner)) = 12 := by
  let f : Fin 4 × Fin 3 → Finset (Bool × Fin 3) :=
    stripEdge stripFixtureOuter stripFixtureInner
  have hf : Function.Injective f := stripEdge_injective stripFixtureOuter stripFixtureInner
    (by norm_num) stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
  calc
    Fintype.card (Set.range f) = Fintype.card (Fin 4 × Fin 3) :=
      Fintype.card_congr (Equiv.ofInjective f hf).symm
    _ = 12 := by norm_num

example : Fintype.card (Set.range
    (stripTri (stripFixtureOuter : Fin 4 → Bool × Fin 4) stripFixtureInner)) = 8 := by
  let f : Bool × Fin 4 → Finset (Bool × Fin 4) :=
    stripTri stripFixtureOuter stripFixtureInner
  have hf : Function.Injective f := stripTri_injective stripFixtureOuter stripFixtureInner
    (by norm_num) stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
  calc
    Fintype.card (Set.range f) = Fintype.card (Bool × Fin 4) :=
      Fintype.card_congr (Equiv.ofInjective f hf).symm
    _ = 8 := by norm_num

example : Fintype.card (Set.range
    (stripEdge (stripFixtureOuter : Fin 4 → Bool × Fin 4) stripFixtureInner)) = 16 := by
  let f : Fin 4 × Fin 4 → Finset (Bool × Fin 4) :=
    stripEdge stripFixtureOuter stripFixtureInner
  have hf : Function.Injective f := stripEdge_injective stripFixtureOuter stripFixtureInner
    (by norm_num) stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
  calc
    Fintype.card (Set.range f) = Fintype.card (Fin 4 × Fin 4) :=
      Fintype.card_congr (Equiv.ofInjective f hf).symm
    _ = 16 := by norm_num

example : Function.Injective (fun i : Fin 3 =>
    ({stripFixtureOuter i, stripFixtureOuter (cycNext i)} : Finset (Bool × Fin 3))) :=
  cycPair_injective stripFixtureOuter (by norm_num) stripFixtureOuter_injective

example (e : Finset (Bool × Fin 3)) :
    (e.card = 2 ∧ ∃ z, e ⊆ stripTri stripFixtureOuter stripFixtureInner z) ↔
      ∃ q, e = stripEdge stripFixtureOuter stripFixtureInner q :=
  stripEdge_exhaustive stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint e

example (x y : Bool × Fin 3) :
    Relation.ReflTransGen (stripAdjacent stripFixtureOuter stripFixtureInner) x y :=
  strip_connected stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint x y

example (z : Bool × Fin 3) :
    (stripTri stripFixtureOuter stripFixtureInner z).card = 3 :=
  stripTri_card stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint z

example (z : Bool × Fin 4) :
    (stripTri stripFixtureOuter stripFixtureInner z).card = 3 :=
  stripTri_card stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint z

example (i : Fin 4) (z : Bool × Fin 4) :
    stripEdge stripFixtureOuter stripFixtureInner (0, i) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔ z = (false, i) :=
  outerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint i z

example (i : Fin 4) (z : Bool × Fin 4) :
    stripEdge stripFixtureOuter stripFixtureInner (1, i) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔ z = (true, i) :=
  innerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint i z

example (i : Fin 4) (z : Bool × Fin 4) :
    stripEdge stripFixtureOuter stripFixtureInner (2, i) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔
        z = (false, i) ∨ z = (true, i) :=
  diagonal_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint i z

example (i : Fin 4) (z : Bool × Fin 4) :
    stripEdge stripFixtureOuter stripFixtureInner (3, i) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔
        z = (true, i) ∨ z = (false, (finRotate 4).symm i) :=
  radial_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint i z

example (i : Fin 3) (z : Bool × Fin 3) :
    stripEdge stripFixtureOuter stripFixtureInner (0, i) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔ z = (false, i) :=
  outerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint i z

example : stripEdge stripFixtureOuter stripFixtureInner (0, Fin.last 2) ⊆
    stripTri stripFixtureOuter stripFixtureInner (false, Fin.last 2) :=
  (outerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 2) (false, Fin.last 2)).2 rfl

example : ¬ stripEdge stripFixtureOuter stripFixtureInner (0, Fin.last 2) ⊆
    stripTri stripFixtureOuter stripFixtureInner (true, 0) := by
  intro h
  have hz := (outerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 2) (true, 0)).1 h
  norm_num at hz

example (i : Fin 3) (z : Bool × Fin 3) :
    stripEdge stripFixtureOuter stripFixtureInner (1, i) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔ z = (true, i) :=
  innerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint i z

example (i : Fin 3) (z : Bool × Fin 3) :
    stripEdge stripFixtureOuter stripFixtureInner (2, i) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔
        z = (false, i) ∨ z = (true, i) :=
  diagonal_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint i z

example (i : Fin 3) (z : Bool × Fin 3) :
    stripEdge stripFixtureOuter stripFixtureInner (3, i) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔
        z = (true, i) ∨ z = (false, (finRotate 3).symm i) :=
  radial_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint i z

example : stripEdge stripFixtureOuter stripFixtureInner (1, (0 : Fin 3)) ⊆
    stripTri stripFixtureOuter stripFixtureInner (true, 0) :=
  (innerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (0 : Fin 3) (true, 0)).2 rfl

example : ¬ stripEdge stripFixtureOuter stripFixtureInner (1, (0 : Fin 3)) ⊆
    stripTri stripFixtureOuter stripFixtureInner (false, 0) := by
  intro h
  have hz := (innerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (0 : Fin 3) (false, 0)).1 h
  norm_num at hz

example (z : Bool × Fin 3) :
    stripEdge stripFixtureOuter stripFixtureInner (2, Fin.last 2) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔
        z = (false, Fin.last 2) ∨ z = (true, Fin.last 2) :=
  diagonal_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 2) z

example : stripEdge stripFixtureOuter stripFixtureInner (2, Fin.last 2) ⊆
    stripTri stripFixtureOuter stripFixtureInner (false, Fin.last 2) :=
  (diagonal_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 2) (false, Fin.last 2)).2 (Or.inl rfl)

example : stripEdge stripFixtureOuter stripFixtureInner (2, Fin.last 2) ⊆
    stripTri stripFixtureOuter stripFixtureInner (true, Fin.last 2) :=
  (diagonal_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 2) (true, Fin.last 2)).2 (Or.inr rfl)

example : ¬ stripEdge stripFixtureOuter stripFixtureInner (2, Fin.last 2) ⊆
    stripTri stripFixtureOuter stripFixtureInner (false, 0) := by
  intro h
  have hz := (diagonal_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 2) (false, 0)).1 h
  norm_num at hz

example : stripEdge stripFixtureOuter stripFixtureInner (3, (0 : Fin 3)) ⊆
    stripTri stripFixtureOuter stripFixtureInner (true, 0) :=
  (radial_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (0 : Fin 3) (true, 0)).2 (Or.inl rfl)

example (z : Bool × Fin 3) :
    stripEdge stripFixtureOuter stripFixtureInner (3, (0 : Fin 3)) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔
        z = (true, 0) ∨ z = (false, (finRotate 3).symm 0) :=
  radial_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint (0 : Fin 3) z

private theorem stripFixture_prev_zero_three :
    (finRotate 3).symm (0 : Fin 3) = Fin.last 2 := by
  apply (finRotate 3).injective
  simp

example : stripEdge stripFixtureOuter stripFixtureInner (3, (0 : Fin 3)) ⊆
    stripTri stripFixtureOuter stripFixtureInner (false, Fin.last 2) :=
  (radial_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (0 : Fin 3) (false, Fin.last 2)).2
    (Or.inr (congrArg (fun i => (false, i)) stripFixture_prev_zero_three.symm))

example : stripEdge stripFixtureOuter stripFixtureInner (0, (0 : Fin 4)) ⊆
    stripTri stripFixtureOuter stripFixtureInner (false, 0) :=
  (outerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (0 : Fin 4) (false, 0)).2 rfl

example : ¬ stripEdge stripFixtureOuter stripFixtureInner (0, (0 : Fin 4)) ⊆
    stripTri stripFixtureOuter stripFixtureInner (true, 0) := by
  intro h
  have hz := (outerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (0 : Fin 4) (true, 0)).1 h
  norm_num at hz

example (z : Bool × Fin 4) :
    stripEdge stripFixtureOuter stripFixtureInner (0, (0 : Fin 4)) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔ z = (false, 0) :=
  outerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint (0 : Fin 4) z

example (z : Bool × Fin 4) :
    stripEdge stripFixtureOuter stripFixtureInner (1, Fin.last 3) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔ z = (true, Fin.last 3) :=
  innerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 3) z

example : stripEdge stripFixtureOuter stripFixtureInner (1, Fin.last 3) ⊆
    stripTri stripFixtureOuter stripFixtureInner (true, Fin.last 3) :=
  (innerEdge_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 3) (true, Fin.last 3)).2 rfl

example : stripEdge stripFixtureOuter stripFixtureInner (2, Fin.last 3) ⊆
    stripTri stripFixtureOuter stripFixtureInner (false, Fin.last 3) :=
  (diagonal_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 3) (false, Fin.last 3)).2 (Or.inl rfl)

example : stripEdge stripFixtureOuter stripFixtureInner (2, Fin.last 3) ⊆
    stripTri stripFixtureOuter stripFixtureInner (true, Fin.last 3) :=
  (diagonal_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 3) (true, Fin.last 3)).2 (Or.inr rfl)

example (z : Bool × Fin 4) :
    stripEdge stripFixtureOuter stripFixtureInner (2, Fin.last 3) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔
        z = (false, Fin.last 3) ∨ z = (true, Fin.last 3) :=
  diagonal_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (Fin.last 3) z

example : stripEdge stripFixtureOuter stripFixtureInner (3, (0 : Fin 4)) ⊆
    stripTri stripFixtureOuter stripFixtureInner (true, 0) :=
  (radial_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (0 : Fin 4) (true, 0)).2 (Or.inl rfl)

example (z : Bool × Fin 4) :
    stripEdge stripFixtureOuter stripFixtureInner (3, (0 : Fin 4)) ⊆
      stripTri stripFixtureOuter stripFixtureInner z ↔
        z = (true, 0) ∨ z = (false, (finRotate 4).symm 0) :=
  radial_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint (0 : Fin 4) z

private theorem stripFixture_prev_zero_four :
    (finRotate 4).symm (0 : Fin 4) = Fin.last 3 := by
  apply (finRotate 4).injective
  simp

example : stripEdge stripFixtureOuter stripFixtureInner (3, (0 : Fin 4)) ⊆
    stripTri stripFixtureOuter stripFixtureInner (false, Fin.last 3) :=
  (radial_incident_iff stripFixtureOuter stripFixtureInner (by norm_num)
    stripFixtureOuter_injective stripFixtureInner_injective stripFixture_disjoint
    (0 : Fin 4) (false, Fin.last 3)).2
    (Or.inr (congrArg (fun i => (false, i)) stripFixture_prev_zero_four.symm))

example : ({stripFixtureOuter (0 : Fin 2),
    stripFixtureOuter (cycNext (0 : Fin 2))} : Finset (Bool × Fin 2)) =
    {stripFixtureOuter (1 : Fin 2), stripFixtureOuter (cycNext (1 : Fin 2))} := by
  simpa [cycNext, stripFixtureOuter] using
    (Finset.pair_comm (stripFixtureOuter (0 : Fin 2)) (stripFixtureOuter (1 : Fin 2)))

example : IsEmpty (Fin 0) := inferInstance

example : Fintype.card (Bool × Fin 0) = 0 := by simp

example : Fintype.card (Fin 4 × Fin 0) = 0 := by simp

private def stripFixtureRepeated (_i : Fin 3) : Bool × Fin 3 := (false, 0)

example : ¬Function.Injective stripFixtureRepeated := by
  intro hinj
  have heq := hinj (show stripFixtureRepeated (0 : Fin 3) = stripFixtureRepeated 1 from rfl)
  exact (show (0 : Fin 3) ≠ 1 by decide) heq

end TDA.Simplicial.Patch
