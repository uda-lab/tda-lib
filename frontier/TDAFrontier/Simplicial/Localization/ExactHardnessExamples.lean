import TDAFrontier.Simplicial.Localization.ExactHardness
import TDA.Simplicial.Localization.WireExamples
import Batteries.Tactic.OpenPrivate

namespace TDA.Simplicial.Localization

open Cslib.Complexity
open Turing.MultiTapeTM

open private sparseColumns from TDA.Simplicial.Localization.Wire
open private rawValidCycle rawValidCycle_eq_wireRecords emitted_valid emitted_yes
  emitted_strict_no
  from TDAFrontier.Simplicial.Localization.ExactHardness
open private repeatedSource recordsOfLength emit_valid repeatedSource_reversed_perimeters
  from TDA.Simplicial.Localization.WireExamples

private def zeroEmpty : ThreeDMInstance := ⟨0, []⟩
private def zeroBad : ThreeDMInstance := ⟨0, [⟨0, 0, 0⟩]⟩
private def oneBadOnly : ThreeDMInstance := ⟨1, [⟨1, 0, 0⟩]⟩
private def oneMixed : ThreeDMInstance := ⟨1, [⟨0, 0, 0⟩, ⟨1, 0, 0⟩]⟩
private def oneRepeated : ThreeDMInstance := ⟨1, [⟨0, 0, 0⟩, ⟨0, 0, 0⟩]⟩
private def oneEmpty : ThreeDMInstance := ⟨1, []⟩

example : systemOfDM zeroEmpty = (0, [], [], 0) := by rfl

example : systemOfDM zeroBad = (1, [], [true], 0) := by rfl

example : systemOfDM oneBadOnly = (2, [], [true, true], 1) := by rfl

example : systemOfDM oneMixed = (2, [], [true, true], 1) := by rfl

example : systemOfDM oneRepeated =
    (8, [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 7]],
      [true, true, true, true, true, true, false, false], 1) := by rfl

example : systemOfDM oneEmpty =
    (6, [], [true, true, true, true, true, true], 1) := by rfl

private theorem zeroEmpty_threeDM : zeroEmpty ∈ ThreeDM := by
  change (∀ t ∈ zeroEmpty.triples,
      t.w < zeroEmpty.size ∧ t.x < zeroEmpty.size ∧ t.y < zeroEmpty.size) ∧
    (∃ M, IsThreeDM zeroEmpty M)
  refine ⟨by simp [zeroEmpty], ?_⟩
  refine ⟨[], ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [zeroEmpty]

example : systemOfDM zeroEmpty ∈ equationYes :=
  (systemOfDM_iff zeroEmpty).mp zeroEmpty_threeDM

private theorem oneRepeated_threeDM : oneRepeated ∈ ThreeDM := by
  change (∀ t ∈ oneRepeated.triples,
      t.w < oneRepeated.size ∧ t.x < oneRepeated.size ∧ t.y < oneRepeated.size) ∧
    (∃ M, IsThreeDM oneRepeated M)
  refine ⟨by simp [oneRepeated], ?_⟩
  refine ⟨[⟨0, 0, 0⟩], ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst t
    simp [oneRepeated]
  · simp [oneRepeated]
  · simp [oneRepeated]
  · simp [oneRepeated]

example : systemOfDM oneRepeated ∈ equationYes :=
  (systemOfDM_iff oneRepeated).mp oneRepeated_threeDM

private theorem zeroBad_not_threeDM : zeroBad ∉ ThreeDM := by
  change ¬ ((∀ t ∈ zeroBad.triples,
      t.w < zeroBad.size ∧ t.x < zeroBad.size ∧ t.y < zeroBad.size) ∧
    ∃ M, IsThreeDM zeroBad M)
  rintro ⟨hrange, _⟩
  have h := hrange ⟨0, 0, 0⟩ (by simp [zeroBad])
  norm_num [zeroBad] at h

private theorem oneBadOnly_not_threeDM : oneBadOnly ∉ ThreeDM := by
  change ¬ ((∀ t ∈ oneBadOnly.triples,
      t.w < oneBadOnly.size ∧ t.x < oneBadOnly.size ∧ t.y < oneBadOnly.size) ∧
    ∃ M, IsThreeDM oneBadOnly M)
  rintro ⟨hrange, _⟩
  have h := hrange ⟨1, 0, 0⟩ (by simp [oneBadOnly])
  norm_num [oneBadOnly] at h

private theorem oneMixed_not_threeDM : oneMixed ∉ ThreeDM := by
  change ¬ ((∀ t ∈ oneMixed.triples,
      t.w < oneMixed.size ∧ t.x < oneMixed.size ∧ t.y < oneMixed.size) ∧
    ∃ M, IsThreeDM oneMixed M)
  rintro ⟨hrange, _⟩
  have h := hrange ⟨1, 0, 0⟩ (by simp [oneMixed])
  norm_num [oneMixed] at h

private theorem oneEmpty_not_threeDM : oneEmpty ∉ ThreeDM := by
  change ¬ ((∀ t ∈ oneEmpty.triples,
      t.w < oneEmpty.size ∧ t.x < oneEmpty.size ∧ t.y < oneEmpty.size) ∧
    ∃ M, IsThreeDM oneEmpty M)
  rintro ⟨_, M, hM⟩
  have hlen := hM.length_eq
  have hMnil : M = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    have ht' := hM.subset_triples t ht
    simp [oneEmpty] at ht'
  simp [hMnil, oneEmpty] at hlen

example : systemOfDM zeroBad ∉ equationYes := by
  intro h
  exact zeroBad_not_threeDM ((systemOfDM_iff zeroBad).mpr h)

example : systemOfDM oneBadOnly ∉ equationYes := by
  intro h
  exact oneBadOnly_not_threeDM ((systemOfDM_iff oneBadOnly).mpr h)

example : systemOfDM oneMixed ∉ equationYes := by
  intro h
  exact oneMixed_not_threeDM ((systemOfDM_iff oneMixed).mpr h)

example : systemOfDM oneEmpty ∉ equationYes := by
  intro h
  exact oneEmpty_not_threeDM ((systemOfDM_iff oneEmpty).mpr h)

example : cycleValid (emitUnit (systemOfDM zeroBad)) ∧
    (emitUnit (systemOfDM zeroBad)).2.2 = 3 * 0 :=
  emitted_valid zeroBad

example : cycleValid (emitUnit (systemOfDM oneEmpty)) ∧
    (emitUnit (systemOfDM oneEmpty)).2.2 = 3 * 1 :=
  emitted_valid oneEmpty

example : ((emitUnit (systemOfDM zeroEmpty)).1, (emitUnit (systemOfDM zeroEmpty)).2.1,
    3 * 0) ∈ cycleYes :=
  emitted_yes zeroEmpty zeroEmpty_threeDM

example : ((emitUnit (systemOfDM oneRepeated)).1, (emitUnit (systemOfDM oneRepeated)).2.1,
    3 * 1) ∈ cycleYes :=
  emitted_yes oneRepeated oneRepeated_threeDM

example : ((emitUnit (systemOfDM zeroBad)).1, (emitUnit (systemOfDM zeroBad)).2.1,
    3 * 0 + 2) ∉ cycleYes :=
  emitted_strict_no zeroBad zeroBad_not_threeDM

example : ((emitUnit (systemOfDM oneBadOnly)).1, (emitUnit (systemOfDM oneBadOnly)).2.1,
    3 * 1 + 2) ∉ cycleYes :=
  emitted_strict_no oneBadOnly oneBadOnly_not_threeDM

example : ((emitUnit (systemOfDM oneMixed)).1, (emitUnit (systemOfDM oneMixed)).2.1,
    3 * 1 + 2) ∉ cycleYes :=
  emitted_strict_no oneMixed oneMixed_not_threeDM

example : ((emitUnit (systemOfDM oneEmpty)).1, (emitUnit (systemOfDM oneEmpty)).2.1,
    3 * 1 + 2) ∉ cycleYes :=
  emitted_strict_no oneEmpty oneEmpty_not_threeDM

private abbrev largeThresholdSource : EquationWire := (0, [], [], 2 ^ 64)
private abbrev zeroThresholdSource : EquationWire := (0, [], [], 0)

example : (emitUnit largeThresholdSource).2.2 = 3 * 2 ^ 64 :=
  (emitUnit_decode largeThresholdSource rfl).2.1

example : (emitUnit largeThresholdSource).1 = (emitUnit zeroThresholdSource).1 ∧
    (emitUnit largeThresholdSource).2.1 = (emitUnit zeroThresholdSource).2.1 := by
  simp only [emitUnit, dite_eq_left (show equationValid largeThresholdSource from rfl),
    dite_eq_left (show equationValid zeroThresholdSource from rfl)]
  exact ⟨rfl, rfl⟩

-- The certified numeric emitter reads the shared path in opposite directions on two collars.
example :
    ((recordsOfLength (rawValidCycle ⟨repeatedSource.1, sparseColumns repeatedSource rfl⟩
        repeatedSource.2.2.1 repeatedSource.2.2.2) 2).drop 215).take 4 =
      [[6, 171], [54, 172], [53, 173], [52, 174]] ∧
    ((recordsOfLength (rawValidCycle ⟨repeatedSource.1, sparseColumns repeatedSource rfl⟩
        repeatedSource.2.2.1 repeatedSource.2.2.2) 2).drop 363).take 5 =
      [[4, 212], [52, 213], [53, 214], [54, 215], [6, 216]] := by
  have h := repeatedSource_reversed_perimeters
  rw [emit_valid repeatedSource rfl] at h
  rw [rawValidCycle_eq_wireRecords]
  exact h

example : ComputableInPolyTime emitUnit encEq encCycle := unit_poly

example : NPHard encCycle cycleYes := unit_hard

end TDA.Simplicial.Localization
