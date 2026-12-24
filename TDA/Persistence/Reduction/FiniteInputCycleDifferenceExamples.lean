import Init.Core
import Init.Data.Fin.Basic
import Init.Data.Fin.Package
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.NeZero
import Init.Data.Option.Basic
import Init.Data.Order.PackageFactories
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Init.SimpLemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import TDA.Persistence.Reduction.FiniteInput
import TDA.Persistence.Reduction.FiniteInputActiveBasis
import TDA.Persistence.Reduction.FiniteInputCycleCoordinates
import TDA.Persistence.Reduction.FiniteInputCycleFillingCorrectness
import TDA.Persistence.Reduction.FiniteInputExamples
import TDA.Persistence.Reduction.FiniteInputNormalCoordinates
import TDA.Persistence.Reduction.FiniteInputRepresentatives
import TDA.Persistence.Reduction.FiniteInputSublevelQuery
import TDA.Persistence.Reduction.FiniteInputVertexMapChains
import TDA.Persistence.Reduction.MatrixReduction
import TDA.Persistence.Reduction.Pivot
import TDA.Persistence.Reduction.Trace

/-! Fill differences of representatives of one class and reject differences across classes. -/

namespace TDA.Persistence.Reduction.FiniteInput.CycleDifferenceExamples

open TDA.Simplicial TDA.Filtration

private local instance : NeZero Examples.filled.length := ⟨by decide⟩

private def firstVertex : Fin Examples.filled.length → ZMod 2 := chainVector [0]
private def secondVertex : Fin Examples.filled.length → ZMod 2 := chainVector [1]

private theorem firstAdmitted : CycleInput Examples.filled 0 0 firstVertex := by decide +kernel
private theorem secondAdmitted : CycleInput Examples.filled 0 0 secondVertex := by decide +kernel

private theorem gradeOneCoordinates :
    runCycleCoordinates Examples.filled 0 1 firstVertex = some [1] ∧
      runCycleCoordinates Examples.filled 0 1 secondVertex = some [1] := by
  have hf := cycleInput_mono Examples.filled 0 0 1 (by decide) _ firstAdmitted
  have hs := cycleInput_mono Examples.filled 0 0 1 (by decide) _ secondAdmitted
  unfold runCycleCoordinates
  simp only [(validBool_iff Examples.filled).mpr Examples.filled_valid, hf, hs, ite_true]
  unfold normalCoordinateVector activeRepresentatives
    representedOccurrences pairedRepresentative essentialRepresentative pairedVector essentialVector
    essentialIndices pivotPairs reduced change trace
  rw [Examples.filled_boundary]
  decide +kernel

example :
    firstVertex ≠ secondVertex ∧
      ∃ (hf : CycleInput Examples.filled 0 1 firstVertex)
        (hs : CycleInput Examples.filled 0 1 secondVertex),
        vectorSublevelClass Examples.filled Examples.filled_valid 0 1 firstVertex hf =
          vectorSublevelClass Examples.filled Examples.filled_valid 0 1 secondVertex hs ∧
        vectorSublevelClass Examples.filled Examples.filled_valid 0 1 firstVertex hf ≠ 0 ∧
        ∃ B : Chain ((gradeFilter Examples.filled Examples.filled_valid).sublevel 1) (ZMod 2) 1,
          TDA.Simplicial.boundary ((gradeFilter Examples.filled Examples.filled_valid).sublevel 1)
              (ZMod 2) 0 B =
            (vectorSublevelCycle Examples.filled Examples.filled_valid 0 1 firstVertex hf).1 -
              (vectorSublevelCycle Examples.filled Examples.filled_valid 0 1 secondVertex hs).1 := by
  let xs := Examples.filled
  let h := Examples.filled_valid
  have hf : CycleInput xs 0 1 firstVertex := cycleInput_mono xs 0 0 1 (by decide) _ firstAdmitted
  have hs : CycleInput xs 0 1 secondVertex := cycleInput_mono xs 0 0 1 (by decide) _ secondAdmitted
  have hadmitted := cycleInput_sub xs h 0 1 firstVertex secondVertex hf hs
  obtain ⟨hFirst, hSecond⟩ := gradeOneCoordinates
  rw [runCycleCoordinates_coefficients xs h 0 1 firstVertex hf] at hFirst
  rw [runCycleCoordinates_coefficients xs h 0 1 secondVertex hs] at hSecond
  have hSame := List.ofFn_injective (Option.some.inj (hFirst.trans hSecond.symm))
  refine ⟨?_, hf, hs, (rawCycleCoordinates_eq_iff xs h 0 1 _ _ hf hs).mp hSame, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    change (1 : ZMod 2) = 0 at h0
    exact one_ne_zero h0
  · intro hzero
    rw [(rawCycleCoordinates_eq_zero_iff xs h 0 1 _ hf).mpr hzero] at hFirst
    have hMem : (1 : ZMod 2) ∈ List.ofFn (0 : BasisIndex xs 0 1 → ZMod 2) := by
      rw [Option.some.inj hFirst]
      simp
    obtain ⟨_, hi⟩ := List.mem_ofFn.mp hMem
    exact zero_ne_one hi
  · obtain ⟨b, hb⟩ := (runCycleFilling_sub_exists_iff xs h 0 1 _ _ hf hs).mpr hSame
    obtain ⟨_, _, B, _, hB⟩ := runCycleFilling_correct xs 0 1 _ b hb
    refine ⟨B, hB.trans ?_⟩
    apply sublevelChainVector_injective xs h 0 1
    change sublevelChainVector xs h 0 1 (vectorSublevelCycle xs h 0 1 _ hadmitted).1 = _
    rw [map_sub, sublevelChainVector_cycle, sublevelChainVector_cycle, sublevelChainVector_cycle]

example :
    ¬ ∃ b, runCycleFilling Examples.filled 0 0 (firstVertex - secondVertex) = some b := by
  rw [runCycleFilling_sub_exists_iff Examples.filled Examples.filled_valid 0 0 _ _
    firstAdmitted secondAdmitted]
  intro heq
  have hFirst := runCycleCoordinates_coefficients
    Examples.filled Examples.filled_valid 0 0 firstVertex firstAdmitted
  have hSecond := runCycleCoordinates_coefficients
    Examples.filled Examples.filled_valid 0 0 secondVertex secondAdmitted
  rw [heq, ← hSecond] at hFirst
  unfold runCycleCoordinates at hFirst
  simp only [(validBool_iff Examples.filled).mpr Examples.filled_valid,
    firstAdmitted, secondAdmitted, ite_true] at hFirst
  unfold normalCoordinateVector activeRepresentatives
    representedOccurrences pairedRepresentative essentialRepresentative pairedVector essentialVector
    essentialIndices pivotPairs reduced change trace at hFirst
  rw [Examples.filled_boundary] at hFirst
  exact (by decide +kernel : ¬ _) hFirst

end TDA.Persistence.Reduction.FiniteInput.CycleDifferenceExamples
