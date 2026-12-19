import TDA.Persistence.Reduction.CountedReductionCorrectness
import TDA.Persistence.Reduction.CountedReductionExamples
import TDA.Persistence.Reduction.CountedReductionEdgeExamples

set_option autoImplicit false

namespace TDA.Persistence.Reduction.Counted.Examples

open TDA.Persistence.Reduction.Counted
open TDA.Persistence.Morse.ReducerDiagram

example : readColumns expectedTwoCancellation =
    reduced (readColumns twoCancellationMatrix) := by
  calc
    readColumns expectedTwoCancellation =
        readColumns (countedReduceColumns twoCancellationMatrix).1 :=
      congrArg readColumns twoCancellationFixture_evaluates.1.symm
    _ = reduced (readColumns twoCancellationMatrix) :=
      countedReduceColumns_read_eq_reduced (readColumns twoCancellationMatrix)

example : readColumns zeroColumnMatrix = reduced (readColumns zeroColumnMatrix) := by
  calc
    readColumns zeroColumnMatrix = readColumns (countedReduceColumns zeroColumnMatrix).1 :=
      congrArg readColumns edgeFixtures_evaluate.1.1.symm
    _ = reduced (readColumns zeroColumnMatrix) :=
      countedReduceColumns_read_eq_reduced (readColumns zeroColumnMatrix)

example : readColumns zeroDimensionalMatrix =
    reduced (readColumns zeroDimensionalMatrix) := by
  calc
    readColumns zeroDimensionalMatrix =
        readColumns (countedReduceColumns zeroDimensionalMatrix).1 :=
      congrArg readColumns edgeFixtures_evaluate.2.1.symm
    _ = reduced (readColumns zeroDimensionalMatrix) :=
      countedReduceColumns_read_eq_reduced (readColumns zeroDimensionalMatrix)

example : (countedPivotData twoCancellationMatrix).1 =
    (pivotPairs (readColumns twoCancellationMatrix),
      essentialIndices (readColumns twoCancellationMatrix)) :=
  countedPivotData_eq_reference twoCancellationMatrix

example : (countedPivotData zeroColumnMatrix).1 =
    (pivotPairs (readColumns zeroColumnMatrix),
      essentialIndices (readColumns zeroColumnMatrix)) :=
  countedPivotData_eq_reference zeroColumnMatrix

example : (countedPivotData zeroDimensionalMatrix).1 =
    (pivotPairs (readColumns zeroDimensionalMatrix),
      essentialIndices (readColumns zeroDimensionalMatrix)) :=
  countedPivotData_eq_reference zeroDimensionalMatrix

end TDA.Persistence.Reduction.Counted.Examples
