import TDA.Persistence
import TDA.Persistence.Reduction.FiniteInputExamples

namespace TDA.Persistence.Reduction.FiniteInput

example :
    basisTransition Examples.hollow 0 1 2 * basisTransition Examples.hollow 0 0 1 =
      basisTransition Examples.hollow 0 0 2 :=
  basisTransition_comp Examples.hollow 0 0 1 2 (by decide) (by decide)

end TDA.Persistence.Reduction.FiniteInput
