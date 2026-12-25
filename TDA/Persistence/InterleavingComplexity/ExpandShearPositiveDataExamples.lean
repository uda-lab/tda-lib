import TDA.Persistence.InterleavingComplexity.ExpandShearDataExamples
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput
open scoped Matrix

def shearExamplePositiveShiftFamily : Family 2 3 := fun i t d =>
  shearExampleFamily i t d + 1

def shearExamplePositiveShiftCertificate :
    Cert (presentation shearExampleFamily) (presentation shearExamplePositiveShiftFamily) where
  A := shearExampleGeneratorLift
  B := shearExampleGeneratorLift
  U := shearExampleRelationLift
  V := shearExampleRelationLift
  H := shearExampleCompositeWitness
  K := shearExampleCompositeWitness

end TDA.Persistence.InterleavingComplexity.Examples
