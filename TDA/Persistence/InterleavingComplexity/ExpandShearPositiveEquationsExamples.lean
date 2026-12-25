import TDA.Persistence.InterleavingComplexity.ExpandShearPositiveDataExamples
import TDA.Persistence.InterleavingComplexity.ExpandShearEquationsExamples

set_option autoImplicit false
set_option linter.defProp false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput
open scoped Matrix

def shearExamplePositive_A_mul_D :
    shearExamplePositiveShiftCertificate.A * D (presentation shearExampleFamily) =
      D (presentation shearExamplePositiveShiftFamily) *
        shearExamplePositiveShiftCertificate.U := by
  decide

def shearExamplePositive_B_mul_D :
    shearExamplePositiveShiftCertificate.B * D (presentation shearExamplePositiveShiftFamily) =
      D (presentation shearExampleFamily) * shearExamplePositiveShiftCertificate.V := by
  decide

def shearExamplePositive_B_mul_A_add_one :
    shearExamplePositiveShiftCertificate.B * shearExamplePositiveShiftCertificate.A + 1 =
      D (presentation shearExampleFamily) * shearExamplePositiveShiftCertificate.H := by
  decide

def shearExamplePositive_A_mul_B_add_one :
    shearExamplePositiveShiftCertificate.A * shearExamplePositiveShiftCertificate.B + 1 =
      D (presentation shearExamplePositiveShiftFamily) * shearExamplePositiveShiftCertificate.K := by
  decide

end TDA.Persistence.InterleavingComplexity.Examples
