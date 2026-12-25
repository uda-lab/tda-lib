import TDA.Persistence.InterleavingComplexity.ExpandShearDataExamples

set_option autoImplicit false
set_option linter.defProp false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput
open scoped Matrix

def shearExample_A_mul_D :
    shearExampleCertificate.A * D (presentation shearExampleFamily) =
      D (presentation shearExampleFamily) * shearExampleCertificate.U := by
  decide

def shearExample_B_mul_D :
    shearExampleCertificate.B * D (presentation shearExampleFamily) =
      D (presentation shearExampleFamily) * shearExampleCertificate.V := by
  decide

def shearExample_B_mul_A_add_one :
    shearExampleCertificate.B * shearExampleCertificate.A + 1 =
      D (presentation shearExampleFamily) * shearExampleCertificate.H := by
  decide

def shearExample_A_mul_B_add_one :
    shearExampleCertificate.A * shearExampleCertificate.B + 1 =
      D (presentation shearExampleFamily) * shearExampleCertificate.K := by
  decide

end TDA.Persistence.InterleavingComplexity.Examples
