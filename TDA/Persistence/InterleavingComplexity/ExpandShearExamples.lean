import TDA.Persistence.InterleavingComplexity.ExpandShearGeneratorFitsExamples
import TDA.Persistence.InterleavingComplexity.ExpandShearRelationFitsExamples
import TDA.Persistence.InterleavingComplexity.ExpandShearCompositeFitsExamples
import TDA.Persistence.InterleavingComplexity.ExpandShearEquationsExamples
import TDA.Persistence.InterleavingComplexity.Equivalence
import TDA.Persistence.CoordinateInterleaving

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

private theorem shearExampleCertValid :
    ValidAt 0 (presentation shearExampleFamily) (presentation shearExampleFamily)
      shearExampleCertificate := by
  exact ValidAt.intro shearExampleGeneratorLiftFits shearExampleGeneratorLiftFits
    shearExampleRelationLiftFits shearExampleRelationLiftFits
    shearExampleCompositeWitnessFits shearExampleCompositeWitnessFits
    shearExample_A_mul_D shearExample_B_mul_D shearExample_B_mul_A_add_one
    shearExample_A_mul_B_add_one

example : shearExampleCertificate.A * D (presentation shearExampleFamily) =
    D (presentation shearExampleFamily) * shearExampleCertificate.U :=
  shearExampleCertValid.A_mul_D

example : shearExampleCertificate.B * D (presentation shearExampleFamily) =
    D (presentation shearExampleFamily) * shearExampleCertificate.V :=
  shearExampleCertValid.B_mul_D

example : shearExampleCertificate.B * shearExampleCertificate.A + 1 =
    D (presentation shearExampleFamily) * shearExampleCertificate.H :=
  shearExampleCertValid.B_mul_A_add_one

example : shearExampleCertificate.A * shearExampleCertificate.B + 1 =
    D (presentation shearExampleFamily) * shearExampleCertificate.K :=
  shearExampleCertValid.A_mul_B_add_one

private theorem shearExamplePair : MatrixPair 0 shearExampleFamily shearExampleFamily := by
  refine ⟨shearExampleBinary, shearExampleBinary, ?_, ?_, ?_, ?_⟩
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp [shearExampleFamily, realBirth, CoordinateShift.translation]
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp [shearExampleFamily, realBirth, CoordinateShift.translation]
  · decide
  · decide

example : Nonempty (CoordinateInterleaving 0 (presentation shearExampleFamily).presentedModule
    (presentation shearExampleFamily).presentedModule) :=
  expand 0 (by norm_num) shearExamplePair

example : Nonempty (CoordinateInterleaving 0 (presentation shearExampleFamily).presentedModule
    (presentation shearExampleFamily).presentedModule) :=
  (cert_iff 0 (presentation shearExampleFamily) (presentation shearExampleFamily)).mp
    ⟨shearExampleCertificate, shearExampleCertValid⟩

end TDA.Persistence.InterleavingComplexity.Examples
