import TDA.Persistence.InterleavingComplexity.ExpandShearPositiveFitsExamples
import TDA.Persistence.InterleavingComplexity.ExpandShearPositiveEquationsExamples
import TDA.Persistence.InterleavingComplexity.Equivalence
import TDA.Persistence.CoordinateInterleaving

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

private theorem shearExamplePositiveShiftPair : MatrixPair 1 shearExampleFamily
    shearExamplePositiveShiftFamily := by
  refine ⟨shearExampleBinary, shearExampleBinary, ?_, ?_, ?_, ?_⟩
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp [shearExamplePositiveShiftFamily, shearExampleFamily, realBirth, translation]
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    simp only [realBirth, translation_apply, shearExamplePositiveShiftFamily]
    rw [show shearExampleFamily j t d = shearExampleFamily i t d from rfl]
    push_cast
    linarith
  · decide
  · decide

private theorem shearExamplePositiveShiftCertValid :
    ValidAt 1 (presentation shearExampleFamily)
      (presentation shearExamplePositiveShiftFamily) shearExamplePositiveShiftCertificate := by
  exact ValidAt.intro shearExamplePositiveGeneratorLiftAFits
    shearExamplePositiveGeneratorLiftBFits shearExamplePositiveRelationLiftUFits
    shearExamplePositiveRelationLiftVFits shearExamplePositiveCompositeWitnessHFits
    shearExamplePositiveCompositeWitnessKFits shearExamplePositive_A_mul_D
    shearExamplePositive_B_mul_D shearExamplePositive_B_mul_A_add_one
    shearExamplePositive_A_mul_B_add_one

example : shearExamplePositiveShiftCertificate.A * D (presentation shearExampleFamily) =
    D (presentation shearExamplePositiveShiftFamily) *
      shearExamplePositiveShiftCertificate.U :=
  shearExamplePositiveShiftCertValid.A_mul_D

example : shearExamplePositiveShiftCertificate.B *
      D (presentation shearExamplePositiveShiftFamily) =
    D (presentation shearExampleFamily) * shearExamplePositiveShiftCertificate.V :=
  shearExamplePositiveShiftCertValid.B_mul_D

example : shearExamplePositiveShiftCertificate.B * shearExamplePositiveShiftCertificate.A + 1 =
    D (presentation shearExampleFamily) * shearExamplePositiveShiftCertificate.H :=
  shearExamplePositiveShiftCertValid.B_mul_A_add_one

example : shearExamplePositiveShiftCertificate.A * shearExamplePositiveShiftCertificate.B + 1 =
    D (presentation shearExamplePositiveShiftFamily) * shearExamplePositiveShiftCertificate.K :=
  shearExamplePositiveShiftCertValid.A_mul_B_add_one

example : Nonempty (CoordinateInterleaving 1 (presentation shearExampleFamily).presentedModule
    (presentation shearExamplePositiveShiftFamily).presentedModule) :=
  expand 1 (by norm_num) shearExamplePositiveShiftPair

example : Nonempty (CoordinateInterleaving 1 (presentation shearExampleFamily).presentedModule
    (presentation shearExamplePositiveShiftFamily).presentedModule) :=
  (cert_iff 1 (presentation shearExampleFamily)
    (presentation shearExamplePositiveShiftFamily)).mp
    ⟨shearExamplePositiveShiftCertificate, shearExamplePositiveShiftCertValid⟩

end TDA.Persistence.InterleavingComplexity.Examples
