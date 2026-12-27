import TDA.Persistence.RationalSlicePolynomialBits

set_option autoImplicit false

namespace TDA.Persistence.CountedPathBitsClientExamples

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalSliceMatching

private def heightLeftRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 1
  coefficients := fun _ _ => 1

private def heightRightRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 1
  relationGrade := fun _ _ => 2
  coefficients := fun _ _ => 1

private def heightRaw : RawInput := ⟨heightLeftRaw, heightRightRaw⟩

private theorem heightRaw_gradeBound :
    (∀ j c, rationalHeight (heightRaw.left.generatorGrade j c) ≤ 2) ∧
      (∀ i c, rationalHeight (heightRaw.left.relationGrade i c) ≤ 2) ∧
        (∀ j c, rationalHeight (heightRaw.right.generatorGrade j c) ≤ 2) ∧
          ∀ i c, rationalHeight (heightRaw.right.relationGrade i c) ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j c
    change rationalHeight (0 : ℚ) ≤ 2
    norm_num [rationalHeight]
  · intro i c
    change rationalHeight (1 : ℚ) ≤ 2
    norm_num [rationalHeight]
  · intro j c
    change rationalHeight (1 : ℚ) ≤ 2
    norm_num [rationalHeight]
  · intro i c
    change rationalHeight (2 : ℚ) ≤ 2
    norm_num [rationalHeight]

private theorem rawForm_path_heightBound :
    ∃ f ∈ polynomialRawForms (encode heightRaw),
      polynomialRationalOnPath (encode heightRaw) f.const ∧
        Nat.log2 f.const.num.natAbs ≤ 1542 * (Nat.log2 2 + 1) ∧
        Nat.log2 f.const.den ≤ 1542 * (Nat.log2 2 + 1) := by
  let forms := polynomialRawForms (encode heightRaw)
  have hpos : 0 < forms.length := by
    rw [show forms = polynomialRawForms (encode heightRaw) from rfl,
      polynomialRawForms_length]
    omega
  have hne : forms ≠ [] := List.length_pos_iff_ne_nil.mp hpos
  cases hforms : forms with
  | nil => exact (hne hforms).elim
  | cons f fs =>
      have hf : f ∈ polynomialRawForms (encode heightRaw) := by
        change f ∈ forms
        rw [hforms]
        simp
      rcases polynomialRationalOnPath_covers_rawForm (encode heightRaw) f hf with
        ⟨_, _, hpath⟩
      have hstored : storedGradeHeightBound (encode heightRaw) 2 :=
        (storedGradeHeightBound_encode_iff heightRaw 2).mpr heightRaw_gradeBound
      have hbits := polynomialPath_num_den_log2_le (encode heightRaw) 2 (by norm_num)
        hstored f.const hpath
      exact ⟨f, hf, hpath, hbits.1, hbits.2⟩

end TDA.Persistence.CountedPathBitsClientExamples
