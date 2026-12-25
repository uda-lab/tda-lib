import TDA.Sheaf.ClosedBoxConvolution

/-! # Closed-box convolution in three dimensions -/

open CategoryTheory TDA.Sheaf.NormedBand TDA.Sheaf.ClosedBoxConvolution
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxConvolutionExamples

/-- A displacement attaining the radius in its second coordinate belongs to the band. -/
example : ((0 : Fin 3 → ℝ), ![1, -2, 0]) ∈ band (Fin 3 → ℝ) 2 := by
  apply (mem_band_iff_sub_mem_box 3 2 _ _).2
  rw [sub_zero]
  constructor <;> intro i <;> fin_cases i <;> norm_num

attribute [local instance] HasDerivedCategory.standard

/-- The convolution isomorphism on an arbitrary bounded-below input in dimension three. -/
noncomputable example (k : Type) [Field k] (r : ℝ≥0)
    (F : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space (Fin 3 → ℝ)))) :
    (T k (Fin 3 → ℝ) r).obj F ≅ (convolution 3 k r).obj F :=
  (bandIsoConvolution 3 k r).app F

end TDA.Sheaf.ClosedBoxConvolutionExamples
