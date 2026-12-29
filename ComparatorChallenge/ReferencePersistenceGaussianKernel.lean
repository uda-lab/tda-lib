import ComparatorChallenge.ReferencePersistenceAdditiveFeatures

namespace TDA.Persistence.GaussianKernel

open MeasureTheory Set

-- Fixed data and construction, the normalized one-dimensional Gaussian of variance σ².
noncomputable def density1D (σ u x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal u ⟨σ ^ 2, sq_nonneg σ⟩ x

-- Analytic proof, “The one-dimensional density has maximum 1/(σ sqrt(2π)).”
noncomputable def peak (σ : ℝ) : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹

-- Every-matching estimate, “Write cσ = sqrt(2/π)/σ”.
noncomputable def translationConstant (σ : ℝ) : ℝ := Real.sqrt (2 / Real.pi) / σ

-- Fixed data and construction, gσ,u is the product of the two one-dimensional densities.
noncomputable def density2D (σ : ℝ) (u z : ℝ × ℝ) : ℝ :=
  density1D σ u.1 z.1 * density1D σ u.2 z.2

end TDA.Persistence.GaussianKernel
