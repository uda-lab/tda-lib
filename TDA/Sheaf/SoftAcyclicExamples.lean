import TDA.Sheaf.SoftAcyclic

/-! # Softness and vanishing fixtures on the closed unit interval -/

noncomputable section

open CategoryTheory Limits Topology

namespace TDA.Sheaf.SoftAcyclicExamples

attribute [local instance] HasDerivedCategory.standard

/-- A flasque rational sheaf on the real line restricts to a soft sheaf on the closed unit
interval. -/
theorem isSoft_pullback_unitInterval (F : TopologicalSheaf (ModuleCat.{0} ℚ) (TopCat.of ℝ))
    [TopCat.Sheaf.IsFlasque F] :
    IsSoft ((TopologicalSheaf.pullback (ModuleCat.{0} ℚ)
      (subspaceInclusion (X := TopCat.of ℝ) (Set.Icc 0 1))).obj F) :=
  isSoft_pullback_of_isFlasque _ (𝟙 (TopCat.of ℝ)) IsInducing.subtypeVal F

/-- The restriction of a flasque rational sheaf to the closed unit interval has zero first
cohomology. -/
theorem isZero_H1_pullback_unitInterval (F : TopologicalSheaf (ModuleCat.{0} ℚ) (TopCat.of ℝ))
    [TopCat.Sheaf.IsFlasque F] :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ 1).obj
      ((pushforwardPlus ℚ (toPt (TopCat.of (Set.Icc (0 : ℝ) 1)))).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((TopologicalSheaf.pullback (ModuleCat.{0} ℚ)
            (subspaceInclusion (X := TopCat.of ℝ) (Set.Icc 0 1))).obj F)))) := by
  let : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isZero_H_of_isSoft _ (isSoft_pullback_unitInterval F) (by decide)

end TDA.Sheaf.SoftAcyclicExamples
