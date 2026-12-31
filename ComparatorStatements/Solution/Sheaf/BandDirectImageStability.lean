import TDA.Sheaf.BandDirectImageStability

open CategoryTheory DerivedCategory
open _root_.TDA.Sheaf _root_.TDA.Sheaf.BandConvolution
open scoped ENNReal

namespace ComparatorStatement.TDA.Sheaf.BandConvolution

variable (k : Type) [Ring k]

variable {X : TopCat.{0}} [HasDerivedCategory (TopologicalSheaf (ModuleCat k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) realLine)]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (D a))]

variable [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Set.Icc u v)))]

theorem distance_directImage_le (f g : X ⟶ realLine)
    (F : Plus (TopologicalSheaf (ModuleCat k) X)) :
    distance ((pushforwardPlus k f).obj F) ((pushforwardPlus k g).obj F) ≤
      ⨆ x : X, edist (f x) (g x) := by
  exact _root_.TDA.Sheaf.BandConvolution.distance_directImage_le k f g F

end ComparatorStatement.TDA.Sheaf.BandConvolution
