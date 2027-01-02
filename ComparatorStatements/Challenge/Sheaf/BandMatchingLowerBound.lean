import TDA.Sheaf.BandMatchingLowerBound

universe u_1 u_2 u_3 u_4 u_5

namespace ComparatorStatement.TDA.Sheaf.BandConvolution

open _root_.TDA.Sheaf
open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite TopologicalSpace
open _root_.TDA.Persistence _root_.TDA.Persistence.FiniteMatchingRank _root_.TDA.Sheaf.AlternatingDiagram
open _root_.TDA.Sheaf.RealConstructible _root_.TDA.Sheaf.RealStratification _root_.TDA.Sheaf.BandConvolution
open scoped ENNReal BigOperators

variable {k : Type} [Field k]
variable [HasDerivedCategory (TopologicalSheaf (ModuleCat k) realLine)]
variable [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (D r))]
variable [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (Z a b))]
variable [HasDerivedCategory (TopologicalSheaf (ModuleCat k) pt)]
variable [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Set.Icc u v)))]
variable {I J : Type} [Fintype I] [Fintype J]
variable {mi : I → ℕ} {nj : J → ℕ}
variable {pi : (i : I) → Fin (mi i) → ℝ} {qj : (j : J) → Fin (nj j) → ℝ}
variable (hpi : ∀ i, StrictMono (pi i)) (hqj : ∀ j, StrictMono (qj j))
variable {X : (i : I) → GradedInterval (mi i)} {Y : (j : J) → GradedInterval (nj j)}

theorem distance_eq_matchingDistance_of_iso
    {K L : DerivedCategory.Plus (TopologicalSheaf (ModuleCat k) realLine)}
    (e : K ≅ ⨁ (fun i => GradedInterval.obj k (hpi i) (X i)))
    (f : L ≅ ⨁ (fun j => GradedInterval.obj k (hqj j) (Y j))) :
    distance K L =
      matchingDistance (fun i => GradedInterval.obj k (hpi i) (X i))
        (fun j => GradedInterval.obj k (hqj j) (Y j)) := by
  sorry

end ComparatorStatement.TDA.Sheaf.BandConvolution
