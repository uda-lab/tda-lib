import TDA.Sheaf.BandIntervalRawExt
import TDA.Sheaf.RealIntervalSectionsExamples

/-!
# Raw interval extension fixtures

A point admits a first extension into the line and has no first self-extension.
At the open-interval threshold the augmentation from the shifted midpoint is nonzero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open TDA.Persistence TDA.Sheaf.AlternatingDiagram TDA.Sheaf.RealConstructible
open TDA.Sheaf.RealStratification TDA.Sheaf.RealIntervalSectionsExamples
open TDA.Sheaf.RealIntervalSetsExamples
open TDA.Sheaf.ClientExamples (q2 q2_strictMono)

namespace TDA.Sheaf.BandConvolution.Examples

attribute [local instance] hasExt_sheaf_realLine HasDerivedCategory.standard

private def grid : Fin 1 → ℝ := fun _ => 0
private theorem grid_strictMono : StrictMono grid := by
  intro i j hij
  fin_cases i
  fin_cases j
  omega

private def point : FiniteInterval 3 := ⟨1, 2, by decide, by decide⟩
private def line : FiniteInterval 3 := ⟨0, 3, by decide, by decide⟩

private def pointEndpoints : IntervalEndpoints := .icc 0 0 le_rfl

private theorem point_support : intervalSet grid point = pointEndpoints.support :=
  intervalSet_eq_Icc grid_strictMono (i := 0) (j := 0) rfl rfl

private theorem line_support : intervalSet grid line = IntervalEndpoints.univ.support :=
  intervalSet_eq_univ grid_strictMono rfl rfl

local notation "Sh[" J "]" =>
  Functor.obj (TopologicalSheaf.asTarget (extension ℚ grid_strictMono)) (interval (orient 1) J)

example : Module.finrank ℚ (Ext Sh[point] Sh[line] 1) = 1 := by
  have h := finrank_intervalExtOne_add_card ℚ grid_strictMono point line
  have hv : Fintype.card (intervalCommonVertices (m := 1) point line) = 1 := by decide
  have ha : Fintype.card (intervalExtArrows (m := 1) point line) = 2 := by decide
  have hh := pointEndpoints.finrank_intervalSheaf_hom (k := ℚ) .univ grid_strictMono
    grid_strictMono point_support line_support
  have hn : ¬ pointEndpoints.homAllowed .univ := fun h => h.2.1
  rw [ite_eq_right hn] at hh
  omega

example : Module.finrank ℚ (Ext Sh[point] Sh[point] 1) = 0 := by
  have h := finrank_intervalExtOne_add_card ℚ grid_strictMono point point
  have hv : Fintype.card (intervalCommonVertices (m := 1) point point) = 1 := by decide
  have ha : Fintype.card (intervalExtArrows (m := 1) point point) = 0 := by decide
  have hh := pointEndpoints.finrank_intervalSheaf_hom (k := ℚ) pointEndpoints
    grid_strictMono grid_strictMono point_support point_support
  have hy : pointEndpoints.homAllowed pointEndpoints :=
    ⟨⟨0, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, le_rfl, le_rfl⟩
  rw [ite_eq_left hy] at hh
  omega

local notation "P" => sortedBreakpoints (bandBreakpoints q2 (1 / 2))
local notation "F" =>
  Functor.obj (TopologicalSheaf.asTarget (extension ℚ q2_strictMono)) (interval (orient 2) Joo)
local notation "G[" K "]" =>
  Functor.obj (TopologicalSheaf.asTarget
    (extension ℚ (strictMono_sortedBreakpoints (bandBreakpoints q2 (1 / 2)))))
    (interval _ K)

example : ∃ K, intervalSet P K = {1 / 2} ∧ ∃ ξ : Ext G[K] F 1, ξ ≠ 0 := by
  obtain ⟨K, hK, _, ξ, hξ, _⟩ := exists_ext_one_aug_interval_Ioo_threshold (k := ℚ)
    q2_strictMono Joo (ε := 1 / 2) (by norm_num) zero_lt_one (by norm_num) intervalSet_q2_Joo
  exact ⟨K, by simpa using hK, ξ, hξ⟩

end TDA.Sheaf.BandConvolution.Examples
