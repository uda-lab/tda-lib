import Init.Core
import Init.Data.Nat.Basic
import Init.Data.Zero
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Order.Basic
import Mathlib.Order.Defs.Lattice
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.UniformSpace.Defs
import TDA.Sheaf.LocallyClosedConstantMaps
import TDA.Sheaf.RealConstructibleExamples
import TDA.Sheaf.RealIntervalConstant
import TDA.Sheaf.RealIntervalConstantMaps
import TDA.Sheaf.RealIntervalSets
import TDA.Sheaf.RealIntervalSetsExamples
import TDA.Sheaf.RealLine
import TDA.Sheaf.RealStratificationExamples

/-!
# Naturality fixtures at a single breakpoint

The closed left ray restricts to its endpoint. The open left ray extends by zero into
the closed left ray.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open TDA.Sheaf.RealConstructible TDA.Sheaf.RealStratification
  TDA.Sheaf.RealIntervalSetsExamples TDA.Sheaf.RealStratificationExamples
  TDA.Sheaf.RealConstructibleExamples

namespace TDA.Sheaf.RealIntervalConstantMapsExamples

private theorem point_subset : intervalSet p₁ pointSegment ⊆ intervalSet p₁ segLeft := by
  rw [intervalSet_pointSegment, intervalSet_segLeft, Set.singleton_subset_iff]
  exact Set.mem_Iic.2 (le_rfl : (0 : ℝ) ≤ 0)

private theorem point_closed :
    IsClosed ((Subtype.val : intervalSet p₁ segLeft → ℝ) ⁻¹' intervalSet p₁ pointSegment) := by
  rw [intervalSet_pointSegment]
  exact isClosed_singleton.preimage continuous_subtype_val

private theorem left_subset : intervalSet p₁ leftCell ⊆ intervalSet p₁ segLeft := by
  rw [intervalSet_leftCell, intervalSet_segLeft]
  exact fun _ hx => Set.mem_Iic.2 (Set.mem_Iio.1 hx).le

private theorem left_open :
    IsOpen ((Subtype.val : intervalSet p₁ segLeft → ℝ) ⁻¹' intervalSet p₁ leftCell) := by
  rw [intervalSet_leftCell]
  exact isOpen_Iio.preimage continuous_subtype_val

example :
    (extension ℚ p₁_strictMono).map
        (intervalDiagramRestrict ℚ p₁_strictMono point_subset point_closed) ≫
      (extensionIntervalIsoLocallyClosedConstant ℚ p₁_strictMono pointSegment).hom =
    (extensionIntervalIsoLocallyClosedConstant ℚ p₁_strictMono segLeft).hom ≫
      locallyClosedConstantRestrict ℚ (isLocallyClosed_intervalSet p₁_strictMono pointSegment)
        (isLocallyClosed_intervalSet p₁_strictMono segLeft) point_subset point_closed :=
  extensionIntervalIsoLocallyClosedConstant_restrict ℚ p₁_strictMono point_subset point_closed

example :
    (extension ℚ p₁_strictMono).map
        (intervalDiagramExtend ℚ p₁_strictMono left_subset left_open) ≫
      (extensionIntervalIsoLocallyClosedConstant ℚ p₁_strictMono segLeft).hom =
    (extensionIntervalIsoLocallyClosedConstant ℚ p₁_strictMono leftCell).hom ≫
      locallyClosedConstantExtend ℚ (isLocallyClosed_intervalSet p₁_strictMono leftCell)
        (isLocallyClosed_intervalSet p₁_strictMono segLeft) left_subset left_open :=
  extensionIntervalIsoLocallyClosedConstant_extend ℚ p₁_strictMono left_subset left_open

private abbrev small : Set realLine := Set.Icc 0 1
private abbrev large : Set realLine := Set.Icc 0 2
private abbrev window : Opens realLine := ⟨Set.Ioo (-1) 3, isOpen_Ioo⟩

private theorem small_le_large : small ⊆ large :=
  Set.Icc_subset_Icc le_rfl (by norm_num)

/-- Restricting from `[0,2]` to `[0,1]` is invertible on `(-1,3)`. -/
example : IsIso ((locallyClosedConstantRestrict ℚ
    (A := small) (B := large) isClosed_Icc.isLocallyClosed isClosed_Icc.isLocallyClosed
    small_le_large (isClosed_Icc.preimage continuous_subtype_val)).hom.app (op window)) :=
  isIso_locallyClosedConstantRestrict_app_of_closed ℚ isClosed_Icc isClosed_Icc small_le_large
    Set.ordConnected_Icc Set.ordConnected_Icc window Set.ordConnected_Ioo
    ⟨1, by norm_num [small, window, Set.mem_Icc, Set.mem_Ioo]⟩

end TDA.Sheaf.RealIntervalConstantMapsExamples
