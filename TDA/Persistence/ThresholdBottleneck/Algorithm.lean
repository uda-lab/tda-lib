import TDA.Persistence.ThresholdMatching.TreeGrowth
import TDA.Persistence.ThresholdMatching.EssentialBackend

/-!
# Counted rational bottleneck algorithm

The finite stage uses counted threshold-free tree growth. The essential stage sorts birth
lists by insertion sort and compares the sorted lists directly over `ℚ`. The combined
counter includes both stage counters and the length scans, equality test and maximum
comparison used by this wrapper. An array access counts as one operation in the compiled
code model. This is a model assumption, not a claim about kernel reduction or wall time.
Each read of `rationalFiniteCostTable D E`, which indexes the filtered off-diagonal bar lists
and performs rational operations, counts as one table access.
`RationalSliceMatching.polynomialThresholdBottleneckCounted` instead builds array copies of the
off-diagonal bar lists once and charges the array reads and rational operations of every cost
read.
-/

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

open TDA.Persistence.RationalBottleneck

/-- Finite and essential values returned by the rational threshold bottleneck. -/
structure ThresholdBottleneckResult (D E : RationalDiagram) where
  finite : TreeGrowthResult D.offDiagonalBars.length E.offDiagonalBars.length ℚ
  essentialValue : ℚ
  value : WithTop ℚ

/-- Run the finite matcher and sorted essential-birth rule, returning their combined counter. -/
def thresholdBottleneckCounted (D E : RationalDiagram) :
    ThresholdBottleneckResult D E × ℕ :=
  let finiteRun := treeGrowthCounted (rationalFiniteCostTable D E) none
  let essentialRun := rationalEssentialBottleneckCounted D E
  let result : ThresholdBottleneckResult D E :=
    { finite := finiteRun.1
      essentialValue := essentialRun.1
      value := if _hlen : D.essentialBirths.length = E.essentialBirths.length then
        ((max finiteRun.1.value essentialRun.1 : ℚ) : WithTop ℚ)
      else ⊤ }
  (result, finiteRun.2 + essentialRun.2 +
    D.essentialBirths.length + E.essentialBirths.length + 3)

/-- Uncounted view of the rational bottleneck result, definitionally the counted result's
first projection. -/
def thresholdBottleneck (D E : RationalDiagram) : ThresholdBottleneckResult D E :=
  (thresholdBottleneckCounted D E).1

end TDA.Persistence.ThresholdMatching
