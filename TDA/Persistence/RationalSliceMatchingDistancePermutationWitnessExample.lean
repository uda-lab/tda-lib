import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceMatchingDistanceCorrectness

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalBottleneck

private def permutationLeftRows : RationalDiagram :=
  chartDiagram permutationRowsSwapped.raw (1 / 2, 0)

private def permutationRightBase : RationalDiagram :=
  chartDiagram permutationRawPresentation (1 / 2, 0)

private def permutationLeftBase : RationalDiagram :=
  chartDiagram permutationRawPresentation (1 / 2, 0)

private def permutationRightColumns : RationalDiagram :=
  chartDiagram permutationColumnsSwapped.raw (1 / 2, 0)

private theorem permutation_witnesses_kernel :
    let rows := RationalBottleneck.run permutationLeftRows permutationRightBase
    let columns := RationalBottleneck.run permutationLeftBase permutationRightColumns
    rows.matching.isSome ∧ columns.matching.isSome ∧
      RationalBottleneck.exactBottleneck permutationLeftRows permutationRightBase =
        RationalBottleneck.exactBottleneck permutationLeftBase permutationRightColumns := by
  decide +kernel

private theorem permutation_witnesses_same_cost :
    ∃ a b,
      (RationalBottleneck.run permutationLeftRows permutationRightBase).matching = some a ∧
      (RationalBottleneck.run permutationLeftBase permutationRightColumns).matching = some b ∧
      a.toMatching.cost
          (fun i => rationalFiniteAt
            (commonDenominator permutationLeftRows permutationRightBase)
            permutationLeftRows i)
          (fun j => rationalFiniteAt
            (commonDenominator permutationLeftRows permutationRightBase)
            permutationRightBase j)
          (rationalEssentialAt
            (commonDenominator permutationLeftRows permutationRightBase) permutationLeftRows)
          (rationalEssentialAt
            (commonDenominator permutationLeftRows permutationRightBase) permutationRightBase) =
        b.toMatching.cost
          (fun i => rationalFiniteAt
            (commonDenominator permutationLeftBase permutationRightColumns)
            permutationLeftBase i)
          (fun j => rationalFiniteAt
            (commonDenominator permutationLeftBase permutationRightColumns)
            permutationRightColumns j)
          (rationalEssentialAt
            (commonDenominator permutationLeftBase permutationRightColumns)
            permutationLeftBase)
          (rationalEssentialAt
            (commonDenominator permutationLeftBase permutationRightColumns)
            permutationRightColumns) := by
  have hkernel := permutation_witnesses_kernel
  have hrows : (RationalBottleneck.run permutationLeftRows permutationRightBase).matching.isSome :=
    hkernel.1
  have hcolumns :
      (RationalBottleneck.run permutationLeftBase permutationRightColumns).matching.isSome :=
    hkernel.2.1
  obtain ⟨a, ha⟩ : ∃ a,
      (RationalBottleneck.run permutationLeftRows permutationRightBase).matching = some a := by
    cases hm : (RationalBottleneck.run permutationLeftRows permutationRightBase).matching with
    | none => simp [hm] at hrows
    | some a => exact ⟨a, by simpa using hm⟩
  obtain ⟨b, hb⟩ : ∃ b,
      (RationalBottleneck.run permutationLeftBase permutationRightColumns).matching = some b := by
    cases hm : (RationalBottleneck.run permutationLeftBase permutationRightColumns).matching with
    | none => simp [hm] at hcolumns
    | some b => exact ⟨b, by simpa using hm⟩
  refine ⟨a, b, ha, hb, ?_⟩
  calc
    _ = RationalBottleneck.embedValue
        (RationalBottleneck.exactBottleneck permutationLeftRows permutationRightBase) :=
      RationalBottleneck.run_witness_cost permutationLeftRows permutationRightBase a ha
    _ = RationalBottleneck.embedValue
        (RationalBottleneck.exactBottleneck permutationLeftBase permutationRightColumns) := by
      rw [hkernel.2.2]
    _ = _ :=
      (RationalBottleneck.run_witness_cost permutationLeftBase permutationRightColumns b hb).symm

example : ∃ a b,
    (RationalBottleneck.run permutationLeftRows permutationRightBase).matching = some a ∧
      (RationalBottleneck.run permutationLeftBase permutationRightColumns).matching = some b ∧
      a.toMatching.cost
          (fun i => rationalFiniteAt
            (commonDenominator permutationLeftRows permutationRightBase)
            permutationLeftRows i)
          (fun j => rationalFiniteAt
            (commonDenominator permutationLeftRows permutationRightBase)
            permutationRightBase j)
          (rationalEssentialAt
            (commonDenominator permutationLeftRows permutationRightBase) permutationLeftRows)
          (rationalEssentialAt
            (commonDenominator permutationLeftRows permutationRightBase) permutationRightBase) =
        b.toMatching.cost
          (fun i => rationalFiniteAt
            (commonDenominator permutationLeftBase permutationRightColumns)
            permutationLeftBase i)
          (fun j => rationalFiniteAt
            (commonDenominator permutationLeftBase permutationRightColumns)
            permutationRightColumns j)
          (rationalEssentialAt
            (commonDenominator permutationLeftBase permutationRightColumns)
            permutationLeftBase)
          (rationalEssentialAt
            (commonDenominator permutationLeftBase permutationRightColumns)
            permutationRightColumns) :=
  permutation_witnesses_same_cost

end TDA.Persistence.RationalSliceMatching
