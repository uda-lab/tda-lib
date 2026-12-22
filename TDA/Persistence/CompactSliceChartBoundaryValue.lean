import TDA.Persistence.CompactSliceChartBoundaryBarcode
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open scoped Classical ENNReal

private theorem boundaryDeletionInterval_bottleneck_empty :
    bottleneck boundaryDeletionIntervalDiagram Diagram.empty = 1 := by
  have he : essentialPart boundaryDeletionIntervalDiagram.points = 0 := by
    change essentialPart (orderedQ 1 0 (fun _ => (0, 2), Fin.elim0)).points = 0
    rw [essentialPart_orderedQ]
    simp
  have hfinite : finitePart boundaryDeletionIntervalDiagram.points = {(0, 2)} := by
    change finitePart (orderedQ 1 0 (fun _ => (0, 2), Fin.elim0)).points = _
    rw [finitePart_orderedQ]
    simp
  change bottleneck boundaryDeletionIntervalDiagram
    (orderedQ 0 0 ((Fin.elim0 : Fin 0 → ℝ × ℝ), (Fin.elim0 : Fin 0 → ℝ))) = 1
  rw [bottleneck_finite_only_empty _ he]
  have hcard : Fintype.card boundaryDeletionIntervalDiagram.finiteOccurrences = 1 := by
    rw [Fintype.card_eq_nat_card]
    change Nat.card (finitePart boundaryDeletionIntervalDiagram.points) = 1
    rw [hfinite, Nat.card_eq_fintype_card, Multiset.card_coe,
      Multiset.card_singleton]
  have hcost (p : boundaryDeletionIntervalDiagram.finiteOccurrences) :
      diagonalCost p.1 = 1 := by
    let x : ℝ × ℝ := p.1
    have hcount : 0 < (finitePart boundaryDeletionIntervalDiagram.points).count x := by
      dsimp [x]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    rw [hfinite, Multiset.count_singleton] at hcount
    have hp : p.1 = (0, 2) := by
      by_contra hne
      have hne' : ¬ p.1 = (0, (2 : ℝ)) := by simpa using hne
      simp [x, hne'] at hcount
    norm_num [diagonalCost, hp]
  have hsup :
      (Finset.univ : Finset boundaryDeletionIntervalDiagram.finiteOccurrences).sup
        (fun p => diagonalCost p.1) = 1 := by
    rw [show (fun p : boundaryDeletionIntervalDiagram.finiteOccurrences =>
        diagonalCost p.1) = fun _ => (1 : ℝ≥0∞) from funext hcost]
    have hnonempty : Nonempty boundaryDeletionIntervalDiagram.finiteOccurrences :=
      Fintype.card_pos_iff.mp (by rw [hcard]; norm_num)
    have huniv :
        (Finset.univ : Finset boundaryDeletionIntervalDiagram.finiteOccurrences).Nonempty := by
      rcases hnonempty with ⟨p⟩
      exact ⟨p, Finset.mem_univ _⟩
    exact Finset.sup_const huniv _
  rw [hsup]

private theorem boundaryZero_chartBarcode_empty (p : CompactSliceParameter) (q : ℝ) :
    (compactSliceRegrade boundaryZeroPresentation p q).ordinaryBarcode = Diagram.empty := by
  apply Diagram.ext
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨⟨j, _⟩, _⟩ :=
    (compactSliceRegrade boundaryZeroPresentation p q).ordinaryBarcode_endpoint_labels z hz
  exact Fin.elim0 j

/-- The positive boundary deletion has value one on the left closed-strip axis. -/
theorem boundaryDeletion_leftAxisValue :
    compactSliceChartValue boundaryZeroPresentation boundaryDeletionPresentation
      ⟨(0 : ℝ), by norm_num⟩ 0 = 1 := by
  change (ENNReal.ofReal (compactSliceNormalization 0))⁻¹ *
    bottleneck (compactSliceRegrade boundaryZeroPresentation ⟨0, by norm_num⟩ 0).ordinaryBarcode
      boundaryDeletionLeftPresentation.ordinaryBarcode = 1
  rw [boundaryZero_chartBarcode_empty, boundaryDeletion_leftAxisBarcode,
    bottleneck_comm, boundaryDeletionInterval_bottleneck_empty]
  norm_num [compactSliceNormalization]

/-- The coordinate-swapped positive deletion has value one on the right axis. -/
theorem boundaryDeletion_rightAxisValue :
    compactSliceChartValue boundaryZeroPresentation boundaryDeletionSwappedPresentation
      ⟨(1 : ℝ), by norm_num⟩ 0 = 1 := by
  change (ENNReal.ofReal (compactSliceNormalization 1))⁻¹ *
    bottleneck (compactSliceRegrade boundaryZeroPresentation ⟨1, by norm_num⟩ 0).ordinaryBarcode
      boundaryDeletionRightPresentation.ordinaryBarcode = 1
  rw [boundaryZero_chartBarcode_empty, boundaryDeletion_rightAxisBarcode,
    bottleneck_comm, boundaryDeletionInterval_bottleneck_empty]
  norm_num [compactSliceNormalization]

end TDA.Persistence
