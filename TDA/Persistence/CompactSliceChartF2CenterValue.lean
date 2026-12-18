import TDA.Persistence.CompactSliceChartF2CenterBarcode
import TDA.Persistence.MatrixPresentationIntervalExamples
import TDA.Persistence.MatrixPresentationEndpointSupport

set_option autoImplicit false

namespace TDA.Persistence

open scoped Classical ENNReal

/-- The F₂ shared-relation fixture reaches value one half at the chart center. -/
theorem f2SharedRelation_centerValue :
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      f2CenterParameter 0 = (1 / 2 : ℝ≥0∞) := by
  change (ENNReal.ofReal (compactSliceNormalization f2CenterParameter.1))⁻¹ *
    bottleneck (compactSliceRegrade f2ZeroPresentation f2CenterParameter 0).ordinaryBarcode
      f2CenterPresentation.ordinaryBarcode = (1 / 2 : ℝ≥0∞)
  rw [f2SharedRelation_centerBarcode]
  have hzero :
      (compactSliceRegrade f2ZeroPresentation f2CenterParameter 0).ordinaryBarcode =
        Diagram.empty := by
    apply Diagram.ext
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨⟨j, _⟩, _⟩ :=
      (compactSliceRegrade f2ZeroPresentation f2CenterParameter 0).ordinaryBarcode_endpoint_labels
        z hz
    exact Fin.elim0 j
  rw [hzero]
  have hempty :
      Diagram.empty = orderedQ 0 0
        ((Fin.elim0 : Fin 0 → ℝ × ℝ), (Fin.elim0 : Fin 0 → ℝ)) := rfl
  rw [hempty, bottleneck_comm, bottleneck_finite_only_empty]
  · have hfinite : finitePart f2CenterIntervalDiagram.points =
        {(0, (1 / 2 : ℝ))} := by
      change Multiset.filterMap
        (fun p : ℝ × WithTop ℝ => match p.2 with
          | none => none
          | some d => some (p.1, d))
        ((0, ((1 / 2 : ℝ) : WithTop ℝ)) ::ₘ 0) = _
      rw [Multiset.filterMap_cons_some]
      · rfl
      · simp
    have hcard : Fintype.card f2CenterIntervalDiagram.finiteOccurrences = 1 := by
      rw [Fintype.card_eq_nat_card]
      change Nat.card (finitePart f2CenterIntervalDiagram.points) = 1
      rw [hfinite, Nat.card_eq_fintype_card, Multiset.card_coe,
        Multiset.card_singleton]
    have hcost (p : f2CenterIntervalDiagram.finiteOccurrences) :
        diagonalCost p.1 = ENNReal.ofReal (1 / 4 : ℝ) := by
      let x : ℝ × ℝ := p.1
      have hcount : 0 < (finitePart f2CenterIntervalDiagram.points).count x := by
        dsimp [x]
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
      rw [hfinite, Multiset.count_singleton] at hcount
      have hp' : p.1 = (0, (1 / 2 : ℝ)) := by
        by_contra hne
        have hne' : ¬ p.1 = (0, (2 : ℝ)⁻¹) := by simpa using hne
        simp [x, hne'] at hcount
      norm_num [diagonalCost, hp']
    have hsup :
        (Finset.univ : Finset f2CenterIntervalDiagram.finiteOccurrences).sup
          (fun p => diagonalCost p.1) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [show (fun p : f2CenterIntervalDiagram.finiteOccurrences =>
          diagonalCost p.1) = fun _ => ENNReal.ofReal (1 / 4 : ℝ) from
        funext hcost]
      letI : Nonempty f2CenterIntervalDiagram.finiteOccurrences :=
        Fintype.card_pos_iff.mp (by rw [hcard]; norm_num)
      exact Finset.sup_const Finset.univ_nonempty _
    rw [hsup]
    have hnorm : compactSliceNormalization f2CenterParameter.1 = (1 / 2 : ℝ) := by
      norm_num [compactSliceNormalization, f2CenterParameter]
    rw [hnorm]
    calc
      (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ * ENNReal.ofReal (1 / 4 : ℝ) =
          ENNReal.ofReal 2 * ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num
      _ = ENNReal.ofReal (2 * (1 / 4 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = 2⁻¹ := by
        rw [show 2 * (1 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [ENNReal.ofReal_ofNat]
      _ = (1 : ℝ≥0∞) / 2 := by
        rw [ENNReal.div_eq_inv_mul, mul_one]
  · change Multiset.filterMap
      (fun p : ℝ × WithTop ℝ => match p.2 with
        | none => some p.1
        | some _ => none)
      ((0, ((1 / 2 : ℝ) : WithTop ℝ)) ::ₘ 0) = 0
    rw [Multiset.filterMap_cons_none _ _ (by simp)]
    rfl

end TDA.Persistence
