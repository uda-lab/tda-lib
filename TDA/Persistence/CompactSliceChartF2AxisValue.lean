import TDA.Persistence.CompactSliceChartF2AxisBarcode

set_option autoImplicit false

namespace TDA.Persistence

open scoped Classical ENNReal

private theorem f2ZeroPresentation_ordinaryBarcode_empty
    (p : CompactSliceParameter) (q : ℝ) :
    (compactSliceRegrade f2ZeroPresentation p q).ordinaryBarcode = Diagram.empty := by
  apply Diagram.ext
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨⟨j, _⟩, _⟩ :=
    (compactSliceRegrade f2ZeroPresentation p q).ordinaryBarcode_endpoint_labels z hz
  exact Fin.elim0 j

/-- The F₂ fixture has zero chart value at the left closed-strip endpoint. -/
theorem f2SharedRelation_leftAxisValue :
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(0 : ℝ), by norm_num⟩ 0 = 0 := by
  change (ENNReal.ofReal (compactSliceNormalization 0))⁻¹ *
    bottleneck (compactSliceRegrade f2ZeroPresentation ⟨0, by norm_num⟩ 0).ordinaryBarcode
      f2SharedRelation_leftAxisPresentation.ordinaryBarcode = 0
  rw [f2ZeroPresentation_ordinaryBarcode_empty,
    f2SharedRelation_leftAxisBarcode_empty, bottleneck_self]
  simp [compactSliceNormalization]

/-- The F₂ fixture has zero chart value at the right closed-strip endpoint. -/
theorem f2SharedRelation_rightAxisValue :
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(1 : ℝ), by norm_num⟩ 0 = 0 := by
  change (ENNReal.ofReal (compactSliceNormalization 1))⁻¹ *
    bottleneck (compactSliceRegrade f2ZeroPresentation ⟨1, by norm_num⟩ 0).ordinaryBarcode
      f2SharedRelation_rightAxisPresentation.ordinaryBarcode = 0
  rw [f2ZeroPresentation_ordinaryBarcode_empty,
    f2SharedRelation_rightAxisBarcode_empty, bottleneck_self]
  simp [compactSliceNormalization]

end TDA.Persistence
