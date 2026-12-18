import TDA.Persistence.Reduction.PresentationBarcodeExampleData
import TDA.Persistence.Reduction.PresentationBarcodePrefixCycles

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Reduction.PresentationBarcode.Examples

theorem tied_generator_has_event_position_zero :
    eventPositionEquiv oneBirth tiedRelation (Sum.inl 0) = 0 := by
  decide +kernel

private theorem tied_relation_event_position_one :
    eventPositionEquiv oneBirth tiedRelation (Sum.inr 0) = 1 := by
  decide +kernel

theorem tied_event_order :
    eventOrder oneBirth tiedRelation = [Sum.inl 0, Sum.inr 0] := by
  decide +kernel

/-- Every event at the tied height belongs to the same prefix stage. -/
theorem tied_events_enter_at_one_stage :
    eventStage oneBirth tiedRelation 0 = 2 := by
  classical
  let pos := eventPositionEquiv oneBirth tiedRelation
  have hinv0 : pos.symm 0 = Sum.inl 0 := by
    rw [← tied_generator_has_event_position_zero, Equiv.symm_apply_apply]
  have hinv1 : pos.symm 1 = Sum.inr 0 := by
    rw [← tied_relation_event_position_one, Equiv.symm_apply_apply]
  have hgrade : ∀ p : Fin 2, eventRealGrade oneBirth tiedRelation p ≤ 0 := by
    intro p
    fin_cases p
    · simp [eventRealGrade, pos, hinv0, eventHeight, oneBirth]
    · simp [eventRealGrade, pos, hinv1, eventHeight, tiedRelation]
  have hfilter :
      (Finset.univ.filter fun p : Fin 2 => eventRealGrade oneBirth tiedRelation p ≤ 0) =
        Finset.univ :=
    Finset.filter_eq_self.mpr (by intro p _; exact hgrade p)
  simp [eventStage, hfilter]

/-- The tie refinement places the generator occurrence before the relation occurrence. -/
theorem tied_generator_precedes_relation :
    eventPositionEquiv oneBirth tiedRelation (Sum.inl 0) <
      eventPositionEquiv oneBirth tiedRelation (Sum.inr 0) := by
  exact eventPosition_generator_lt_relation oneBirth tiedRelation 0 0 rfl

end TDA.Persistence.Reduction.PresentationBarcode
