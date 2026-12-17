import TDA.Persistence
import TDA.Persistence.LeftBoundedPfdInterleavingAcceptanceExamples

/-!
# Public-import client examples for canonical left-bounded diagrams
-/

set_option autoImplicit false

namespace TDA.Persistence.LeftBoundedPfdInterleavingPublicImportExamples

open CategoryTheory RectangleMeasure
open TDA.Persistence.LeftBoundedPfdInterleavingAcceptanceExamples

/-- A downstream import can apply the family multiplicity theorem to the actual fixture. -/
theorem public_import_repeated_family_multiplicity :
    moduleExtendedDiagramMultiplicity repeatedLeft
      (PModule.qTame_of_finiteDimensional repeatedLeft (fun _ => inferInstance))
      (minusCut 0, minusCut 1) =
      Nat.card {i : Fin 2 // repeatedSupport i =
        Cut.support (minusCut 0) (minusCut 1) ∧
        ∃ s t : ℝ, s < t ∧ s ∈ repeatedSupport i ∧ t ∈ repeatedSupport i} := by
  exact TDA.Persistence.leftBounded_pfd_multiplicity_eq_card_family repeatedLeft
    repeatedSupport repeatedSupport_ordConnected repeatedSupport_nonempty (Iso.refl _)
    repeatedLeft_isLeftBounded (minusCut 0, minusCut 1)

/-- A downstream import can apply the left-bounded pfd interleaving capstone. -/
theorem public_import_occurrence_capstone :
    realInterleavingDistance singletonLeft singletonRight ≤
      LocallyFiniteDecoratedDiagram.bottleneck singletonLeftDiagram singletonRightDiagram := by
  exact TDA.Persistence.realInterleavingDistance_le_bottleneck_of_leftBounded_pfd
    singletonLeft singletonRight singletonLeft_isLeftBounded repeatedLeft_isLeftBounded

end TDA.Persistence.LeftBoundedPfdInterleavingPublicImportExamples
