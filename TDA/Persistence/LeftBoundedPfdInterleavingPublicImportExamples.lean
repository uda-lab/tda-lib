import TDA.Persistence.LeftBoundedFamilyMultiplicity
import TDA.Persistence.LeftBoundedPfdInterleaving

/-!
# Public-import client examples for canonical left-bounded diagrams
-/

set_option autoImplicit false

namespace TDA.Persistence.LeftBoundedPfdInterleavingPublicImportExamples

open CategoryTheory RectangleMeasure

def publicImportSupport (_ : Fin 1) : Set ℝ := Set.Ico (0 : ℝ) 1

theorem publicImportSupport_ordConnected (i : Fin 1) :
    (publicImportSupport i).OrdConnected := Set.ordConnected_Ico

theorem publicImportSupport_nonempty (i : Fin 1) :
    (publicImportSupport i).Nonempty := ⟨0, by simp [publicImportSupport]⟩

noncomputable def publicImportModule : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (publicImportSupport i)
      (publicImportSupport_ordConnected i))

instance publicImportModule_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (publicImportModule.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (publicImportSupport i)
      (publicImportSupport_ordConnected i))).obj t)
  exact FiniteObservation.locallyFinite_family_finiteDimensional publicImportSupport
    publicImportSupport_ordConnected (fun _ => Set.toFinite _) t

theorem publicImportModule_isLeftBounded : publicImportModule.IsLeftBounded := by
  change (AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (publicImportSupport i)
      (publicImportSupport_ordConnected i))).IsLeftBounded
  refine ⟨0, fun t ht => ?_⟩
  have hnot (i : Fin 1) : t ∉ publicImportSupport i := by
    intro hx
    exact not_le_of_gt ht (Set.mem_Ico.mp (by simpa [publicImportSupport] using hx)).1
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
  apply DFinsupp.ext
  intro i
  apply Subtype.ext
  exact (SupportInterval.val_eq_zero (publicImportSupport i) (hnot i) _).trans
    (SupportInterval.val_eq_zero (publicImportSupport i) (hnot i) _).symm

noncomputable abbrev publicImportDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram publicImportModule

/-- A downstream module importing only `TDA.Persistence` can use the family count theorem. -/
theorem public_import_family_multiplicity :
    moduleExtendedDiagramMultiplicity publicImportModule
      (PModule.qTame_of_finiteDimensional publicImportModule (fun _ => inferInstance))
      (minusCut 0, minusCut 1) =
      Nat.card {i : Fin 1 // publicImportSupport i =
        Cut.support (minusCut 0) (minusCut 1) ∧
        ∃ s t : ℝ, s < t ∧ s ∈ publicImportSupport i ∧ t ∈ publicImportSupport i} := by
  exact TDA.Persistence.leftBounded_pfd_multiplicity_eq_card_family publicImportModule
    publicImportSupport publicImportSupport_ordConnected publicImportSupport_nonempty
    (Iso.refl _) publicImportModule_isLeftBounded (minusCut 0, minusCut 1)

/-- A downstream module importing only `TDA.Persistence` can use the interleaving capstone. -/
theorem public_import_occurrence_capstone :
    realInterleavingDistance publicImportModule publicImportModule ≤
      LocallyFiniteDecoratedDiagram.bottleneck publicImportDiagram publicImportDiagram := by
  exact TDA.Persistence.realInterleavingDistance_le_bottleneck_of_leftBounded_pfd
    publicImportModule publicImportModule publicImportModule_isLeftBounded
    publicImportModule_isLeftBounded

end TDA.Persistence.LeftBoundedPfdInterleavingPublicImportExamples
