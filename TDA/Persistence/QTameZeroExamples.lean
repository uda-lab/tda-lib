import TDA.Persistence.LeftBoundedQTameIsometry
import TDA.Persistence.LeftBoundedPfdInterleavingEndpointExamples

set_option autoImplicit false

namespace TDA.Persistence.QTameZeroExamples

open CategoryTheory

private theorem supportFamily_isLeftBounded {J : Type} (S : J → Set ℝ)
    (hS : ∀ j, (S j).OrdConnected)
    (hlower : ∀ j x, x ∈ S j → 0 ≤ x) :
    (AlgebraicFamily.familyModule
      (fun j => SupportInterval.module (k := ℚ) (S j) (hS j))).IsLeftBounded := by
  refine ⟨0, fun t ht => ?_⟩
  have hnot (j : J) : t ∉ S j := fun hx => not_le_of_gt ht (hlower j t hx)
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
  apply DFinsupp.ext
  intro j
  apply Subtype.ext
  exact (SupportInterval.val_eq_zero (S j) (hnot j) _).trans
    (SupportInterval.val_eq_zero (S j) (hnot j) _).symm

private theorem closedUnitInterval_isLeftBounded :
    LeftBoundedPfdInterleavingEndpointExamples.closedUnitInterval.IsLeftBounded := by
  change (AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ)
      (LeftBoundedPfdInterleavingEndpointExamples.closedUnitSupport i)
      (LeftBoundedPfdInterleavingEndpointExamples.closedUnitSupport_ordConnected i))).IsLeftBounded
  exact supportFamily_isLeftBounded
    LeftBoundedPfdInterleavingEndpointExamples.closedUnitSupport
    LeftBoundedPfdInterleavingEndpointExamples.closedUnitSupport_ordConnected
    (fun _ _ hx => (Set.mem_Icc.mp hx).1)

private theorem rightOpenUnitInterval_isLeftBounded :
    LeftBoundedPfdInterleavingEndpointExamples.rightOpenUnitInterval.IsLeftBounded := by
  change PModule.IsLeftBounded
    (AlgebraicFamily.familyModule
      (fun i : Fin 1 =>
        SupportInterval.module (k := ℚ)
          (LeftBoundedPfdInterleavingEndpointExamples.rightOpenUnitSupport i)
          (LeftBoundedPfdInterleavingEndpointExamples.rightOpenUnitSupport_ordConnected i)))
  exact supportFamily_isLeftBounded
    LeftBoundedPfdInterleavingEndpointExamples.rightOpenUnitSupport
    LeftBoundedPfdInterleavingEndpointExamples.rightOpenUnitSupport_ordConnected
    (fun _ _ hx => le_of_lt (Set.mem_Ioc.mp hx).1)

/-- The q-tame isometry preserves the zero distance of the two endpoint-decorated
canonical diagrams. -/
theorem endpointDecoration_qTame_isometry :
    realInterleavingDistance
      LeftBoundedPfdInterleavingEndpointExamples.closedUnitInterval
      LeftBoundedPfdInterleavingEndpointExamples.rightOpenUnitInterval = 0 := by
  let M := LeftBoundedPfdInterleavingEndpointExamples.closedUnitInterval
  let N := LeftBoundedPfdInterleavingEndpointExamples.rightOpenUnitInterval
  let hM : M.QTame := PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)
  let hN : N.QTame := PModule.qTame_of_finiteDimensional N (fun _ => inferInstance)
  have hIso := realInterleavingDistance_eq_bottleneck_of_leftBounded_qTame
    hM hN closedUnitInterval_isLeftBounded rightOpenUnitInterval_isLeftBounded
  rw [hIso]
  simpa [M, N, LeftBoundedPfdInterleavingEndpointExamples.closedUnitIntervalDiagram,
    LeftBoundedPfdInterleavingEndpointExamples.rightOpenUnitIntervalDiagram,
    canonicalLeftBoundedPfdDiagram] using
    LeftBoundedPfdInterleavingEndpointExamples.endpointDecoration_bottleneck_zero

/-- The endpoint-decorated modules still have no zero-interleaving. -/
theorem endpointDecoration_no_zero_interleaving :
    IsEmpty (RealInterleaving 0
      LeftBoundedPfdInterleavingEndpointExamples.closedUnitInterval
      LeftBoundedPfdInterleavingEndpointExamples.rightOpenUnitInterval) :=
  LeftBoundedPfdInterleavingEndpointExamples.endpointDecoration_no_zero_interleaving

end TDA.Persistence.QTameZeroExamples
