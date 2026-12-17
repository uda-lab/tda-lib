import TDA.Persistence.LeftBoundedQTameIsometry
import TDA.Persistence.LeftBoundedPfdInterleavingEssentialMultiplicityExamples

set_option autoImplicit false

namespace TDA.Persistence.QTameInfExamples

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

private theorem essentialOne_isLeftBounded :
    LeftBoundedPfdInterleavingEssentialMultiplicityExamples.essentialOne.IsLeftBounded := by
  change (AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (Set.Ici 0) Set.ordConnected_Ici)).IsLeftBounded
  exact supportFamily_isLeftBounded (fun _ : Fin 1 => Set.Ici 0)
    (fun _ => Set.ordConnected_Ici) (fun _ _ hx => Set.mem_Ici.mp hx)

private theorem essentialTwo_isLeftBounded :
    LeftBoundedPfdInterleavingEssentialMultiplicityExamples.essentialTwo.IsLeftBounded := by
  change (AlgebraicFamily.familyModule (fun i : Fin 2 =>
    SupportInterval.module (k := ℚ) (Set.Ici 0) Set.ordConnected_Ici)).IsLeftBounded
  exact supportFamily_isLeftBounded (fun _ : Fin 2 => Set.Ici 0)
    (fun _ => Set.ordConnected_Ici) (fun _ _ hx => Set.mem_Ici.mp hx)

/-- Different finite essential counts force infinite interleaving distance by the
left-bounded q-tame isometry, since their canonical decorated bottleneck is top. -/
theorem unequalEssentialCounts_realInterleavingDistance_top :
    realInterleavingDistance
      LeftBoundedPfdInterleavingEssentialMultiplicityExamples.essentialOne
      LeftBoundedPfdInterleavingEssentialMultiplicityExamples.essentialTwo = ⊤ := by
  let M := LeftBoundedPfdInterleavingEssentialMultiplicityExamples.essentialOne
  let N := LeftBoundedPfdInterleavingEssentialMultiplicityExamples.essentialTwo
  let hM : M.QTame := PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)
  let hN : N.QTame := PModule.qTame_of_finiteDimensional N (fun _ => inferInstance)
  have hIso := realInterleavingDistance_eq_bottleneck_of_leftBounded_qTame
    hM hN essentialOne_isLeftBounded essentialTwo_isLeftBounded
  rw [hIso]
  exact LeftBoundedPfdInterleavingEssentialMultiplicityExamples.unequalEssential_bottleneck_top

end TDA.Persistence.QTameInfExamples
