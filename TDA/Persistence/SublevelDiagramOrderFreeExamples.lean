import TDA.Persistence.CechStabilityOrderFree
import TDA.Persistence.FiniteFilterStabilityOrderFree
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 800000

universe v

namespace TDA.Persistence.SublevelDiagramOrderFreeExamples

open TDA.Filtration TDA.Simplicial TDA.Persistence

noncomputable section

/-! The ambient carrier is `Nat`; only the face `{0}` occurs, so all other natural numbers
are unused by this finite complex. -/

private abbrev natSingletonComplex : PreAbstractSimplicialComplex Nat :=
  singletonFace (0 : Nat)

private def natSingletonFace : TotalFace natSingletonComplex :=
  ⟨{0}, (mem_singletonFace_iff 0 _).2 rfl⟩

private theorem natSingletonFace_eq (s : TotalFace natSingletonComplex) :
    s = natSingletonFace := by
  apply Subtype.ext
  exact (mem_singletonFace_iff 0 _).1 s.property

private noncomputable def natSingletonEquiv : Fin 1 ≃ TotalFace natSingletonComplex :=
  Equiv.ofBijective (fun _ => natSingletonFace)
    ⟨by intro a b _; fin_cases a; fin_cases b; rfl,
      by intro s; exact ⟨0, (natSingletonFace_eq s).symm⟩⟩

private instance natSingletonFaces : Fintype (TotalFace natSingletonComplex) :=
  Fintype.ofEquiv (Fin 1) natSingletonEquiv

private def natSingletonFilter : FilterFunction natSingletonComplex ℝ where
  value _ := 0
  mono := by intros; exact le_rfl

theorem nat_singleton_ordered_diagram_agrees :
    dgmOrderFree (ZMod 2) natSingletonFilter 0 = dgm (ZMod 2) natSingletonFilter 0 :=
  dgmOrderFree_eq_dgm (k := ZMod 2) natSingletonFilter 0

theorem nat_one_is_unused : 1 ∉ usedVertices natSingletonComplex := by
  unfold usedVertices
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rintro ⟨s, hs⟩
  have hface := natSingletonFace_eq s
  rw [hface] at hs
  norm_num [natSingletonFace] at hs

/-- The ambient vertex type `Nat` is infinite for the finite `natSingletonComplex` fixture. -/
theorem nat_ambient_is_infinite : Infinite Nat := inferInstance

private def natPair : PreAbstractSimplicialComplex Nat :=
  singletonFace 0 ⊔ singletonFace 1

private noncomputable instance : Fintype (TotalFace natPair) :=
  Fintype.ofFinset ({{0}, {1}} : Finset (Finset Nat)) (by
    intro s
    change s ∈ ({{0}, {1}} : Finset (Finset Nat)) ↔
      s ∈ singletonFace (0 : Nat) ∨ s ∈ singletonFace (1 : Nat)
    simp [mem_singletonFace_iff])

private def natPairFilter (a : ℝ) (ha : a ≤ 2) : FilterFunction natPair ℝ where
  value s := if 1 ∈ s.val then 2 else a
  mono := by
    intro s t hst
    by_cases hs : 1 ∈ s.val
    · simp [hs, hst hs]
    · by_cases ht : 1 ∈ t.val <;> simp [hs, ht, ha]

/-- Moving the earlier birth from zero to one gives a radius-one bound on the infinite carrier. -/
example :
    bottleneck (dgmOrderFree (ZMod 2) (natPairFilter 0 (by norm_num)) 0)
      (dgmOrderFree (ZMod 2) (natPairFilter 1 (by norm_num)) 0) ≤ ENNReal.ofReal 1 := by
  refine bottleneck_dgmOrderFree_le_of_abs_sub_le (ZMod 2) _ _ (by norm_num) ?_ 0
  intro s
  by_cases h : 1 ∈ s.val <;> norm_num [natPairFilter, h]

theorem cech_stability_client (p q : Fin 2 → ℝ) (n : ℕ) :
    bottleneck (Cech.diagram (ZMod 2) p n) (Cech.diagram (ZMod 2) q n) ≤
      ENNReal.ofReal (Cech.displacement p q) :=
  Cech.bottleneck_diagramOrderFree_le_displacement (ZMod 2) p q n

end

end TDA.Persistence.SublevelDiagramOrderFreeExamples
