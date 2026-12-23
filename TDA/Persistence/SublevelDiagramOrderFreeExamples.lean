import TDA.Persistence.CechStabilityOrderFree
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

theorem nat_ambient_is_infinite : Infinite Nat := inferInstance

theorem cech_stability_client (p q : Fin 2 → ℝ) (n : ℕ) :
    bottleneck (Cech.diagram (ZMod 2) p n) (Cech.diagram (ZMod 2) q n) ≤
      ENNReal.ofReal (Cech.displacement p q) :=
  Cech.bottleneck_diagramOrderFree_le_displacement (ZMod 2) p q n

end

end TDA.Persistence.SublevelDiagramOrderFreeExamples
