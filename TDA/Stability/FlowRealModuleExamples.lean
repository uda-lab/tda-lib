import TDA.Stability.FlowRealModule
import TDA.Persistence.RealInterleavingDistanceExamples

/-!
# Examples for real-module shifts as a strong flow

These kernel-checked examples apply the public real-flow identifications to existing
persistence fixtures and use generic flow composition.
-/

open CategoryTheory
open scoped NNReal ENNReal ZeroObject

universe u w

namespace TDA.Stability.Examples

example : Flow (TDA.Persistence.PModule.{0,0,0} ℚ ℝ) := realShift ℚ

/-- An essential real interval remains at infinite distance from zero after identification. -/
example (b : ℝ) :
    (realShift ℚ).interleavingDist
        (TDA.Persistence.RealBarcode.intervalModule (k := ℚ) (b, ⊤)) 0 = ⊤ := by
  rw [interleavingDist_realShift]
  exact TDA.Persistence.RealInterleavingDistanceExamples.essential_distance_top b

/-- Transported reflexive witnesses compose at the sum of their real parameters. -/
example (M : TDA.Persistence.PModule.{0,0,0} ℚ ℝ) :
    Nonempty ((realShift ℚ).Interleaving (1 + 2) M M) := by
  let i : (realShift ℚ).Interleaving 1 M M :=
    realInterleavingEquiv 1 M M (TDA.Persistence.RealInterleaving.refl 1 M)
  let j : (realShift ℚ).Interleaving 2 M M :=
    realInterleavingEquiv 2 M M (TDA.Persistence.RealInterleaving.refl 2 M)
  exact ⟨i.trans j⟩

/-- The real-flow triangle inequality gives the concrete inequality for every ring. -/
example {R : Type u} [Ring R] (M N P : TDA.Persistence.PModule.{u,0,w} R ℝ) :
    TDA.Persistence.realInterleavingDistance M P ≤
      TDA.Persistence.realInterleavingDistance M N +
        TDA.Persistence.realInterleavingDistance N P := by
  simpa only [← interleavingDist_realShift] using
    Flow.interleavingDist_triangle (realShift.{u,w} R) M N P

end TDA.Stability.Examples
