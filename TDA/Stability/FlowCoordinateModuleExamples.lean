import TDA.Stability.FlowCoordinateModule

/-!
# Examples for coordinate-module shifts as a strong flow

These examples specialize the public identification to the empty and two-coordinate index sets,
transport reflexive concrete witnesses through the equivalence, and recover the concrete triangle
inequality from the generic flow theorem.
-/

open CategoryTheory
open scoped NNReal TDA.Persistence

universe u w

namespace TDA.Stability.Examples

/-- Identification of coordinate shifts when the coordinate set is empty. -/
example (ε : ℝ≥0) :
    (coordinateShift ℚ 0).obj ε = TDA.Persistence.CoordinateShift.shift ε :=
  coordinateShift_obj ε

/-- Identification of coordinate shifts on two real coordinates. -/
example (ε : ℝ≥0) :
    (coordinateShift ℚ 2).obj ε = TDA.Persistence.CoordinateShift.shift ε :=
  coordinateShift_obj ε

/-- Transported reflexive coordinate witnesses compose at the sum of their parameters. -/
example {R : Type u} [Ring R] {n : ℕ}
    (M : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :
    Nonempty ((coordinateShift.{u,w} R n).Interleaving (1 + 2) M M) := by
  let i : (coordinateShift R n).Interleaving 1 M M :=
    coordinateInterleavingEquiv 1 M M
      (TDA.Persistence.CoordinateInterleaving.refl 1 M)
  let j : (coordinateShift R n).Interleaving 2 M M :=
    coordinateInterleavingEquiv 2 M M
      (TDA.Persistence.CoordinateInterleaving.refl 2 M)
  exact ⟨i.trans j⟩

/-- The generic flow triangle inequality gives the coordinate interleaving triangle. -/
example {R : Type u} [Ring R] {n : ℕ}
    (M N P : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :
    TDA.Persistence.coordinateInterleavingDistance M P ≤
      TDA.Persistence.coordinateInterleavingDistance M N +
        TDA.Persistence.coordinateInterleavingDistance N P := by
  simpa only [← interleavingDist_coordinateShift] using
    Flow.interleavingDist_triangle (coordinateShift.{u,w} R n) M N P

end TDA.Stability.Examples
