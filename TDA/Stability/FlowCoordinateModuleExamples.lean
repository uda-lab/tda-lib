import TDA.Stability.FlowCoordinateModule
import TDA.Persistence.RectangleSharpExample

/-!
# Examples for coordinate-module shifts as a strong flow

These examples specialize the public identification to the empty and two-coordinate index sets,
transport reflexive concrete witnesses through the equivalence, recover the concrete triangle
inequality from the generic flow theorem, and evaluate
the flow distance for a rank mismatch and for two families of rectangles.
-/

open CategoryTheory
open scoped NNReal TDA.Persistence ZeroObject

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

open TDA.Persistence in
/-- At zero coordinates, the constant rational module and the zero module have infinite distance. -/
example :
    (coordinateShift ℚ 0).interleavingDist
      ((Functor.const (Fin 0 → ℝ)).obj (ModuleCat.of ℚ ℚ))
      (0 : PModule ℚ (Fin 0 → ℝ)) = ⊤ := by
  rw [interleavingDist_coordinateShift]
  apply coordinateInterleavingDistance_eq_top_iff.mpr
  intro ε
  refine ⟨fun i => ?_⟩
  have h := i.φ_ψ_structureMap (0 : Fin 0 → ℝ)
  have hzero := (CategoryTheory.Limits.IsZero.eq_of_tgt
    ((Functor.isZero_iff _).mp (CategoryTheory.Limits.isZero_zero _) _)
    (i.φ.app (0 : Fin 0 → ℝ)) 0)
  rw [hzero] at h
  have h01 : (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 𝟙 _ :=
    (Limits.zero_comp (f := i.ψ.app (CoordinateShift.translation ε 0))).symm.trans h
  exact zero_ne_one (congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom 1) h01)

open TDA.Persistence.RectangleFamily TDA.Persistence.RectangleSharpExample in
/-- The flow distance between the two two-coordinate rectangle families is exactly one. -/
example :
    (coordinateShift ℚ 2).interleavingDist (module (k := ℚ) source) (module target) = 1 :=
  (interleavingDist_coordinateShift _ _).trans (interleavingDistance_eq_one (k := ℚ))

end TDA.Stability.Examples
