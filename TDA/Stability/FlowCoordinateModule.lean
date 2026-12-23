import TDA.Stability.FlowTranslation
import TDA.Stability.FlowInterleavingDistance
import TDA.Persistence.CoordinateInterleavingDistance

/-!
# Coordinate-indexed module shifts as a strong flow

The existing diagonal shift and coordinate interleaving distance identify with the generic
strong-flow construction. The concrete persistence API remains unchanged.
-/

open CategoryTheory
open scoped NNReal TDA.Persistence

universe u w

namespace TDA.Stability

variable {R : Type u} [Ring R] {n : ℕ}

private theorem coordinateModuleMap_eq
    (M : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ))
    {a b : Fin n → ℝ} (f g : a ⟶ b) : M.map f = M.map g :=
  congrArg M.map (Subsingleton.elim f g)

/-- The diagonal translation of the coordinate order used by `CoordinateShift`. -/
def coordinateTranslation (n : ℕ) : Translation (Fin n → ℝ) where
  toFun := TDA.Persistence.CoordinateShift.translation
  apply_le_apply {a b} h p := by
    intro i
    change p i + (a : ℝ) ≤ p i + (b : ℝ)
    exact add_le_add le_rfl (by exact_mod_cast h)
  apply_zero_le p := by
    intro i
    change p i + (0 : ℝ) ≤ p i
    simp
  le_apply_zero p := by
    intro i
    change p i ≤ p i + (0 : ℝ)
    simp
  apply_apply_le a b p := by
    intro i
    change (p i + (a : ℝ)) + (b : ℝ) ≤ p i + ((a + b : ℝ≥0) : ℝ)
    simp [add_assoc]
  le_apply_apply a b p := by
    intro i
    change p i + ((a + b : ℝ≥0) : ℝ) ≤ (p i + (a : ℝ)) + (b : ℝ)
    simp [add_assoc]

/-- The strong flow on coordinate-indexed modules induced by the diagonal translation. -/
def coordinateShift (R : Type u) [Ring R] (n : ℕ) :
    Flow (TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :=
  Flow.ofTranslation (coordinateTranslation n) (ModuleCat.{w} R)

/-- The flow endofunctor is the existing coordinate-module shift. -/
theorem coordinateShift_obj (ε : ℝ≥0) :
    (coordinateShift.{u,w} R n).obj ε = TDA.Persistence.CoordinateShift.shift ε := rfl

/-- The flow order map is the existing coordinate-module shift map. -/
theorem coordinateShift_le_app {ε δ : ℝ≥0} (h : ε ≤ δ)
    (M : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :
    ((coordinateShift R n).le h).app M = TDA.Persistence.CoordinateShift.shiftLE h M := by
  unfold coordinateShift
  apply NatTrans.ext
  funext a
  rw [Flow.ofTranslation_le_app_app, TDA.Persistence.CoordinateShift.shiftLE_app]
  exact coordinateModuleMap_eq M _ _

/-- The flow zero isomorphism is the existing coordinate-shift zero isomorphism. -/
theorem coordinateShift_zeroIso_app
    (M : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :
    (coordinateShift R n).zeroIso.app M = TDA.Persistence.CoordinateShift.zeroIso M := by
  unfold coordinateShift
  apply Iso.ext
  apply NatTrans.ext
  funext a
  change
    ((Flow.ofTranslation (coordinateTranslation n) (ModuleCat.{w} R)).zeroIso.hom.app M).app a =
      (TDA.Persistence.CoordinateShift.zeroIso M).hom.app a
  rw [Flow.ofTranslation_zeroIso_hom_app_app,
    TDA.Persistence.CoordinateShift.zeroIso_hom_app]
  exact coordinateModuleMap_eq M _ _

/-- The flow composition isomorphism is the existing coordinate-shift composition. -/
theorem coordinateShift_compIso_app (ε δ : ℝ≥0)
    (M : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :
    ((coordinateShift R n).compIso ε δ).app M =
      TDA.Persistence.CoordinateShift.compIso ε δ M := by
  unfold coordinateShift
  apply Iso.ext
  apply NatTrans.ext
  funext a
  change
    (((Flow.ofTranslation (coordinateTranslation n)
        (ModuleCat.{w} R)).compIso ε δ).hom.app M).app a =
      (TDA.Persistence.CoordinateShift.compIso ε δ M).hom.app a
  rw [Flow.ofTranslation_compIso_hom_app_app,
    TDA.Persistence.CoordinateShift.compIso_hom_app]
  exact coordinateModuleMap_eq M _ _

private theorem coordinateShift_compIso_hom_app (ε δ : ℝ≥0)
    (M : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :
    ((coordinateShift R n).compIso ε δ).hom.app M =
      (TDA.Persistence.CoordinateShift.compIso ε δ M).hom :=
  congrArg (fun e => e.hom) (coordinateShift_compIso_app ε δ M)

/-- The flow unit is the existing coordinate-module transition. -/
theorem coordinateShift_unit_app (ε : ℝ≥0)
    (M : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :
    ((coordinateShift R n).unit ε).app M = TDA.Persistence.CoordinateShift.transition ε M := by
  unfold coordinateShift
  apply NatTrans.ext
  funext a
  rw [Flow.ofTranslation_unit_app_app, TDA.Persistence.CoordinateShift.transition_app]
  exact coordinateModuleMap_eq M _ _

/-- Identify concrete coordinate interleavings with interleavings over the shift flow. -/
def coordinateInterleavingEquiv (ε : ℝ≥0)
    (M N : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :
    TDA.Persistence.CoordinateInterleaving ε M N ≃
      (coordinateShift R n).Interleaving ε M N where
  toFun i :=
    { φ := i.φ
      ψ := i.ψ
      φ_ψ := by
        simpa only [coordinateShift_obj, coordinateShift_compIso_hom_app,
          coordinateShift_unit_app] using i.φ_ψ
      ψ_φ := by
        simpa only [coordinateShift_obj, coordinateShift_compIso_hom_app,
          coordinateShift_unit_app] using i.ψ_φ }
  invFun i :=
    { φ := i.φ
      ψ := i.ψ
      φ_ψ := by
        simpa only [coordinateShift_obj, coordinateShift_compIso_hom_app,
          coordinateShift_unit_app] using i.φ_ψ
      ψ_φ := by
        simpa only [coordinateShift_obj, coordinateShift_compIso_hom_app,
          coordinateShift_unit_app] using i.ψ_φ }
  left_inv i := by
    apply TDA.Persistence.CoordinateInterleaving.ext <;> rfl
  right_inv i := by
    apply Flow.Interleaving.ext <;> rfl

/-- The coordinate-shift-flow distance is the existing coordinate interleaving distance. -/
theorem interleavingDist_coordinateShift
    (M N : TDA.Persistence.PModule.{u,0,w} R (Fin n → ℝ)) :
    (coordinateShift R n).interleavingDist M N =
      TDA.Persistence.coordinateInterleavingDistance M N := by
  apply le_antisymm
  · refine le_iInf₂ fun ε h => ?_
    exact Flow.interleavingDist_le_of_nonempty
      ((coordinateInterleavingEquiv ε M N).nonempty_congr.mp h)
  · refine le_iInf₂ fun ε h => ?_
    exact TDA.Persistence.coordinateInterleavingDistance_le_of_nonempty
      ((coordinateInterleavingEquiv ε M N).nonempty_congr.mpr h)

end TDA.Stability
