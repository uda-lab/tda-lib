import TDA.Stability.FlowTranslation
import TDA.Stability.FlowInterleavingDistance
import TDA.Stability.FlowRealTranslation
import TDA.Persistence.RealInterleavingDistance

/-!
# Real-indexed module shifts as a strong flow

The existing positive real shift and real interleaving distance identify with the generic
strong-flow construction (DMP15-v1, Definitions 4.1 and 4.4). The concrete persistence API
remains unchanged.
-/

open CategoryTheory
open scoped NNReal

universe u w

namespace TDA.Stability

private theorem realModuleMap_eq {R : Type u} [Ring R]
    (M : TDA.Persistence.PModule.{u,0,w} R ℝ) {s t : ℝ} (f g : s ⟶ t) :
    M.map f = M.map g :=
  congrArg M.map (Subsingleton.elim f g)

/-- The core real translation agrees with the existing real-module index translation. -/
theorem realTranslation_toFun_eq (a : ℝ≥0) :
    realTranslation.toFun a = TDA.Persistence.RealShift.translation a := rfl

/-- The strong flow on real-indexed modules induced by `realTranslation`. -/
def realShift (R : Type u) [Ring R] :
    Flow (TDA.Persistence.PModule.{u,0,w} R ℝ) :=
  Flow.ofTranslation realTranslation (ModuleCat.{w} R)

/-- The flow endofunctor is the existing real-module shift. -/
theorem realShift_obj {R : Type u} [Ring R] (ε : ℝ≥0) :
    (realShift.{u,w} R).obj ε = TDA.Persistence.RealShift.shift ε := rfl

/-- The flow order map is the existing real-module shift map. -/
theorem realShift_le_app {R : Type u} [Ring R] {ε δ : ℝ≥0} (h : ε ≤ δ)
    (M : TDA.Persistence.PModule.{u,0,w} R ℝ) :
    ((realShift R).le h).app M = TDA.Persistence.RealShift.shiftLE h M := by
  unfold realShift
  apply NatTrans.ext
  funext t
  rw [Flow.ofTranslation_le_app_app, TDA.Persistence.RealShift.shiftLE_app]
  exact realModuleMap_eq M _ _

/-- The flow zero isomorphism at a module is the existing real-shift zero isomorphism. -/
theorem realShift_zeroIso_app {R : Type u} [Ring R]
    (M : TDA.Persistence.PModule.{u,0,w} R ℝ) :
    (realShift R).zeroIso.app M = TDA.Persistence.RealShift.zeroIso M := by
  unfold realShift
  apply Iso.ext
  apply NatTrans.ext
  funext t
  change ((Flow.ofTranslation realTranslation (ModuleCat.{w} R)).zeroIso.hom.app M).app t =
    (TDA.Persistence.RealShift.zeroIso M).hom.app t
  rw [Flow.ofTranslation_zeroIso_hom_app_app,
    TDA.Persistence.RealShift.zeroIso_hom_app]
  exact realModuleMap_eq M _ _

/-- The flow composition isomorphism at a module is the existing real-shift composition. -/
theorem realShift_compIso_app {R : Type u} [Ring R] (ε δ : ℝ≥0)
    (M : TDA.Persistence.PModule.{u,0,w} R ℝ) :
    ((realShift R).compIso ε δ).app M =
      TDA.Persistence.RealShift.compIso ε δ M := by
  unfold realShift
  apply Iso.ext
  apply NatTrans.ext
  funext t
  change (((Flow.ofTranslation realTranslation (ModuleCat.{w} R)).compIso ε δ).hom.app M).app t =
    (TDA.Persistence.RealShift.compIso ε δ M).hom.app t
  rw [Flow.ofTranslation_compIso_hom_app_app,
    TDA.Persistence.RealShift.compIso_hom_app]
  exact realModuleMap_eq M _ _

private theorem realShift_compIso_hom_app {R : Type u} [Ring R] (ε δ : ℝ≥0)
    (M : TDA.Persistence.PModule.{u,0,w} R ℝ) :
    ((realShift R).compIso ε δ).hom.app M =
      (TDA.Persistence.RealShift.compIso ε δ M).hom := by
  exact congrArg (fun e => e.hom) (realShift_compIso_app ε δ M)

/-- The flow unit at a module is the existing real-module transition. -/
theorem realShift_unit_app {R : Type u} [Ring R] (ε : ℝ≥0)
    (M : TDA.Persistence.PModule.{u,0,w} R ℝ) :
    ((realShift R).unit ε).app M = TDA.Persistence.RealShift.transition ε M := by
  unfold realShift
  apply NatTrans.ext
  funext t
  rw [Flow.ofTranslation_unit_app_app, TDA.Persistence.RealShift.transition_app]
  exact realModuleMap_eq M _ _

/-- Identify concrete real-module interleavings with interleavings over the shift flow. -/
def realInterleavingEquiv {R : Type u} [Ring R] (ε : ℝ≥0)
    (M N : TDA.Persistence.PModule.{u,0,w} R ℝ) :
    TDA.Persistence.RealInterleaving ε M N ≃ (realShift R).Interleaving ε M N where
  toFun i :=
    { φ := i.φ
      ψ := i.ψ
      φ_ψ := by
        simpa only [realShift_obj, realShift_compIso_hom_app, realShift_unit_app] using i.φ_ψ
      ψ_φ := by
        simpa only [realShift_obj, realShift_compIso_hom_app, realShift_unit_app] using i.ψ_φ }
  invFun i :=
    { φ := i.φ
      ψ := i.ψ
      φ_ψ := by
        simpa only [realShift_obj, realShift_compIso_hom_app, realShift_unit_app] using i.φ_ψ
      ψ_φ := by
        simpa only [realShift_obj, realShift_compIso_hom_app, realShift_unit_app] using i.ψ_φ }
  left_inv i := by
    apply TDA.Persistence.RealInterleaving.ext <;> rfl
  right_inv i := by
    apply Flow.Interleaving.ext <;> rfl

/-- Real-shift-flow distance is exactly the existing real interleaving distance. -/
theorem interleavingDist_realShift {R : Type u} [Ring R]
    (M N : TDA.Persistence.PModule.{u,0,w} R ℝ) :
    (realShift R).interleavingDist M N = TDA.Persistence.realInterleavingDistance M N := by
  apply le_antisymm
  · refine le_iInf₂ fun ε h => ?_
    exact Flow.interleavingDist_le_of_nonempty
      ((realInterleavingEquiv ε M N).nonempty_congr.mp h)
  · refine le_iInf₂ fun ε h => ?_
    exact TDA.Persistence.realInterleavingDistance_le_of_nonempty
      ((realInterleavingEquiv ε M N).nonempty_congr.mpr h)

end TDA.Stability
