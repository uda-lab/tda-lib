import TDA.Stability.FlowTranslation
import TDA.Stability.FlowInterleavingDistance
import TDA.Reeb.InterleavingDistance

/-!
# Interval-precosheaf smoothing as a strong flow

The existing interval-precosheaf smoothing and interleaving distance (DMP15-v1,
Definitions 4.1, 4.4, 4.14 and Proposition 4.16) identify with the generic strong-flow
construction. The concrete definitions and proofs remain in `TDA.Reeb`.
-/

open CategoryTheory
open scoped NNReal

universe v u

namespace TDA.Stability

private theorem intervalMap_eq {C : Type u} [Category.{v} C]
    (F : TDA.Reeb.OpenInterval ⥤ C) {I J : TDA.Reeb.OpenInterval} (f g : I ⟶ J) :
    F.map f = F.map g :=
  congrArg F.map (Subsingleton.elim f g)

/-- The order translation of open intervals given by the existing thickening. -/
def intervalThickening : Translation TDA.Reeb.OpenInterval where
  toFun ε :=
    ⟨TDA.Reeb.OpenInterval.thicken ε, TDA.Reeb.OpenInterval.thicken_monotone ε⟩
  apply_le_apply {a b} h I := TDA.Reeb.OpenInterval.thicken_le_thicken_of_le h I
  apply_zero_le I := by simp [TDA.Reeb.OpenInterval.thicken_zero]
  le_apply_zero I := by simp [TDA.Reeb.OpenInterval.thicken_zero]
  apply_apply_le a b I := by
    apply le_of_eq
    change TDA.Reeb.OpenInterval.thicken b (TDA.Reeb.OpenInterval.thicken a I) =
      TDA.Reeb.OpenInterval.thicken (a + b) I
    exact TDA.Reeb.OpenInterval.thicken_thicken' a b I
  le_apply_apply a b I := by
    apply le_of_eq
    change TDA.Reeb.OpenInterval.thicken (a + b) I =
      TDA.Reeb.OpenInterval.thicken b (TDA.Reeb.OpenInterval.thicken a I)
    exact (TDA.Reeb.OpenInterval.thicken_thicken' a b I).symm

/-- The strong flow on interval precosheaves induced by `intervalThickening`. -/
def intervalSmoothing (C : Type u) [Category.{v} C] :
    Flow (TDA.Reeb.OpenInterval ⥤ C) :=
  Flow.ofTranslation intervalThickening C

/-- The flow endofunctor is the existing precosheaf smoothing. -/
theorem intervalSmoothing_obj {C : Type u} [Category.{v} C] (ε : ℝ≥0) :
    (intervalSmoothing C).obj ε = TDA.Reeb.smoothing ε := rfl

/-- The flow order map is the existing smoothing map. -/
theorem intervalSmoothing_le {C : Type u} [Category.{v} C] {ε δ : ℝ≥0} (h : ε ≤ δ) :
    (intervalSmoothing C).le h = TDA.Reeb.smoothingMap h := by
  apply NatTrans.ext
  funext F
  apply NatTrans.ext
  funext I
  exact intervalMap_eq F _ _

/-- The flow zero isomorphism is the existing smoothing zero isomorphism. -/
theorem intervalSmoothing_zeroIso {C : Type u} [Category.{v} C] :
    (intervalSmoothing C).zeroIso = TDA.Reeb.smoothingZeroIso := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  apply NatTrans.ext
  funext I
  exact intervalMap_eq F _ _

/-- The flow composition isomorphism is the existing smoothing composition isomorphism. -/
theorem intervalSmoothing_compIso {C : Type u} [Category.{v} C] (ε δ : ℝ≥0) :
    (intervalSmoothing C).compIso ε δ = TDA.Reeb.smoothingCompIso ε δ := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  apply NatTrans.ext
  funext I
  exact intervalMap_eq F _ _

/-- The flow unit is the existing smoothing unit. -/
theorem intervalSmoothing_unit {C : Type u} [Category.{v} C] (ε : ℝ≥0) :
    (intervalSmoothing C).unit ε = TDA.Reeb.smoothingUnit ε := by
  unfold intervalSmoothing
  apply NatTrans.ext
  funext F
  apply NatTrans.ext
  funext I
  rw [Flow.ofTranslation_unit_app_app, TDA.Reeb.smoothingUnit_app_app]
  exact intervalMap_eq F _ _

/-- Identify concrete precosheaf interleavings with interleavings over the smoothing flow. -/
def intervalInterleavingEquiv {C : Type u} [Category.{v} C] (ε : ℝ≥0)
    (F G : TDA.Reeb.OpenInterval ⥤ C) :
    TDA.Reeb.Interleaving ε F G ≃ (intervalSmoothing C).Interleaving ε F G where
  toFun i :=
    { φ := i.φ
      ψ := i.ψ
      φ_ψ := by
        simpa only [intervalSmoothing_obj, intervalSmoothing_compIso, intervalSmoothing_unit]
          using i.φ_ψ
      ψ_φ := by
        simpa only [intervalSmoothing_obj, intervalSmoothing_compIso, intervalSmoothing_unit]
          using i.ψ_φ }
  invFun i :=
    { φ := i.φ
      ψ := i.ψ
      φ_ψ := by
        simpa only [intervalSmoothing_obj, intervalSmoothing_compIso, intervalSmoothing_unit]
          using i.φ_ψ
      ψ_φ := by
        simpa only [intervalSmoothing_obj, intervalSmoothing_compIso, intervalSmoothing_unit]
          using i.ψ_φ }
  left_inv i := by
    apply TDA.Reeb.Interleaving.ext <;> rfl
  right_inv i := by
    apply Flow.Interleaving.ext <;> rfl

/-- Smoothing-flow distance is exactly the existing interval-precosheaf distance. -/
theorem interleavingDist_intervalSmoothing {C : Type u} [Category.{v} C]
    (F G : TDA.Reeb.OpenInterval ⥤ C) :
    (intervalSmoothing C).interleavingDist F G = TDA.Reeb.interleavingDistance F G := by
  apply le_antisymm
  · refine le_iInf₂ fun ε h => ?_
    exact Flow.interleavingDist_le_of_nonempty
      ((intervalInterleavingEquiv ε F G).nonempty_congr.mp h)
  · refine le_iInf₂ fun ε h => ?_
    exact TDA.Reeb.interleavingDistance_le_of_nonempty
      ((intervalInterleavingEquiv ε F G).nonempty_congr.mpr h)

end TDA.Stability
