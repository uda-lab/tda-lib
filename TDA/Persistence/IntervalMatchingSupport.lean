import TDA.Persistence.IntervalMatching
import TDA.Persistence.RealInterleaving

/-!
# Interleavings of two matched support modules

The symmetric overlap conditions give coefficient-preserving comparison maps
whose composites are the support-module structure maps.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence.IntervalMatching

open CategoryTheory RealShift
open scoped NNReal Classical

variable {k : Type u} [Field k] {ε : ℝ≥0}

private def shiftSupport (T : Set ℝ) : Set ℝ :=
  {t | t + (ε : ℝ) ∈ T}

private theorem shiftSupport_ordConnected {T : Set ℝ} (hT : T.OrdConnected) :
    (shiftSupport (ε := ε) T).OrdConnected := by
  refine ⟨?_⟩
  intro a ha c hc b hb
  change a + (ε : ℝ) ∈ T at ha
  change c + (ε : ℝ) ∈ T at hc
  apply hT.out ha hc
  exact ⟨by simpa [add_comm] using add_le_add_left hb.1 (ε : ℝ),
    by simpa [add_comm] using add_le_add_left hb.2 (ε : ℝ)⟩

private noncomputable def supportComparison {S T : Set ℝ}
    (hS : S.OrdConnected) (hT : T.OrdConnected)
    (hclose : directedClose ε S T) :
    SupportInterval.module (k := k) S hS ⟶
      (shift ε).obj (SupportInterval.module (k := k) T hT) := by
  let U := shiftSupport (ε := ε) T
  have hU : U.OrdConnected := shiftSupport_ordConnected (ε := ε) hT
  have hcompat : ∀ p q, p ≤ q → p ∈ S → q ∈ U → (q ∈ S ↔ p ∈ U) := by
    intro p q hpq hp hq
    change q + (ε : ℝ) ∈ T at hq
    obtain ⟨hqs, hpt⟩ := hclose.1 p q hpq hp hq
    exact ⟨fun _ => hpt, fun _ => hqs⟩
  change SupportInterval.module (k := k) S hS ⟶
    SupportInterval.module (k := k) U hU
  exact SupportInterval.comparison S U hS hU 1 hcompat

private theorem supportComparison_app_val {S T : Set ℝ}
    (hS : S.OrdConnected) (hT : T.OrdConnected)
    (hclose : directedClose ε S T) (t : ℝ)
    (x : (SupportInterval.module (k := k) S hS).obj t) :
    (((supportComparison (k := k) hS hT hclose).app t).hom x).val =
      if t + (ε : ℝ) ∈ T then x.val else 0 := by
  classical
  let U := shiftSupport (ε := ε) T
  have hU : U.OrdConnected := shiftSupport_ordConnected (ε := ε) hT
  have hcompat : ∀ p q, p ≤ q → p ∈ S → q ∈ U → (q ∈ S ↔ p ∈ U) := by
    intro p q hpq hp hq
    change q + (ε : ℝ) ∈ T at hq
    obtain ⟨hqs, hpt⟩ := hclose.1 p q hpq hp hq
    exact ⟨fun _ => hpt, fun _ => hqs⟩
  change (((SupportInterval.comparison S U hS hU 1 hcompat).app t).hom x).val =
    if t ∈ U then x.val else 0
  simpa using SupportInterval.comparison_app_val S U hS hU 1 hcompat t x

/-- A `2ε`-thin support has zero transition by `2ε` on its support module. -/
theorem transition_eq_zero_of_twoThin {S : Set ℝ}
    (hS : S.OrdConnected) (hthin : twoThin ε S) :
    transition (ε + ε) (SupportInterval.module (k := k) S hS) = 0 := by
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  have hnot : ¬ (t ∈ S ∧ t + ((ε + ε : ℝ≥0) : ℝ) ∈ S) := by
    rintro ⟨ht, ht2⟩
    exact hthin t ht (by simpa [NNReal.coe_add, add_assoc] using ht2)
  have hz := SupportInterval.structureMap_eq_zero_of_not_mem (k := k) S hS
    (le_add_of_nonneg_right (ε + ε).coe_nonneg) hnot
  change structureMapLinear (SupportInterval.module (k := k) S hS)
    (le_add_of_nonneg_right (ε + ε).coe_nonneg) = 0
  exact hz

private theorem compIso_app_val {S : Set ℝ} (hS : S.OrdConnected)
    (t : ℝ) (x : (SupportInterval.module (k := k) S hS).obj ((t + (ε : ℝ)) + (ε : ℝ))) :
    (((compIso ε ε (SupportInterval.module (k := k) S hS)).hom.app t).hom x).val =
      if t + ((ε + ε : ℝ≥0) : ℝ) ∈ S then x.val else 0 := by
  rw [RealShift.compIso_hom_app]
  have heq : (t + (ε : ℝ)) + (ε : ℝ) =
      t + ((ε + ε : ℝ≥0) : ℝ) := by simp [NNReal.coe_add, add_assoc]
  change (structureMapLinear (SupportInterval.module (k := k) S hS)
    (leOfHom (eqToHom heq)) x).val = _
  exact SupportInterval.structureMap_val S hS (leOfHom (eqToHom (show
    (t + (ε : ℝ)) + (ε : ℝ) = t + ((ε + ε : ℝ≥0) : ℝ) by
      simp [NNReal.coe_add, add_assoc]))) x

/-- Symmetrically close supports give an `ε`-interleaving of their modules. -/
noncomputable def matchedSupportInterleaving {S T : Set ℝ}
    (hS : S.OrdConnected) (hT : T.OrdConnected)
    (hclose : epsilonClose ε S T) :
    RealInterleaving ε (SupportInterval.module (k := k) S hS)
      (SupportInterval.module (k := k) T hT) := by
  let φ := supportComparison (k := k) hS hT hclose.1
  let ψ := supportComparison (k := k) hT hS hclose.2
  refine RealInterleaving.ofApp φ ψ ?_ ?_
  · intro t
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    let lhs := ((compIso ε ε (SupportInterval.module (k := k) S hS)).hom.app t).hom
      ((ψ.app (t + (ε : ℝ))).hom ((φ.app t).hom x))
    let rhs := ((transition (ε + ε) (SupportInterval.module (k := k) S hS)).app t).hom x
    change lhs.val = rhs.val
    have hφ := supportComparison_app_val (k := k) hS hT hclose.1 t x
    have hψ := supportComparison_app_val (k := k) hT hS hclose.2
      (t + (ε : ℝ)) ((φ.app t).hom x)
    have hcomp := compIso_app_val (k := k) hS t
      ((ψ.app (t + (ε : ℝ))).hom ((φ.app t).hom x))
    have hrhs : rhs.val =
        if t + ((ε + ε : ℝ≥0) : ℝ) ∈ S then x.val else 0 := by
      change (((transition (ε + ε) (SupportInterval.module (k := k) S hS)).app t).hom x).val = _
      rw [RealShift.transition_app]
      exact SupportInterval.structureMap_val S hS
        (le_add_of_nonneg_right (ε + ε).coe_nonneg) x
    rw [hcomp, hψ, hφ, hrhs]
    by_cases ht : t ∈ S
    · by_cases ht2 : t + (ε : ℝ) + (ε : ℝ) ∈ S
      · have ht2right : t + ((ε : ℝ) + (ε : ℝ)) ∈ S := by
          simpa [add_assoc] using ht2
        have hmid : t + (ε : ℝ) ∈ T := hclose.1.2 t ht ht2
        simp [ht2, ht2right, hmid, NNReal.coe_add]
      · have ht2right : t + ((ε : ℝ) + (ε : ℝ)) ∉ S := by
          intro h
          apply ht2
          simpa [add_assoc] using h
        simp [ht2right, NNReal.coe_add]
    · simp [SupportInterval.val_eq_zero, ht, NNReal.coe_add, add_assoc]
  · intro t
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    let lhs := ((compIso ε ε (SupportInterval.module (k := k) T hT)).hom.app t).hom
      ((φ.app (t + (ε : ℝ))).hom ((ψ.app t).hom x))
    let rhs := ((transition (ε + ε) (SupportInterval.module (k := k) T hT)).app t).hom x
    change lhs.val = rhs.val
    have hψ := supportComparison_app_val (k := k) hT hS hclose.2 t x
    have hφ := supportComparison_app_val (k := k) hS hT hclose.1
      (t + (ε : ℝ)) ((ψ.app t).hom x)
    have hcomp := compIso_app_val (k := k) hT t
      ((φ.app (t + (ε : ℝ))).hom ((ψ.app t).hom x))
    have hrhs : rhs.val =
        if t + ((ε + ε : ℝ≥0) : ℝ) ∈ T then x.val else 0 := by
      change (((transition (ε + ε) (SupportInterval.module (k := k) T hT)).app t).hom x).val = _
      rw [RealShift.transition_app]
      exact SupportInterval.structureMap_val T hT
        (le_add_of_nonneg_right (ε + ε).coe_nonneg) x
    rw [hcomp, hφ, hψ, hrhs]
    by_cases ht : t ∈ T
    · by_cases ht2 : t + (ε : ℝ) + (ε : ℝ) ∈ T
      · have ht2right : t + ((ε : ℝ) + (ε : ℝ)) ∈ T := by
          simpa [add_assoc] using ht2
        have hmid : t + (ε : ℝ) ∈ S := hclose.2.2 t ht ht2
        simp [ht2, ht2right, hmid, NNReal.coe_add]
      · have ht2right : t + ((ε : ℝ) + (ε : ℝ)) ∉ T := by
          intro h
          apply ht2
          simpa [add_assoc] using h
        simp [ht2right, NNReal.coe_add]
    · simp [SupportInterval.val_eq_zero, ht, NNReal.coe_add, add_assoc]

end TDA.Persistence.IntervalMatching
