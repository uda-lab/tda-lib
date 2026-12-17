import TDA.Reeb.FunctionalDistortionDistance
import TDA.Reeb.GeometricInterleavingEquivalence
import TDA.Reeb.HeightMapPair

/-!
# Functional distortion bounds geometric interleaving

A finite-radius functional-distortion witness gives a height-map pair at every strictly larger
radius. Its paths come from strict slack in the ENNReal path-distance infimum. For graph objects,
the resulting interval-component interleaving transfers to the existing geometric interleaving
distance.
-/

open Set CategoryTheory
open scoped NNReal ENNReal

universe u

namespace TDA.Reeb

namespace FunctionalDistortionWitness

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X, ℝ)} {g : C(Y, ℝ)} {r r' : ℝ≥0}

/-- A witness at `r` gives a `HeightMapPair` at every radius strictly larger than `r`. -/
def toHeightMapPair (w : FunctionalDistortionWitness f g r) (hrr : r < r') :
    HeightMapPair f g r' where
  φ := w.φ
  ψ := w.ψ
  hφ x := (w.hφ x).trans (by exact_mod_cast hrr.le)
  hψ y := (w.hψ y).trans (by exact_mod_cast hrr.le)
  hψφ x := by
    let p : X × Y := (x, w.φ x)
    let q : X × Y := (w.ψ (w.φ x), w.φ x)
    have hp : p ∈ functionalDistortionCorrespondence w.φ w.ψ :=
      Or.inl ⟨x, rfl⟩
    have hq : q ∈ functionalDistortionCorrespondence w.φ w.ψ :=
      Or.inr ⟨w.φ x, rfl⟩
    have hfd := w.distortion.1 p q hp hq
    have hfd' : heightPathDistance f x (w.ψ (w.φ x)) ≤
        ((r + r : ℝ≥0) : ℝ≥0∞) := by
      simpa [p, q, heightPathDistance_self] using hfd
    have hstrict : heightPathDistance f x (w.ψ (w.φ x)) <
        ((r' + r' : ℝ≥0) : ℝ≥0∞) :=
      hfd'.trans_lt (ENNReal.coe_lt_coe.2 (add_lt_add hrr hrr))
    obtain ⟨γ, hγ⟩ := heightPathDistance_lt_iff.1 hstrict
    have hosc_nonneg : 0 ≤ heightPathOscillation f γ :=
      (abs_nonneg _).trans
        (heightPathOscillation_abs_sub_le f γ (0 : unitInterval))
    have hosc : heightPathOscillation f γ < ((r' + r' : ℝ≥0) : ℝ) :=
      (ENNReal.ofReal_lt_coe_iff hosc_nonneg).1 hγ
    refine ⟨γ, fun t => ?_⟩
    change |f (γ t) - f x| ≤ ((r' + r' : ℝ≥0) : ℝ)
    exact (heightPathOscillation_abs_sub_le f γ t).trans hosc.le
  hφψ y := by
    let p : X × Y := (w.ψ y, y)
    let q : X × Y := (w.ψ y, w.φ (w.ψ y))
    have hp : p ∈ functionalDistortionCorrespondence w.φ w.ψ :=
      Or.inr ⟨y, rfl⟩
    have hq : q ∈ functionalDistortionCorrespondence w.φ w.ψ :=
      Or.inl ⟨w.ψ y, rfl⟩
    have hfd := w.distortion.2 p q hp hq
    have hfd' : heightPathDistance g y (w.φ (w.ψ y)) ≤
        ((r + r : ℝ≥0) : ℝ≥0∞) := by
      simpa [p, q, heightPathDistance_self] using hfd
    have hstrict : heightPathDistance g y (w.φ (w.ψ y)) <
        ((r' + r' : ℝ≥0) : ℝ≥0∞) :=
      hfd'.trans_lt (ENNReal.coe_lt_coe.2 (add_lt_add hrr hrr))
    obtain ⟨γ, hγ⟩ := heightPathDistance_lt_iff.1 hstrict
    have hosc_nonneg : 0 ≤ heightPathOscillation g γ :=
      (abs_nonneg _).trans
        (heightPathOscillation_abs_sub_le g γ (0 : unitInterval))
    have hosc : heightPathOscillation g γ < ((r' + r' : ℝ≥0) : ℝ) :=
      (ENNReal.ofReal_lt_coe_iff hosc_nonneg).1 hγ
    refine ⟨γ, fun t => ?_⟩
    change |g (γ t) - g y| ≤ ((r' + r' : ℝ≥0) : ℝ)
    exact (heightPathOscillation_abs_sub_le g γ t).trans hosc.le

end FunctionalDistortionWitness

namespace RGraph

/-- Every graph-object functional-distortion witness bounds the existing geometric
interleaving distance by its radius, by taking the strict-radius limit through the component
precosheaves. -/
theorem geometricInterleavingDistance_le_dFD (A B : RGraphCat) :
    geometricInterleavingDistance A B ≤ dFD A B := by
  apply (le_dFD_iff A B).2
  intro r hw
  obtain ⟨w⟩ := hw
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hrb
  by_cases hb : b = ⊤
  · simp [hb]
  · obtain ⟨r', hrr', hr'b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrb
    have pair := w.toHeightMapPair (ENNReal.coe_lt_coe.1 hrr')
    have hgeo : geometricInterleavingDistance A B ≤ (r' : ℝ≥0∞) := by
      rw [geometricInterleavingDistance_eq_interleavingDistance,
        cosheafFunctor_obj_obj, cosheafFunctor_obj_obj]
      exact pair.interleavingDistance_le
    exact hgeo.trans hr'b.le

end RGraph

end TDA.Reeb
