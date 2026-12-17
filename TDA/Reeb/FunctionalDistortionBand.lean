import TDA.Reeb.FunctionalDistortionPath
import Mathlib.Topology.Order.Compact
import Mathlib.Basic.ENNReal.Real

universe u

namespace TDA.Reeb

open scoped NNReal ENNReal

noncomputable section

structure HeightBandPath {X : Type u} [TopologicalSpace X]
    (f : C(X, ℝ)) (x x' : X) where
  lower : ℝ
  upper : ℝ
  lower_le_upper : lower ≤ upper
  path : Path x x'
  height_mem : ∀ t, f (path t) ∈ Set.Icc lower upper

noncomputable def heightPathBandDistance {X : Type u} [TopologicalSpace X]
    (f : C(X, ℝ)) (x x' : X) : ℝ≥0∞ :=
  ⨅ B : HeightBandPath f x x', ENNReal.ofReal (B.upper - B.lower)

private theorem heightPathRange_isCompact_band {X : Type u} [TopologicalSpace X]
    {x x' : X} (f : C(X, ℝ)) (γ : Path x x') :
    IsCompact (heightPathRange f γ) := by
  unfold heightPathRange
  exact isCompact_range (f.continuous.comp γ.continuous)

theorem heightPathDistance_eq_heightPathBandDistance {X : Type u}
    [TopologicalSpace X] (f : C(X, ℝ)) (x x' : X) :
    heightPathDistance f x x' = heightPathBandDistance f x x' := by
  apply le_antisymm
  · refine le_iInf fun B => ?_
    let S := heightPathRange f B.path
    have hcompact : IsCompact S := heightPathRange_isCompact_band f B.path
    have hne : S.Nonempty := ⟨f (B.path 0), ⟨0, rfl⟩⟩
    have hmin := hcompact.isLeast_sInf hne
    have hmax := hcompact.isGreatest_sSup hne
    have hlower : B.lower ≤ sInf S :=
      le_csInf hne (by
        rintro z ⟨t, rfl⟩
        exact (B.height_mem t).1)
    have hupper : sSup S ≤ B.upper :=
      csSup_le hne (by
        rintro z ⟨t, rfl⟩
        exact (B.height_mem t).2)
    have hwidth : heightPathOscillation f B.path ≤ B.upper - B.lower := by
      unfold heightPathOscillation
      change sSup S - sInf S ≤ B.upper - B.lower
      linarith
    exact (iInf_le _ B.path).trans (ENNReal.ofReal_le_ofReal hwidth)
  · refine le_iInf fun γ => ?_
    let S := heightPathRange f γ
    have hcompact : IsCompact S := heightPathRange_isCompact_band f γ
    have hne : S.Nonempty := ⟨f (γ 0), ⟨0, rfl⟩⟩
    have hmin := hcompact.isLeast_sInf hne
    have hmax := hcompact.isGreatest_sSup hne
    let B : HeightBandPath f x x' := {
      lower := sInf S
      upper := sSup S
      lower_le_upper := by
        exact hmax.2 hmin.1
      path := γ
      height_mem := by
        intro t
        exact ⟨hmin.2 ⟨t, rfl⟩, hmax.2 ⟨t, rfl⟩⟩
    }
    have hle := iInf_le
      (fun C : HeightBandPath f x x' => ENNReal.ofReal (C.upper - C.lower)) B
    simpa [heightPathBandDistance, B, S, heightPathOscillation] using hle

theorem heightPathDistance_lt_iff {X : Type u} [TopologicalSpace X]
    {f : C(X, ℝ)} {x x' : X} {c : ℝ≥0∞} :
    heightPathDistance f x x' < c ↔
      ∃ γ : Path x x', ENNReal.ofReal (heightPathOscillation f γ) < c := by
  change (⨅ γ : Path x x', ENNReal.ofReal (heightPathOscillation f γ)) < c ↔ _
  exact iInf_lt_iff

theorem heightPathBandDistance_lt_iff {X : Type u} [TopologicalSpace X]
    {f : C(X, ℝ)} {x x' : X} {c : ℝ≥0∞} :
    heightPathDistance f x x' < c ↔
      ∃ B : HeightBandPath f x x', ENNReal.ofReal (B.upper - B.lower) < c := by
  rw [heightPathDistance_eq_heightPathBandDistance]
  change (⨅ B : HeightBandPath f x x', ENNReal.ofReal (B.upper - B.lower)) < c ↔ _
  exact iInf_lt_iff

end

end TDA.Reeb
