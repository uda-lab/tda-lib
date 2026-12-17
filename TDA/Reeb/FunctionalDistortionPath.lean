import Mathlib.Topology.Path
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.ContinuousMap.Algebra

universe u

namespace TDA.Reeb

open scoped NNReal ENNReal

noncomputable section

def heightPathRange {X : Type u} [TopologicalSpace X] {x x' : X}
    (f : C(X, ℝ)) (γ : Path x x') : Set ℝ :=
  Set.range (fun t : unitInterval => f (γ t))

private theorem heightPathRange_isCompact {X : Type u} [TopologicalSpace X]
    {x x' : X} (f : C(X, ℝ)) (γ : Path x x') :
    IsCompact (heightPathRange f γ) := by
  unfold heightPathRange
  exact isCompact_range (f.continuous.comp γ.continuous)

noncomputable def heightPathOscillation {X : Type u} [TopologicalSpace X]
    {x x' : X} (f : C(X, ℝ)) (γ : Path x x') : ℝ :=
  sSup (heightPathRange f γ) - sInf (heightPathRange f γ)

noncomputable def heightPathDistance {X : Type u} [TopologicalSpace X]
    (f : C(X, ℝ)) (x x' : X) : ℝ≥0∞ :=
  ⨅ γ : Path x x', ENNReal.ofReal (heightPathOscillation f γ)

theorem heightPathOscillation_abs_sub_le {X : Type u} [TopologicalSpace X]
    {x x' : X} (f : C(X, ℝ)) (γ : Path x x') (t : unitInterval) :
    |f (γ t) - f x| ≤ heightPathOscillation f γ := by
  let S := heightPathRange f γ
  have hcompact : IsCompact S := heightPathRange_isCompact f γ
  have hne : S.Nonempty := ⟨f (γ 0), ⟨0, rfl⟩⟩
  have hmin := hcompact.isLeast_sInf hne
  have hmax := hcompact.isGreatest_sSup hne
  have ht : f (γ t) ∈ S := ⟨t, rfl⟩
  have hx : f x ∈ S := by
    rw [← γ.source]
    exact ⟨0, rfl⟩
  unfold heightPathOscillation
  change |f (γ t) - f x| ≤ sSup S - sInf S
  apply abs_le.mpr
  constructor
  · linarith [hmin.2 (by simpa [S] using ht), hmax.2 (by simpa [S] using hx)]
  · linarith [hmax.2 (by simpa [S] using ht), hmin.2 (by simpa [S] using hx)]

theorem heightPathOscillation_add_const {X : Type u} [TopologicalSpace X]
    {x x' : X} (f : C(X, ℝ)) (c : ℝ) (γ : Path x x') :
    heightPathOscillation (f + ContinuousMap.const X c) γ = heightPathOscillation f γ := by
  let S := heightPathRange f γ
  have hcompact : IsCompact S := heightPathRange_isCompact f γ
  have hne : S.Nonempty := ⟨f (γ 0), ⟨0, rfl⟩⟩
  have hrange : heightPathRange (f + ContinuousMap.const X c) γ =
      (OrderIso.addRight c) '' S := by
    change Set.range (fun t : unitInterval => f (γ t) + c) =
      (fun z : ℝ => z + c) '' Set.range (fun t : unitInterval => f (γ t))
    exact Set.range_comp (fun z : ℝ => z + c) (fun t : unitInterval => f (γ t))
  unfold heightPathOscillation
  rw [hrange]
  rw [← (OrderIso.addRight c).map_csSup' hne hcompact.bddAbove]
  rw [← (OrderIso.addRight c).map_csInf' hne hcompact.bddBelow]
  simp [S, OrderIso.addRight_apply]

theorem heightPathDistance_self {X : Type u} [TopologicalSpace X]
    (f : C(X, ℝ)) (x : X) : heightPathDistance f x x = 0 := by
  unfold heightPathDistance
  apply le_antisymm
  · exact (iInf_le _ (Path.refl x)).trans_eq (by
      simp [heightPathOscillation, heightPathRange])
  · exact bot_le

private theorem heightPathOscillation_symm {X : Type u} [TopologicalSpace X]
    {x x' : X} (f : C(X, ℝ)) (γ : Path x x') :
    heightPathOscillation f γ.symm = heightPathOscillation f γ := by
  have hrange : heightPathRange f γ.symm = heightPathRange f γ := by
    unfold heightPathRange
    change Set.range ((fun t : unitInterval => f (γ t)) ∘ unitInterval.symm) = _
    exact EquivLike.range_comp _ unitInterval.symmHomeomorph
  rw [heightPathOscillation, heightPathOscillation, hrange]

theorem heightPathDistance_comm {X : Type u} [TopologicalSpace X]
    (f : C(X, ℝ)) (x x' : X) :
    heightPathDistance f x x' = heightPathDistance f x' x := by
  unfold heightPathDistance
  let e : Path x x' ≃ Path x' x :=
    Equiv.ofBijective (Path.symm : Path x x' → Path x' x) Path.symm_bijective
  refine Equiv.iInf_congr e ?_
  intro γ
  exact congrArg ENNReal.ofReal (heightPathOscillation_symm f γ)

theorem heightPathDistance_add_const {X : Type u} [TopologicalSpace X]
    (f : C(X, ℝ)) (c : ℝ) (x x' : X) :
    heightPathDistance (f + ContinuousMap.const X c) x x' = heightPathDistance f x x' := by
  unfold heightPathDistance
  refine iInf_congr ?_
  intro γ
  exact congrArg ENNReal.ofReal (heightPathOscillation_add_const f c γ)

theorem heightPathDistance_eq_top_of_noPath {X : Type u} [TopologicalSpace X]
    (f : C(X, ℝ)) {x x' : X} (h : IsEmpty (Path x x')) :
    heightPathDistance f x x' = ⊤ := by
  letI := h
  simp [heightPathDistance]

theorem heightPathDistance_eq_of_heightPreservingHomeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, ℝ)) (g : C(Y, ℝ)) (e : X ≃ₜ Y)
    (he : ∀ x, g (e x) = f x) (x x' : X) :
    heightPathDistance f x x' = heightPathDistance g (e x) (e x') := by
  let p : Path x x' ≃ Path (e x) (e x') := {
    toFun γ := γ.map e.continuous
    invFun γ := (γ.map e.symm.continuous).cast (by simp) (by simp)
    left_inv γ := by
      ext t
      simp [Path.map_coe]
    right_inv γ := by
      ext t
      simp [Path.map_coe]
  }
  have hrange (γ : Path x x') :
      heightPathRange f γ = heightPathRange g (p γ) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      simpa [p, Path.map_coe] using he (γ t)
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      simpa [p, Path.map_coe] using (he (γ t)).symm
  unfold heightPathDistance
  refine Equiv.iInf_congr p ?_
  intro γ
  rw [heightPathOscillation, heightPathOscillation, hrange]

end

end TDA.Reeb
