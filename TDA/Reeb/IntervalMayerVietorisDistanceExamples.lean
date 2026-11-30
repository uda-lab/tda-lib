import TDA.Reeb.IntervalMayerVietorisDistance
import TDA.Reeb.CircleMayerVietorisExamples
import TDA.Reeb.IntervalSingularHomologyStabilityExamples
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Translation and discrimination for the graded Mayer–Vietoris distance

With coefficients in a nontrivial ring, a translate of a height on a nonempty compact space
has distance equal to the absolute displacement. A point and a circle at the same constant height
have infinite graded distance. Their degree-zero systems are naturally isomorphic over any ring.
-/

open CategoryTheory Limits AlgebraicTopology
open scoped NNReal ENNReal

namespace TDA.Reeb.Examples.IntervalMayerVietorisDistance

open OpenInterval
open IntervalSingularHomologyStability (pointAt isZero_obj_of_preimage_empty)
open CircleMayerVietoris (circleHeight circleSquare circleHeight_mem_ne
  circle_intervalMVδ_ne_zero_of_nontrivial)

noncomputable section

private theorem map_ne_zero_of_point (k : Type) [Ring k] [Nontrivial k]
    {X : Type} [TopologicalSpace X] (f : C(X, ℝ)) {I J : OpenInterval} (i : I ⟶ J)
    (x : (intervalPreimageTopCat f).obj I) :
    (intervalSingularHomology k 0 f).map i ≠ 0 := by
  intro hz
  let Y := (intervalPreimageTopCat f).obj J
  let R := ModuleCat.of k k
  let a : (intervalSingularHomology k 0 f).obj J ⟶ R :=
    singularHomology₀Desc Y R (fun _ => 𝟙 R) (IsLocallyConstant.const _)
  have he : intervalClass k f I x ≫ (intervalSingularHomology k 0 f).map i ≫ a = 𝟙 R := by
    rw [intervalClass_comp_map_assoc]
    exact singularHomology₀Class_comp_singularHomology₀Desc _ _ _ _ _
  rw [hz, zero_comp, comp_zero] at he
  have h1 := congrArg (fun m : R ⟶ R => m.hom (1 : k)) he
  simp at h1

private theorem ofReal_le_intervalMVDistance_add_const (k : Type) [Ring k] [Nontrivial k]
    {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : C(X, ℝ)) (t : ℝ) :
    ENNReal.ofReal t ≤ intervalMVDistance k f (f + ContinuousMap.const X t) := by
  refine le_intervalMVDistance_iff.2 fun ε ⟨w⟩ => ?_
  by_contra! hε
  have hlt : (ε : ℝ) < t := by
    rw [← ENNReal.ofReal_coe_nnreal] at hε
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.coe_nonneg).1 hε
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
  have hmin (y : X) : f x ≤ f y := hx (Set.mem_univ y)
  let b := f x + (t - ε) / 2
  let I := iio b
  let g := f + ContinuousMap.const X t
  have hxI : f x ∈ I := by change f x < b; dsimp [b]; linarith
  have hg (y : X) : g y ∉ thicken ε I := by
    change g y ∉ thicken ε (iio b)
    rw [thicken_iio]
    change ¬ f y + t < b + ε
    dsimp [b]
    linarith [hmin y]
  have hz := isZero_obj_of_preimage_empty k g (thicken ε I) hg
  have he := (w.degree 0).φ_ψ_app I
  have hφ : (w.degree 0).φ.app I = 0 := hz.eq_of_tgt _ _
  rw [hφ, zero_comp] at he
  exact map_ne_zero_of_point k f _ ⟨x, hxI⟩ he.symm

/-- A height and its translate by `t) on a nonempty compact space have distance `|t|`. -/
theorem intervalMVDistance_add_const (k : Type) [Ring k] [Nontrivial k]
    {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] (f : C(X, ℝ)) (t : ℝ) :
    intervalMVDistance k f (f + ContinuousMap.const X t) = ENNReal.ofReal |t| := by
  apply le_antisymm
  · apply intervalMVDistance_le_of_abs_sub_le k (abs_nonneg t)
    intro x
    change |f x - (f x + t)| ≤ |t|
    rw [sub_add_cancel_left, abs_neg]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact ofReal_le_intervalMVDistance_add_const k f t
  · have hback : f + ContinuousMap.const X t + ContinuousMap.const X (-t) = f := by
      ext
      simp
    rw [abs_of_neg (lt_of_not_ge ht), intervalMVDistance_comm k]
    simpa only [hback] using
      ofReal_le_intervalMVDistance_add_const k (f + ContinuousMap.const X t)
        (-t)

private def constPreimageHomeomorph {X : Type} [TopologicalSpace X]
    {c : ℝ} {I : OpenInterval} (hc : c ∈ I) :
    (intervalPreimageTopCat (ContinuousMap.const X c)).obj I ≃ₜ X where
  toFun x := x.1
  invFun x := ⟨x, hc⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private theorem not_isZero_circle_const (k : Type) [Ring k] [Nontrivial k] (c : ℝ) :
    ¬ IsZero ((intervalSingularHomology k 1 (ContinuousMap.const Circle c)).obj ⊤) := by
  intro hz
  let e : (intervalPreimageTopCat circleHeight).obj circleSquare.ne ≃ₜ Circle :=
    { toFun := Subtype.val
      invFun := fun z => ⟨z, circleHeight_mem_ne z⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let ec : (intervalPreimageTopCat (ContinuousMap.const Circle c)).obj ⊤ ≃ₜ Circle :=
    constPreimageHomeomorph (show c ∈ (⊤ : OpenInterval) from trivial)
  have he := ((singularHomologyFunctor (ModuleCat k) 1).obj (ModuleCat.of k k)).mapIso
    (TopCat.isoOfHomeo (e.trans ec.symm))
  exact circle_intervalMVδ_ne_zero_of_nontrivial k ((IsZero.of_iso hz he).eq_of_src _ _)

/-- The graded distance between a constant point and a constant circle is infinite. -/
theorem intervalMVDistance_point_circle_const (k : Type) [Ring k] [Nontrivial k] (c : ℝ) :
    intervalMVDistance k (pointAt c) (ContinuousMap.const Circle c) = ⊤ := by
  refine intervalMVDistance_eq_top_iff.2 fun ε => ⟨fun w => ?_⟩
  let i := w.degree 1
  let G := intervalSingularHomology k 1 (ContinuousMap.const Circle c)
  let I : OpenInterval := ⊤
  let P := (intervalPreimageTopCat (pointAt c)).obj (thicken ε I)
  have : Subsingleton P := ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  have hz : IsZero ((intervalSingularHomology k 1 (pointAt c)).obj (thicken ε I)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ P (by decide)
  have hψ : i.ψ.app I = 0 := hz.eq_of_tgt _ _
  have he := i.ψ_φ_app I
  change i.ψ.app I ≫ _ = G.map _ at he
  rw [hψ, zero_comp] at he
  have hI : thicken ε (thicken ε I) = I := by simp [I]
  let back : thicken ε (thicken ε I) ⟶ I := homOfLE hI.le
  have hid : (𝟙 (G.obj I)) = 0 := by
    rw [← G.map_id I, ← map_comp_map_of_interval G _ back, ← he, zero_comp]
  exact not_isZero_circle_const k c ((IsZero.iff_id_eq_zero _).2 hid)

private def constCircleToPoint (c : ℝ) :
    intervalPreimageTopCat (ContinuousMap.const Circle c) ⟶ intervalPreimageTopCat (pointAt c) where
  app I := TopCat.ofHom ⟨fun x => ⟨(), x.2⟩, continuous_const.subtype_mk _⟩
  naturality _ _ _ := by ext; rfl

/-- The constant circle and constant point have naturally isomorphic degree-zero systems. -/
def intervalSingularHomology₀CircleIsoPoint (k : Type) [Ring k] (c : ℝ) :
    intervalSingularHomology k 0 (ContinuousMap.const Circle c) ≅
      intervalSingularHomology k 0 (pointAt c) := by
  let F := (singularHomologyFunctor (ModuleCat k) 0).obj (ModuleCat.of k k)
  let α := Functor.whiskerRight (constCircleToPoint c) F
  letI (I : OpenInterval) : IsIso (α.app I) := by
    by_cases hc : c ∈ I
    · let CX := (intervalPreimageTopCat (ContinuousMap.const Circle c)).obj I
      let PX := (intervalPreimageTopCat (pointAt c)).obj I
      let eC : CX ≃ₜ Circle := constPreimageHomeomorph hc
      have : PathConnectedSpace CX := eC.symm.surjective.pathConnectedSpace eC.symm.continuous
      have : PathConnectedSpace PX :=
        IntervalSingularHomologyStability.pathConnectedSpace_pointAt c I hc
      let η := TopCat.singularHomology₀ε PX (ModuleCat.of k k)
      have h : α.app I ≫ η = TopCat.singularHomology₀ε CX (ModuleCat.of k k) :=
        singularHomology₀ε_naturality ((constCircleToPoint c).app I) _
      have : IsIso (α.app I ≫ η) := h ▸ inferInstanceAs
        (IsIso (TopCat.singularHomology₀ε CX (ModuleCat.of k k)))
      exact IsIso.of_isIso_comp_right (α.app I) η
    · exact (isZero_obj_of_preimage_empty k _ I (fun _ => hc)).isIso
        (isZero_obj_of_preimage_empty k _ I (fun _ => hc)) (α.app I)
  exact @asIso _ _ _ _ α (NatIso.isIso_of_isIso_app α)

/-- The constant point and circle have degree-zero interleaving distance zero. -/
theorem interleavingDistance₀_point_circle_const (k : Type) [Ring k] (c : ℝ) :
    interleavingDistance (intervalSingularHomology k 0 (pointAt c))
      (intervalSingularHomology k 0 (ContinuousMap.const Circle c)) = 0 :=
  interleavingDistance_eq_zero_of_iso (intervalSingularHomology₀CircleIsoPoint k c).symm

end

end TDA.Reeb.Examples.IntervalMayerVietorisDistance
