import TDA.Sheaf.BandAmplitude
import TDA.Sheaf.ClosedEmbedding
import TDA.Sheaf.CompactConvexProjection
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Amplitude of derived sections on compact convex sets

Degrees are those of the canonical t-structure on `D⁺`, as in `TDA.Sheaf.BandAmplitude`. The
coefficients are complexes of sheaves of `k`-modules, for a ring `k`.

* `isLE_pushforwardPlus_obj_of_isClosedEmbedding`: the derived direct image along a closed
  embedding keeps `IsLE n`.
* `isLE_pushforwardPlus_comp_obj`: a bound for `Rg_* (Rf_* G)` is a bound for `R(f ≫ g)_* G`.
* `IntervalFibration.isLE_pushforwardPlus_obj`: the derived direct image along an interval
  fibration sends `IsLE n` to `IsLE (n + 1)`. The stalk at `y` is `RΓ` of the fibre interval
  (`IntervalFibration.stalkFormula`), which has this bound (`isLE_pushforwardPlus_toPt_Icc`).
* `isLE_pushforwardPlus_toPt_of_isCompact_convex`: for a compact convex `C ⊆ V → ℝ` with `V`
  finite, `RΓ(C; -)` sends `IsLE n` to `IsLE (n + Nat.card V)`. The coordinates are forgotten one
  at a time; each projection of a compact convex set onto its image is an interval fibration
  (`CompactConvexProjection.intervalFibration`).
* `isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank`: the same bound with
  `Module.finrank ℝ E` for a compact convex subset of a finite-dimensional real normed space `E`.
* `isGE_isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank`: amplitude `[0, finrank ℝ E]`.

The bounds hold for the empty set and for a point as well. They say nothing about invertibility
of a derived unit.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology

namespace TDA.Sheaf

section general

variable {k : Type} [Ring k] {X Y Z : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

/-- The derived direct image along a closed embedding does not raise degrees. -/
theorem isLE_pushforwardPlus_obj_of_isClosedEmbedding {f : X ⟶ Y} (hf : IsClosedEmbedding f)
    (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X)) (n : ℤ) [G.IsLE n] :
    ((pushforwardPlus k f).obj G).IsLE n := by
  have := preservesFiniteColimits_pushforward_of_isClosedEmbedding k hf
  exact isLE_rightDerivedFunctorPlus_obj_of_exact (TopologicalSheaf.pushforward (ModuleCat.{0} k) f) G n

/-- A bound for `Rg_* (Rf_* G)` is a bound for `R(f ≫ g)_* G`. -/
theorem isLE_pushforwardPlus_comp_obj [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z) (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X)) (m : ℤ)
    [((pushforwardPlus k g).obj ((pushforwardPlus k f).obj G)).IsLE m] :
    ((pushforwardPlus k (f ≫ g)).obj G).IsLE m := by
  have : ((pushforwardPlus k f ⋙ pushforwardPlus k g).obj G).IsLE m := ‹_›
  exact DerivedCategory.Plus.TStructure.t.isLE_of_iso
    ((asIso (pushforwardPlusComp k f g)).app G).symm m

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

/-- **Direct image along an interval fibration raises degrees by at most one.** If
`G ∈ D⁺(Sh X)` lies in degrees `≤ n`, then `Rπ_* G` lies in degrees `≤ n + 1`. -/
theorem IntervalFibration.isLE_pushforwardPlus_obj {π : X ⟶ Y} (hπ : IntervalFibration π)
    (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X)) (n : ℤ) [G.IsLE n] :
    ((pushforwardPlus k π).obj G).IsLE (n + 1) := by
  rw [plus_isLE_iff]
  intro i hi
  let M := (DerivedCategory.Plus.homologyFunctor _ i).obj ((pushforwardPlus k π).obj G)
  refine (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero M.toMathlib).2 ?_
  intro y
  classical
  letI := pullback_additive k (ptOf y)
  letI := pullback_preservesFiniteLimits k (ptOf y)
  letI := (TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
    (ptOf y)).leftAdjoint_preservesColimits
  letI := pullback_additive k (hπ.e y)
  letI := pullback_preservesFiniteLimits k (hπ.e y)
  letI := (TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
    (hπ.e y)).leftAdjoint_preservesColimits
  have h : IsZero ((TopologicalSheaf.pullback (ModuleCat.{0} k) (ptOf y)).obj M) := by
    obtain ⟨e₁⟩ := nonempty_homology_rightDerivedFunctorPlus_of_exact
      (TopologicalSheaf.pullback (ModuleCat.{0} k) (ptOf y)) ((pushforwardPlus k π).obj G) i
    let e₂ := (DerivedCategory.Plus.homologyFunctor _ i).mapIso ((hπ.stalkFormula k y).app G)
    have := isLE_rightDerivedFunctorPlus_obj_of_exact
      (TopologicalSheaf.pullback (ModuleCat.{0} k) (hπ.e y)) G n
    have : ((pullbackPlus k (hπ.e y) ⋙ pushforwardPlus k (toPt _)).obj G).IsLE (n + 1) :=
      isLE_pushforwardPlus_toPt_Icc ((pullbackPlus k (hπ.e y)).obj G) n
    exact (DerivedCategory.Plus.isZero_homology_of_isLE _ (n + 1) i hi).of_iso (e₁.symm ≪≫ e₂)
  let stalk := TopologicalSheaf.forget (ModuleCat.{0} k) pt ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) PUnit.unit
  let sky := skyscraperSheafFunctor (X := pt) (C := ModuleCat.{0} k) PUnit.unit
  let adj := stalkSkyscraperSheafAdjunction (X := pt) (C := ModuleCat.{0} k) PUnit.unit
  letI : PreservesLimits sky := adj.rightAdjoint_preservesLimits
  letI : sky.Additive := Functor.additive_of_preserves_binary_products sky
  letI : stalk.Additive := adj.left_adjoint_additive
  exact (Functor.map_isZero stalk h).of_iso
    (stalkPullbackSheafIso k (ptOf y) M PUnit.unit)

end general

section convex

variable (k : Type) [Ring k] [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

/-- The last coordinate split off from a function on `Option U`. -/
private def splitOption (U : Type) : (Option U → ℝ) ≃L[ℝ] (U → ℝ) × ℝ :=
  let ev : (Option U → ℝ) ≃L[ℝ] ℝ × (U → ℝ) :=
    { toLinearEquiv := LinearEquiv.piOptionEquivProd ℝ
      continuous_toFun := (continuous_apply none).prodMk
        (continuous_pi fun v => continuous_apply (some v))
      continuous_invFun := continuous_pi fun v => by
        cases v
        · exact continuous_fst
        · change Continuous (fun p : ℝ × (U → ℝ) => p.2 _)
          fun_prop }
  ev.trans (ContinuousLinearEquiv.prodComm ℝ ℝ (U → ℝ))

/-- **Cohomological dimension of a compact convex set.** For a compact convex `C ⊆ V → ℝ` with
`V` finite, if `G ∈ D⁺(Sh C)` lies in degrees `≤ n`, then `RΓ(C; G)` lies in degrees
`≤ n + Nat.card V`. -/
theorem isLE_pushforwardPlus_toPt_of_isCompact_convex {V : Type} [Finite V] {C : Set (V → ℝ)}
    (hc : IsCompact C) (hv : Convex ℝ C)
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of C))]
    (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of C))) (n : ℤ) [G.IsLE n] :
    ((pushforwardPlus k (toPt (TopCat.of C))).obj G).IsLE (n + Nat.card V) := by
  let P (V : Type) := ∀ (C : Set (V → ℝ)), IsCompact C → Convex ℝ C →
    ∀ [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of C))]
      (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of C))) (n : ℤ) [G.IsLE n],
      ((pushforwardPlus k (toPt (TopCat.of C))).obj G).IsLE (n + Nat.card V)
  suffices h : P V from h C hc hv G n
  apply Finite.induction_empty_option (P := P) _ _ _ V
  · intro U W e ih C hc hv _ G n _
    let a : (W → ℝ) ≃L[ℝ] (U → ℝ) := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : U => ℝ) e.symm
    let D := a '' C
    let instD : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of D)) := .standard _
    let i : TopCat.of C ≅ TopCat.of D := TopCat.isoOfHomeo (a.toHomeomorph.image C)
    have hi : IsClosedEmbedding i.hom := (TopCat.homeoOfIso i).isClosedEmbedding
    have := isLE_pushforwardPlus_obj_of_isClosedEmbedding hi G n
    have h := @ih D (hc.image a.continuous) (hv.linear_image a.toLinearMap) instD
      ((pushforwardPlus k i.hom).obj G) n _
    rw [Nat.card_congr e] at h
    have hfac : toPt (TopCat.of C) = i.hom ≫ toPt (TopCat.of D) := rfl
    rw [hfac]
    exact isLE_pushforwardPlus_comp_obj i.hom (toPt _) G _
  · intro C hc _ _ G n _
    let : CompactSpace C := isCompact_iff_compactSpace.mp hc
    have hemb : IsClosedEmbedding (toPt (TopCat.of C)) :=
      (toPt (TopCat.of C)).hom.continuous.isClosedEmbedding fun a b _ =>
        Subtype.ext (Subsingleton.elim _ _)
    have := isLE_pushforwardPlus_obj_of_isClosedEmbedding hemb G n
    simpa using this
  · intro U _ ih C hc hv _ G n _
    let a : (Option U → ℝ) ≃L[ℝ] (U → ℝ) × ℝ := splitOption U
    let D := a '' C
    let B := Prod.fst '' D
    let instD : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of D)) := .standard _
    let instB : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of B)) := .standard _
    have hd : IsCompact D := hc.image a.continuous
    have hD : Convex ℝ D := hv.linear_image a.toLinearMap
    let i : TopCat.of C ≅ TopCat.of D := TopCat.isoOfHomeo (a.toHomeomorph.image C)
    have hi : IsClosedEmbedding i.hom := (TopCat.homeoOfIso i).isClosedEmbedding
    have := isLE_pushforwardPlus_obj_of_isClosedEmbedding hi G n
    have := (CompactConvexProjection.intervalFibration hd hD).isLE_pushforwardPlus_obj
      ((pushforwardPlus k i.hom).obj G) n
    have h := @ih B (hd.image continuous_fst) (hD.linear_image (LinearMap.fst _ _ _)) instB
      ((pushforwardPlus k (CompactConvexProjection.project D)).obj
        ((pushforwardPlus k i.hom).obj G)) (n + 1) _
    have hcard : n + 1 + (Nat.card U : ℤ) = n + (Nat.card (Option U) : ℤ) := by
      rw [Finite.card_option]
      push_cast
      ring
    rw [hcard] at h
    have hfac : toPt (TopCat.of C) =
        i.hom ≫ CompactConvexProjection.project D ≫ toPt (TopCat.of B) := rfl
    rw [hfac]
    have := isLE_pushforwardPlus_comp_obj (CompactConvexProjection.project D) (toPt (TopCat.of B))
      ((pushforwardPlus k i.hom).obj G) (n + Nat.card (Option U))
    exact isLE_pushforwardPlus_comp_obj i.hom
      (CompactConvexProjection.project D ≫ toPt (TopCat.of B)) G _

/-- **Cohomological dimension of a compact convex set in a finite-dimensional space.** For a
compact convex subset `K` of a finite-dimensional real normed space `E`, if `G ∈ D⁺(Sh K)` lies
in degrees `≤ n`, then `RΓ(K; G)` lies in degrees `≤ n + finrank ℝ E`. -/
theorem isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of K))]
    (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of K))) (n : ℤ) [G.IsLE n] :
    ((pushforwardPlus k (toPt (TopCat.of K))).obj G).IsLE (n + Module.finrank ℝ E) := by
  let a : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let D := a '' K
  let instD : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of D)) := .standard _
  let i : TopCat.of K ≅ TopCat.of D := TopCat.isoOfHomeo (a.toHomeomorph.image K)
  have hi : IsClosedEmbedding i.hom := (TopCat.homeoOfIso i).isClosedEmbedding
  have := isLE_pushforwardPlus_obj_of_isClosedEmbedding hi G n
  have h := isLE_pushforwardPlus_toPt_of_isCompact_convex k (hc.image a.continuous)
    (hv.linear_image a.toLinearMap) ((pushforwardPlus k i.hom).obj G) n
  rw [Nat.card_fin] at h
  have hfac : toPt (TopCat.of K) = i.hom ≫ toPt (TopCat.of D) := rfl
  rw [hfac]
  exact isLE_pushforwardPlus_comp_obj i.hom (toPt _) G _

/-- **Amplitude `[0, finrank ℝ E]` of `RΓ` on a compact convex set.** If `G ∈ D⁺(Sh K)` lies in
degrees `[m, n]`, then `RΓ(K; G)` lies in degrees `[m, n + finrank ℝ E]`. -/
theorem isGE_isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hc : IsCompact K) (hv : Convex ℝ K)
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of K))]
    (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of K))) (m n : ℤ)
    [G.IsGE m] [G.IsLE n] :
    ((pushforwardPlus k (toPt (TopCat.of K))).obj G).IsGE m ∧
      ((pushforwardPlus k (toPt (TopCat.of K))).obj G).IsLE (n + Module.finrank ℝ E) :=
  have := pushforward_additive k (toPt (TopCat.of K))
  ⟨isGE_rightDerivedFunctorPlus_obj _ G m,
    isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank k hc hv G n⟩

end convex

end TDA.Sheaf
