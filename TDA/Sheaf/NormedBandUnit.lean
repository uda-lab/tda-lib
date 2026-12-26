import TDA.Sheaf.NormedBand
import TDA.Sheaf.PointDetection

/-!
# The derived unit of the forget-middle projection of band chains

For a normed group `E` in `Type` and `a b : ℝ`, `NormedBand.Z E a b` is the space of chains
`{(x, y, z) | dist x y ≤ a ∧ dist y z ≤ b}` with its projections

* `pr₁₂ E a b : Z E a b ⟶ D E a`, `(x, y, z) ↦ (x, y)`;
* `pr₂₃ E a b : Z E a b ⟶ D E b`, `(x, y, z) ↦ (y, z)`;
* `pr₁₃ E a b : Z E a b ⟶ D E (a + b)`, `(x, y, z) ↦ (x, z)`.

They satisfy `pr₁₂ ≫ q a = pr₂₃ ≫ p b` (`pr₁₂_q`), `pr₁₃ ≫ p (a + b) = pr₁₂ ≫ p a` (`pr₁₃_p`) and
`pr₁₃ ≫ q (a + b) = pr₂₃ ≫ q b` (`pr₁₃_q`). In a proper space `pr₂₃` and `pr₁₃` are proper. The
fibre of `pr₁₃` over `(x, z)` is the lens of `x` and `z`, embedded by `lensEmb`
(`range_lensEmb`).

* `isIso_derivedUnit_of_compactFibres` applies to a closed map `f : X ⟶ Y` with a common map
  `r : X ⟶ A` to a regular space. For every fibre there must be a map `i : K ⟶ X` from a compact
  Hausdorff space with that fibre as its range and `i ≫ r` inducing. If each `K ⟶ pt` has an
  invertible derived unit, then the derived unit `𝟭 ⟶ f⁻¹ ⋙ Rf_*` is an isomorphism.
* `isIso_derivedUnit_toPt_of_isCompact_convex`: for a nonempty compact convex subset `K` of a
  finite-dimensional real normed space, the derived unit of `K ⟶ pt` is an isomorphism.
* `isIso_derivedUnit_pr₁₃`: on a finite-dimensional real normed space, for `0 ≤ a` and `0 ≤ b`,
  the derived unit of `pr₁₃ E a b` is an isomorphism. The lens fibres are nonempty for every
  point of the band of radius `a + b`, the boundary `dist x z = a + b` and `a = b = 0` included
  (`lens_nonempty_iff`).

The degree bounds of `TDA.Sheaf.CompactConvexAmplitude` are not used: invertibility of the unit
comes from the coordinate projections of `TDA.Sheaf.CompactConvexProjection`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Metric

namespace TDA.Sheaf

section fibres

variable (k : Type) [Ring k] {X Y A : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]

/-- **The derived unit of a closed map, detected on compact fibres.** Let `f : X ⟶ Y` be a
closed map and `r : X ⟶ A` a map to a regular space. Suppose that every fibre `f ⁻¹' {y}` is the
range of a map `i : K ⟶ X` from a compact Hausdorff space with `i ≫ r` inducing, and that the
derived unit of `K ⟶ pt` is an isomorphism. Then the derived unit of `f` is an isomorphism. -/
theorem isIso_derivedUnit_of_compactFibres [RegularSpace A] {f : X ⟶ Y} (hf : IsClosedMap f)
    (r : X ⟶ A)
    (hfib : ∀ y : Y, ∃ (K : TopCat.{0}) (_ : CompactSpace K) (_ : T2Space K) (i : K ⟶ X),
      IsInducing (i ≫ r) ∧ Set.range i = f ⁻¹' {y} ∧
        ∀ [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) K)],
          IsIso (derivedUnit k (toPt K))) :
    IsIso (derivedUnit k f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  rw [isIso_iff_forall_isIso_pullbackPlus_pt]
  intro y
  obtain ⟨K, _, _, i, hi, hrange, hK⟩ := hfib y
  let instK : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) K) := .standard _
  have w : i ≫ f = toPt K ≫ ptOf y := TopCat.ext fun x => by
    have hx : i x ∈ f ⁻¹' {y} := hrange ▸ Set.mem_range_self x
    exact hx
  have := isIso_baseChange_of_compactFibre k hf y i r hi hrange w
  have : IsIso (derivedUnit k (toPt K)) := hK
  have h₁ : IsIso ((pullbackPlus k (ptOf y)).map ((derivedUnit k f).app N) ≫
      (baseChange k w).app ((pullbackPlus k f).obj N)) := by
    rw [derivedUnit_baseChange]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((baseChange k w).app ((pullbackPlus k f).obj N))

end fibres

section convex

variable (k : Type) [Ring k] [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

omit [(u v : ℝ) → HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)] in
private theorem isIso_unit_comp {X Y Z : TopCat.{0}}
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso (derivedUnit k f)] [IsIso (derivedUnit k g)] :
    IsIso (derivedUnit k (f ≫ g)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro B
  rw [derivedUnit_comp_app']
  infer_instance

/-- A continuous bijection from a compact space to a Hausdorff space is an isomorphism of
`TopCat`. -/
private theorem isIso_of_bijective {X Y : TopCat.{0}} [CompactSpace X] [T2Space Y] (f : X ⟶ Y)
    (hf : Function.Bijective f) : IsIso f := by
  have h : IsHomeomorph f :=
    isHomeomorph_iff_continuous_bijective.mpr ⟨f.hom.continuous, hf⟩
  change IsIso (TopCat.isoOfHomeo h.homeomorph).hom
  infer_instance

/-- **The derived unit of a nonempty compact convex set.** For a nonempty compact convex subset
`K` of a finite-dimensional real normed space, the derived unit `𝟭 ⟶ (toPt K)⁻¹ ⋙ RΓ(K; -)` is an
isomorphism: `RΓ(K; -)` of a constant complex is that complex. -/
theorem isIso_derivedUnit_toPt_of_isCompact_convex {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hne : K.Nonempty) [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of K))] :
    IsIso (derivedUnit k (toPt (TopCat.of K))) := by
  let V := Fin (Module.finrank ℝ E)
  let a : E ≃L[ℝ] (V → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let L : E →ₗ[ℝ] PUnit.{1} × (V → ℝ) := (LinearMap.inr ℝ PUnit.{1} (V → ℝ)).comp a.toLinearMap
  have hL : Continuous L := by
    change Continuous fun x => ((0 : PUnit.{1}), a x)
    fun_prop
  let C : Set (PUnit.{1} × (V → ℝ)) := L '' K
  let S : Set PUnit.{1} := Prod.fst '' C
  have hcC : IsCompact C := hc.image hL
  have hvC : Convex ℝ C := hv.linear_image L
  let instC : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of C)) := .standard _
  let instS : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of S)) := .standard _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : CompactSpace S := isCompact_iff_compactSpace.mp (hcC.image continuous_fst)
  let i : TopCat.of K ⟶ TopCat.of C :=
    TopCat.ofHom ⟨fun x => ⟨L x.1, Set.mem_image_of_mem L x.2⟩, by fun_prop⟩
  have hi : IsIso i := by
    refine isIso_of_bijective i ⟨fun x y hxy => ?_, ?_⟩
    · have h := congrArg (fun w : C => w.1.2) hxy
      exact Subtype.ext (a.injective h)
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hS : IsIso (toPt (TopCat.of S)) := by
    refine isIso_of_bijective _ ⟨fun x y _ => Subsingleton.elim _ _, fun _ => ?_⟩
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨(L x).1, L x, Set.mem_image_of_mem L hx, rfl⟩, Subsingleton.elim _ _⟩
  have := CompactConvexProjection.isIso_derivedUnit_project_pi k hcC hvC
  have hfac : toPt (TopCat.of K) =
      i ≫ CompactConvexProjection.project C ≫ toPt (TopCat.of S) := rfl
  rw [hfac]
  have := isIso_derivedUnit k i
  have := isIso_derivedUnit k (toPt (TopCat.of S))
  have := isIso_unit_comp k (CompactConvexProjection.project C) (toPt (TopCat.of S))
  exact isIso_unit_comp k i (CompactConvexProjection.project C ≫ toPt (TopCat.of S))

end convex

namespace NormedBand

section spaces

variable (E : Type) [NormedAddCommGroup E]

/-- The space of chains of two bands. -/
abbrev Z (a b : ℝ) : TopCat.{0} := TopCat.of (bandChain E a b)

/-- The projection `(x, y, z) ↦ (x, y)` of the chains. -/
def pr₁₂ (a b : ℝ) : Z E a b ⟶ D E a :=
  TopCat.ofHom ⟨fun w => ⟨(w.1.1, w.1.2.1), w.2.1⟩, by fun_prop⟩

/-- The projection `(x, y, z) ↦ (y, z)` of the chains. -/
def pr₂₃ (a b : ℝ) : Z E a b ⟶ D E b :=
  TopCat.ofHom ⟨forgetFirst a b, continuous_forgetFirst a b⟩

/-- The projection `(x, y, z) ↦ (x, z)` of the chains. -/
def pr₁₃ (a b : ℝ) : Z E a b ⟶ D E (a + b) :=
  TopCat.ofHom ⟨forgetMiddle a b, continuous_forgetMiddle a b⟩

/-- The inclusion of the chains into the triple product. -/
def toProd₃ (a b : ℝ) : Z E a b ⟶ TopCat.of (E × E × E) :=
  TopCat.ofHom ⟨fun w => w.1, by fun_prop⟩

variable {E}

@[simp]
lemma coe_pr₁₂_apply (a b : ℝ) (w : Z E a b) :
    ((pr₁₂ E a b w : band E a) : E × E) = (w.1.1, w.1.2.1) := rfl

@[simp]
lemma coe_pr₂₃_apply (a b : ℝ) (w : Z E a b) :
    ((pr₂₃ E a b w : band E b) : E × E) = (w.1.2.1, w.1.2.2) := rfl

@[simp]
lemma coe_pr₁₃_apply (a b : ℝ) (w : Z E a b) :
    ((pr₁₃ E a b w : band E (a + b)) : E × E) = (w.1.1, w.1.2.2) := rfl

variable (E)

/-- The central square of the chains. -/
theorem pr₁₂_q (a b : ℝ) : pr₁₂ E a b ≫ q E a = pr₂₃ E a b ≫ p E b := rfl

/-- The first legs of the outer triangle. -/
theorem pr₁₃_p (a b : ℝ) : pr₁₃ E a b ≫ p E (a + b) = pr₁₂ E a b ≫ p E a := rfl

/-- The second legs of the outer triangle. -/
theorem pr₁₃_q (a b : ℝ) : pr₁₃ E a b ≫ q E (a + b) = pr₂₃ E a b ≫ q E b := rfl

/-- In a proper space `pr₂₃` is proper. -/
theorem isProperMap_pr₂₃ [ProperSpace E] (a b : ℝ) : IsProperMap (pr₂₃ E a b) :=
  isProperMap_forgetFirst a b

/-- In a proper space `pr₁₃` is proper. -/
theorem isProperMap_pr₁₃ [ProperSpace E] (a b : ℝ) : IsProperMap (pr₁₃ E a b) :=
  isProperMap_forgetMiddle a b

/-- The lens of `x` and `z`, embedded in the chains as the fibre of `pr₁₃` over `(x, z)`. -/
def lensEmb (a b : ℝ) (v : D E (a + b)) : TopCat.of (lens v.1.1 v.1.2 a b) ⟶ Z E a b :=
  TopCat.ofHom ⟨fun y => ⟨(v.1.1, y.1, v.1.2), mem_bandChain_iff_mem_lens.2 y.2⟩, by fun_prop⟩

variable {E}

@[simp]
lemma coe_lensEmb_apply (a b : ℝ) (v : D E (a + b)) (y : TopCat.of (lens v.1.1 v.1.2 a b)) :
    ((lensEmb E a b v y : bandChain E a b) : E × E × E) = (v.1.1, y.1, v.1.2) := rfl

/-- The range of `lensEmb E a b v` is the fibre of `pr₁₃ E a b` over `v`. -/
theorem range_lensEmb (a b : ℝ) (v : D E (a + b)) :
    Set.range (lensEmb E a b v) = pr₁₃ E a b ⁻¹' {v} := by
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.ext rfl
  · intro hw
    obtain ⟨h₁, h₂, h₃⟩ := (forgetMiddle_eq_iff w v).1 hw
    exact ⟨⟨w.1.2.1, h₃⟩, Subtype.ext (Prod.ext h₁.symm (Prod.ext rfl h₂.symm))⟩

/-- `lensEmb E a b v` followed by the inclusion into the triple product is inducing. -/
theorem isInducing_lensEmb_toProd₃ (a b : ℝ) (v : D E (a + b)) :
    IsInducing (lensEmb E a b v ≫ toProd₃ E a b) :=
  ((((isEmbedding_prodMkRight v.1.1).comp (isEmbedding_prodMkLeft v.1.2)).isInducing.comp
    IsInducing.subtypeVal :
    IsInducing (((fun u : E × E => (v.1.1, u)) ∘ fun y : E => (y, v.1.2)) ∘
      (Subtype.val : lens v.1.1 v.1.2 a b → E))))

end spaces

section unit

variable (k : Type) [Ring k] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

/-- **The derived unit of `pr₁₃` is an isomorphism.** On a finite-dimensional real normed space,
for `0 ≤ a` and `0 ≤ b`, the derived unit `𝟭 ⟶ pr₁₃⁻¹ ⋙ R(pr₁₃)_*` on `D⁺(Sh (D E (a + b)))` is
an isomorphism: `pr₁₃` is proper with nonempty compact convex fibres. -/
theorem isIso_derivedUnit_pr₁₃ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E (a + b)))] :
    IsIso (derivedUnit k (pr₁₃ E a b)) := by
  refine isIso_derivedUnit_of_compactFibres k (isProperMap_pr₁₃ E a b).isClosedMap
    (toProd₃ E a b) (fun v => ?_)
  have hcompact : IsCompact (lens v.1.1 v.1.2 a b) := isCompact_lens _ _ a b
  refine ⟨TopCat.of (lens v.1.1 v.1.2 a b), isCompact_iff_compactSpace.mp hcompact, inferInstance,
    lensEmb E a b v, isInducing_lensEmb_toProd₃ a b v, range_lensEmb a b v, ?_⟩
  intro _
  exact isIso_derivedUnit_toPt_of_isCompact_convex k hcompact (convex_lens _ _ a b)
    ((lens_nonempty_iff ha hb).2 v.2)

end unit

end NormedBand

end TDA.Sheaf
