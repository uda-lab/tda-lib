import TDA.Sheaf.BandBoundedConvolutionProduct
import TDA.Sheaf.BoundedBandDistance

/-!
# Witnesses for closed-interval convolution

The band comparison transports both witness maps and their augmentation
equations. The induced equivalence preserves the infimum of admissible radii.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal

namespace TDA.Sheaf.BandConvolution

section Transport

variable {D : Type*} [Category* D]
  {T C T₂ C₂ : D ⥤ D} (e : T ≅ C) (E : T₂ ≅ C₂)
  (ν : T ⋙ T ≅ T₂) (μ : C ⋙ C ≅ C₂)

private theorem map_inverse_product
    (h : ν.hom ≫ E.hom = (e.hom ◫ e.hom) ≫ μ.hom) :
    μ.inv ≫ e.inv ◫ e.inv = E.inv ≫ ν.inv := by
  have idh : (e.hom ◫ e.hom) ≫ e.inv ◫ e.inv = 𝟙 (T ⋙ T) := by
    rw [← NatTrans.exchange, e.hom_inv_id]
    ext X
    simp
  have sq := congrArg (fun m => E.inv ≫ ν.inv ≫ m ≫ μ.inv ≫ (e.inv ◫ e.inv)) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    idh, Category.comp_id] at sq
  exact sq

private theorem transported_equation_iff
    (α : T₂ ⟶ 𝟭 D) (β : C₂ ⟶ 𝟭 D)
    (product : ν.hom ≫ E.hom = (e.hom ◫ e.hom) ≫ μ.hom)
    (augmentation : E.hom ≫ β = α)
    {X Y : D} (f : T.obj X ⟶ Y) (g : T.obj Y ⟶ X) :
    μ.inv.app X ≫ C.map (e.inv.app X ≫ f) ≫ e.inv.app Y ≫ g = β.app X ↔
      ν.inv.app X ≫ T.map f ≫ g = α.app X := by
  have hμ := NatTrans.congr_app (map_inverse_product e E ν μ product) X
  simp only [NatTrans.comp_app, NatTrans.hcomp_app, Functor.comp_obj] at hμ
  have hα : E.inv.app X ≫ α.app X = β.app X := by
    rw [← augmentation, NatTrans.comp_app, Iso.inv_hom_id_app_assoc]
  have hnat : C.map f ≫ e.inv.app Y = e.inv.app (T.obj X) ≫ T.map f :=
    e.inv.naturality f
  have h : μ.inv.app X ≫ C.map (e.inv.app X ≫ f) ≫ e.inv.app Y ≫ g =
      E.inv.app X ≫ ν.inv.app X ≫ T.map f ≫ g := by
    simp only [Functor.map_comp, Category.assoc, reassoc_of% hnat]
    -- Express horizontal composition in the other order using naturality.
    rw [reassoc_of% (e.inv.naturality (e.inv.app X)), reassoc_of% hμ]
  rw [h, ← hα]
  exact ⟨(cancel_epi (E.inv.app X)).mp, congrArg (E.inv.app X ≫ ·)⟩

end Transport

/-- The two maps at a fixed radius, with equations for their composites at the sum radius. -/
structure ConvolutionWitnessData {D : Type*} [Category* D] {C C₂ : D ⥤ D}
    (product : C ⋙ C ≅ C₂) (augmentation : C₂ ⟶ 𝟭 D) (F G : D) where
  hom : C.obj F ⟶ G
  inv : C.obj G ⟶ F
  hom_inv : product.inv.app F ≫ C.map hom ≫ inv = augmentation.app F
  inv_hom : product.inv.app G ≫ C.map inv ≫ hom = augmentation.app G

/-- Transport convolution witnesses through natural isomorphisms commuting with the
product and augmentation. -/
def ConvolutionWitnessData.equivOfIso {D : Type*} [Category* D] {T C T₂ C₂ : D ⥤ D}
    (e : T ≅ C) (E : T₂ ≅ C₂) (ν : T ⋙ T ≅ T₂) (μ : C ⋙ C ≅ C₂)
    (α : T₂ ⟶ 𝟭 D) (β : C₂ ⟶ 𝟭 D)
    (product : ν.hom ≫ E.hom = (e.hom ◫ e.hom) ≫ μ.hom)
    (augmentation : E.hom ≫ β = α) (F G : D) :
    ConvolutionWitnessData ν α F G ≃ ConvolutionWitnessData μ β F G where
  toFun w :=
    ⟨e.inv.app F ≫ w.hom, e.inv.app G ≫ w.inv,
      (transported_equation_iff e E ν μ α β product augmentation w.hom w.inv).mpr w.hom_inv,
      (transported_equation_iff e E ν μ α β product augmentation w.inv w.hom).mpr w.inv_hom⟩
  invFun w :=
    ⟨e.hom.app F ≫ w.hom, e.hom.app G ≫ w.inv,
      (transported_equation_iff e E ν μ α β product augmentation _ _).mp (by
        simpa only [Iso.inv_hom_id_app_assoc] using w.hom_inv),
      (transported_equation_iff e E ν μ α β product augmentation _ _).mp (by
        simpa only [Iso.inv_hom_id_app_assoc] using w.inv_hom)⟩
  left_inv w := by
    cases w
    simp only [Iso.hom_inv_id_app_assoc]
  right_inv w := by
    cases w
    simp only [Iso.inv_hom_id_app_assoc]

private theorem composeAugmentationSquare {C : Type*} [Category* C]
    {A A' B B' I : C} (e : A ⟶ B) (e' : A' ⟶ B') (r : A ⟶ A') (s : B ⟶ B')
    (u : B' ⟶ I) (v : A' ⟶ I) (hr : r ≫ e' = e ≫ s) (hu : e' ≫ u = v) :
    e ≫ (s ≫ u) = r ≫ v :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) hr.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) hu)))

private theorem radiusInf_congr {W V : ℝ≥0 → Type*}
    (h : ∀ r, Nonempty (W r) ↔ Nonempty (V r)) :
    (⨅ (r : ℝ≥0) (_ : Nonempty (W r)), (r : ℝ≥0∞)) =
      ⨅ (r : ℝ≥0) (_ : Nonempty (V r)), (r : ℝ≥0∞) := by
  simp only [h]

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space a b))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]

set_option quotPrecheck false in
local notation "D⁺[" k "]" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)

set_option quotPrecheck false in
local notation "Dᵇ[" k "]" => DerivedCategory.Bounded (TopologicalSheaf (ModuleCat.{0} k) realLine)

section Plus

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space a b))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))] in
/-- The bounded-below augmentation by scalar restriction to radius zero and the unit. -/
def convolutionAug {r : ℝ} (hr : 0 ≤ r) : convolutionPlus k r ⟶ 𝟭 _ :=
  convolutionRestr k hr ≫ (convolutionZeroIso k).hom

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space a b))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))] in
/-- The comparison identifies the augmentation maps on bounded-below complexes. -/
theorem bandIsoConvolutionPlus_aug {r : ℝ} (hr : 0 ≤ r) :
    (bandIsoConvolutionPlus k r).hom ≫ convolutionAug k hr = aug k hr :=
  composeAugmentationSquare _ _ _ _ _ _ (bandIsoConvolutionPlus_restr k hr)
    (bandIsoConvolutionPlus_unit k)

/-- A radius-`r` convolution witness on bounded-below complexes. -/
abbrev ConvolutionWitness {r : ℝ} (hr : 0 ≤ r) (F G : D⁺[k]) :=
  ConvolutionWitnessData (convolutionCompPlus k hr hr)
    (convolutionAug k (add_nonneg hr hr)) F G

variable {k} {r : ℝ} {hr : 0 ≤ r} {F G : D⁺[k]}

private def bandWitnessView : Witness k hr F G ≃
    ConvolutionWitnessData (TComp k hr hr) (aug k (add_nonneg hr hr)) F G where
  toFun w := ⟨w.hom, w.inv, w.hom_inv, w.inv_hom⟩
  invFun w := ⟨w.hom, w.inv, w.hom_inv, w.inv_hom⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- Transport both radius-`r` witness maps across the comparison. -/
def convolutionWitnessEquiv : Witness k hr F G ≃ ConvolutionWitness k hr F G :=
  bandWitnessView.trans
    (ConvolutionWitnessData.equivOfIso (bandIsoConvolutionPlus k r)
      (bandIsoConvolutionPlus k (r + r))
      (TComp k hr hr) (convolutionCompPlus k hr hr) (aug k (add_nonneg hr hr))
      (convolutionAug k (add_nonneg hr hr))
      (bandIsoConvolutionPlus_comp k hr hr) (bandIsoConvolutionPlus_aug k (add_nonneg hr hr)) F G)

variable (k) in
/-- The extended infimum of radii admitting a convolution witness on bounded-below complexes. -/
def convolutionDistance (F G : D⁺[k]) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : Nonempty (ConvolutionWitness k r.coe_nonneg F G)), (r : ℝ≥0∞)

variable (k) in
/-- The convolution and band distances on bounded-below complexes agree. -/
theorem convolutionDistance_eq (F G : D⁺[k]) :
    convolutionDistance k F G = distance (k := k) F G :=
  radiusInf_congr fun r =>
    (convolutionWitnessEquiv (k := k) (hr := r.coe_nonneg) (F := F) (G := G)).symm.nonempty_congr

end Plus

section Bounded

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space a b))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))] in
/-- The augmentation on bounded complexes, by scalar restriction to radius zero and the unit. -/
def convolutionAugBounded {r : ℝ} (hr : 0 ≤ r) : convolutionBounded k r ⟶ 𝟭 _ :=
  convolutionRestrBounded k hr ≫ (convolutionZeroIsoBounded k).hom

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space a b))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))] in
/-- The comparison identifies the augmentation maps on bounded complexes. -/
theorem bandIsoConvolutionBounded_aug {r : ℝ} (hr : 0 ≤ r) :
    (bandIsoConvolutionBounded k r).hom ≫ convolutionAugBounded k hr = augB k hr :=
  (composeAugmentationSquare _ _ _ _ _ _ (bandIsoConvolutionBounded_restr k hr)
    (bandIsoConvolutionBounded_unit k)).trans (augB_eq k hr).symm

/-- A radius-`r` convolution witness on bounded complexes. -/
abbrev ConvolutionWitnessBounded {r : ℝ} (hr : 0 ≤ r) (F G : Dᵇ[k]) :=
  ConvolutionWitnessData (convolutionCompBounded k hr hr)
    (convolutionAugBounded k (add_nonneg hr hr)) F G

variable {k} {r : ℝ} {hr : 0 ≤ r} {F G : Dᵇ[k]}

private def bandWitnessViewBounded : WitnessB k hr F G ≃
    ConvolutionWitnessData (TCompB k hr hr) (augB k (add_nonneg hr hr)) F G where
  toFun w := ⟨w.hom, w.inv, w.hom_inv, w.inv_hom⟩
  invFun w := ⟨w.hom, w.inv, w.hom_inv, w.inv_hom⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- Transport both radius-`r` witness maps across the comparison. -/
def convolutionWitnessBoundedEquiv : WitnessB k hr F G ≃ ConvolutionWitnessBounded k hr F G :=
  bandWitnessViewBounded.trans
    (ConvolutionWitnessData.equivOfIso (bandIsoConvolutionBounded k r)
      (bandIsoConvolutionBounded k (r + r))
      (TCompB k hr hr) (convolutionCompBounded k hr hr) (augB k (add_nonneg hr hr))
      (convolutionAugBounded k (add_nonneg hr hr))
      (bandIsoConvolutionBounded_comp k hr hr)
      (bandIsoConvolutionBounded_aug k (add_nonneg hr hr)) F G)

variable (k) in
/-- The extended infimum of radii admitting a convolution witness on bounded complexes. -/
def convolutionDistanceBounded (F G : Dᵇ[k]) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : Nonempty (ConvolutionWitnessBounded k r.coe_nonneg F G)), (r : ℝ≥0∞)

variable (k) in
/-- The convolution and band distances on bounded complexes agree. -/
theorem convolutionDistanceBounded_eq (F G : Dᵇ[k]) :
    convolutionDistanceBounded k F G = distanceB (k := k) F G := by
  rw [distanceB_eq_iInf]
  exact radiusInf_congr fun r =>
    (convolutionWitnessBoundedEquiv (k := k) (hr := r.coe_nonneg)
      (F := F) (G := G)).symm.nonempty_congr

end Bounded

end TDA.Sheaf.BandConvolution
