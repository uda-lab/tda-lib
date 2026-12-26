import TDA.Sheaf.ClosedKernelImage
import TDA.Sheaf.NormedBandWitness

/-!
# Convolution with the constant sheaf on a closed ball

For field coefficients, convolution tensors externally with the closed-ball kernel and takes
the derived proper-support direct image along addition. In a proper normed group the output
map on the kernel cylinder is proper. In the coordinates `(u,x) = (y-x,x)` its correspondence
is the band correspondence. Restricting the kernel and evaluating at radius zero give the
radius maps and augmentation. In finite real dimension the comparison preserves the band
amplitude bound.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Metric Topology

namespace TDA.Sheaf.NormedBand

section Geometry

variable (E : Type) [NormedAddCommGroup E]

/-- The addition map on the ambient product. -/
def additionMap : TopCat.of (E × E) ⟶ space E :=
  TopCat.ofHom ⟨fun z => z.1 + z.2, continuous_fst.add continuous_snd⟩

/-- The addition cylinder with increment in the closed radius-`a` ball. -/
abbrev additionCylinder (a : ℝ) : TopCat.{0} :=
  closedCylinder (X := space E) (closedBall (0 : E) a) (space E)

/-- The initial point of a step in addition coordinates. -/
abbrev cylinderInput (a : ℝ) : additionCylinder E a ⟶ space E :=
  TopCat.prodSnd (X := TopCat.of (closedBall (0 : E) a)) (Y := space E)

/-- The endpoint of a step in addition coordinates. -/
abbrev cylinderOutput (a : ℝ) : additionCylinder E a ⟶ space E :=
  closedCylinderInclusion (X := space E) (closedBall (0 : E) a) (space E) ≫ additionMap E

/-- Inclusion of addition cylinders for nested balls. -/
abbrev cylinderMap {a b : ℝ} (h : a ≤ b) : additionCylinder E a ⟶ additionCylinder E b :=
  closedCylinderMap (X := space E) (closedBall_subset_closedBall h) (space E)

private theorem sub_mem_closedBall (a : ℝ) (x y : E) :
    y - x ∈ closedBall (0 : E) a ↔ dist x y ≤ a := by
  rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]

/-- The band shear `(x,y) ↦ (y-x,x)` with inverse `(u,x) ↦ (x,u+x)`. -/
def shear (a : ℝ) : D E a ≃ₜ additionCylinder E a where
  toFun z := (⟨z.1.2 - z.1.1, (sub_mem_closedBall E a _ _).mpr z.2⟩, z.1.1)
  invFun z := ⟨(z.2, z.1.1 + z.2), (sub_mem_closedBall E a _ _).mp (by
    simpa only [add_sub_cancel_right] using z.1.2)⟩
  left_inv z := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv z := Prod.ext (Subtype.ext (add_sub_cancel_right _ _)) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear preserves the input. -/
theorem shear_input (a : ℝ) :
    (TopCat.isoOfHomeo (shear E a)).hom ≫ cylinderInput E a = p E a := rfl

/-- The shear preserves the output. -/
theorem shear_output (a : ℝ) :
    (TopCat.isoOfHomeo (shear E a)).hom ≫ cylinderOutput E a = q E a :=
  TopCat.ext fun _ => sub_add_cancel _ _

/-- The output on the closed kernel cylinder is proper when closed balls are compact. -/
theorem isProperMap_cylinderOutput [ProperSpace E] (a : ℝ) : IsProperMap (cylinderOutput E a) :=
  (isProperMap_q E a).comp (shear E a).symm.isProperMap

private theorem zeroOutput : cylinderInput E 0 = cylinderOutput E 0 :=
  TopCat.ext fun z => by
    have h : (z.1 : E) = 0 := dist_le_zero.mp z.1.2
    exact ((congrArg (· + z.2) h).trans (zero_add _)).symm

private def zeroCylinderHomeo : additionCylinder E 0 ≃ₜ space E where
  toFun := Prod.snd
  invFun x := (⟨0, by simp⟩, x)
  left_inv z := Prod.ext (Subtype.ext (dist_le_zero.mp z.1.2).symm) rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd
  continuous_invFun := continuous_const.prodMk continuous_id

private instance isIso_zeroOutput : IsIso (cylinderOutput E 0) := by
  rw [← zeroOutput]
  exact (TopCat.isoOfHomeo (zeroCylinderHomeo E)).isIso_hom

end Geometry

variable (k : Type) [Field k] (E : Type) [NormedAddCommGroup E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (E × E)))]

set_option quotPrecheck false in
local notation "D₊" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))

/-- Convolution on `D⁺` with the constant scalar sheaf on the closed ball. -/
def convolutionPlus (a : ℝ) : D₊ ⥤ D₊ :=
  ClosedKernelImage.imagePlus k (X := space E) (Y := space E) (additionMap E)
    (A := closedBall (0 : E) a) isClosed_closedBall

/-- Radius restriction induced by the scalar kernel map. -/
def convolutionRestr {a b : ℝ} (h : a ≤ b) : convolutionPlus k E b ⟶ convolutionPlus k E a :=
  ClosedKernelImage.restrict k (X := space E) (Y := space E) (additionMap E)
    (A := closedBall (0 : E) a) (B := closedBall (0 : E) b) isClosed_closedBall isClosed_closedBall
    (closedBall_subset_closedBall h)

variable [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder E a))]

/-- The push-pull correspondence on the closed kernel cylinder. -/
abbrev cylinderPlus (a : ℝ) : D₊ ⥤ D₊ :=
  pullbackPlus k (cylinderInput E a) ⋙ pushforwardPlus k (cylinderOutput E a)

/-- Proper-support convolution is computed on the closed cylinder. -/
def convolutionIsoCylinder [ProperSpace E] (a : ℝ) :
    convolutionPlus k E a ≅ cylinderPlus k E a :=
  ClosedKernelImage.isoCylinder k (X := space E) (Y := space E) (additionMap E)
    (A := closedBall (0 : E) a) isClosed_closedBall
    (isProperMap_cylinderOutput E a)

/-- Radius zero on the cylinder is the identity via its second projection. -/
def cylinderZeroIso : cylinderPlus k E 0 ≅ 𝟭 D₊ := corrUnitIso k (zeroOutput E)

/-- The zero-radius convolution unit. -/
def convolutionZeroIso [ProperSpace E] : convolutionPlus k E 0 ≅ 𝟭 D₊ :=
  convolutionIsoCylinder k E 0 ≪≫ cylinderZeroIso k E

/-- The augmentation restricts the kernel to the origin and evaluates the zero cylinder. -/
def convolutionAug [ProperSpace E] {a : ℝ} (h : 0 ≤ a) : convolutionPlus k E a ⟶ 𝟭 D₊ :=
  convolutionRestr k E h ≫ (convolutionZeroIso k E).hom

variable [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]

/-- Restriction along the shear identifies the cylinder and band correspondences. -/
def cylinderIsoBand (a : ℝ) : cylinderPlus k E a ≅ T k E a :=
  asIso (corrRestrAlong k (TopCat.isoOfHomeo (shear E a)).hom (cylinderInput E a)
    (cylinderOutput E a) (shear_input E a) (shear_output E a))

/-- The band functor is naturally isomorphic to closed-ball convolution. -/
def bandIsoConvolutionPlus [ProperSpace E] (a : ℝ) : T k E a ≅ convolutionPlus k E a :=
  (cylinderIsoBand k E a).symm ≪≫ (convolutionIsoCylinder k E a).symm

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (E × E)))] in
private theorem cylinderIsoBand_restrict {a b : ℝ} (h : a ≤ b) :
    corrRestr k (cylinderMap E h) (cylinderInput E b) (cylinderOutput E b) ≫
      (cylinderIsoBand k E a).hom = (cylinderIsoBand k E b).hom ≫ restr k E h := by
  let sa := (TopCat.isoOfHomeo (shear E a)).hom
  let sb := (TopCat.isoOfHomeo (shear E b)).hom
  have sq := BandConvolution.corrRestrAlong_comp_eq k sa (cylinderMap E h) (incl E h) sb rfl
    (cylinderInput E b) (cylinderOutput E b) (cylinderInput E a) (cylinderOutput E a)
    (p E b) (q E b) (p E a) (q E a) rfl rfl (shear_input E b) (shear_output E b)
    (shear_input E a) (shear_output E a) rfl rfl
  let ra := cylinderInput E a
  let rb := cylinderInput E b
  let ta := cylinderOutput E a
  let tb := cylinderOutput E b
  have hl : corrRestrAlong k (cylinderMap E h) rb tb (p' := ra) (q' := ta) rfl rfl =
      corrRestr k (cylinderMap E h) rb tb := Category.comp_id _
  have hr : corrRestrAlong k (incl E h) (p E b) (q E b) (incl_p E h) (incl_q E h) =
      restr k E h := Category.comp_id _
  exact (congrArg (· ≫ (cylinderIsoBand k E a).hom) hl).symm.trans
    (sq.trans (congrArg ((cylinderIsoBand k E b).hom ≫ ·) hr))

variable [ProperSpace E]

/-- The natural comparison carries band restriction to scalar kernel restriction. -/
theorem bandIsoConvolutionPlus_restr {a b : ℝ} (h : a ≤ b) :
    restr k E h ≫ (bandIsoConvolutionPlus k E a).hom =
      (bandIsoConvolutionPlus k E b).hom ≫ convolutionRestr k E h := by
  let ea := cylinderIsoBand k E a
  let eb := cylinderIsoBand k E b
  let ca := convolutionIsoCylinder k E a
  let cb := convolutionIsoCylinder k E b
  have hc := ClosedKernelImage.isoCylinder_restrict k (X := space E) (Y := space E) (additionMap E)
    (A := closedBall (0 : E) a) (B := closedBall (0 : E) b)
    isClosed_closedBall isClosed_closedBall (closedBall_subset_closedBall h)
    (isProperMap_cylinderOutput E a) (isProperMap_cylinderOutput E b)
  have hs := cylinderIsoBand_restrict k E h
  apply (cancel_epi (cb.hom ≫ eb.hom)).mp
  apply (cancel_mono (ca.hom ≫ ea.hom)).mp
  change ((_ ≫ _) ≫ restr k E h ≫ ea.inv ≫ ca.inv) ≫ ca.hom ≫ ea.hom =
    ((_ ≫ _) ≫ (eb.inv ≫ cb.inv) ≫ convolutionRestr k E h) ≫ ca.hom ≫ ea.hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact (congrArg (cb.hom ≫ ·) hs.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ea.hom) hc.symm)) |>.trans
      (Category.assoc _ _ _)

/-- The band unit commutes with the closed-ball convolution unit. -/
theorem bandIsoConvolutionPlus_unit :
    (bandIsoConvolutionPlus k E 0).hom ≫ (convolutionZeroIso k E).hom = (T0Iso k E).hom := by
  have h := corrUnitIso_inv_corrRestrAlong k (TopCat.isoOfHomeo (shear E 0)).hom
    (cylinderInput E 0) (cylinderOutput E 0) (zeroOutput E)
    (p E 0) (q E 0) (p_zero_eq_q_zero E) (shear_input E 0) (shear_output E 0)
  have he : (cylinderIsoBand k E 0).symm ≪≫ cylinderZeroIso k E = T0Iso k E :=
    Iso.symm_eq_iff.mp (Iso.ext h)
  simpa only [bandIsoConvolutionPlus, convolutionZeroIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc] using congrArg Iso.hom he

/-- The convolution augmentation corresponds to the band augmentation. -/
theorem bandIsoConvolutionPlus_aug {a : ℝ} (h : 0 ≤ a) :
    (bandIsoConvolutionPlus k E a).hom ≫ convolutionAug k E h = aug k E h := by
  rw [convolutionAug, ← Category.assoc, ← bandIsoConvolutionPlus_restr, Category.assoc,
    bandIsoConvolutionPlus_unit, aug]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]

/-- An input supported in degrees `[m,n]` has convolution in degrees `[m,n+finrank ℝ E]`. -/
theorem isGE_isLE_convolutionPlus_obj (a : ℝ) (F : D₊) (m n : ℤ) [F.IsGE m] [F.IsLE n] :
    ((convolutionPlus k E a).obj F).IsGE m ∧
      ((convolutionPlus k E a).obj F).IsLE (n + Module.finrank ℝ E) := by
  obtain ⟨hm, hn⟩ := isGE_isLE_T_obj k E a F m n
  let e := (bandIsoConvolutionPlus k E a).app F
  exact ⟨DerivedCategory.Plus.TStructure.t.isGE_of_iso e m,
    DerivedCategory.Plus.TStructure.t.isLE_of_iso e (n + Module.finrank ℝ E)⟩

end TDA.Sheaf.NormedBand
