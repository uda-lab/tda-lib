import TDA.Sheaf.NormedBandConvolution
import TDA.Sheaf.ClosedBoxConvolution
import TDA.Sheaf.BandConvolutionComparison

/-!
# Real-line and sup-norm specializations of closed-ball convolution

The closed ball around zero is an interval on the line and a coordinate box for the Pi sup
norm. Substituting the closed set identifies the external tensor kernels. The comparison
isomorphisms also agree: their cylinder maps have the same increment and input coordinates.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Metric
open scoped NNReal

namespace TDA.Sheaf.NormedBand

section Presentation

variable (k : Type) [Field k] (E : Type) [NormedAddCommGroup E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (E × E)))]

local notation "imageOf" => ClosedKernelImage.imagePlus k (X := space E) (Y := space E)
  (additionMap E)

private theorem imagePlus_congr {A B : Set E} (h : A = B) (hA : IsClosed A) (hB : IsClosed B) :
    imageOf hA = imageOf hB := by
  subst B
  rfl

variable [∀ A : Set E, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (closedCylinder (X := space E) A
    (space E)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]

local notation "π₂(" A ")" => TopCat.prodSnd (X := TopCat.of A) (Y := space E)
local notation "σ(" A ")" =>
  closedCylinderInclusion (X := space E) A (space E) ≫ additionMap E

private def imageToBand {a : ℝ} {A : Set E} (hA : IsClosed A) (hf : IsProperMap σ(A))
    (j : D E a ⟶ closedCylinder (X := space E) A (space E))
    (hp : j ≫ π₂(A) = p E a) (hq : j ≫ σ(A) = q E a) : imageOf hA ⟶ T k E a :=
  (ClosedKernelImage.isoCylinder k (X := space E) (Y := space E) (additionMap E) hA hf).hom ≫
    corrRestrAlong k j π₂(A) σ(A) hp hq

private theorem bandIso_inv [ProperSpace E] (a : ℝ) :
    (bandIsoConvolutionPlus k E a).inv =
      imageToBand k E (A := closedBall (0 : E) a) isClosed_closedBall
        (isProperMap_cylinderOutput E a) (TopCat.isoOfHomeo (shear E a)).hom
        (shear_input E a) (shear_output E a) := rfl

private theorem imageToBand_congr {a : ℝ} {A B : Set E} (h : A = B)
    (hA : IsClosed A) (hB : IsClosed B) (hf : IsProperMap σ(A)) (hg : IsProperMap σ(B))
    (j : D E a ⟶ closedCylinder (X := space E) A (space E))
    (l : D E a ⟶ closedCylinder (X := space E) B (space E))
    (jp : j ≫ π₂(A) = p E a) (jq : j ≫ σ(A) = q E a)
    (lp : l ≫ π₂(B) = p E a) (lq : l ≫ σ(B) = q E a)
    (uj : ∀ z, ((j z).1 : E) = z.1.2 - z.1.1)
    (ul : ∀ z, ((l z).1 : E) = z.1.2 - z.1.1) :
    eqToHom (imagePlus_congr k E h hA hB).symm ≫ imageToBand k E hA hf j jp jq =
      imageToBand k E hB hg l lp lq := by
  subst B
  have e : j = l := TopCat.ext fun z => Prod.ext (Subtype.ext ((uj z).trans (ul z).symm))
    (DFunLike.congr_fun (congrArg TopCat.Hom.hom (jp.trans lp.symm)) z)
  subst l
  exact Category.id_comp _

end Presentation

section RealLine

variable (k : Type) [Field k] [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]

private theorem radiusInterval (a : ℝ) : closedBall (0 : ℝ) a = Set.Icc (-a) a := by
  simp only [Real.closedBall_eq_Icc, zero_sub, zero_add]

/-- The closed-ball convolution functor on the real line equals interval convolution. -/
theorem convolutionPlus_real (a : ℝ) :
    convolutionPlus k ℝ a = BandConvolution.convolutionPlus k a :=
  imagePlus_congr k ℝ (radiusInterval a) isClosed_closedBall isClosed_Icc

variable [∀ A : Set ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (closedCylinder (X := realLine) A
    realLine))]
  [∀ B : Set (ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of B))]

/-- After identifying the kernels, the real-line comparison is the interval comparison. -/
theorem bandIsoConvolutionPlus_real (a : ℝ) :
    bandIsoConvolutionPlus k ℝ a ≪≫ eqToIso (convolutionPlus_real k a) =
      BandConvolution.bandIsoConvolutionPlus k a := by
  apply Iso.ext_inv
  have hs := imageToBand_congr k ℝ (a := a) (radiusInterval a) isClosed_closedBall isClosed_Icc
    (isProperMap_cylinderOutput ℝ a) (BandConvolution.isProperMap_additionCylinderOutput a)
    (TopCat.isoOfHomeo (shear ℝ a)).hom (BandConvolution.bandToAdditionCylinder a).hom
    (shear_input ℝ a) (shear_output ℝ a) (BandConvolution.bandToAdditionCylinder_input a)
    (BandConvolution.bandToAdditionCylinder_output a) (fun _ => rfl) (fun _ => rfl)
  rw [Iso.trans_inv, bandIso_inv]
  refine hs.trans ?_
  let H := (BandConvolution.convolutionPlusIsoAdditionCylinder k a).hom
  change H ≫ _ = H ≫ (BandConvolution.additionCylinderIsoBand k a).hom
  refine congrArg (H ≫ ·) (Eq.trans ?_ (BandConvolution.additionCylinderIsoBand_hom_eq_corrRestr k a).symm)
  exact congrArg (corrRestr k (BandConvolution.bandToAdditionCylinder a).hom
    (BandConvolution.additionCylinderInput a) (BandConvolution.additionCylinderOutput a) ≫ ·)
    (congrIsoOfEq₂_hom (fun l r => pullbackPlus k l ⋙ pushforwardPlus k r)
      (BandConvolution.bandToAdditionCylinder_input a)
      (BandConvolution.bandToAdditionCylinder_output a))

private theorem compareRestrictions {C : Type*} [Category* C] {A B A₁ B₁ A₂ B₂ : C}
    (a : A ≅ A₁) (b : B ≅ B₁) (u : A₁ ≅ A₂) (v : B₁ ≅ B₂)
    (f : B ⟶ A) (g : B₁ ⟶ A₁) (h : B₂ ⟶ A₂)
    (hg : f ≫ a.hom = b.hom ≫ g) (hh : f ≫ (a ≪≫ u).hom = (b ≪≫ v).hom ≫ h) :
    g ≫ u.hom = v.hom ≫ h := by
  apply (cancel_epi b.hom).mp
  rw [← Category.assoc, ← hg, Category.assoc]
  exact hh.trans (Category.assoc _ _ _)

/-- Under the equality of the two kernel functors, radius restriction on the line is interval
kernel restriction. -/
theorem convolutionRestr_real {a b : ℝ} (h : a ≤ b) :
    convolutionRestr k ℝ h ≫ eqToHom (convolutionPlus_real k a) =
      eqToHom (convolutionPlus_real k b) ≫ BandConvolution.convolutionRestr k h := by
  apply compareRestrictions (bandIsoConvolutionPlus k ℝ a) (bandIsoConvolutionPlus k ℝ b)
    (eqToIso (convolutionPlus_real k a)) (eqToIso (convolutionPlus_real k b)) (restr k ℝ h)
    _ _ (bandIsoConvolutionPlus_restr k ℝ h)
  rw [bandIsoConvolutionPlus_real, bandIsoConvolutionPlus_real]
  exact BandConvolution.bandIsoConvolutionPlus_restr k h

/-- The zero-radius convolution unit agrees with the interval-kernel unit. -/
theorem convolutionZeroIso_real :
    eqToHom (convolutionPlus_real k 0) ≫ (BandConvolution.convolutionZeroIso k).hom =
      (convolutionZeroIso k ℝ).hom := by
  apply (cancel_epi (bandIsoConvolutionPlus k ℝ 0).hom).mp
  rw [bandIsoConvolutionPlus_unit, ← Category.assoc]
  have he := congrArg Iso.hom (bandIsoConvolutionPlus_real k 0)
  exact (congrArg (· ≫ (BandConvolution.convolutionZeroIso k).hom) he).trans
    (BandConvolution.bandIsoConvolutionPlus_unit k)

end RealLine

section SupNorm

variable (n : ℕ)
local notation "V" => (Fin n → ℝ)

/-- The closed sup-norm ball about zero is the coordinate box, including dimension zero. -/
theorem closedBall_eq_box (r : ℝ≥0) :
    closedBall (0 : V) (r : ℝ) = ClosedBoxConvolution.box n r := by
  ext u
  rw [mem_closedBall, dist_zero_right, ClosedBoxConvolution.mem_box_iff_gauge_le,
    OrthantSheaf.gauge_diagonal_cube]

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space (Fin n → ℝ)))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of ((Fin n → ℝ) × (Fin n → ℝ))))]

/-- At nonnegative radii, closed-ball convolution for the Pi sup norm equals box convolution. -/
theorem convolutionPlus_eq_box (r : ℝ≥0) :
    convolutionPlus k V r = ClosedBoxConvolution.convolution n k r :=
  imagePlus_congr k V (closedBall_eq_box n r) isClosed_closedBall isClosed_Icc

variable [∀ A : Set (Fin n → ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (closedCylinder
    (X := space (Fin n → ℝ)) A (space (Fin n → ℝ))))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D (Fin n → ℝ) a))]

private theorem boxComparison_inv (r : ℝ≥0) :
    (ClosedBoxConvolution.bandIsoConvolution n k r).inv =
      imageToBand k V (a := (r : ℝ)) (A := ClosedBoxConvolution.box n r) isClosed_Icc
        (ClosedBoxConvolution.isProperMap_output n r) (ClosedBoxConvolution.shear n r).hom
        (ClosedBoxConvolution.shear_input n r) (ClosedBoxConvolution.shear_output n r) := by
  dsimp only [ClosedBoxConvolution.bandIsoConvolution, ClosedBoxConvolution.convolutionIsoCylinder,
    imageToBand, ClosedKernelImage.isoCylinder, Iso.trans, Iso.symm, asIso, eqToIso,
    corrRestrAlong, corrCast]
  rfl

/-- After identifying the kernels, the sup-norm comparison is the closed-box comparison. -/
theorem bandIsoConvolutionPlus_eq_box (r : ℝ≥0) :
    bandIsoConvolutionPlus k V r ≪≫ eqToIso (convolutionPlus_eq_box n k r) =
      ClosedBoxConvolution.bandIsoConvolution n k r := by
  apply Iso.ext_inv
  have hs := imageToBand_congr k V (a := (r : ℝ)) (closedBall_eq_box n r)
    isClosed_closedBall isClosed_Icc
    (isProperMap_cylinderOutput V r) (ClosedBoxConvolution.isProperMap_output n r)
    (TopCat.isoOfHomeo (shear V r)).hom (ClosedBoxConvolution.shear n r).hom
    (shear_input V r) (shear_output V r) (ClosedBoxConvolution.shear_input n r)
    (ClosedBoxConvolution.shear_output n r) (fun _ => rfl) (fun _ => rfl)
  rw [Iso.trans_inv, bandIso_inv, boxComparison_inv]
  exact hs

end SupNorm

end TDA.Sheaf.NormedBand
