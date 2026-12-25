import TDA.Sheaf.ClosedExternalTensor
import TDA.Sheaf.DerivedProperSupport
import TDA.Sheaf.NormedBandWitness
import TDA.Sheaf.OrthantInverseTranslation

/-!
# Convolution with a closed coordinate box

In the Pi sup norm the band is the cylinder on the gauge box in displacement
coordinates. Addition is proper on this cylinder. Thus the derived direct image
with proper support of the external tensor with the closed-box scalar sheaf
computes the band functor.
-/

noncomputable section

open CategoryTheory TopCat Metric Set
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxConvolution

open NormedBand

variable (n : ℕ)

local notation "V" => (Fin n → ℝ)

/-- The closed coordinate box of radius `r` centered at zero. -/
def box (r : ℝ≥0) : Set V := Icc (fun _ => -(r : ℝ)) (fun _ => (r : ℝ))

/-- The negative-diagonal gauge cuts out this box. -/
theorem mem_box_iff_gauge_le (r : ℝ≥0) (u : V) :
    u ∈ box n r ↔ gauge (Icc (-1) 1) u ≤ r := by
  rw [OrthantSheaf.gauge_diagonal_cube, pi_norm_le_iff_of_nonneg r.coe_nonneg]
  change ((∀ i, -(r : ℝ) ≤ u i) ∧ ∀ i, u i ≤ r) ↔ ∀ i, ‖u i‖ ≤ r
  simp only [Real.norm_eq_abs, abs_le, forall_and]

/-- A pair lies in the band exactly when its output minus its input lies in the box. -/
theorem mem_band_iff_sub_mem_box (r : ℝ≥0) (x y : V) :
    (x, y) ∈ band V r ↔ y - x ∈ box n r := by
  rw [mem_band, mem_box_iff_gauge_le, OrthantSheaf.gauge_diagonal_cube, dist_comm, dist_eq_norm]

/-- The addition cylinder of the closed box. -/
abbrev cylinder (r : ℝ≥0) : TopCat.{0} := closedCylinder (X := space V) (box n r) (space V)

/-- Displacement and input coordinates on the band. -/
def shear (r : ℝ≥0) : D V r ≅ cylinder n r := TopCat.isoOfHomeo
  { toFun := fun z => (⟨z.1.2 - z.1.1, (mem_band_iff_sub_mem_box n r _ _).mp z.2⟩, z.1.1)
    invFun := fun z => ⟨(z.2, z.1.val + z.2),
      (mem_band_iff_sub_mem_box n r _ _).mpr (by simp)⟩
    left_inv := fun z => Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
    right_inv := fun z => Prod.ext (Subtype.ext (add_sub_cancel_right _ _)) rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- Addition on displacement and input coordinates in the ambient product. -/
def addition : TopCat.of (V × V) ⟶ space V :=
  TopCat.ofHom ⟨fun z => z.1 + z.2, continuous_fst.add continuous_snd⟩

/-- Input projection of the kernel cylinder. -/
abbrev input (r : ℝ≥0) : cylinder n r ⟶ space V :=
  TopCat.prodSnd (X := TopCat.of (box n r))

/-- Addition on the kernel cylinder. -/
abbrev output (r : ℝ≥0) : cylinder n r ⟶ space V :=
  closedCylinderInclusion (X := space V) (box n r) (space V) ≫ addition n

/-- The shear preserves the input. -/
theorem shear_input (r : ℝ≥0) : (shear n r).hom ≫ input n r = p V r := rfl

/-- The shear turns addition into the output projection of the band. -/
theorem shear_output (r : ℝ≥0) : (shear n r).hom ≫ output n r = q V r :=
  TopCat.ext fun _ => sub_add_cancel _ _

/-- Restriction to a nested cube commutes with the shear. -/
theorem incl_shear {r s : ℝ≥0} (h : r ≤ s) :
    incl V (show (r : ℝ) ≤ s from h) ≫ (shear n s).hom =
      (shear n r).hom ≫ closedCylinderMap (X := space V)
        (A := box n r) (B := box n s)
        (Icc_subset_Icc (fun _ => neg_le_neg h) (fun _ => h)) (space V) := rfl

/-- Addition restricted to the box cylinder is proper. -/
theorem isProperMap_output (r : ℝ≥0) : IsProperMap (output n r) := by
  have h : (shear n r).inv ≫ q V r = output n r := by
    rw [← shear_output, Iso.inv_hom_id_assoc]
  rw [← h]
  exact (isProperMap_q V r).comp (TopCat.homeoOfIso (shear n r).symm).isProperMap

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space (Fin n → ℝ)))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of ((Fin n → ℝ) × (Fin n → ℝ))))]

/-- Convolution by the scalar sheaf of the closed box along ambient addition. -/
def convolution (r : ℝ≥0) : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space V)) ⥤
    DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space V)) :=
  externalTensorLeftPlus k (Y := space V)
    (locallyClosedConstant k (X := space V) (box n r) isClosed_Icc.isLocallyClosed) ⋙
    pushforwardWithProperSupportPlus k (addition n)

variable [∀ r : ℝ≥0, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (cylinder n r))]

/-- On the closed box, proper-support convolution is the correspondence with
input the second projection and output addition. -/
def convolutionIsoCylinder (r : ℝ≥0) :
    convolution n k r ≅ pullbackPlus k (input n r) ⋙ pushforwardPlus k (output n r) := by
  let K := externalTensorLeftPlus k (Y := space V)
    (locallyClosedConstant k (X := space V) (box n r) isClosed_Icc.isLocallyClosed)
  let i := closedCylinderInclusion (X := space V) (box n r) (space V)
  let e := closedKernelExternalTensorPlusIso (l := k) (X := space V) (Y := space V)
    (A := box n r) isClosed_Icc
  let j := pushforwardWithProperSupportPlusToPushforward k (addition n)
  have hj : IsIso (Functor.whiskerLeft K j) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro F
    exact (NatTrans.isIso_app_iff_of_iso j (e.app F)).2
      (isIso_pushforwardWithProperSupportPlusToPushforward_app_pushforwardPlus k i (addition n)
        (isClosedEmbedding_closedCylinderInclusion (X := space V) (Y := space V)
          (A := box n r) isClosed_Icc)
        (isProperMap_output n r) ((pullbackPlus k (input n r)).obj F))
  exact @asIso _ _ _ _ (Functor.whiskerLeft K j) hj ≪≫ Functor.isoWhiskerRight e _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pushforwardPlusCompIso k i _).symm

variable [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D (Fin n → ℝ) a))]

/-- The sup-norm band functor is naturally isomorphic to convolution by the closed box. -/
def bandIsoConvolution (r : ℝ≥0) : T k V r ≅ convolution n k r :=
  ((convolutionIsoCylinder n k r) ≪≫
    asIso (corrRestr k (shear n r).hom (input n r) (output n r)) ≪≫
    congrIsoOfEq₂ (fun f g => pullbackPlus k f ⋙ pushforwardPlus k g)
      (shear_input n r) (shear_output n r)).symm

end TDA.Sheaf.ClosedBoxConvolution
