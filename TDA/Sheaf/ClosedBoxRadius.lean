import TDA.Sheaf.ClosedBoxConvolution
import TDA.Sheaf.BandConvolutionComparison

/-! # Restriction, augmentation and composition for closed-box convolution -/

noncomputable section

open CategoryTheory TopCat Set
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxConvolution

open NormedBand

variable (n : ℕ)
local notation "V" => (Fin n → ℝ)
local notation "E" => (space (Fin n → ℝ))

/-- Inclusion of boxes as the radius increases. -/
theorem box_mono {r s : ℝ≥0} (h : r ≤ s) : box n r ⊆ box n s :=
  Icc_subset_Icc (fun _ => neg_le_neg h) (fun _ => h)

private theorem input_eq_output_zero : input n 0 = output n 0 := by
  apply TopCat.ext
  intro z
  change z.2 = z.1.val + z.2
  have hv : z.1.val = 0 := by
    funext i
    change z.1.val i = (0 : ℝ)
    exact le_antisymm (z.1.property.2 i) (by simpa using z.1.property.1 i)
  rw [hv, zero_add]

private instance : IsIso (output n 0) := by
  have h : (shear n 0).inv ≫ q V ((0 : ℝ≥0) : ℝ) = output n 0 := by
    rw [← shear_output n 0, Iso.inv_hom_id_assoc]
  have : IsIso (q V ((0 : ℝ≥0) : ℝ)) := isIso_q_zero V
  rw [← h]
  infer_instance

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space (Fin n → ℝ)))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of ((Fin n → ℝ) × (Fin n → ℝ))))]
  [∀ r : ℝ≥0, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (cylinder n r))]

/-- Scalar restriction from the larger closed box to the smaller one. -/
def convolutionRestr {r s : ℝ≥0} (h : r ≤ s) :
    convolution n k s ⟶ convolution n k r :=
  Functor.whiskerRight (externalTensorLeftPlusMap k (Y := E)
    (closedKernelRestrict k (X := E) isClosed_Icc isClosed_Icc (box_mono n h)))
    (pushforwardWithProperSupportPlus k (addition n))

/-- The zero box has coincident legs, both isomorphisms. -/
def convolutionZeroIso : convolution n k 0 ≅ 𝟭 _ :=
  convolutionIsoCylinder n k 0 ≪≫ corrUnitIso k (input_eq_output_zero n)

private theorem composeComponentSquare {C : Type*} [Category* C] {A B U₁ V₁ W Z : C}
    (m : A ⟶ B) (v : A ⟶ U₁) (w : B ⟶ V₁) (g : U₁ ⟶ V₁) (f : W ⟶ Z)
    (er : B ⟶ Z) (es : A ⟶ W) (xr : V₁ ⟶ Z) (xs : U₁ ⟶ W)
    (hr : er = w ≫ xr) (hs : es = v ≫ xs)
    (hm : m ≫ w = v ≫ g) (hg : g ≫ xr = xs ≫ f) : m ≫ er = es ≫ f := by
  rw [hr, hs, ← Category.assoc, hm, Category.assoc, hg, Category.assoc]

private theorem restrict_convolutionIsoCylinder {r s : ℝ≥0} (h : r ≤ s) :
    convolutionRestr n k h ≫ (convolutionIsoCylinder n k r).hom =
      (convolutionIsoCylinder n k s).hom ≫ corrRestr k
        (closedCylinderMap (X := E) (box_mono n h) E) (input n s) (output n s) := by
  apply NatTrans.ext
  funext F
  let R := pushforwardPlus k (addition n)
  let A := pushforwardWithProperSupportPlusToPushforward k (addition n)
  let i := fun t : ℝ≥0 => closedCylinderInclusion (X := E) (box n t) E
  let b := fun t : ℝ≥0 => closedKernelExternalTensorPlusIso (l := k) (X := E)
    (Y := E) (A := box n t) isClosed_Icc
  let ρ := (externalTensorLeftPlusMap k (Y := E)
    (closedKernelRestrict k (X := E) isClosed_Icc isClosed_Icc (box_mono n h))).app F
  let j := closedCylinderMap (X := E) (box_mono n h) E
  let g := (corrRestr k j (input n s) (i s)).app F
  let f := (corrRestr k j (input n s) (output n s)).app F
  let c := fun t : ℝ≥0 => (pushforwardPlusCompIso k (i t) (addition n)).inv.app
    ((pullbackPlus k (input n t)).obj F)
  have hρ : ρ ≫ (b r).hom.app F = (b s).hom.app F ≫ g :=
    NatTrans.congr_app (closedKernelExternalTensorPlusIso_restrict (l := k) (X := E) (Y := E)
      (A := box n r) (B := box n s) isClosed_Icc isClosed_Icc (box_mono n h)) F
  have hA := A.naturality ρ
  have hg : R.map g ≫ c r = c s ≫ f :=
    BandConvolution.corrRestr_postcompose_app k j (input n s) (i s) (addition n) F
  let o := fun t : ℝ≥0 => (externalTensorLeftPlus k (Y := E)
    (locallyClosedConstant k (X := E) (box n t) isClosed_Icc.isLocallyClosed)).obj F
  have he (t : ℝ≥0) : (convolutionIsoCylinder n k t).hom.app F =
      A.app (o t) ≫ R.map ((b t).hom.app F) ≫ c t := by
    change A.app (o t) ≫ R.map ((b t).hom.app F) ≫ 𝟙 _ ≫ c t = _
    let x := (A.app (o t))
    let y := R.map ((b t).hom.app F)
    let z := c t
    exact congrArg (fun m => x ≫ y ≫ m) (Category.id_comp z)
  have hp : R.map ρ ≫ R.map ((b r).hom.app F) ≫ c r =
      R.map ((b s).hom.app F) ≫ c s ≫ f :=
    (R.map_comp_assoc _ _ _).symm.trans
      ((congrArg (fun m => R.map m ≫ c r) hρ).trans
        ((R.map_comp_assoc _ _ _).trans (congrArg (R.map _ ≫ ·) hg)))
  exact composeComponentSquare ((pushforwardWithProperSupportPlus k (addition n)).map ρ)
    (A.app (o s)) (A.app (o r)) (R.map ρ) f
    ((convolutionIsoCylinder n k r).hom.app F) ((convolutionIsoCylinder n k s).hom.app F)
    (R.map ((b r).hom.app F) ≫ c r) (R.map ((b s).hom.app F) ≫ c s)
    (he r) (he s) hA (hp.trans (Category.assoc _ _ _).symm)

section Transport

variable {A D X : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) D)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]

private theorem unit_restr (j : A ⟶ D) (p q : D ⟶ X) (h : p = q)
    [IsIso (derivedUnit k q)] {pA qA : A ⟶ X} (a : j ≫ p = pA) (b : j ≫ q = qA)
    [IsIso (derivedUnit k qA)] :
    (corrUnitIso k h).inv ≫ corrRestrAlong k j p q a b =
      (corrUnitIso k (a.symm.trans ((congrArg (j ≫ ·) h).trans b))).inv := by
  subst p qA pA
  simp only [corrRestrAlong, corrCast, congrIsoOfEq₂_hom, eqToHom_refl, Category.comp_id]
  rw [corrUnitIso_inv_corrRestr]
  simp only [eqToHom_refl, Functor.whiskerRight_id', Category.comp_id, corrUnitIso, Iso.trans_inv,
    Iso.symm_inv, asIso_hom, Functor.isoWhiskerRight_inv, congrIsoOfEq_refl, Iso.refl_inv]

end Transport

variable [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D (Fin n → ℝ) a))]

private def cylinderIsoBand (r : ℝ≥0) :
    pullbackPlus k (input n r) ⋙ pushforwardPlus k (output n r) ≅ T k V r :=
  asIso (corrRestr k (shear n r).hom (input n r) (output n r)) ≪≫
    congrIsoOfEq₂ (fun p q => pullbackPlus k p ⋙ pushforwardPlus k q)
      (shear_input n r) (shear_output n r)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of ((Fin n → ℝ) × (Fin n → ℝ))))] in
private theorem cylinderIsoBand_hom (r : ℝ≥0) :
    (cylinderIsoBand n k r).hom =
      corrRestrAlong k (shear n r).hom (input n r) (output n r)
        (p' := p V (r : ℝ)) (q' := q V (r : ℝ)) (shear_input n r) (shear_output n r) := by
  simp only [cylinderIsoBand, Iso.trans_hom, asIso_hom, corrRestrAlong, corrCast]

private theorem changeSquare {C : Type*} [Category* C] {W X Y Z : C}
    (a a' : W ⟶ X) (b b' : X ⟶ Z) (c c' : W ⟶ Y) (d d' : Y ⟶ Z)
    (h : a ≫ b = c ≫ d) (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    a' ≫ b' = c' ≫ d' := by subst a' b' c' d'; exact h

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of ((Fin n → ℝ) × (Fin n → ℝ))))] in
private theorem cylinderIsoBand_restr {r s : ℝ≥0} (h : r ≤ s) :
    corrRestr k (closedCylinderMap (X := E) (box_mono n h) E) (input n s) (output n s) ≫
      (cylinderIsoBand n k r).hom = (cylinderIsoBand n k s).hom ≫
        restr k V (show (r : ℝ) ≤ s from h) := by
  have H := BandConvolution.corrRestrAlong_comp_eq k (shear n r).hom
    (closedCylinderMap (X := E) (box_mono n h) E)
    (incl V (show (r : ℝ) ≤ s from h)) (shear n s).hom (incl_shear n h).symm
    (input n s) (output n s) (input n r) (output n r) (p V s) (q V s) (p V r) (q V r)
    rfl rfl (shear_input n s) (shear_output n s)
    (shear_input n r) (shear_output n r) rfl rfl
  let j := closedCylinderMap (X := E) (box_mono n h) E
  let φ := corrRestr k j (input n s) (output n s)
  let h' : (r : ℝ) ≤ s := h
  let ψ := restr k V h'
  have hl : corrRestrAlong k j (input n s) (output n s)
      (show j ≫ input n s = input n r from rfl) (show j ≫ output n s = output n r from rfl) = φ :=
    Category.comp_id _
  have hr : corrRestrAlong k (incl V h') (p V s) (q V s) (incl_p V h') (incl_q V h') = ψ :=
    Category.comp_id _
  exact changeSquare _ φ _ (cylinderIsoBand n k r).hom _ (cylinderIsoBand n k s).hom _ ψ
    H hl (cylinderIsoBand_hom n k r).symm (cylinderIsoBand_hom n k s).symm hr

private theorem invertTwoSquares {C : Type*} [Category* C] {A B D A' B' D' : C}
    (d : A ≅ B) (c : B ≅ D) (d' : A' ≅ B') (c' : B' ≅ D')
    (x : A ⟶ A') (y : B ⟶ B') (z : D ⟶ D')
    (hd : x ≫ d'.hom = d.hom ≫ y) (hc : y ≫ c'.hom = c.hom ≫ z) :
    z ≫ (d' ≪≫ c').inv = (d ≪≫ c).inv ≫ x := by
  apply (cancel_epi (d ≪≫ c).hom).1
  apply (cancel_mono (d' ≪≫ c').hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  simp only [Iso.trans_hom, Category.assoc, ← hc, ← reassoc_of% hd]

/-- The band-to-convolution isomorphism takes restriction of bands to scalar kernel restriction. -/
theorem bandIsoConvolution_restr {r s : ℝ≥0} (h : r ≤ s) :
    restr k V (show (r : ℝ) ≤ s from h) ≫ (bandIsoConvolution n k r).hom =
      (bandIsoConvolution n k s).hom ≫ convolutionRestr n k h := by
  exact invertTwoSquares (convolutionIsoCylinder n k s) (cylinderIsoBand n k s)
    (convolutionIsoCylinder n k r) (cylinderIsoBand n k r)
    (convolutionRestr n k h) _ _ (restrict_convolutionIsoCylinder n k h)
    (cylinderIsoBand_restr n k h)

/-- The isomorphism at zero identifies the unit induced by the diagonal with the zero-box unit. -/
theorem bandIsoConvolution_unit :
    (bandIsoConvolution n k 0).hom ≫ (convolutionZeroIso n k).hom = (T0Iso k V).hom := by
  let c := cylinderIsoBand n k 0
  let d := convolutionIsoCylinder n k 0
  let u := corrUnitIso k (input_eq_output_zero n)
  have : IsIso (q V ((0 : ℝ≥0) : ℝ)) := isIso_q_zero V
  have : IsIso (derivedUnit k (q V ((0 : ℝ≥0) : ℝ))) := isIso_derivedUnit k _
  have H₀ := unit_restr k (shear n 0).hom (input n 0) (output n 0) (input_eq_output_zero n)
      (pA := p V ((0 : ℝ≥0) : ℝ)) (qA := q V ((0 : ℝ≥0) : ℝ))
      (shear_input n 0) (shear_output n 0)
  have hc := (cylinderIsoBand_hom n k 0).symm
  have H : u.inv ≫ c.hom = (T0Iso k V).inv :=
    (congrArg (u.inv ≫ ·) hc.symm).trans H₀
  have hu : c.symm ≪≫ u = T0Iso k V := Iso.symm_eq_iff.mp (Iso.ext H)
  change (c.inv ≫ d.inv) ≫ (d.hom ≫ u.hom) = _
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    using congrArg Iso.hom hu

/-- Restriction of the scalar kernel to the zero box followed by the zero-box unit. -/
def convolutionAug (r : ℝ≥0) : convolution n k r ⟶ 𝟭 _ :=
  convolutionRestr n k (show (0 : ℝ≥0) ≤ r from bot_le) ≫ (convolutionZeroIso n k).hom

/-- Restricting the scalar kernel to the origin agrees with band augmentation. -/
theorem bandIsoConvolution_aug (r : ℝ≥0) :
    (bandIsoConvolution n k r).hom ≫ convolutionAug n k r = aug k V r.coe_nonneg := by
  unfold convolutionAug aug
  rw [← Category.assoc, ← bandIsoConvolution_restr n k (show (0 : ℝ≥0) ≤ r from bot_le),
    Category.assoc, bandIsoConvolution_unit]
  rfl

/-- Two successive scalar kernel restrictions equal the restriction between the outer boxes. -/
theorem convolutionRestr_trans {r s t : ℝ≥0} (h : r ≤ s) (j : s ≤ t) :
    convolutionRestr n k j ≫ convolutionRestr n k h = convolutionRestr n k (h.trans j) := by
  apply (cancel_epi (bandIsoConvolution n k t).hom).1
  rw [← Category.assoc, ← bandIsoConvolution_restr n k j, Category.assoc,
    ← bandIsoConvolution_restr n k h, ← Category.assoc, restr_trans,
    bandIsoConvolution_restr n k (h.trans j)]

/-- Restricting the scalar kernel to the same box is the identity. -/
theorem convolutionRestr_refl (r : ℝ≥0) : convolutionRestr n k (le_refl r) = 𝟙 _ := by
  let e := bandIsoConvolution n k r
  apply (cancel_epi e.hom).1
  exact (bandIsoConvolution_restr n k (le_refl r)).symm.trans
    ((congrArg (· ≫ e.hom) (restr_refl k V (r : ℝ))).trans
      ((Category.id_comp e.hom).trans (Category.comp_id e.hom).symm))

/-- Restricting through an intermediate box gives the same augmentation. -/
theorem convolutionRestr_aug {r s : ℝ≥0} (h : r ≤ s) :
    convolutionRestr n k h ≫ convolutionAug n k r = convolutionAug n k s := by
  unfold convolutionAug
  rw [← Category.assoc, convolutionRestr_trans]

variable [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z (Fin n → ℝ) a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Icc u v)))]

/-- Compose two closed-box convolutions via the band compositor on their sheared cylinders. -/
def convolutionComp (r s : ℝ≥0) :
    convolution n k r ⋙ convolution n k s ≅ convolution n k (r + s) :=
  (NatIso.hcomp (bandIsoConvolution n k r) (bandIsoConvolution n k s)).symm ≪≫
    TComp k V r.coe_nonneg s.coe_nonneg ≪≫ bandIsoConvolution n k (r + s)

/-- Comparing two boxes with their bands intertwines their compositors. -/
theorem bandIsoConvolution_comp (r s : ℝ≥0) :
    (TComp k V r.coe_nonneg s.coe_nonneg).hom ≫ (bandIsoConvolution n k (r+s)).hom =
      ((bandIsoConvolution n k r).hom ◫ (bandIsoConvolution n k s).hom) ≫
        (convolutionComp n k r s).hom := by
  exact (Iso.hom_inv_id_assoc (NatIso.hcomp (bandIsoConvolution n k r)
    (bandIsoConvolution n k s)) _).symm

end TDA.Sheaf.ClosedBoxConvolution
