import Mathlib.Tactic.IrreducibleDef
import TDA.Sheaf.ClosedBoxCornerImage
import TDA.Sheaf.RightDerivedHomologyNaturality
import TDA.Sheaf.OrthantInverseTranslation
import TDA.Sheaf.NormedBandDirectImage

/-! # The closed-band functor on Euclidean inverse images and the orthant source shift -/

noncomputable section

open CategoryTheory
open scoped NNReal

namespace TDA.Sheaf

open CategoryTheory TopCat DerivedCategory

variable (k : Type) [Ring k] {X Y B : TopCat.{0}}
  [HasDerivedCategory (X.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (B.Sheaf (ModuleCat.{0} k))]

private theorem singleComparison_specializes {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x)
    (F : Y.Sheaf (ModuleCat.{0} k)) :
    (singleRightDerivedFunctorPlusComparison (TopCat.Sheaf.pullback _ f) 0).app F ≫
        (pullbackSpecializesPlus k h).app ((Plus.singleFunctor _ 0).obj F) =
      (Plus.singleFunctor _ 0).map ((pullbackSpecializes k h).app F) ≫
        (singleRightDerivedFunctorPlusComparison (TopCat.Sheaf.pullback _ g) 0).app F := by
  rw [singleRightDerivedFunctorPlusComparison_app, singleRightDerivedFunctorPlusComparison_app]
  let τ := pullbackSpecializes k h
  exact singleRightDerivedComparison_naturality τ τ.rightDerivedFunctorPlus F _ _
    (τ.rightDerivedFunctorPlus_fac_app (singlePlus 0 F))

private def singleGraph (q : X ⟶ B) (p : X ⟶ Y) :
    Y.Sheaf (ModuleCat.{0} k) ⥤ Plus (B.Sheaf (ModuleCat.{0} k)) :=
  TopCat.Sheaf.pullback _ p ⋙ Plus.singleFunctor _ 0 ⋙ pushforwardPlus k q

/-- Write a derived input graph on degree-zero objects as the graph of ordinary inverse image. -/
private def singleGraphIso (q : X ⟶ B) (p : X ⟶ Y) :
    Plus.singleFunctor _ 0 ⋙ (pullbackPlus k p ⋙ pushforwardPlus k q) ≅ singleGraph k q p :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (singleRightDerivedFunctorPlusComparison
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) p) 0)).symm _ ≪≫ Functor.associator _ _ _

/-- The input specialization of a graph on single objects is the ordinary inverse-image map. -/
private theorem singleGraphIso_hom_app (q : X ⟶ B) (p : X ⟶ Y) (F : Y.Sheaf (ModuleCat.{0} k)) :
    (singleGraphIso k q p).hom.app F =
      (pushforwardPlus k q).map ((asIso (singleRightDerivedFunctorPlusComparison
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) p) 0)).inv.app F) := by
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.id_comp]
  exact Category.comp_id _

private theorem singleGraphIso_specializes {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x) (q : X ⟶ B)
    (F : Y.Sheaf (ModuleCat.{0} k)) :
    (singleGraphIso k q f).hom.app F ≫ (pushforwardPlus k q).map
        ((Plus.singleFunctor _ 0).map ((pullbackSpecializes k h).app F)) =
      (specializeInput k h q).app ((Plus.singleFunctor _ 0).obj F) ≫
        (singleGraphIso k q g).hom.app F := by
  let z (p : X ⟶ Y) := asIso (singleRightDerivedFunctorPlusComparison
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) p) 0)
  let τ := (pullbackSpecializesPlus k h).app ((Plus.singleFunctor _ 0).obj F)
  let a := (Plus.singleFunctor _ 0).map ((pullbackSpecializes k h).app F)
  have H : (z f).hom.app F ≫ τ = a ≫ (z g).hom.app F := singleComparison_specializes k h F
  have H' : (z f).inv.app F ≫ a = τ ≫ (z g).inv.app F := by
    apply (cancel_epi ((z f).hom.app F)).1
    rw [Iso.hom_inv_id_app_assoc, ← Category.assoc, H, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [singleGraphIso_hom_app, singleGraphIso_hom_app]
  change (pushforwardPlus k q).map _ ≫ (pushforwardPlus k q).map _ =
    (pushforwardPlus k q).map _ ≫ (pushforwardPlus k q).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (pushforwardPlus k q).map H'

end TDA.Sheaf

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat TopologicalSpace Opposite Set OrthantSheaf

variable (n : ℕ) (k : Type) [Ring k]
set_option quotPrecheck false in
local notation "Mod" => (ModuleCat.{0} k)

private theorem sourceTarget {r : ℝ≥0} (x : orthantSpace n) : x ⤳ orthantTranslate r x := by
  rw [specializes_iff_forall_open]
  intro U hU hx
  exact isUpperSet_opens (⟨U,hU⟩ : Opens (orthantSpace n))
    (show (fun i => WithOrthant.ofOrthant x i - (r : ℝ)) ≤ WithOrthant.ofOrthant x
      from fun i => sub_le_self _ r.coe_nonneg) hx

private def sourceRestriction (r : ℝ≥0) : sourceShift (n := n) Mod r ⟶ 𝟭 _ where
  app := sourceTransition r
  naturality {F G} f := by
    apply CategoryTheory.Sheaf.hom_ext
    ext U : 2
    exact (f.hom.naturality _).symm

private theorem conjugate_sourceRestriction (r : ℝ≥0) :
    conjugateEquiv Adjunction.id (inverseTranslationAdjunction (n := n) Mod r) (sourceRestriction n k r) =
      (orthantTranslation n).transition Mod r := by
  apply NatTrans.ext
  funext F
  have h := unit_conjugateEquiv Adjunction.id (inverseTranslationAdjunction (n := n) Mod r)
    (sourceRestriction n k r) F
  change 𝟙 _ ≫ _ = (inverseTranslationAdjunction Mod r).unit.app F ≫ _ at h
  rw [Category.id_comp] at h
  exact h.trans (homEquiv_sourceTransition r F)

private abbrev PB (f : TopCat.of (Fin n → ℝ) ⟶ orthantSpace n) := TopCat.Sheaf.pullback Mod f

/-- The translated input graph is the Euclidean inverse image of the ordinary source shift. -/
private def graphShift (r : ℝ≥0) :
    PB n k (toOrthant n ≫ orthantTranslate r) ≅ sourceShift Mod r ⋙ PB n k (toOrthant n) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction Mod (toOrthant n ≫ orthantTranslate r)).leftAdjointUniq
    ((inverseTranslationAdjunction (n := n) Mod r).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction Mod (toOrthant n)))

private theorem ordinary_shift_normalization (r : ℝ≥0) :
    (graphShift n k r).hom ≫ Functor.whiskerRight (sourceRestriction n k r) (PB n k (toOrthant n)) =
      pullbackSpecializes k (f := toOrthant n ≫ orthantTranslate r) (g := toOrthant n)
        (fun x => sourceTarget n (r := r) (toOrthant n x)) := by
  let A := TopCat.Sheaf.pullbackPushforwardAdjunction Mod (toOrthant n)
  let S := inverseTranslationAdjunction (n := n) Mod r
  let B := TopCat.Sheaf.pullbackPushforwardAdjunction Mod (toOrthant n ≫ orthantTranslate r)
  let l := (PB n k (toOrthant n)).leftUnitor
  have hleft : conjugateEquiv A (Adjunction.id.comp A) l.hom = 𝟙 _ := by
    exact (conjugateEquiv_leftUnitor_hom A).trans (by ext F : 2; rfl)
  apply (conjugateEquiv A B).injective
  change conjugateEquiv A B ((B.leftAdjointUniq (S.comp A)).hom ≫ _) =
    (conjugateEquiv A B) ((conjugateEquiv A B).symm _)
  rw [Equiv.apply_symm_apply, ← conjugateEquiv_comp A (S.comp A) B]
  erw [conjugate_leftAdjointUniq B (S.comp A), Category.comp_id]
  change conjugateEquiv A (S.comp A) (Functor.whiskerRight (sourceRestriction n k r) _ ≫ l.hom) = _
  rw [← conjugateEquiv_comp A (Adjunction.id.comp A) (S.comp A), hleft, Category.id_comp,
    conjugateEquiv_whiskerRight, conjugate_sourceRestriction]
  apply NatTrans.ext
  funext F
  apply CategoryTheory.Sheaf.hom_ext
  ext U : 2
  rfl

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat DerivedCategory OrthantSheaf
open scoped NNReal

attribute [local instance] HasDerivedCategory.standard
variable (n : ℕ) (k : Type) [Field k]
local notation "V" => (Fin n → ℝ)
local notation "E" => (TopCat.of (Fin n → ℝ))
local notation "Γ" => (orthantSpace n)
set_option quotPrecheck false in
local notation "Mod" => (ModuleCat.{0} k)

private def imageGraphShift (r : ℝ≥0) :
    singleGraph k (𝟙 E) (toOrthant n ≫ orthantTranslate r) ≅
      sourceShift Mod r ⋙ singleGraph k (𝟙 E) (toOrthant n) :=
  Functor.isoWhiskerRight (graphShift n k r) (Plus.singleFunctor _ 0 ⋙ pushforwardPlus k (𝟙 E)) ≪≫
    Functor.associator _ _ _

private theorem imageGraphShift_app (r : ℝ≥0) (F : (Γ).Sheaf Mod) :
    (imageGraphShift n k r).hom.app F ≫ (singleGraph k (𝟙 E) (toOrthant n)).map
        (sourceTransition r F) =
      (pushforwardPlus k (𝟙 E)).map ((Plus.singleFunctor _ 0).map
        ((pullbackSpecializes k (f := toOrthant n ≫ orthantTranslate r) (g := toOrthant n)
          (fun x => sourceTarget n (r := r) (toOrthant n x))).app F)) := by
  let L := Plus.singleFunctor ((E).Sheaf Mod) 0 ⋙ pushforwardPlus k (𝟙 E)
  have H := NatTrans.congr_app (ordinary_shift_normalization n k r) F
  change (graphShift n k r).hom.app F ≫ (PB n k (toOrthant n)).map (sourceTransition r F) = _ at H
  change (L.map ((graphShift n k r).hom.app F) ≫ 𝟙 _) ≫ L.map _ = L.map _
  rw [Category.comp_id, ← L.map_comp, H]

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

variable {C D : Type*} [Category* C] [Category* D]
variable (I : C ⥤ D) (S : C ⥤ C) (B₀ Bᵣ : D ⥤ D) (G₀ Gᵣ : C ⥤ D)
  (z : I ⋙ B₀ ≅ G₀) (b : I ⋙ Bᵣ ≅ Gᵣ) (g : Gᵣ ≅ S ⋙ G₀)
  (u : B₀ ≅ 𝟭 D)

private def graphZeroComparison : G₀ ≅ I :=
  z.symm ≪≫ Functor.isoWhiskerLeft I u ≪≫ I.rightUnitor

private def normalizedGraphComparison : I ⋙ Bᵣ ≅ S ⋙ I :=
  b ≪≫ g ≪≫ Functor.isoWhiskerLeft S (graphZeroComparison I B₀ G₀ z u)

private theorem normalizedGraphComparison_aug (ρ : Bᵣ ⟶ B₀) (σ : S ⟶ 𝟭 C)
    (h : ∀ F, b.hom.app F ≫ g.hom.app F ≫ G₀.map (σ.app F) =
      ρ.app (I.obj F) ≫ z.hom.app F) (F : C) :
    (normalizedGraphComparison I S B₀ Bᵣ G₀ Gᵣ z b g u).hom.app F ≫ I.map (σ.app F) =
      (ρ ≫ u.hom).app (I.obj F) := by
  let δ := graphZeroComparison I B₀ G₀ z u
  have e : z.hom.app F ≫ δ.hom.app F = u.hom.app (I.obj F) := by
    simp only [δ, graphZeroComparison, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      Iso.hom_inv_id_app_assoc]
    exact Category.comp_id _
  change (b.hom.app F ≫ g.hom.app F ≫ δ.hom.app (S.obj F)) ≫ I.map (σ.app F) = _
  rw [Category.assoc, Category.assoc, ← δ.hom.naturality]
  change b.hom.app F ≫ g.hom.app F ≫ G₀.map (σ.app F) ≫ δ.hom.app F =
    ρ.app (I.obj F) ≫ u.hom.app (I.obj F)
  rw [reassoc_of% (h F), e]

/-- Augmentation compatibility for any isomorphism equal to the normalized comparison. -/
private theorem normalizedGraphComparison_aug' {C D : Type*} [Category* C] [Category* D]
    (I : C ⥤ D) (S : C ⥤ C) (B₀ Bᵣ : D ⥤ D) (G₀ Gᵣ : C ⥤ D)
    (z : I ⋙ B₀ ≅ G₀) (b : I ⋙ Bᵣ ≅ Gᵣ) (g : Gᵣ ≅ S ⋙ G₀)
    (u : B₀ ≅ 𝟭 D) (ρ : Bᵣ ⟶ B₀) (σ : S ⟶ 𝟭 C)
    (h : ∀ F, b.hom.app F ≫ g.hom.app F ≫ G₀.map (σ.app F) =
      ρ.app (I.obj F) ≫ z.hom.app F) (F : C)
    (e : I ⋙ Bᵣ ≅ S ⋙ I)
    (he : normalizedGraphComparison I S B₀ Bᵣ G₀ Gᵣ z b g u = e) :
    e.hom.app F ≫ I.map (σ.app F) = (ρ ≫ u.hom).app (I.obj F) := by
  subst he
  exact normalizedGraphComparison_aug I S B₀ Bᵣ G₀ Gᵣ z b g u ρ σ h F

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat DerivedCategory NormedBand OrthantSheaf ClosedBoxConvolution
open scoped NNReal

attribute [local instance] HasDerivedCategory.standard
variable (n : ℕ) (k : Type) [Field k]
local notation "V" => (Fin n → ℝ)
local notation "E" => (TopCat.of (Fin n → ℝ))
set_option quotPrecheck false in
local notation "S₀" => (Plus.singleFunctor ((orthantSpace n).Sheaf (ModuleCat.{0} k)) 0)
local notation "φ" => (toOrthant n)

private abbrev singleImage : (orthantSpace n).Sheaf (ModuleCat.{0} k) ⥤
    Plus ((TopCat.of V).Sheaf (ModuleCat.{0} k)) :=
  S₀ ⋙ pullbackPlus k φ

set_option quotPrecheck false in
local notation "J" => (singleImage n k)

/-- On a single orthant sheaf the composite input leg gives the same band correspondence. -/
private def bandUpperInput (r : ℝ≥0) :
    J ⋙ T k V r ≅ S₀ ⋙ (pullbackPlus k (p V r ≫ φ) ⋙ pushforwardPlus k (q V r)) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S₀ (corrPullbackInputIso k (p V r) φ (q V r))

private def bandGraph {r : ℝ≥0} (c : E ⟶ D V r) (p' : E ⟶ orthantSpace n)
    (hp : c ≫ p V r ≫ φ = p') (hq : c ≫ q V r = 𝟙 E) :
    J ⋙ T k V r ⟶ singleGraph k (𝟙 E) p' :=
  (bandUpperInput n k r).hom ≫ Functor.whiskerLeft S₀
      (corrRestrAlong k c (p V r ≫ φ) (q V r) hp hq) ≫ (singleGraphIso k (𝟙 E) p').hom

private theorem isIso_bandGraph {r : ℝ≥0} (c : E ⟶ D V r) (p' : E ⟶ orthantSpace n)
    (hp : c ≫ p V r ≫ φ = p') (hq : c ≫ q V r = 𝟙 E)
    [IsIso (corrRestrAlong k c (p V r ≫ φ) (q V r) hp hq)] :
    IsIso (bandGraph n k c p' hp hq) := by unfold bandGraph; infer_instance

private def bandGraphIso {r : ℝ≥0} (c : E ⟶ D V r) (p' : E ⟶ orthantSpace n)
    (hp : c ≫ p V r ≫ φ = p') (hq : c ≫ q V r = 𝟙 E)
    (h : IsIso (corrRestrAlong k c (p V r ≫ φ) (q V r) hp hq)) :
    J ⋙ T k V r ≅ singleGraph k (𝟙 E) p' :=
  @asIso _ _ _ _ _ (isIso_bandGraph n k c p' hp hq)

private def diagonal : E ⟶ D V 0 := directImageGraph (𝟙 E) (𝟙 E) (fun y => (dist_self y).le)

private theorem corner_shifted_input (r : ℝ≥0) :
    corner n r ≫ upperInput n r = φ ≫ orthantTranslate r := rfl

private theorem diagonal_input : diagonal n ≫ upperInput n 0 = φ := rfl

private theorem diagonal_output : diagonal n ≫ q V 0 = 𝟙 E := rfl

private theorem incl_input (r : ℝ≥0) :
    incl V r.coe_nonneg ≫ upperInput n r = upperInput n 0 := rfl

private theorem incl_output (r : ℝ≥0) :
    incl V r.coe_nonneg ≫ q V r = q V 0 := rfl

private theorem isIso_diagonal : IsIso (diagonal n) := by
  have := isIso_q_zero V
  exact IsIso.of_isIso_fac_right (diagonal_output n)

private def zeroGraph : J ⋙ T k V 0 ≅ singleGraph k (𝟙 E) φ := by
  have := isIso_diagonal n
  exact bandGraphIso n k (r := 0) (diagonal n) φ (diagonal_input n) (diagonal_output n)
    (isIso_restrictAlong k (diagonal n) (p V 0 ≫ φ) (q V 0)
      (diagonal_input n) (diagonal_output n))

private theorem isIso_shifted_corner (r : ℝ≥0) :
    IsIso (corrRestrAlong k (corner n r) (p V r ≫ φ) (q V r)
      (corner_shifted_input n r) (corner_q n r)) :=
  isIso_lower_restriction n k r

private def lowerGraph (r : ℝ≥0) :
    J ⋙ T k V r ≅ singleGraph k (𝟙 E) (φ ≫ orthantTranslate r) :=
  bandGraphIso n k (corner n r) (φ ≫ orthantTranslate r) (corner_shifted_input n r) (corner_q n r)
    (isIso_shifted_corner n k r)

private theorem restrict_upper_diagonal (r : ℝ≥0) :
    corrRestrAlong k (corner n r) (upperInput n r) (q V r) (corner_shifted_input n r) (corner_q n r) ≫
        specializeInput k (p := φ ≫ orthantTranslate r) (p' := φ)
          (fun x => sourceTarget n (r := r) (φ x)) (𝟙 E) =
      corrRestrAlong k (incl V r.coe_nonneg) (upperInput n r) (q V r)
          (incl_input n r) (incl_output n r) ≫
        corrRestrAlong k (diagonal n) (upperInput n 0) (q V 0) (diagonal_input n) (diagonal_output n) := by
  have : IsIso (corrRestrAlong k (corner n r) (upperInput n r) (q V r)
      (corner_shifted_input n r) (corner_q n r)) := isIso_shifted_corner n k r
  have dcq : (diagonal n ≫ incl V r.coe_nonneg) ≫ q V r = 𝟙 E := rfl
  have dcp : (diagonal n ≫ incl V r.coe_nonneg) ≫ upperInput n r = φ := rfl
  have e := BandConvolution.corrRestrAlong_comp k (diagonal n) (incl V r.coe_nonneg)
    (upperInput n r) (q V r) (upperInput n 0) (q V 0) φ (𝟙 E)
    (incl_input n r) (incl_output n r) (diagonal_input n) (diagonal_output n)
  refine Eq.trans ?_ e.symm
  exact restrict_section_factors k (g := φ ≫ orthantTranslate r) (q V r)
    (specializes_lower n r) (corner n r) (corner_q n r) (corner_shifted_input n r)
    (diagonal n ≫ incl V r.coe_nonneg) dcq dcp

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat DerivedCategory NormedBand OrthantSheaf ClosedBoxConvolution
open scoped NNReal

attribute [local instance] HasDerivedCategory.standard
variable (n : ℕ) (k : Type) [Field k]
local notation "V" => (Fin n → ℝ)
local notation "E" => (TopCat.of (Fin n → ℝ))
set_option quotPrecheck false in
local notation "S₀" => (Plus.singleFunctor ((orthantSpace n).Sheaf (ModuleCat.{0} k)) 0)
local notation "φ" => (toOrthant n)
set_option quotPrecheck false in
local notation "J" => (singleImage n k)
local notation "R" => (pushforwardPlus k (𝟙 E))

private theorem bandUpperInput_hom_app (r : ℝ≥0) (F : (orthantSpace n).Sheaf (ModuleCat.{0} k)) :
    (bandUpperInput n k r).hom.app F =
      (corrPullbackInputIso k (p V r) φ (q V r)).hom.app ((S₀).obj F) :=
  Category.id_comp _

private theorem replaceSquare {C : Type*} [Category* C] {A B D Q : C}
    {r r' : A ⟶ B} {z z' : B ⟶ Q} {e e' : A ⟶ D} {j : D ⟶ Q}
    (v : r ≫ z = e ≫ j) (hr : r = r') (hz : z' = z) (he : e' = e) :
    r' ≫ z' = e' ≫ j := by
  cases hr
  cases hz
  cases he
  exact v

private theorem bandUpperInput_restr (r : ℝ≥0) (F : (orthantSpace n).Sheaf (ModuleCat.{0} k)) :
    (restr k V r.coe_nonneg).app ((J).obj F) ≫ (bandUpperInput n k 0).hom.app F =
      (bandUpperInput n k r).hom.app F ≫
        (corrRestrAlong k (incl V r.coe_nonneg) (p V r ≫ φ) (q V r) (rfl : _ = upperInput n 0)
          (rfl : _ = q V 0)).app ((S₀).obj F) := by
  have v := corrRestrAlong_pullbackInput_app k (incl V r.coe_nonneg) (p V r) (q V r) φ
    (rfl : _ = p V 0) (rfl : _ = q V 0) ((S₀).obj F)
  have w : corrRestrAlong k (incl V r.coe_nonneg) (p V r) (q V r)
      (rfl : _ = p V 0) (rfl : _ = q V 0) = restr k V r.coe_nonneg := Category.comp_id _
  exact replaceSquare v (NatTrans.congr_app w ((J).obj F))
    (bandUpperInput_hom_app n k 0 F) (bandUpperInput_hom_app n k r F)

private theorem pasteGraphRestriction {C : Type*} [Category* C]
    {A B D Q H L M N : C}
    (e : A ⟶ B) (a : B ⟶ D) (v : D ⟶ Q) (t : Q ⟶ N)
    (u : D ⟶ M) (z₀ : M ⟶ N) (j : B ⟶ L) (z : L ⟶ M)
    (ρ : A ⟶ H) (e₀ : H ⟶ L)
    (h₁ : v ≫ t = u ≫ z₀) (h₂ : a ≫ u = j ≫ z) (h₃ : ρ ≫ e₀ = e ≫ j) :
    (e ≫ a ≫ v) ≫ t = ρ ≫ e₀ ≫ z ≫ z₀ := by
  rw [Category.assoc, Category.assoc, h₁, ← Category.assoc a u, h₂, Category.assoc j z,
    ← Category.assoc e j, ← h₃, Category.assoc]

private theorem bandGraph_restrict (r : ℝ≥0) (F : (orthantSpace n).Sheaf (ModuleCat.{0} k)) :
    (lowerGraph n k r).hom.app F ≫ (imageGraphShift n k r).hom.app F ≫
        (singleGraph k (𝟙 E) φ).map (sourceTransition r F) =
      (restr k V r.coe_nonneg).app ((J).obj F) ≫ (zeroGraph n k).hom.app F := by
  let p' := φ ≫ orthantTranslate r
  let h (x : E) : φ x ⤳ p' x := sourceTarget n (r := r) (φ x)
  let a := (corrRestrAlong k (corner n r) (upperInput n r) (q V r) (corner_shifted_input n r) (corner_q n r)).app ((S₀).obj F)
  let z := (corrRestrAlong k (diagonal n) (upperInput n 0) (q V 0) (diagonal_input n) (diagonal_output n)).app ((S₀).obj F)
  let j := (corrRestrAlong k (incl V r.coe_nonneg) (upperInput n r) (q V r)
    (incl_input n r) (incl_output n r)).app ((S₀).obj F)
  let e := (bandUpperInput n k r).hom.app F
  let e₀ := (bandUpperInput n k 0).hom.app F
  let v := (singleGraphIso k (𝟙 E) p').hom.app F
  let v₀ := (singleGraphIso k (𝟙 E) φ).hom.app F
  let sp := (specializeInput k (p := p') (p' := φ) h (𝟙 E)).app ((S₀).obj F)
  let t := (R).map ((Plus.singleFunctor _ 0).map ((pullbackSpecializes k (f := p') (g := φ) h).app F))
  have s₁ : v ≫ t = sp ≫ v₀ := singleGraphIso_specializes k (f := p') (g := φ) h (𝟙 E) F
  have s₂ : a ≫ sp = j ≫ z := NatTrans.congr_app (restrict_upper_diagonal n k r) ((S₀).obj F)
  have s₃ : (restr k V r.coe_nonneg).app ((J).obj F) ≫ e₀ = e ≫ j := bandUpperInput_restr n k r F
  have g := imageGraphShift_app n k r F
  exact (congrArg ((lowerGraph n k r).hom.app F ≫ ·) g).trans
    (pasteGraphRestriction e a v t sp v₀ j z _ e₀ s₁ s₂ s₃)

/-- The band on the degree-zero derived inverse image is the source translation with its
zero-radius graph normalized by the diagonal unit. -/
private irreducible_def bandOnJ (r : ℝ≥0) : J ⋙ T k V r ≅ sourceShift (ModuleCat.{0} k) r ⋙ J :=
  normalizedGraphComparison J _ (T k V 0) (T k V r) _ _ (zeroGraph n k) (lowerGraph n k r)
    (imageGraphShift n k r) (T0Iso k V)

/-- The band comparison is given by the normalized graph comparison. -/
private theorem bandOnJ_eq_ngc (r : ℝ≥0) :
    normalizedGraphComparison J _ (T k V 0) (T k V r) _ _ (zeroGraph n k)
      (lowerGraph n k r) (imageGraphShift n k r) (T0Iso k V) = bandOnJ n k r :=
  (bandOnJ_def n k r).symm

/-- The source transition commutes with the band comparison. -/
private theorem bandOnJ_aug (r : ℝ≥0)
    (F : (orthantSpace n).Sheaf (ModuleCat.{0} k)) :
    (bandOnJ n k r).hom.app F ≫ (J).map (sourceTransition r F) =
      (aug k V r.coe_nonneg).app ((J).obj F) :=
  normalizedGraphComparison_aug' J _ _ _ _ _ (zeroGraph n k) (lowerGraph n k r)
    (imageGraphShift n k r) (T0Iso k V) (restr k V r.coe_nonneg)
    (sourceRestriction n k r) (bandGraph_restrict n k r) F (e := bandOnJ n k r)
    (he := bandOnJ_eq_ngc n k r)

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

variable {C D : Type*} [Category* C] [Category* D] {I J : C ⥤ D}
    (d : I ≅ J) {S : C ⥤ C} {T : D ⥤ D} (e : J ⋙ T ≅ S ⋙ J)

private def shiftAlongIso : I ⋙ T ≅ S ⋙ I :=
  Functor.isoWhiskerRight d T ≪≫ e ≪≫ Functor.isoWhiskerLeft S d.symm

private theorem shiftAlongIso_aug {F : C} (f : S.obj F ⟶ F) (α : T ⟶ 𝟭 D)
    (e' : I ⋙ T ≅ S ⋙ I) (he : shiftAlongIso d e = e')
    (h : e.hom.app F ≫ J.map f = α.app (J.obj F)) :
    e'.hom.app F ≫ I.map f = α.app (I.obj F) := by
  subst he
  change (T.map (d.hom.app F) ≫ e.hom.app F ≫ d.inv.app (S.obj F)) ≫ I.map f = _
  rw [Category.assoc, Category.assoc, ← d.inv.naturality, ← Category.assoc (e.hom.app F), h]
  rw [← Category.assoc, α.naturality, Category.assoc]
  change α.app (I.obj F) ≫ d.hom.app F ≫ d.inv.app F = α.app (I.obj F)
  rw [Iso.hom_inv_id_app]
  exact Category.comp_id _

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat DerivedCategory NormedBand OrthantSheaf
open scoped NNReal

attribute [local instance] HasDerivedCategory.standard
variable (n : ℕ) (k : Type) [Field k]

private irreducible_def imageSingleIso : inverseImage n k ≅ singleImage n k :=
  singleRightDerivedFunctorPlusIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) (toOrthant n)) 0

set_option quotPrecheck false in
local notation "C₀" => (orthantSpace n).Sheaf (ModuleCat.{0} k)
local notation "V" => (Fin n → ℝ)

/-- Transport a band comparison while retaining the source and target presentations
of the derived Euclidean category. The functor types retain the instances used
by the two inverse-image constructions. -/
private theorem transportImageAug
    (I : type_of% (inverseImage n k)) (J : type_of% (singleImage n k))
    (B : Plus ((space V).Sheaf (ModuleCat.{0} k)) ⥤ Plus ((space V).Sheaf (ModuleCat.{0} k)))
    (S : C₀ ⥤ C₀) (d : I ≅ J) (b : J ⋙ B ≅ S ⋙ J) (α : B ⟶ 𝟭 _)
    (e : I ⋙ B ≅ S ⋙ I) (he : shiftAlongIso d b = e) (F : C₀) (f : S.obj F ⟶ F)
    (h : b.hom.app F ≫ J.map f = α.app (J.obj F)) :
    e.hom.app F ≫ I.map f = α.app (I.obj F) :=
  shiftAlongIso_aug d b f α e he h

/-- The closed band on a Euclidean inverse image is the inverse image of the source shift. -/
def bandSourceShiftIso (r : ℝ≥0) :
    inverseImage n k ⋙ T k (Fin n → ℝ) r ≅ sourceShift (ModuleCat.{0} k) r ⋙ inverseImage n k :=
  shiftAlongIso (imageSingleIso n k) (bandOnJ n k r)

/-- The source transition corresponds to the band augmentation. -/
theorem bandSourceShiftIso_aug (r : ℝ≥0) (F : (orthantSpace n).Sheaf (ModuleCat.{0} k)) :
    (bandSourceShiftIso n k r).hom.app F ≫ (inverseImage n k).map (sourceTransition r F) =
      (aug k (Fin n → ℝ) r.coe_nonneg).app ((inverseImage n k).obj F) :=
  transportImageAug n k (inverseImage n k) (singleImage n k)
    (T k (Fin n → ℝ) r) (sourceShift (ModuleCat.{0} k) r) (imageSingleIso n k)
    (bandOnJ n k r) (aug k (Fin n → ℝ) r.coe_nonneg) (bandSourceShiftIso n k r) rfl F
    (sourceTransition r F) (bandOnJ_aug n k r F)

/-- The source transition at zero corresponds to the diagonal band unit. -/
theorem bandSourceShiftIso_zero (F : (orthantSpace n).Sheaf (ModuleCat.{0} k)) :
    (bandSourceShiftIso n k 0).hom.app F ≫ (inverseImage n k).map (sourceTransition 0 F) =
      (T0Iso k (Fin n → ℝ)).hom.app ((inverseImage n k).obj F) :=
  (bandSourceShiftIso_aug n k 0 F).trans (NatTrans.congr_app (aug_zero k _) _)

end TDA.Sheaf.EuclideanOrthantImage
