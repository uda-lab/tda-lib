import TDA.Sheaf.BaseChangeRestriction
import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Inverse images along pointwise specializations -/

noncomputable section

open CategoryTheory TopCat TopologicalSpace Opposite

namespace TDA.Sheaf

variable (k : Type) [Ring k] {X Y : TopCat.{0}}

private theorem inverseOpen_le {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x) (U : Opens Y) :
    (Opens.map f).obj U ≤ (Opens.map g).obj U :=
  fun x hx => (h x).mem_open U.isOpen hx

/-- Restriction of sections along a pointwise specialization of maps to a space. -/
def pushforwardSpecializes {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x) :
    TopologicalSheaf.pushforward (ModuleCat.{0} k) g ⟶
      TopologicalSheaf.pushforward (ModuleCat.{0} k) f where
  app F := ObjectProperty.homMk {
    app := fun U => F.presheaf.map (homOfLE (inverseOpen_le h U.unop)).op
    naturality := fun _ _ _ => by
      change F.presheaf.map _ ≫ F.presheaf.map _ = F.presheaf.map _ ≫ F.presheaf.map _
      rw [← F.presheaf.map_comp, ← F.presheaf.map_comp]
      congr 1 }
  naturality {F G} m := by
    apply CategoryTheory.Sheaf.hom_ext
    ext U : 2
    exact (m.hom.naturality (homOfLE (inverseOpen_le h U.unop)).op).symm

/-- Restriction along reflexive specialization is the identity. -/
theorem pushforwardSpecializes_refl (f : X ⟶ Y) :
    pushforwardSpecializes k (f := f) (g := f) (fun _ => specializes_rfl) = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  apply CategoryTheory.Sheaf.hom_ext
  ext U : 2
  exact F.presheaf.map_id _

/-- Restrictions of direct images compose along successive specializations. -/
theorem pushforwardSpecializes_trans {f g l : X ⟶ Y}
    (h : ∀ x, g x ⤳ f x) (j : ∀ x, l x ⤳ g x) :
    pushforwardSpecializes k j ≫ pushforwardSpecializes k h =
      pushforwardSpecializes k (fun x => (j x).trans (h x)) := by
  apply NatTrans.ext
  funext F
  apply CategoryTheory.Sheaf.hom_ext
  ext U : 2
  exact (F.presheaf.map_comp _ _).symm

/-- Specialization of ordinary inverse images, the left mate of restriction of sections. -/
def pullbackSpecializes {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x) :
    TopologicalSheaf.pullback (ModuleCat.{0} k) f ⟶ TopologicalSheaf.pullback (ModuleCat.{0} k) g :=
  (conjugateEquiv (TopologicalSheaf.pullbackPushforwardAdjunction _ g)
    (TopologicalSheaf.pullbackPushforwardAdjunction _ f)).symm (pushforwardSpecializes k h)

/-- The mate of reflexive specialization is the identity on inverse image. -/
theorem pullbackSpecializes_refl (f : X ⟶ Y) :
    pullbackSpecializes k (f := f) (g := f) (fun _ => specializes_rfl) = 𝟙 _ := by
  rw [pullbackSpecializes, pushforwardSpecializes_refl, conjugateEquiv_symm_id]

/-- Specializations of ordinary inverse images compose. -/
theorem pullbackSpecializes_trans {f g l : X ⟶ Y}
    (h : ∀ x, g x ⤳ f x) (j : ∀ x, l x ⤳ g x) :
    pullbackSpecializes k h ≫ pullbackSpecializes k j =
      pullbackSpecializes k (fun x => (j x).trans (h x)) := by
  simp only [pullbackSpecializes, conjugateEquiv_symm_comp, pushforwardSpecializes_trans]

/-- The mate of the canonical isomorphism between two left adjoints is the identity. -/
theorem conjugate_leftAdjointUniq {C D : Type*} [Category* C] [Category* D]
    {L M : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (b : M ⊣ R) :
    conjugateEquiv b a (a.leftAdjointUniq b).hom = 𝟙 R :=
  (conjugateEquiv b a).apply_symm_apply (𝟙 R)

variable {W : TopCat.{0}}

/-- Inverse image along a further map commutes with specialization of maps. -/
theorem pullbackSpecializes_comp (i : W ⟶ X) {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x) :
    Functor.whiskerRight (pullbackSpecializes k h) (TopologicalSheaf.pullback _ i) ≫
        (pullbackCompIso k i g).hom =
      (pullbackCompIso k i f).hom ≫ pullbackSpecializes k
        (f := i ≫ f) (g := i ≫ g) (fun w => h (i w)) := by
  let ai := TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i
  let af := TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f
  let ag := TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) g
  let aif := TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (i ≫ f)
  let aig := TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (i ≫ g)
  apply (conjugateEquiv aig (af.comp ai)).injective
  rw [← conjugateEquiv_comp aig (ag.comp ai) (af.comp ai),
    ← conjugateEquiv_comp aig aif (af.comp ai)]
  change conjugateEquiv aig (ag.comp ai) ((ag.comp ai).leftAdjointUniq aig).hom ≫ _ =
    _ ≫ conjugateEquiv aif (af.comp ai) ((af.comp ai).leftAdjointUniq aif).hom
  erw [conjugate_leftAdjointUniq (ag.comp ai) aig, conjugate_leftAdjointUniq (af.comp ai) aif,
    Category.id_comp, Category.comp_id, conjugateEquiv_whiskerRight ag af ai]
  simp only [pullbackSpecializes, Equiv.apply_symm_apply, ag, af, aif, aig]
  apply NatTrans.ext
  funext G
  apply CategoryTheory.Sheaf.hom_ext
  ext U : 2
  rfl

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

/-- The specialization of inverse images on bounded-below complexes. -/
def pullbackSpecializesPlus {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x) :
    pullbackPlus k f ⟶ pullbackPlus k g :=
  (pullbackSpecializes k h).rightDerivedFunctorPlus

/-- Reflexive specialization acts identically on derived inverse images. -/
theorem pullbackSpecializesPlus_refl (f : X ⟶ Y) :
    pullbackSpecializesPlus k (f := f) (g := f) (fun _ => specializes_rfl) = 𝟙 _ := by
  rw [pullbackSpecializesPlus, pullbackSpecializes_refl, NatTrans.rightDerivedFunctorPlus_id]

/-- Derived inverse-image maps compose along successive specializations. -/
theorem pullbackSpecializesPlus_trans {f g l : X ⟶ Y}
    (h : ∀ x, g x ⤳ f x) (j : ∀ x, l x ⤳ g x) :
    pullbackSpecializesPlus k h ≫ pullbackSpecializesPlus k j =
      pullbackSpecializesPlus k (fun x => (j x).trans (h x)) := by
  simp only [pullbackSpecializesPlus, ← NatTrans.rightDerivedFunctorPlus_comp,
    pullbackSpecializes_trans]

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) W)]

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) W)] in
private theorem compIso_inv_specializes (i : W ⟶ X) {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x)
    (K : CochainComplex.Plus (TopologicalSheaf (ModuleCat.{0} k) Y)) :
    (pullbackSpecializes k (f := i ≫ f) (g := i ≫ g)
      (fun w => h (i w))).mapCochainComplexPlus.app K ≫
        (mapCochainComplexPlusCompIso (pullbackCompIso k i g)).inv.app K =
      (mapCochainComplexPlusCompIso (pullbackCompIso k i f)).inv.app K ≫
        (TopologicalSheaf.pullback (ModuleCat.{0} k) i).mapCochainComplexPlus.map
          ((pullbackSpecializes k h).mapCochainComplexPlus.app K) := by
  ext a : 2
  let d := (pullbackCompIso k i f).app (K.obj.X a)
  let e := (pullbackCompIso k i g).app (K.obj.X a)
  let l := (TopologicalSheaf.pullback _ i).map ((pullbackSpecializes k h).app (K.obj.X a))
  let m := (pullbackSpecializes k (f := i ≫ f) (g := i ≫ g) (fun w => h (i w))).app (K.obj.X a)
  change m ≫ e.inv = d.inv ≫ l
  have H : l ≫ e.hom = d.hom ≫ m := NatTrans.congr_app (pullbackSpecializes_comp k i h) (K.obj.X a)
  apply (cancel_epi d.hom).mp
  apply (cancel_mono e.hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using H.symm

private theorem paste_comparison_units {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (Q : C ⥤ D) (R : E ⥤ D) {A B C₀ D₀ : C} {X Y P S : E}
    (a : A ⟶ B) (b : B ⟶ D₀) (c : A ⟶ C₀) (d : C₀ ⟶ D₀)
    (m : Q.obj C₀ ⟶ R.obj X) (m' : Q.obj D₀ ⟶ R.obj Y)
    (u : X ⟶ Y) (f : X ⟶ P) (g : Y ⟶ S) (t : P ⟶ S)
    (h₁ : a ≫ b = c ≫ d) (h₂ : Q.map d ≫ m' = m ≫ R.map u) (h₃ : f ≫ t = u ≫ g) :
    Q.map a ≫ Q.map b ≫ m' ≫ R.map g = Q.map c ≫ m ≫ R.map f ≫ R.map t := by
  rw [← Q.map_comp_assoc, h₁, Q.map_comp, Category.assoc, reassoc_of% h₂,
    ← R.map_comp, ← h₃, R.map_comp]

private theorem pullbackSpecializesPlus_comp_inv (i : W ⟶ X) {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x) :
    pullbackSpecializesPlus k (f := i ≫ f) (g := i ≫ g) (fun w => h (i w)) ≫
        pullbackPlusCompHom k i g =
      pullbackPlusCompHom k i f ≫ Functor.whiskerRight (pullbackSpecializesPlus k h)
        (pullbackPlus k i) := by
  letI : UnivLE.{0, 0} := UnivLE.self
  apply Functor.rightDerived_ext (pullbackPlus k (i ≫ f))
    (TopologicalSheaf.pullback (ModuleCat.{0} k) (i ≫ f)).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso _)
  refine NatTrans.ext (funext fun K => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    pullbackSpecializesPlus, NatTrans.rightDerivedFunctorPlus_fac_app_assoc,
    pullbackPlusCompHom_fac_app_assoc, pullbackPlusCompHom_fac_app]
  let p := TopologicalSheaf.pullback (ModuleCat.{0} k) i
  let f₀ := TopologicalSheaf.pullback (ModuleCat.{0} k) f
  let g₀ := TopologicalSheaf.pullback (ModuleCat.{0} k) g
  let τ := pullbackSpecializes k h
  let u := τ.mapCochainComplexPlus.app K
  let a := ((pullbackSpecializes k (f := i ≫ f) (g := i ≫ g)
    (fun w => h (i w))).mapCochainComplexPlus.app K)
  let b := (mapCochainComplexPlusCompIso (pullbackCompIso k i g)).inv.app K
  let c := (mapCochainComplexPlusCompIso (pullbackCompIso k i f)).inv.app K
  let d := p.mapCochainComplexPlus.map u
  let m := p.rightDerivedFunctorPlusUnit.app (f₀.mapCochainComplexPlus.obj K)
  let m' := p.rightDerivedFunctorPlusUnit.app (g₀.mapCochainComplexPlus.obj K)
  let r := DerivedCategory.Plus.Q.map u
  let α := f₀.rightDerivedFunctorPlusUnit.app K
  let β := g₀.rightDerivedFunctorPlusUnit.app K
  let γ := τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K)
  let Q := DerivedCategory.Plus.Q (C := TopologicalSheaf (ModuleCat.{0} k) W)
  let R := pullbackPlus k i
  have hComp : a ≫ b = c ≫ d := compIso_inv_specializes k i h K
  have hUnit : Q.map d ≫ m' = m ≫ R.map r := p.rightDerivedFunctorPlusUnit.naturality u
  have hNat : α ≫ γ = r ≫ β := τ.rightDerivedFunctorPlus_fac_app K
  have hPaste := paste_comparison_units Q R a b c d m m' r α β γ hComp hUnit hNat
  dsimp only [Q, R, a, b, c, m, m', α, β, γ, p, f₀, g₀, τ] at hPaste
  exact hPaste

/-- The derived inverse-image compositor commutes with specialization of maps. -/
theorem pullbackSpecializesPlus_comp (i : W ⟶ X) {f g : X ⟶ Y} (h : ∀ x, g x ⤳ f x) :
    (pullbackPlusCompIso k i f).hom ≫
        pullbackSpecializesPlus k (f := i ≫ f) (g := i ≫ g) (fun w => h (i w)) =
      Functor.whiskerRight (pullbackSpecializesPlus k h) (pullbackPlus k i) ≫
        (pullbackPlusCompIso k i g).hom := by
  apply (cancel_epi (pullbackPlusCompIso k i f).inv).1
  apply (cancel_mono (pullbackPlusCompIso k i g).inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  exact pullbackSpecializesPlus_comp_inv k i h

end TDA.Sheaf
