import TDA.Stability.Flow
import TDA.Sheaf.BandCompositionAssociativity

/-!
# Real-band convolution on the opposite derived category

Band restriction maps decrease the radius. Taking opposites gives a strong flow on the
opposite of the bounded-below derived category of sheaves of modules on the real line.
-/

noncomputable section

open CategoryTheory Opposite
open scoped NNReal

namespace TDA.Sheaf.BandConvolution

variable (k : Type) [Ring k]
  [HasDerivedCategory (realLine.Sheaf (ModuleCat k))]
  [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat k))]

local notation "D⁺[" k "]" => DerivedCategory.Plus (realLine.Sheaf (ModuleCat k))

omit [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat k))] in
private theorem eqToHom_restr {a b c : ℝ} (e : a = b) (h : c ≤ b) :
    eqToHom (congrArg (T k) e) ≫ restr k h = restr k (e.symm ▸ h) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

omit [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat k))] in
private theorem restr_eqToHom_of_eq {a b : ℝ} (e : a = b) :
    restr k e.ge = eqToHom (congrArg (T k) e) := by
  subst e
  rw [eqToHom_refl, restr_refl]

private def bandComp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    T k b ⋙ T k a ≅ T k (a + b) :=
  TCompOfEq k hb ha (add_comm b a)

private theorem bandComp_order {a a' b b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ a') (h' : b ≤ b') :
    (restr k h' ◫ restr k h) ≫ (bandComp k ha hb).hom =
      (bandComp k (ha.trans h) (hb.trans h')).hom ≫ restr k (add_le_add h h') := by
  simp only [bandComp, TCompOfEq_hom, Category.assoc]
  rw [← Category.assoc, hcomp_restr_TComp_hom k hb ha h' h,
    Category.assoc, restr_eqToHom k _ (add_comm b a), eqToHom_restr k (add_comm b' a')]

private theorem inv_square {C : Type*} [Category* C] {W X Y Z : C}
    (i : W ≅ X) (j : Y ≅ Z) {f : W ⟶ Y} {g : X ⟶ Z}
    (h : f ≫ j.hom = i.hom ≫ g) :
    g ≫ j.inv = i.inv ≫ f := by
  rw [← cancel_mono j.hom, Category.assoc, j.inv_hom_id, Category.comp_id,
    Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem bandComp_order_left_inv {a a' b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ a') (F : D⁺[k]) :
    (restr k (add_le_add h (le_refl b))).app F ≫ (bandComp k ha hb).inv.app F =
      (bandComp k (ha.trans h) hb).inv.app F ≫ (restr k h).app ((T k b).obj F) := by
  have e := inv_square (bandComp k (ha.trans h) hb) (bandComp k ha hb)
    (bandComp_order k ha hb h (le_refl b))
  rw [restr_refl] at e
  simpa only [NatTrans.comp_app, NatTrans.id_hcomp_app] using NatTrans.congr_app e F

private theorem bandComp_order_right_inv {a b b' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ b') (F : D⁺[k]) :
    (restr k (add_le_add (le_refl a) h)).app F ≫ (bandComp k ha hb).inv.app F =
      (bandComp k ha (hb.trans h)).inv.app F ≫ (T k a).map ((restr k h).app F) := by
  have e := inv_square (bandComp k ha (hb.trans h)) (bandComp k ha hb)
    (bandComp_order k ha hb (le_refl a) h)
  rw [restr_refl] at e
  simpa only [NatTrans.comp_app, NatTrans.hcomp_id_app] using NatTrans.congr_app e F

private theorem bandComp_assoc {a b c ab bc s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (eab : a + b = ab) (ebc : b + c = bc) (es : ab + c = s) (es' : a + bc = s) :
    Functor.whiskerRight (TCompOfEq k ha hb eab).hom (T k c) ≫
        (TCompOfEq k (eab ▸ add_nonneg ha hb) hc es).hom =
      (Functor.associator (T k a) (T k b) (T k c)).hom ≫
        Functor.whiskerLeft (T k a) (TCompOfEq k hb hc ebc).hom ≫
          (TCompOfEq k ha (ebc ▸ add_nonneg hb hc) es').hom := by
  subst ab
  subst bc
  subst s
  simpa only [TCompOfEq_rfl] using TComp_assoc_hom k ha hb hc

private theorem bandComp_assoc_inv {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (F : D⁺[k]) :
    (restr k (add_assoc a b c).ge).app F ≫ (bandComp k ha (add_nonneg hb hc)).inv.app F ≫
        (T k a).map ((bandComp k hb hc).inv.app F) =
      (bandComp k (add_nonneg ha hb) hc).inv.app F ≫
        (bandComp k ha hb).inv.app ((T k c).obj F) := by
  let lhs := Functor.isoWhiskerRight (bandComp k hb hc) (T k a) ≪≫
    bandComp k ha (add_nonneg hb hc)
  let rhs := Functor.isoWhiskerLeft (T k c) (bandComp k ha hb) ≪≫
    bandComp k (add_nonneg ha hb) hc
  let transport := eqToIso (congrArg (T k) (add_assoc a b c).symm)
  let reassociate := (Functor.associator (T k c) (T k b) (T k a)).symm
  have he : rhs = reassociate ≪≫ lhs ≪≫ transport := by
    apply Iso.ext
    have h := bandComp_assoc k hc hb ha (add_comm c b) (add_comm b a)
      (show b + c + a = (a + b) + c by ac_rfl)
      (show c + (a + b) = (a + b) + c by ac_rfl)
    simp only [TCompOfEq_hom] at h
    simp only [lhs, rhs, transport, reassociate, Iso.trans_hom, Iso.symm_hom,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, bandComp, TCompOfEq_hom,
      eqToIso.hom, Category.assoc, eqToHom_trans]
    refine NatTrans.ext (funext fun M => ?_)
    have hm := NatTrans.congr_app h M
    simpa only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp] using hm.symm
  have hi := NatTrans.congr_app (congrArg Iso.inv he.symm) F
  rw [restr_eqToHom_of_eq k (add_assoc a b c)]
  simpa only [lhs, rhs, transport, reassociate, Iso.trans_inv, Iso.symm_inv,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    eqToIso.inv, Category.assoc, Category.comp_id] using hi

private theorem bandComp_zero_left_inv {b : ℝ} (hb : 0 ≤ b) (F : D⁺[k]) :
    (restr k (zero_add b).le).app F ≫ (bandComp k (le_refl (0 : ℝ)) hb).inv.app F =
      (T0Iso k).inv.app ((T k b).obj F) := by
  have e : bandComp k (le_refl (0 : ℝ)) hb ≪≫ eqToIso (congrArg (T k) (zero_add b)) =
      Functor.isoWhiskerLeft (T k b) (T0Iso k) ≪≫ Functor.rightUnitor (T k b) := by
    apply Iso.ext
    simpa only [bandComp, Iso.trans_hom, eqToIso.hom, TCompOfEq_hom,
      Category.assoc, eqToHom_trans, Functor.isoWhiskerLeft_hom] using
      TCompOfEq_zero_right_hom k hb
  rw [restr_eqToHom_of_eq k (zero_add b).symm]
  simpa only [Iso.trans_inv, eqToIso.inv,
    NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Functor.rightUnitor_inv_app, Category.id_comp] using
    NatTrans.congr_app (congrArg Iso.inv e) F

private theorem bandComp_zero_right_inv {a : ℝ} (ha : 0 ≤ a) (F : D⁺[k]) :
    (restr k (add_zero a).le).app F ≫ (bandComp k ha (le_refl (0 : ℝ))).inv.app F =
      (T k a).map ((T0Iso k).inv.app F) := by
  have e : bandComp k ha (le_refl (0 : ℝ)) ≪≫ eqToIso (congrArg (T k) (add_zero a)) =
      Functor.isoWhiskerRight (T0Iso k) (T k a) ≪≫ Functor.leftUnitor (T k a) := by
    apply Iso.ext
    simpa only [bandComp, Iso.trans_hom, eqToIso.hom, TCompOfEq_hom,
      Category.assoc, eqToHom_trans, Functor.isoWhiskerRight_hom] using
      TCompOfEq_zero_left_hom k ha
  rw [restr_eqToHom_of_eq k (add_zero a).symm]
  simpa only [Iso.trans_inv, eqToIso.inv,
    NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Functor.leftUnitor_inv_app, Category.id_comp] using
    NatTrans.congr_app (congrArg Iso.inv e) F

private def oppositeFlow {C : Type*} [Category* C] (F : ℝ → C ⥤ C)
    (r : ∀ {a b : ℝ}, a ≤ b → (F b ⟶ F a))
    (r_refl : ∀ a, r (le_refl a) = 𝟙 (F a))
    (r_trans : ∀ {a b c} (h : a ≤ b) (h' : b ≤ c), r h' ≫ r h = r (h.trans h'))
    (zero : F 0 ≅ 𝟭 C)
    (comp : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (F b ⋙ F a ≅ F (a + b)))
    (order_left : ∀ {a a' b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ a') (X : C),
      (r (add_le_add h (le_refl b))).app X ≫ (comp ha hb).inv.app X =
        (comp (ha.trans h) hb).inv.app X ≫ (r h).app ((F b).obj X))
    (order_right : ∀ {a b b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ b') (X : C),
      (r (add_le_add (le_refl a) h)).app X ≫ (comp ha hb).inv.app X =
        (comp ha (hb.trans h)).inv.app X ≫ (F a).map ((r h).app X))
    (assoc : ∀ {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (X : C),
      (r (add_assoc a b c).ge).app X ≫ (comp ha (add_nonneg hb hc)).inv.app X ≫
          (F a).map ((comp hb hc).inv.app X) =
        (comp (add_nonneg ha hb) hc).inv.app X ≫ (comp ha hb).inv.app ((F c).obj X))
    (zero_left : ∀ {b : ℝ} (hb : 0 ≤ b) (X : C),
      (r (zero_add b).le).app X ≫ (comp (le_refl 0) hb).inv.app X =
        zero.inv.app ((F b).obj X))
    (zero_right : ∀ {a : ℝ} (ha : 0 ≤ a) (X : C),
      (r (add_zero a).le).app X ≫ (comp ha (le_refl 0)).inv.app X =
        (F a).map (zero.inv.app X)) : TDA.Stability.Flow Cᵒᵖ where
  obj a := (F a).op
  le h := NatTrans.op (r h)
  le_id a := congrArg NatTrans.op (r_refl a)
  le_comp h h' := congrArg NatTrans.op (r_trans h h')
  zeroIso := (NatIso.op zero).symm
  compIso a b := (NatIso.op (comp a.coe_nonneg b.coe_nonneg)).symm
  compIso_hom_le_left {a _} h b X :=
    Quiver.Hom.unop_inj (order_left a.coe_nonneg b.coe_nonneg h X.unop)
  compIso_hom_le_right a {b _} h X :=
    Quiver.Hom.unop_inj (order_right a.coe_nonneg b.coe_nonneg h X.unop)
  assoc a b c X :=
    Quiver.Hom.unop_inj ((Category.assoc _ _ _).trans
      (assoc a.coe_nonneg b.coe_nonneg c.coe_nonneg X.unop))
  zero_left b X := Quiver.Hom.unop_inj (zero_left b.coe_nonneg X.unop)
  zero_right a X := Quiver.Hom.unop_inj (zero_right a.coe_nonneg X.unop)

/-- Real-band convolution defines a strong flow on the opposite bounded-below derived category
of sheaves of `k`-modules on the real line. -/
def bandOpFlow : TDA.Stability.Flow (D⁺[k])ᵒᵖ :=
  oppositeFlow (T k) (fun h => restr k h) (restr_refl k) (fun h h' => restr_trans k h h')
    (T0Iso k) (fun ha hb => bandComp k ha hb)
    (fun ha hb h => bandComp_order_left_inv k ha hb h)
    (fun ha hb h => bandComp_order_right_inv k ha hb h)
    (fun ha hb hc => bandComp_assoc_inv k ha hb hc)
    (fun hb => bandComp_zero_left_inv k hb) (fun ha => bandComp_zero_right_inv k ha)

/-- The unit of the opposite flow is the opposite of the band augmentation. -/
theorem bandOpFlow_unit (a : ℝ≥0) :
    (bandOpFlow k).unit a = NatTrans.op (aug k a.coe_nonneg) :=
  rfl

end TDA.Sheaf.BandConvolution
