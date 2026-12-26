import TDA.Sheaf.BaseChangeRestriction

/-!
# Base-change mates for composed correspondences

Transport of a counit along the chain projection commutes with restriction of
the first correspondence. The map from the twofold correspondence to the
chain is given by restriction of the second correspondence followed by this
transported counit.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace TDA.Sheaf

variable (k : Type) [Ring k]

set_option quotPrecheck false in
local notation "D⁺[" X "]" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X)

set_option quotPrecheck false in
local notation "C[" p ", " q "]" => pullbackPlus k p ⋙ pushforwardPlus k q

section Restriction

variable {H A' A X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

/-- Pulling back a correspondence restriction before applying the transported counit
gives transport of the original counit along the composite chain projection. -/
theorem transportCounit_corrRestr (α : H ⟶ A') (j : A' ⟶ A) (p : A ⟶ X) (q : A ⟶ Y)
    (M : D⁺[X]) :
    (pullbackPlus k (α ≫ j ≫ q)).map ((corrRestr k j p q).app M) ≫
      (transportCounit k α (j ≫ p) (j ≫ q)).app M =
    (transportCounit k (α ≫ j) p q).app M := by
  let F := (C[p, q]).obj M
  have n := (pullbackPlusCompIso k α (j ≫ q)).inv.naturality ((corrRestr k j p q).app M)
  simp only [Functor.comp_map, Functor.comp_obj] at n
  simp only [transportCounit_app, Functor.comp_obj]
  rw [reassoc_of% n, ← Functor.map_comp_assoc, corrRestr_counit]
  exact ((pullbackPlusCompIso k α (j ≫ q)).app F).inv_comp_eq.mpr
    (pullbackPlusCompIso_transport k α j q p F M
      ((derivedCounit k q).app ((pullbackPlus k p).obj M))).symm

variable {H' : TopCat.{0}} [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]

/-- The counit transported to a chain can be pulled back along a map of chains. -/
theorem transportCounit_comp (α : H ⟶ A) (d : H' ⟶ H) (p : A ⟶ X) (q : A ⟶ Y)
    (M : D⁺[X]) :
    (transportCounit k (d ≫ α) p q).app M =
      (pullbackPlusCompIso k d (α ≫ q)).inv.app ((C[p, q]).obj M) ≫
        (pullbackPlus k d).map ((transportCounit k α p q).app M) ≫
        (pullbackPlusCompIso k d (α ≫ p)).hom.app M := by
  let F := (C[p, q]).obj M
  rw [transportCounit_app k (d ≫ α) p q M, transportCounit_app k α p q M]
  exact ((pullbackPlusCompIso k d (α ≫ q)).app F).eq_inv_comp.mpr
    (pullbackPlusCompIso_transport k d α q p F M
      ((derivedCounit k q).app ((pullbackPlus k p).obj M)))

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')] in
/-- Transports along equal chain projections agree after identifying the two inverse images. -/
theorem transportCounit_eq {τ π : H ⟶ A} (h : τ = π)
    (p : A ⟶ X) (q : A ⟶ Y) (M : D⁺[X]) :
    (transportCounit k τ p q).app M ≫
        eqToHom (congrArg (fun l => (pullbackPlus k (l ≫ p)).obj M) h) =
      eqToHom (congrArg (fun l => (pullbackPlus k (l ≫ q)).obj ((C[p, q]).obj M)) h) ≫
        (transportCounit k π p q).app M := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

end Restriction

section Counit

variable {A H X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  (p : A ⟶ X) (q : A ⟶ Y)

private theorem whiskerLeft_comp_app {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    (P : C ⥤ D) {U V : D ⥤ E} {Q : C ⥤ E}
    (a : U ⟶ V) (b : P ⋙ V ⟶ Q) (t : P ⋙ U ⟶ Q)
    (ht : t = Functor.whiskerLeft P a ≫ b) (M : C) :
    t.app M = a.app (P.obj M) ≫ b.app M := by
  subst t
  rfl

/-- The first counit transported to the chain, with inverse image along the
second leg as its source. -/
def chainCounitNat (α : H ⟶ A) (v : H ⟶ Y) (h : α ≫ q = v) :
    C[p, q] ⋙ pullbackPlus k v ⟶ pullbackPlus k (α ≫ p) :=
  Functor.whiskerLeft (C[p, q]) (pullbackPlusCongrIso k h.symm).hom ≫
    transportCounit k α p q

/-- The transported counit first identifies its source and then applies the counit. -/
theorem chainCounitNat_eq_whiskerLeft (α : H ⟶ A) (v : H ⟶ Y) (h : α ≫ q = v) :
    chainCounitNat k p q α v h =
      Functor.whiskerLeft (C[p, q]) (eqToHom (congrArg (pullbackPlus k) h.symm)) ≫
        transportCounit k α p q := by
  simp only [chainCounitNat, congrIsoOfEq_hom]

/-- The component of the transported counit at an object of the starting category. -/
abbrev chainCounit (α : H ⟶ A) (v : H ⟶ Y) (h : α ≫ q = v) (M : D⁺[X]) :
    (pullbackPlus k v).obj ((C[p, q]).obj M) ⟶ (pullbackPlus k (α ≫ p)).obj M :=
  (chainCounitNat k p q α v h).app M

/-- The component of the first counit is evaluated after identifying its source. -/
theorem chainCounit_app (α : H ⟶ A) (v : H ⟶ Y) (h : α ≫ q = v) (M : D⁺[X]) :
    chainCounit k p q α v h M =
      (eqToHom (congrArg (pullbackPlus k) h.symm)).app ((C[p, q]).obj M) ≫
        (transportCounit k α p q).app M :=
  whiskerLeft_comp_app (C[p, q]) (eqToHom (congrArg (pullbackPlus k) h.symm))
    (transportCounit k α p q) (chainCounitNat k p q α v h)
    (chainCounitNat_eq_whiskerLeft k p q α v h) M

end Counit


private def composeBaseChange {X A Y B H Z : Type*}
    [Category* X] [Category* A] [Category* Y] [Category* B] [Category* H] [Category* Z]
    (P : X ⥤ A) (Q : A ⥤ Y) (R : Y ⥤ B) (S : B ⥤ Z)
    (U : A ⥤ H) (V : H ⥤ B) (L : X ⥤ H) (K : H ⥤ Z)
    (mate : Q ⋙ R ⟶ U ⋙ V) (push : V ⋙ S ⟶ K) (pull : P ⋙ U ⟶ L) :
    (P ⋙ Q) ⋙ (R ⋙ S) ⟶ L ⋙ K :=
  (Functor.associator P Q (R ⋙ S)).hom ≫
    Functor.whiskerLeft P (Functor.associator Q R S).inv ≫
    Functor.whiskerLeft P (Functor.whiskerRight mate S) ≫
    Functor.whiskerLeft P (Functor.associator U V S).hom ≫
    (Functor.associator P U (V ⋙ S)).inv ≫
    Functor.whiskerLeft (P ⋙ U) push ≫ Functor.whiskerRight pull K

private theorem composeBaseChange_app {X A Y B H Z : Type*}
    [Category* X] [Category* A] [Category* Y] [Category* B] [Category* H] [Category* Z]
    (P : X ⥤ A) (Q : A ⥤ Y) (R : Y ⥤ B) (S : B ⥤ Z)
    (U : A ⥤ H) (V : H ⥤ B) (L : X ⥤ H) (K : H ⥤ Z)
    (mate : Q ⋙ R ⟶ U ⋙ V) (push : V ⋙ S ⟶ K) (pull : P ⋙ U ⟶ L) (M : X) :
    (composeBaseChange P Q R S U V L K mate push pull).app M =
      S.map (mate.app (P.obj M)) ≫ push.app (U.obj (P.obj M)) ≫ K.map (pull.app M) := by
  simp [composeBaseChange]

section Composition

variable {A B H X Y Z : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]
  (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y) (s : B ⟶ Z)
  (α : H ⟶ A) (β : H ⟶ B) (w : α ≫ q = β ≫ r)

/-- The base-change mate from the twofold correspondence to the chain, with the
composition maps of direct and inverse images. -/
def corrCompToChain :
    C[p, q] ⋙ C[r, s] ⟶ C[(α ≫ p), (β ≫ s)] :=
  composeBaseChange (pullbackPlus k p) (pushforwardPlus k q) (pullbackPlus k r)
    (pushforwardPlus k s) (pullbackPlus k α) (pushforwardPlus k β) (pullbackPlus k (α ≫ p))
    (pushforwardPlus k (β ≫ s)) (baseChange k w) (pushforwardPlusCompIso k β s).inv
    (pullbackPlusCompIso k α p).hom

private theorem corrCompToChain_eq_composeBaseChange :
    corrCompToChain k p q r s α β w =
      composeBaseChange (pullbackPlus k p) (pushforwardPlus k q) (pullbackPlus k r)
        (pushforwardPlus k s) (pullbackPlus k α) (pushforwardPlus k β) (pullbackPlus k (α ≫ p))
        (pushforwardPlus k (β ≫ s)) (baseChange k w) (pushforwardPlusCompIso k β s).inv
        (pullbackPlusCompIso k α p).hom :=
  rfl

/-- The base-change mate with the two direct and inverse image composition maps. -/
theorem corrCompToChain_app_whisker (M : D⁺[X]) :
    (corrCompToChain k p q r s α β w).app M =
      (pushforwardPlus k s).map ((baseChange k w).app ((pullbackPlus k p).obj M)) ≫
        (pushforwardPlusCompIso k β s).inv.app
          ((pullbackPlus k α).obj ((pullbackPlus k p).obj M)) ≫
        (pushforwardPlus k (β ≫ s)).map ((pullbackPlusCompIso k α p).hom.app M) :=
  (NatTrans.congr_app (corrCompToChain_eq_composeBaseChange k p q r s α β w) M).trans
    (composeBaseChange_app (pullbackPlus k p) (pushforwardPlus k q) (pullbackPlus k r)
      (pushforwardPlus k s) (pullbackPlus k α) (pushforwardPlus k β) (pullbackPlus k (α ≫ p))
      (pushforwardPlus k (β ≫ s)) (baseChange k w) (pushforwardPlusCompIso k β s).inv
      (pullbackPlusCompIso k α p).hom M)

include w in
/-- Invertibility of the central mate gives invertibility of the map to the chain. -/
theorem isIso_corrCompToChain [IsIso (baseChange k w)] :
    IsIso (corrCompToChain k p q r s α β w) := by
  unfold corrCompToChain composeBaseChange
  infer_instance

end Composition

section ChainTransport

variable {A A' H H' X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

/-- Pullback of the first restriction intertwines the chain counits of two
central squares. The equality of the second legs identifies their sources,
and equality of the first projections identifies the targets. -/
theorem chainCounit_map_corrRestr (α : H ⟶ A) (α' : H' ⟶ A') (j : A' ⟶ A) (d : H' ⟶ H)
    (h : α' ≫ j = d ≫ α) (p : A ⟶ X) (q : A ⟶ Y)
    (v : H ⟶ Y) (v' : H' ⟶ Y) (w : α ≫ q = v) (w' : α' ≫ j ≫ q = v')
    (hv : v' = d ≫ v) (M : D⁺[X]) :
    let F := (C[p, q]).obj M
    let hp := congrArg (fun l : H' ⟶ A => (pullbackPlus k (l ≫ p)).obj M) h
    let hv' := congrArg (fun l : H' ⟶ Y => (pullbackPlus k l).obj F) hv
    ((pullbackPlus k v').map ((corrRestr k j p q).app M) ≫
        chainCounit k (j ≫ p) (j ≫ q) α' v' w' M) ≫ eqToHom hp =
      eqToHom hv' ≫ (pullbackPlusCompIso k d v).inv.app F ≫
        (pullbackPlus k d).map (chainCounit k p q α v w M) ≫
        (pullbackPlusCompIso k d (α ≫ p)).hom.app M := by
  subst v
  subst v'
  simp only [chainCounit_app, eqToHom_refl, NatTrans.id_app, Category.id_comp]
  rw [transportCounit_corrRestr k α' j p q M]
  rw [transportCounit_eq k h p q M, transportCounit_comp k α d p q M]

end ChainTransport

end TDA.Sheaf
