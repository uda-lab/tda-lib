import TDA.Sheaf.CorrespondenceComposition
import TDA.Sheaf.BaseChangePasting

/-!
# Restriction of chain correspondence maps

A commuting map of the two central squares intertwines the restrictions of the
factors and the restriction of the chain.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace TDA.Sheaf

section PullbackCoherence

open CategoryTheory.Functor
open scoped CategoryTheory.TwoSquare

private theorem mate_whisker_app {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] {L : A ⥤ B} {R : B ⥤ A} {J : C ⥤ D} {S : D ⥤ C}
    (a : L ⊣ R) (b : J ⊣ S) {G G' : A ⥤ C} {H H' : B ⥤ D}
    (f : TwoSquare G' L J H') (u : G ⟶ G') (v : H' ⟶ H) (X : B) :
    (mateEquiv a b ((f.whiskerTop u).whiskerBottom v)).app X =
      u.app (R.obj X) ≫ (mateEquiv a b f).app X ≫ S.map (v.app X) := by
  simp [mateEquiv_apply, TwoSquare.whiskerTop, TwoSquare.whiskerBottom, Category.assoc]

-- Recover a square from the component formula for the pasting of its mates.
private theorem square_of_pasted_mates {A B C D E F : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* F]
    {G₁ : A ⥤ C} {G₂ : C ⥤ E} {H₁ : B ⥤ D} {H₂ : D ⥤ F} {G : A ⥤ E} {H : B ⥤ F}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {L₃ : E ⥤ F} {R₃ : F ⥤ E}
    (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂) (c : L₃ ⊣ R₃)
    (e : TwoSquare G₁ L₁ L₂ H₁) (f : TwoSquare G₂ L₂ L₃ H₂)
    (s : TwoSquare G L₁ L₃ H) (u : G ⟶ G₁ ⋙ G₂) (v : H₁ ⋙ H₂ ⟶ H)
    (h : ∀ X, (mateEquiv a c s).app X = u.app (R₁.obj X) ≫
      G₂.map ((mateEquiv a b e).app X) ≫ (mateEquiv b c f).app (H₁.obj X) ≫ R₃.map (v.app X))
    (Y : A) :
    s.app Y = L₃.map (u.app Y) ≫ f.app (G₁.obj Y) ≫ H₂.map (e.app Y) ≫ v.app (L₁.obj Y) := by
  have hs : s = ((e ≫ₕ f).whiskerTop u).whiskerBottom v := by
    apply (mateEquiv a c).injective
    exact NatTrans.ext (funext fun X => by
      rw [mate_whisker_app, mateEquiv_vcomp a b c e f, h]
      simp [TwoSquare.vComp])
  rw [hs]
  simp [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.hComp]

private theorem cancel_square_isos {D : Type*} [Category* D] {X Y Z U V : D}
    (a : X ≅ Y) (b : U ≅ V) (f : Y ⟶ Z) (c : Z ⟶ V) (g : X ⟶ U)
    (h : f ≫ c ≫ b.inv = a.inv ≫ g) : a.hom ≫ f ≫ c = g ≫ b.hom := by
  rw [← cancel_mono b.inv]
  simp only [Category.assoc, h, a.hom_inv_id_assoc, b.hom_inv_id, Category.comp_id]

-- Each endpoint square identifies the two paths of isomorphisms.
-- A morphism commuting with their middle arrows commutes with the conjugated paths.
private theorem conjugate_across {C : Type*} [Category* C]
    {X Y X₁ Y₁ X₂ Y₂ Xr Yr Xl Yl : C}
    (a : X ≅ X₁) (b : Y ≅ Y₁) (c : X₁ ≅ Xr) (d : Y₁ ≅ Yr)
    (e : X ≅ X₂) (f : Y ≅ Y₂) (g : X₂ ≅ Xl) (h : Y₂ ≅ Yl)
    (l : Xr ≅ Xl) (r : Yr ≅ Yl) (v : X ⟶ Y) (w : X₂ ⟶ Y₂)
    (hx : a.hom ≫ c.hom ≫ l.hom = e.hom ≫ g.hom)
    (hy : b.hom ≫ d.hom ≫ r.hom = f.hom ≫ h.hom)
    (hn : v ≫ f.hom = e.hom ≫ w) :
    (g.inv ≫ w ≫ h.hom) ≫ r.inv =
      l.inv ≫ c.inv ≫ (a.inv ≫ v ≫ b.hom) ≫ d.hom := by
  apply (cancel_epi (e.hom ≫ g.hom)).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% hn]
  have hy' : f.hom ≫ h.hom ≫ r.inv = b.hom ≫ d.hom := by
    rw [← Category.assoc, ← hy]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hy']
  have hx' : e.hom ≫ g.hom ≫ l.inv = a.hom ≫ c.hom := by
    rw [← Category.assoc, ← hx]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hx']
  simp only [Iso.hom_inv_id_assoc]

private theorem map_comp_through {U V W : Type*} [Category* U] [Category* V] [Category* W]
    (P : U ⥤ V) (Q : V ⥤ W) (R : U ⥤ W) (n : R ⟶ P ⋙ Q)
    {A B : U} {Z : V} {Y : W} (m : A ⟶ B) (e : P.obj B ⟶ Z)
    (t : P.obj A ⟶ Z) (v : Q.obj Z ⟶ Y) (hm : P.map m ≫ e = t) :
    R.map m ≫ n.app B ≫ Q.map e ≫ v = n.app A ≫ Q.map t ≫ v := by
  have h := n.naturality m
  simp only [Functor.comp_map] at h
  rw [reassoc_of% h, ← Functor.map_comp_assoc, hm]

private theorem reverse_cast_square {D : Type*} [Category* D] {L R L' R' : D}
    (l : L ≅ L') (r : R ≅ R') (f : L ⟶ R) (g : L' ⟶ R') (h : f ≫ r.hom = l.hom ≫ g) :
    g ≫ r.inv = l.inv ≫ f := by
  rw [l.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, r.hom_inv_id, Category.comp_id]

private theorem transpose_comp {A₀ B₀ : Type*} [Category* A₀] [Category* B₀]
    {P : A₀ ⥤ B₀} {Q : B₀ ⥤ A₀} (a : P ⊣ Q) {U V : A₀} {W : B₀} (u : U ⟶ V)
    (v : V ⟶ Q.obj W) :
    (a.homEquiv U W).symm (u ≫ v) = P.map u ≫ (a.homEquiv V W).symm v := by
  simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc]

private theorem cancel_target_cast {D : Type*} [Category* D] {L R X Y : D} (a : L ≅ R)
    (x : X ⟶ L) (u : X ⟶ Y) (v : Y ⟶ R) (h : x ≫ a.hom = u ≫ v) :
    u ≫ v ≫ a.inv = x := by
  rw [← Category.assoc, ← h, Category.assoc, a.hom_inv_id, Category.comp_id]

variable (k : Type) [Ring k]
variable {A B C D X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) C)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) D)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

-- Paste the two reflexive squares; the outer square carries the associativity equation.
private theorem pullbackSquare_assoc (i : A ⟶ B) (j : B ⟶ C) (p : C ⟶ D)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) D)) :
    (pullbackPlusSquare k (Category.assoc i j p)).app M =
      (pullbackPlus k i).map ((pullbackPlusCompIso k j p).inv.app M) ≫
        (pullbackPlusSquare k (rfl : i ≫ j = i ≫ j)).app ((pullbackPlus k p).obj M) ≫
        (pullbackPlus k i).map ((pullbackPlusSquare k (rfl : j ≫ p = j ≫ p)).app M) ≫
        (pullbackPlusCompIso k i j).hom.app ((pullbackPlus k p).obj M) := by
  apply square_of_pasted_mates
    (derivedAdjunction k p) (derivedAdjunction k j) (derivedAdjunction k i)
    (pullbackPlusSquare k (rfl : j ≫ p = j ≫ p)) (pullbackPlusSquare k (rfl : i ≫ j = i ≫ j))
    (pullbackPlusSquare k (Category.assoc i j p))
    (pullbackPlusCompIso k j p).inv (pullbackPlusCompIso k i j).hom _ M
  intro X
  exact baseChange_comp_app k (rfl : j ≫ p = j ≫ p) (rfl : i ≫ j = i ≫ j)
    (Category.assoc i j p) X

private theorem pullbackSquare_refl (i : A ⟶ B) (j : B ⟶ C) :
    pullbackPlusSquare k (rfl : i ≫ j = i ≫ j) = 𝟙 _ := by
  simp [pullbackPlusSquare]

private theorem pullbackSquare_at_eq {i : A ⟶ B} {p : B ⟶ D} {j : A ⟶ C} {q : C ⟶ D}
    (h : i ≫ p = j ≫ q) :
    pullbackPlusSquare k h =
      (pullbackPlusCompIso k j q).hom ≫ eqToHom (congrArg (pullbackPlus k) h.symm) ≫
        (pullbackPlusCompIso k i p).inv := by
  simp only [pullbackPlusSquare, congrIsoOfEq_hom]

-- Both paths start at the triple inverse image. The cast identifies their composite indices.
private theorem pullbackComp_assoc_cast (i : A ⟶ B) (j : B ⟶ C) (p : C ⟶ D)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) D)) :
    (pullbackPlus k i).map ((pullbackPlusCompIso k j p).hom.app M) ≫
      (pullbackPlusCompIso k i (j ≫ p)).hom.app M ≫
      (eqToHom (congrArg (pullbackPlus k) (Category.assoc i j p).symm)).app M =
    (pullbackPlusCompIso k i j).hom.app ((pullbackPlus k p).obj M) ≫
      (pullbackPlusCompIso k (i ≫ j) p).hom.app M := by
  have h := pullbackSquare_assoc k i j p M
  rw [pullbackSquare_refl, pullbackSquare_refl, pullbackSquare_at_eq] at h
  simp only [NatTrans.comp_app, NatTrans.id_app, Functor.comp_obj, CategoryTheory.Functor.map_id,
    Category.id_comp] at h
  exact cancel_square_isos ((pullbackPlus k i).mapIso ((pullbackPlusCompIso k j p).app M))
    ((pullbackPlusCompIso k (i ≫ j) p).app M) _ _ _ h

private theorem pullbackTransport_cast (i : A ⟶ B) (j : B ⟶ C) (w : A ⟶ C) (hw : w = i ≫ j)
    (q : C ⟶ Y) (p : C ⟶ X)
    (N : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) Y))
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X))
    (φ : (pullbackPlus k q).obj N ⟶ (pullbackPlus k p).obj M) :
    ((pullbackPlusCompIso k w q).inv.app N ≫ (pullbackPlus k w).map φ ≫
        (pullbackPlusCompIso k w p).hom.app M) ≫
        eqToHom (congrArg (fun t => (pullbackPlus k t).obj M)
          ((congrArg (· ≫ p) hw).trans (Category.assoc i j p))) =
      eqToHom (congrArg (fun t => (pullbackPlus k t).obj N)
        ((congrArg (· ≫ q) hw).trans (Category.assoc i j q))) ≫
        (pullbackPlusCompIso k i (j ≫ q)).inv.app N ≫
        (pullbackPlus k i).map ((pullbackPlusCompIso k j q).inv.app N ≫
          (pullbackPlus k j).map φ ≫ (pullbackPlusCompIso k j p).hom.app M) ≫
        (pullbackPlusCompIso k i (j ≫ p)).hom.app M := by
  subst w
  let eqN := congrArg (fun t => (pullbackPlus k t).obj N) (Category.assoc i j q).symm
  let eqM := congrArg (fun t => (pullbackPlus k t).obj M) (Category.assoc i j p).symm
  have x := pullbackComp_assoc_cast k i j q N
  have y := pullbackComp_assoc_cast k i j p M
  rw [eqToHom_app] at x y
  simp only [CategoryTheory.Functor.map_comp]
  exact conjugate_across
    ((pullbackPlus k i).mapIso ((pullbackPlusCompIso k j q).app N))
    ((pullbackPlus k i).mapIso ((pullbackPlusCompIso k j p).app M))
    ((pullbackPlusCompIso k i (j ≫ q)).app N) ((pullbackPlusCompIso k i (j ≫ p)).app M)
    ((pullbackPlusCompIso k i j).app ((pullbackPlus k q).obj N))
    ((pullbackPlusCompIso k i j).app ((pullbackPlus k p).obj M))
    ((pullbackPlusCompIso k (i ≫ j) q).app N) ((pullbackPlusCompIso k (i ≫ j) p).app M)
    (eqToIso eqN) (eqToIso eqM) ((pullbackPlus k i).map ((pullbackPlus k j).map φ))
    ((pullbackPlus k (i ≫ j)).map φ) x y ((pullbackPlusCompIso k i j).hom.naturality φ)

private theorem transpose_corrRestr (j : B ⟶ C) (p : C ⟶ X) (q : C ⟶ Y)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    (pullbackPlus k (j ≫ q)).map ((corrRestr k j p q).app M) ≫
      (derivedCounit k (j ≫ q)).app ((pullbackPlus k (j ≫ p)).obj M) =
      (transportCounit k j p q).app M :=
  (corrRestr_counit k j p q M).trans (transportCounit_app k j p q M).symm

private theorem counit_after_restrictions (i : A ⟶ B) (j : B ⟶ C) (p : C ⟶ X) (q : C ⟶ Y)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    let F := (pullbackPlus k p ⋙ pushforwardPlus k q).obj M
    (pullbackPlus k (i ≫ j ≫ q)).map ((corrRestr k j p q).app M) ≫
        (transportCounit k i (j ≫ p) (j ≫ q)).app M =
      (pullbackPlusCompIso k i (j ≫ q)).inv.app F ≫
        (pullbackPlus k i).map ((transportCounit k j p q).app M) ≫
        (pullbackPlusCompIso k i (j ≫ p)).hom.app M := by
  dsimp only
  rw [transportCounit_app k i (j ≫ p) (j ≫ q) M]
  exact map_comp_through (pullbackPlus k (j ≫ q)) (pullbackPlus k i)
    (pullbackPlus k (i ≫ j ≫ q)) (pullbackPlusCompIso k i (j ≫ q)).inv
    ((corrRestr k j p q).app M) ((derivedCounit k (j ≫ q)).app ((pullbackPlus k (j ≫ p)).obj M))
    ((transportCounit k j p q).app M) ((pullbackPlusCompIso k i (j ≫ p)).hom.app M)
    (transpose_corrRestr k j p q M)

end PullbackCoherence

private theorem postcomposeRestrictionTriangle {D : Type*} [Category* D]
    {O A B C E W : D} (f : O ⟶ A) (g : A ⟶ B) (h : B ⟶ C)
    (l : O ⟶ E) (u : E ⟶ C) (v : C ⟶ W) (eq : f ≫ g ≫ h = l ≫ u) :
    f ≫ g ≫ h ≫ v = l ≫ u ≫ v := by
  simpa only [Category.assoc] using congrArg (· ≫ v) eq

private theorem composeWhiskeredMaps {C : Type*} {D : Type*} {E : Type*}
    [Category* C] [Category* D] [Category* E]
    {R : C ⥤ D} {S : D ⥤ E} {T : C ⥤ E} (e : R ⋙ S ⟶ T)
    {U : D} {V W X Y : C} (u : U ⟶ R.obj V) (a : V ⟶ W) (b : W ⟶ X) (c : X ⟶ Y) :
    S.map u ≫ e.app V ≫ T.map (a ≫ b ≫ c) =
      S.map (u ≫ R.map a ≫ R.map b) ≫ e.app X ≫ T.map c := by
  have n := e.naturality (a ≫ b)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at n
  simp only [Functor.map_comp, Category.assoc, reassoc_of% n]


private theorem composeBaseChangeByCounit {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    {R : C ⥤ D} {S : D ⥤ E} {T : C ⥤ E} (e : R ⋙ S ⟶ T)
    {O : D} {U V W X Y : C} (unit : O ⟶ R.obj U)
    (B : U ⟶ V) (counit : V ⟶ W) (input : W ⟶ Y) (output : U ⟶ X) (ψ : X ⟶ Y)
    (whole : S.obj O ⟶ T.obj Y) (mate : O ⟶ R.obj W) (restrict : S.obj O ⟶ T.obj X)
    (hwhole : whole = S.map mate ≫ e.app W ≫ T.map input)
    (hmate : mate = unit ≫ R.map B ≫ R.map counit)
    (hrestrict : restrict = S.map unit ≫ e.app U ≫ T.map output)
    (h : output ≫ ψ = B ≫ counit ≫ input) :
    whole = restrict ≫ T.map ψ := by
  rw [hwhole, hmate, hrestrict, ← composeWhiskeredMaps e unit B counit input, ← h,
    Functor.map_comp]
  simp only [Category.assoc]

private theorem composeBaseChangeByCounitAt
    {X A Y B H Z : Type*}
    [Category* X] [Category* A] [Category* Y] [Category* B] [Category* H] [Category* Z]
    (P : X ⥤ A) (Q : A ⥤ Y) (R : Y ⥤ B) (S : B ⥤ Z)
    (U : A ⥤ H) (V : H ⥤ B) (Q' : Y ⥤ A) (V' : B ⥤ H)
    (L : X ⥤ H) (J : Y ⥤ H) (K : H ⥤ Z)
    (e : V ⋙ S ⟶ K) (unit : 𝟭 B ⟶ V' ⋙ V) (counit : Q ⋙ Q' ⟶ 𝟭 A)
    (square : R ⋙ V' ⟶ Q' ⋙ U) (output : R ⋙ V' ⟶ J) (input : P ⋙ U ⟶ L)
    (ψ : (P ⋙ Q) ⋙ J ⟶ L)
    (whole : (P ⋙ Q) ⋙ (R ⋙ S) ⟶ L ⋙ K) (mate : Q ⋙ R ⟶ U ⋙ V)
    (restrict : R ⋙ S ⟶ J ⋙ K) (M : X)
    (hwhole : whole.app M = S.map (mate.app (P.obj M)) ≫
      e.app (U.obj (P.obj M)) ≫ K.map (input.app M))
    (hmate : mate.app (P.obj M) = unit.app (R.obj (Q.obj (P.obj M))) ≫
      V.map (square.app (Q.obj (P.obj M))) ≫
      V.map (U.map (counit.app (P.obj M))))
    (hrestrict : restrict.app ((P ⋙ Q).obj M) = S.map (unit.app (R.obj ((P ⋙ Q).obj M))) ≫
      e.app (V'.obj (R.obj ((P ⋙ Q).obj M))) ≫ K.map (output.app ((P ⋙ Q).obj M)))
    (h : output.app ((P ⋙ Q).obj M) ≫ ψ.app M = square.app ((P ⋙ Q).obj M) ≫
      U.map (counit.app (P.obj M)) ≫ input.app M) :
    whole.app M = restrict.app ((P ⋙ Q).obj M) ≫ K.map (ψ.app M) :=
  composeBaseChangeByCounit e (unit.app (R.obj ((P ⋙ Q).obj M)))
    (square.app ((P ⋙ Q).obj M)) (U.map (counit.app (P.obj M))) (input.app M)
    (output.app ((P ⋙ Q).obj M)) (ψ.app M) (whole.app M)
    (mate.app (P.obj M)) (restrict.app ((P ⋙ Q).obj M)) hwhole hmate hrestrict h

private theorem pasteCounit {C : Type*} [Category* C] {O U V W X Y : C}
    (incl : O ⟶ U) (identify : U ⟶ V) (out : V ⟶ W)
    (counit : W ⟶ X) (input : X ⟶ Y)
    (θ : V ⟶ Y) (ψ : U ⟶ Y) (B : O ⟶ W)
    (hB : B = incl ≫ identify ≫ out) (hθ : θ = out ≫ counit ≫ input)
    (hψ : ψ = identify ≫ θ) :
    incl ≫ ψ = B ≫ counit ≫ input := by
  rw [hψ, hθ, hB]
  simp only [Category.assoc]


private def whiskerCounit {C D E W : Type*}
    [Category* C] [Category* D] [Category* E] [Category* W]
    (P : C ⥤ D) (Q : D ⥤ E) (L : E ⥤ D) (H : D ⥤ W)
    (ε : Q ⋙ L ⟶ 𝟭 D) :
    (P ⋙ Q) ⋙ (L ⋙ H) ⟶ P ⋙ H :=
  (Functor.associator P Q (L ⋙ H)).hom ≫
    Functor.whiskerLeft P ((Functor.associator Q L H).inv ≫
      Functor.whiskerRight ε H ≫ (Functor.leftUnitor H).hom)

private theorem whiskerCounit_app {C D E W : Type*}
    [Category* C] [Category* D] [Category* E] [Category* W]
    (P : C ⥤ D) (Q : D ⥤ E) (L : E ⥤ D) (H : D ⥤ W)
    (ε : Q ⋙ L ⟶ 𝟭 D) (M : C) :
    (whiskerCounit P Q L H ε).app M = H.map (ε.app (P.obj M)) := by
  simp [whiskerCounit]



private theorem pasteCounitTransports {C : Type*} [Category* C]
    {U V W T U' V' W' T' : C}
    (a : U = V) (b : V = W) (c : W = T)
    (a' : U' = V') (b' : V' = W') (c' : W' = T')
    (f : U ⟶ U') (g : V ⟶ V') (h : W ⟶ W') (i : T ⟶ T')
    (fg : f ≫ eqToHom a' = eqToHom a ≫ g)
    (gh : g ≫ eqToHom b' = eqToHom b ≫ h)
    (hi : h ≫ eqToHom c' = eqToHom c ≫ i) :
    f ≫ eqToHom (a'.trans (b'.trans c')) = eqToHom (a.trans (b.trans c)) ≫ i := by
  subst V
  subst W
  subst T
  subst V'
  subst W'
  subst T'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at fg gh hi ⊢
  exact fg.trans (gh.trans hi)

private theorem commuteCastOfHEq {C : Type*} [Category* C] {U U' V V' : C}
    (a : U = U') (b : V = V') (f : U ⟶ V) (g : U' ⟶ V') (h : HEq f g) :
    f ≫ eqToHom b = eqToHom a ≫ g := by
  subst U'
  subst V'
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using eq_of_heq h


private theorem mateSquareOfCounitComponents
    {X Y Z H H' : Type*} [Category* X] [Category* Y] [Category* Z]
    [Category* H] [Category* H']
    {F F' : X ⥤ Y} {G G' : Y ⥤ Z}
    {U : X ⥤ H} {U' : X ⥤ H'} {V : H ⥤ Z} {V' : H' ⥤ Z}
    {B : Y ⥤ H} {B' : Y ⥤ H'} {D : X ⥤ Z}
    (f : F ⟶ F') (g : G ⟶ G') (m : F ⋙ G ⟶ U ⋙ V) (m' : F' ⋙ G' ⟶ U' ⋙ V')
    (i : U' ⋙ V' ⟶ D) (j : U ⋙ V ⟶ D)
    (r : G ⟶ B ⋙ V) (r' : G' ⟶ B' ⋙ V')
    (ψ : F ⋙ B ⟶ U) (ψ' : F' ⋙ B' ⟶ U')
    (hm : ∀ M, m.app M = r.app (F.obj M) ≫ V.map (ψ.app M))
    (hm' : ∀ M, m'.app M = r'.app (F'.obj M) ≫ V'.map (ψ'.app M))
    (h : ∀ M, g.app (F.obj M) ≫ G'.map (f.app M) ≫
        r'.app (F'.obj M) ≫ V'.map (ψ'.app M) ≫ i.app M =
      r.app (F.obj M) ≫ V.map (ψ.app M) ≫ j.app M) :
    (f ◫ g) ≫ m' ≫ i = m ≫ j := by
  refine NatTrans.ext (funext fun M => ?_)
  simp only [NatTrans.comp_app, NatTrans.hcomp_app, hm, hm', Category.assoc, h]

variable (k : Type) [Ring k]

set_option quotPrecheck false in
local notation "D⁺[" X "]" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X)

set_option quotPrecheck false in
local notation "C[" p ", " q "]" => pullbackPlus k p ⋙ pushforwardPlus k q

section CompositionTransport

variable {A A' B B' H H' X Y Z : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')] in
/-- The chain map at an object, written as restriction along the second projection
followed by direct image of the transported first counit. -/
def chainMapByCounit (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y) (s : B ⟶ Z)
    (α : H ⟶ A) (β : H ⟶ B) (w : α ≫ q = β ≫ r) (M : D⁺[X]) :
    (C[p, q] ⋙ C[r, s]).obj M ⟶ (C[(α ≫ p), (β ≫ s)]).obj M :=
  (corrRestr k β r s).app ((C[p, q]).obj M) ≫
    (pushforwardPlus k (β ≫ s)).map (chainCounit k p q α (β ≫ r) w M)


omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
private theorem chainCounitNat_along_second
    (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y)
    (α : H ⟶ A) (β : H ⟶ B) (w : α ≫ q = β ≫ r) :
    Functor.whiskerLeft (C[p, q]) (pullbackPlusCompIso k β r).hom ≫
        chainCounitNat k p q α (β ≫ r) w =
      Functor.whiskerLeft (C[p, q]) (pullbackPlusSquare k w) ≫
        whiskerCounit (pullbackPlus k p) (pushforwardPlus k q)
          (pullbackPlus k q) (pullbackPlus k α) (derivedCounit k q) ≫
        (pullbackPlusCompIso k α p).hom := by
  let F := C[p, q]
  let incl := (pullbackPlusCompIso k β r).hom
  let out := (pullbackPlusCompIso k α q).inv
  let cast : pullbackPlus k (β ≫ r) ⟶ pullbackPlus k (α ≫ q) :=
    (pullbackPlusCongrIso k w.symm).hom
  let mid := whiskerCounit (pullbackPlus k p) (pushforwardPlus k q)
    (pullbackPlus k q) (pullbackPlus k α) (derivedCounit k q)
  have hS : pullbackPlusSquare k w = incl ≫ cast ≫ out := rfl
  have hB : Functor.whiskerLeft F (pullbackPlusSquare k w) =
      Functor.whiskerLeft F incl ≫ Functor.whiskerLeft F cast ≫ Functor.whiskerLeft F out := by
    rw [hS, Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
  have hθ : transportCounit k α p q =
      Functor.whiskerLeft F out ≫ mid ≫ (pullbackPlusCompIso k α p).hom := by
    simp only [transportCounit, whiskerCounit, Category.assoc, F, out, mid]
  exact pasteCounit (Functor.whiskerLeft F incl) (Functor.whiskerLeft F cast)
    (Functor.whiskerLeft F out) mid (pullbackPlusCompIso k α p).hom (transportCounit k α p q)
    (chainCounitNat k p q α (β ≫ r) w) (Functor.whiskerLeft F (pullbackPlusSquare k w))
    hB hθ rfl

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
private theorem chainCounit_along_second
    (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y)
    (α : H ⟶ A) (β : H ⟶ B) (w : α ≫ q = β ≫ r) (M : D⁺[X]) :
    (pullbackPlusCompIso k β r).hom.app ((C[p, q]).obj M) ≫ chainCounit k p q α (β ≫ r) w M =
      (pullbackPlusSquare k w).app ((C[p, q]).obj M) ≫
        (pullbackPlus k α).map ((derivedCounit k q).app ((pullbackPlus k p).obj M)) ≫
        (pullbackPlusCompIso k α p).hom.app M := by
  have h := NatTrans.congr_app (chainCounitNat_along_second k p q r α β w) M
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, whiskerCounit_app] using h

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')] in
/-- The central mate is restriction along the second projection followed by
direct image of the transported first counit. -/
theorem corrCompToChain_app
    (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y) (s : B ⟶ Z)
    (α : H ⟶ A) (β : H ⟶ B) (w : α ≫ q = β ≫ r) (M : D⁺[X]) :
    (corrCompToChain k p q r s α β w).app M =
      (corrRestr k β r s).app ((C[p, q]).obj M) ≫
        (pushforwardPlus k (β ≫ s)).map (chainCounit k p q α (β ≫ r) w M) :=
  composeBaseChangeByCounitAt
    (pullbackPlus k p) (pushforwardPlus k q) (pullbackPlus k r) (pushforwardPlus k s)
    (pullbackPlus k α) (pushforwardPlus k β) (pullbackPlus k q) (pullbackPlus k β)
    (pullbackPlus k (α ≫ p)) (pullbackPlus k (β ≫ r)) (pushforwardPlus k (β ≫ s))
    (pushforwardPlusCompIso k β s).inv (derivedUnit k β) (derivedCounit k q)
    (pullbackPlusSquare k w) (pullbackPlusCompIso k β r).hom (pullbackPlusCompIso k α p).hom
    (chainCounitNat k p q α (β ≫ r) w) (corrCompToChain k p q r s α β w)
    (baseChange k w) (corrRestr k β r s) M
    (corrCompToChain_app_whisker k p q r s α β w M)
    (baseChange_app k w ((pullbackPlus k p).obj M))
    (corrRestr_app k β r s ((C[p, q]).obj M)) (chainCounit_along_second k p q r α β w M)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
/-- Transport of an ordinary derived correspondence along equalities of both legs. -/
abbrev corrCast {p p' : A ⟶ X} {q q' : A ⟶ Y} (hp : p = p') (hq : q = q') :
    C[p, q] ⟶ C[p', q'] :=
  (congrIsoOfEq₂ (fun l t => C[l, t]) hp hq).hom

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
/-- Consecutive identifications of the legs compose. -/
theorem corrCast_trans {p p' p'' : A ⟶ X} {q q' q'' : A ⟶ Y}
    (hp : p = p') (hq : q = q') (hp' : p' = p'') (hq' : q' = q'') :
    corrCast k hp hq ≫ corrCast k hp' hq' = corrCast k (hp.trans hp') (hq.trans hq') := by
  simpa only [corrCast, congrIsoOfEq₂_hom] using
    (eqToHom_trans (congrArg₂ (fun l t => C[l, t]) hp hq)
      (congrArg₂ (fun l t => C[l, t]) hp' hq'))

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
/-- Evaluating a leg identification identifies the two correspondence objects. -/
theorem corrCast_app {p p' : A ⟶ X} {q q' : A ⟶ Y}
    (hp : p = p') (hq : q = q') (M : D⁺[X]) :
    (corrCast k hp hq).app M =
      eqToHom (congrArg₂ (fun l t => (C[l, t]).obj M) hp hq) := by
  subst p' q'
  rfl

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
/-- Restriction of a correspondence to a new source with specified equalities of the legs. -/
abbrev corrRestrAlong (j : A' ⟶ A) (p : A ⟶ X) (q : A ⟶ Y)
    {p' : A' ⟶ X} {q' : A' ⟶ Y} (hp : j ≫ p = p') (hq : j ≫ q = q') :
    C[p, q] ⟶ C[p', q'] :=
  corrRestr k j p q ≫ corrCast k hp hq

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
/-- Identifying legs commutes with restriction along a fixed map. -/
theorem corrCast_corrRestr (j : A' ⟶ A) {p p' : A ⟶ X} {q q' : A ⟶ Y}
    (hp : p = p') (hq : q = q') :
    corrCast k hp hq ≫ corrRestr k j p' q' =
      corrRestrAlong k j p q (congrArg (j ≫ ·) hp) (congrArg (j ≫ ·) hq) := by
  subst p'
  subst q'
  simp only [corrCast, corrRestrAlong, congrIsoOfEq₂_hom, eqToHom_refl, Category.id_comp, Category.comp_id]

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')] in
/-- Transport of a composite correspondence along equalities of its four legs. -/
def correspondenceCompCast
    {p p' : A ⟶ X} {q q' : A ⟶ Y} {r r' : B ⟶ Y} {s s' : B ⟶ Z}
    (hp : p = p') (hq : q = q') (hr : r = r') (hs : s = s') :
    C[p, q] ⋙ C[r, s] ⟶ C[p', q'] ⋙ C[r', s'] :=
  corrCast k hp hq ◫ corrCast k hr hs

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')] in
/-- The horizontal composition of the two leg transports is the composite transport. -/
theorem corrCast_hcomp
    {p p' : A ⟶ X} {q q' : A ⟶ Y} {r r' : B ⟶ Y} {s s' : B ⟶ Z}
    (hp : p = p') (hq : q = q') (hr : r = r') (hs : s = s') :
    corrCast k hp hq ◫ corrCast k hr hs =
      correspondenceCompCast k hp hq hr hs := rfl


/-- Postcomposing the two paths in a commuting square gives equal composites. -/
theorem assocWhisker {W U V T : TopCat.{0}}
    {i : W ⟶ U} {j : U ⟶ V} {i' : W ⟶ T} {j' : T ⟶ V}
    (h : i ≫ j = i' ≫ j') {S : TopCat.{0}} (f : V ⟶ S) :
    i ≫ j ≫ f = i' ≫ j' ≫ f :=
  (Category.assoc i j f).symm.trans ((congrArg (· ≫ f) h).trans (Category.assoc i' j' f))


/-- The chain endpoint identification along the commuting projection squares. -/
abbrev chainEndpointCast (p : A ⟶ X) (s : B ⟶ Z)
    (α : H ⟶ A) (β : H ⟶ B) (α' : H' ⟶ A') (β' : H' ⟶ B')
    (j : A' ⟶ A) (j' : B' ⟶ B) (d : H' ⟶ H)
    (ha : α' ≫ j = d ≫ α) (hb : β' ≫ j' = d ≫ β) :
    C[(α' ≫ j ≫ p), (β' ≫ j' ≫ s)] ⟶ C[(d ≫ α ≫ p), (d ≫ β ≫ s)] :=
  corrCast k (assocWhisker ha p) (assocWhisker hb s)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')] in
private theorem corrCompToChain_counitComponent
    (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y) (s : B ⟶ Z)
    (α : H ⟶ A) (β : H ⟶ B) (w : α ≫ q = β ≫ r) (M : D⁺[X]) :
    (corrCompToChain k p q r s α β w).app M =
      (corrRestr k β r s).app ((C[p, q]).obj M) ≫
        (pushforwardPlus k (β ≫ s)).map ((chainCounitNat k p q α (β ≫ r) w).app M) :=
  corrCompToChain_app k p q r s α β w M

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
private theorem transportCounit_composition_cast
    (p : A ⟶ X) (q : A ⟶ Y) (α : H ⟶ A) (d : H' ⟶ H) (M : D⁺[X]) :
    let F := (C[p, q]).obj M
    let e := congrArg (fun l => (pullbackPlus k l).obj F) (Category.assoc d α q)
    let e' := congrArg (fun l => (pullbackPlus k l).obj M) (Category.assoc d α p)
    (transportCounit k (d ≫ α) p q).app M ≫ eqToHom e' =
      eqToHom e ≫ (pullbackPlusCompIso k d (α ≫ q)).inv.app F ≫
        (pullbackPlus k d).map ((transportCounit k α p q).app M) ≫
        (pullbackPlusCompIso k d (α ≫ p)).hom.app M := by
  dsimp only
  rw [transportCounit_app k (d ≫ α) p q M, transportCounit_app k α p q M]
  exact pullbackTransport_cast k d α (d ≫ α) rfl q p _ M
    ((derivedCounit k q).app ((pullbackPlus k p).obj M))

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
private theorem transportCounit_restriction_cast
    (p : A ⟶ X) (q : A ⟶ Y) (α' : H' ⟶ A') (j : A' ⟶ A) (M : D⁺[X]) :
    let F := (C[p, q]).obj M
    let e := congrArg (fun l => (pullbackPlus k l).obj F) (Category.assoc α' j q).symm
    let e' := congrArg (fun l => (pullbackPlus k l).obj M) (Category.assoc α' j p).symm
    ((pullbackPlus k (α' ≫ j ≫ q)).map ((corrRestr k j p q).app M) ≫
        (transportCounit k α' (j ≫ p) (j ≫ q)).app M) ≫ eqToHom e' =
      eqToHom e ≫ (transportCounit k (α' ≫ j) p q).app M := by
  dsimp only
  let F := (pullbackPlus k p ⋙ pushforwardPlus k q).obj M
  let L := eqToIso (congrArg (fun t => (pullbackPlus k t).obj F) (Category.assoc α' j q))
  let R := eqToIso (congrArg (fun t => (pullbackPlus k t).obj M) (Category.assoc α' j p))
  exact reverse_cast_square L R _ _ ((transportCounit_composition_cast k p q j α' M).trans
    (congrArg (L.hom ≫ ·) (counit_after_restrictions k α' j p q M)).symm)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)] in
private theorem transpose_corrRestrAlong (i : H' ⟶ B) (p : B ⟶ Y) (q : B ⟶ Z)
    {u : H' ⟶ Y} {v : H' ⟶ Z} (hp : i ≫ p = u) (hq : i ≫ q = v)
    (M : D⁺[Y]) :
    let F := (pullbackPlus k p ⋙ pushforwardPlus k q).obj M
    ((derivedAdjunction k v).homEquiv F ((pullbackPlus k u).obj M)).symm
      ((corrRestrAlong k i p q hp hq).app M) =
      eqToHom (congrArg (fun t => (pullbackPlus k t).obj F) hq.symm) ≫
        (transportCounit k i p q).app M ≫
          eqToHom (congrArg (fun t => (pullbackPlus k t).obj M) hp) := by
  subst u v
  simp only [corrRestrAlong, corrCast, congrIsoOfEq₂_hom, eqToHom_refl, Category.comp_id, Category.id_comp,
    Adjunction.homEquiv_counit, derivedAdjunction_counit, transportCounit_app]
  exact corrRestr_counit k i p q M

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)] in
private theorem corrRestr_comp_cast (r : B ⟶ Y) (s : B ⟶ Z) (j : B' ⟶ B)
    (i : H' ⟶ B') :
    corrRestr k (i ≫ j) r s ≫
        corrCast k (Category.assoc i j r) (Category.assoc i j s) =
      corrRestr k j r s ≫ corrRestr k i (j ≫ r) (j ≫ s) := by
  apply NatTrans.ext
  funext M
  let u := i ≫ j ≫ r
  let v := i ≫ j ≫ s
  let F := (pullbackPlus k r ⋙ pushforwardPlus k s).obj M
  apply ((derivedAdjunction k v).homEquiv F ((pullbackPlus k u).obj M)).symm.injective
  change ((derivedAdjunction k v).homEquiv _ _).symm
    ((corrRestrAlong k (i ≫ j) r s (Category.assoc i j r) (Category.assoc i j s)).app M) =
    ((derivedAdjunction k v).homEquiv _ _).symm
      ((corrRestr k j r s).app M ≫ (corrRestr k i (j ≫ r) (j ≫ s)).app M)
  rw [transpose_corrRestrAlong, transpose_comp, Adjunction.homEquiv_counit,
    derivedAdjunction_counit, transpose_corrRestr k i (j ≫ r) (j ≫ s) M]
  apply cancel_target_cast
    (eqToIso (congrArg (fun t => (pullbackPlus k t).obj M) (Category.assoc i j r).symm))
  exact transportCounit_restriction_cast k r s i j M

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)] in
private theorem corrRestr_comp_map_assoc (r : B ⟶ Y) (s : B ⟶ Z) (j : B' ⟶ B)
    (i : H' ⟶ B') {F F' : D⁺[Y]} (φ : F ⟶ F') :
    (corrRestr k j r s).app F ≫ (C[(j ≫ r), (j ≫ s)]).map φ ≫
        (corrRestr k i (j ≫ r) (j ≫ s)).app F' =
      ((corrRestr k (i ≫ j) r s ≫
        corrCast k (Category.assoc i j r) (Category.assoc i j s)).app F) ≫
        (pushforwardPlus k (i ≫ j ≫ s)).map ((pullbackPlus k (i ≫ j ≫ r)).map φ) := by
  have n := (corrRestr k i (j ≫ r) (j ≫ s)).naturality φ
  rw [corrRestr_comp_cast k r s j i, NatTrans.comp_app, Category.assoc]
  exact congrArg ((corrRestr k j r s).app F ≫ ·) n

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')] in
private theorem corrRestr_pullback_counit_assoc (r : B ⟶ Y) (s : B ⟶ Z) (β : H ⟶ B)
    (d : H' ⟶ H) (t : H ⟶ X) (F : D⁺[Y]) (M : D⁺[X])
    (ψ : (pullbackPlus k (β ≫ r)).obj F ⟶ (pullbackPlus k t).obj M) :
    (corrRestr k β r s).app F ≫ (pushforwardPlus k (β ≫ s)).map ψ ≫
        (corrRestr k d t (β ≫ s)).app M =
      (corrRestr k (d ≫ β) r s ≫
        corrCast k (Category.assoc d β r) (Category.assoc d β s)).app F ≫
        (pushforwardPlus k (d ≫ β ≫ s)).map
        ((pullbackPlusCompIso k d (β ≫ r)).inv.app F ≫
          (pullbackPlus k d).map ψ ≫ (pullbackPlusCompIso k d t).hom.app M) := by
  let ψd := (pullbackPlusCompIso k d (β ≫ r)).inv.app F ≫
    (pullbackPlus k d).map ψ ≫ (pullbackPlusCompIso k d t).hom.app M
  have h : (pullbackPlusCompIso k d (β ≫ r)).hom.app F ≫ ψd =
      (pullbackPlus k d).map ψ ≫ (pullbackPlusCompIso k d t).hom.app M := by
    simp only [ψd, Iso.hom_inv_id_app_assoc]
  have n := corrRestr_app_comp_map k d (β ≫ r) t (β ≫ s) F M ψ ψd h
  rw [corrRestr_comp_cast k r s β d, NatTrans.comp_app, Category.assoc]
  exact congrArg ((corrRestr k β r s).app F ≫ ·) n.symm

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)] in
private theorem corrRestr_reindex_cast
    {z z' : H' ⟶ B} (h : z = z') (r : B ⟶ Y) (s : B ⟶ Z)
    {u u' : H' ⟶ Y} {v v' : H' ⟶ Z}
    (a : z ≫ r = u) (b : z ≫ s = v) (a' : z' ≫ r = u') (b' : z' ≫ s = v')
    (hu : u = u') (hv : v = v') :
    (corrRestr k z r s ≫ corrCast k a b) ≫
        corrCast k hu hv =
      corrRestr k z' r s ≫ corrCast k a' b' := by
  subst z'
  exact (Category.assoc _ _ _).trans
    (congrArg (corrRestr k z r s ≫ ·) (corrCast_trans k a b hu hv))

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
private theorem chainCounitNat_self (p : A ⟶ X) (q : A ⟶ Y) (α : H ⟶ A) (M : D⁺[X]) :
    (chainCounitNat k p q α (α ≫ q) rfl).app M = (transportCounit k α p q).app M :=
  (chainCounit_app k p q α (α ≫ q) rfl M).trans (Category.id_comp _)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)] in
private theorem chainCounit_restriction_assoc
    (p : A ⟶ X) (q : A ⟶ Y)
    (α : H ⟶ A) (α' : H' ⟶ A') (j : A' ⟶ A) (d : H' ⟶ H)
    (ha : α' ≫ j = d ≫ α) (v : H ⟶ Y) (v' : H' ⟶ Y)
    (w : α ≫ q = v) (w' : α' ≫ j ≫ q = v') (hv : v' = d ≫ v) (M : D⁺[X]) :
    ((pullbackPlus k v').map ((corrRestr k j p q).app M) ≫
        (chainCounitNat k (j ≫ p) (j ≫ q) α' v' w').app M) ≫
      eqToHom (congrArg (fun l => (pullbackPlus k l).obj M) (assocWhisker ha p)) =
        eqToHom (congrArg (fun l => (pullbackPlus k l).obj ((C[p, q]).obj M)) hv) ≫
        (pullbackPlusCompIso k d v).inv.app ((C[p, q]).obj M) ≫
        (pullbackPlus k d).map ((chainCounitNat k p q α v w).app M) ≫
        (pullbackPlusCompIso k d (α ≫ p)).hom.app M := by
  subst w
  subst w'
  simp only [chainCounitNat_self]
  exact pasteCounitTransports _ _ _ _ _ _ _ _ _ _
    (transportCounit_restriction_cast k p q α' j M)
    (transportCounit_eq k ha p q M)
    (transportCounit_composition_cast k p q α d M)


private theorem pasteRestrictedCounit
    {u u' : H' ⟶ X} {v v' : H' ⟶ Y} {t t' : H' ⟶ Z}
    (hu : u = u') (hv : v = v') (ht : t = t')
    {F F' : D⁺[X] ⥤ D⁺[Y]} {G : D⁺[Y] ⥤ D⁺[Z]}
    (φ : F ⟶ F') (ψ : F' ⋙ pullbackPlus k v ⟶ pullbackPlus k u)
    (a : G ⟶ C[v, t]) (a' : G ⟶ C[v', t'])
    (M : D⁺[X]) (w : (pullbackPlus k v').obj (F.obj M) ⟶ (pullbackPlus k u').obj M)
    (hc : ((pullbackPlus k v).map (φ.app M) ≫ ψ.app M) ≫
        eqToHom (congrArg (fun l => (pullbackPlus k l).obj M) hu) =
      eqToHom (congrArg (fun l => (pullbackPlus k l).obj (F.obj M)) hv) ≫ w)
    (ha : a ≫ corrCast k hv ht = a')
    {G' : D⁺[Y] ⥤ D⁺[Z]} (g : G ⟶ G') (b : G' ⟶ C[v, t])
    (lhs : g.app (F.obj M) ≫ G'.map (φ.app M) ≫ b.app (F'.obj M) =
      a.app (F.obj M) ≫ (pushforwardPlus k t).map ((pullbackPlus k v).map (φ.app M)))
    (rhs : (F ⋙ G).obj M ⟶ (C[u', t']).obj M)
    (hRhs : rhs = a'.app (F.obj M) ≫ (pushforwardPlus k t').map w) :
    g.app (F.obj M) ≫ G'.map (φ.app M) ≫ b.app (F'.obj M) ≫
        (pushforwardPlus k t).map (ψ.app M) ≫ (corrCast k hu ht).app M = rhs := by
  have paste :
      a.app (F.obj M) ≫ (pushforwardPlus k t).map ((pullbackPlus k v).map (φ.app M)) ≫
          (pushforwardPlus k t).map (ψ.app M) ≫ (corrCast k hu ht).app M =
        a'.app (F.obj M) ≫ (pushforwardPlus k t').map w := by
    subst u'
    subst v'
    subst t'
    simp only [corrCast, congrIsoOfEq₂_hom, eqToHom_refl, Category.id_comp, Category.comp_id] at ha hc
    subst a'
    simp only [corrCast, congrIsoOfEq₂_hom, eqToHom_refl, NatTrans.id_app, Functor.comp_obj, Category.comp_id]
    rw [← Functor.map_comp, hc]
  exact (postcomposeRestrictionTriangle _ _ _ _ _ _ lhs).trans (paste.trans hRhs.symm)

private theorem counitComponentRestriction
    (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y) (s : B ⟶ Z)
    (α : H ⟶ A) (β : H ⟶ B) (α' : H' ⟶ A') (β' : H' ⟶ B')
    (j : A' ⟶ A) (j' : B' ⟶ B) (d : H' ⟶ H)
    (ha : α' ≫ j = d ≫ α) (hb : β' ≫ j' = d ≫ β)
    (w : α ≫ q = β ≫ r) (w' : α' ≫ j ≫ q = β' ≫ j' ≫ r) (M : D⁺[X]) :
    (corrRestr k j' r s).app ((C[p, q]).obj M) ≫
        (C[(j' ≫ r), (j' ≫ s)]).map ((corrRestr k j p q).app M) ≫
        (corrRestr k β' (j' ≫ r) (j' ≫ s)).app ((C[(j ≫ p), (j ≫ q)]).obj M) ≫
        (pushforwardPlus k (β' ≫ j' ≫ s)).map
          ((chainCounitNat k (j ≫ p) (j ≫ q) α' (β' ≫ j' ≫ r) w').app M) ≫
        (corrCast k (assocWhisker ha p) (assocWhisker hb s)).app M =
      (corrRestr k β r s).app ((C[p, q]).obj M) ≫
        (pushforwardPlus k (β ≫ s)).map ((chainCounitNat k p q α (β ≫ r) w).app M) ≫
        (corrRestr k d (α ≫ p) (β ≫ s)).app M := by
  let F := (C[p, q]).obj M
  let φ := (corrRestr k j p q).app M
  let hbR := assocWhisker hb r
  let hbS := assocWhisker hb s
  let ψ := (chainCounitNat k p q α (β ≫ r) w).app M
  let v' := (pullbackPlusCompIso k d (β ≫ r)).inv.app F ≫
    (pullbackPlus k d).map ψ ≫ (pullbackPlusCompIso k d (α ≫ p)).hom.app M
  let a := corrRestr k (β' ≫ j') r s ≫
    corrCast k (Category.assoc β' j' r) (Category.assoc β' j' s)
  let a' := corrRestr k (d ≫ β) r s ≫
    corrCast k (Category.assoc d β r) (Category.assoc d β s)
  have hc := chainCounit_restriction_assoc k p q α α' j d ha
    (β ≫ r) (β' ≫ j' ≫ r) w w' hbR M
  have hr := corrRestr_reindex_cast k hb r s (Category.assoc β' j' r) (Category.assoc β' j' s)
    (Category.assoc d β r) (Category.assoc d β s) hbR hbS
  exact pasteRestrictedCounit k (assocWhisker ha p) hbR hbS
    (F := C[p, q]) (F' := C[(j ≫ p), (j ≫ q)]) (G := C[r, s]) (corrRestr k j p q)
    (chainCounitNat k (j ≫ p) (j ≫ q) α' (β' ≫ j' ≫ r) w') a a' M v' hc hr
    (G' := C[(j' ≫ r), (j' ≫ s)]) (corrRestr k j' r s)
    (corrRestr k β' (j' ≫ r) (j' ≫ s))
    (corrRestr_comp_map_assoc k r s j' β' φ) _
    (corrRestr_pullback_counit_assoc k r s β d (α ≫ p) F M ψ)

/-- For commuting maps of chains and correspondences, the base-change map to the
chain intertwines the restrictions of the factors and the restriction of the chain. -/
theorem chainMapByCounit_corrRestr
    (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y) (s : B ⟶ Z)
    (α : H ⟶ A) (β : H ⟶ B) (α' : H' ⟶ A') (β' : H' ⟶ B')
    (j : A' ⟶ A) (j' : B' ⟶ B) (d : H' ⟶ H)
    (ha : α' ≫ j = d ≫ α) (hb : β' ≫ j' = d ≫ β)
    (w : α ≫ q = β ≫ r) (w' : α' ≫ j ≫ q = β' ≫ j' ≫ r) (M : D⁺[X]) :
    ((corrRestr k j p q) ◫ (corrRestr k j' r s)).app M ≫
        chainMapByCounit k (j ≫ p) (j ≫ q) (j' ≫ r) (j' ≫ s) α' β' w' M ≫
        (corrCast k (assocWhisker ha p) (assocWhisker hb s)).app M =
      chainMapByCounit k p q r s α β w M ≫ (corrRestr k d (α ≫ p) (β ≫ s)).app M := by
  simp only [NatTrans.hcomp_app, chainMapByCounit, Category.assoc]
  exact counitComponentRestriction k p q r s α β α' β' j j' d ha hb w w' M


/-- The natural base-change map commutes with the restrictions along the
maps of the factors and the chain. -/
theorem corrCompToChain_corrRestr
    (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y) (s : B ⟶ Z)
    (α : H ⟶ A) (β : H ⟶ B) (α' : H' ⟶ A') (β' : H' ⟶ B')
    (j : A' ⟶ A) (j' : B' ⟶ B) (d : H' ⟶ H)
    (ha : α' ≫ j = d ≫ α) (hb : β' ≫ j' = d ≫ β)
    (w : α ≫ q = β ≫ r) (w' : α' ≫ j ≫ q = β' ≫ j' ≫ r) :
    (corrRestr k j p q ◫ corrRestr k j' r s) ≫
        corrCompToChain k (j ≫ p) (j ≫ q) (j' ≫ r) (j' ≫ s) α' β' w' ≫
        corrCast k (assocWhisker ha p) (assocWhisker hb s) =
      corrCompToChain k p q r s α β w ≫ corrRestr k d (α ≫ p) (β ≫ s) := by
  exact mateSquareOfCounitComponents
    (corrRestr k j p q) (corrRestr k j' r s) (corrCompToChain k p q r s α β w)
    (corrCompToChain k (j ≫ p) (j ≫ q) (j' ≫ r) (j' ≫ s) α' β' w')
    (corrCast k (assocWhisker ha p) (assocWhisker hb s)) (corrRestr k d (α ≫ p) (β ≫ s))
    (corrRestr k β r s) (corrRestr k β' (j' ≫ r) (j' ≫ s))
    (chainCounitNat k p q α (β ≫ r) w)
    (chainCounitNat k (j ≫ p) (j ≫ q) α' (β' ≫ j' ≫ r) w')
    (corrCompToChain_counitComponent k p q r s α β w)
    (corrCompToChain_counitComponent k (j ≫ p) (j ≫ q) (j' ≫ r) (j' ≫ s) α' β' w')
    (counitComponentRestriction k p q r s α β α' β' j j' d ha hb w w')

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H')] in
/-- Equal legs of the factors induce equal natural base-change maps after transport. -/
theorem corrCompToChain_congr
    {p p' : A ⟶ X} {q q' : A ⟶ Y} {r r' : B ⟶ Y} {s s' : B ⟶ Z}
    (hp : p = p') (hq : q = q') (hr : r = r') (hs : s = s')
    (α : H ⟶ A) (β : H ⟶ B) (w : α ≫ q = β ≫ r) (w' : α ≫ q' = β ≫ r') :
    correspondenceCompCast k hp hq hr hs ≫ corrCompToChain k p' q' r' s' α β w' =
      corrCompToChain k p q r s α β w ≫
        corrCast k (congrArg (α ≫ ·) hp) (congrArg (β ≫ ·) hs) := by
  subst p'
  subst q'
  subst r'
  subst s'
  simp only [correspondenceCompCast, corrCast, congrIsoOfEq₂_hom, eqToHom_refl, Functor.id_hcomp,
    Functor.whiskerLeft_id', Category.id_comp, Category.comp_id]

/-- Restrictions of the factors commute with the chain base-change map, including the
identifications of the source and target correspondence legs. -/
theorem corrCompToChain_naturality
    (p : A ⟶ X) (q : A ⟶ Y) (r : B ⟶ Y) (s : B ⟶ Z)
    (p' : A' ⟶ X) (q' : A' ⟶ Y) (r' : B' ⟶ Y) (s' : B' ⟶ Z)
    (α : H ⟶ A) (β : H ⟶ B) (α' : H' ⟶ A') (β' : H' ⟶ B')
    (j : A' ⟶ A) (j' : B' ⟶ B) (d : H' ⟶ H)
    (ha : α' ≫ j = d ≫ α) (hb : β' ≫ j' = d ≫ β)
    (hp : j ≫ p = p') (hq : j ≫ q = q') (hr : j' ≫ r = r') (hs : j' ≫ s = s')
    (hl : d ≫ α ≫ p = α' ≫ p') (ht : d ≫ β ≫ s = β' ≫ s')
    (w : α ≫ q = β ≫ r) (w₀ : α' ≫ j ≫ q = β' ≫ j' ≫ r)
    (w' : α' ≫ q' = β' ≫ r') :
    (corrRestrAlong k j p q hp hq ◫ corrRestrAlong k j' r s hr hs) ≫
        corrCompToChain k p' q' r' s' α' β' w' =
      corrCompToChain k p q r s α β w ≫ corrRestrAlong k d (α ≫ p) (β ≫ s) hl ht := by
  have left := corrCompToChain_congr k hp hq hr hs α' β' w₀ w'
  have right := corrCompToChain_corrRestr k p q r s α β α' β' j j' d ha hb w w₀
  have middle : corrCast k (assocWhisker ha p) (assocWhisker hb s) ≫ corrCast k hl ht =
      corrCast k (congrArg (α' ≫ ·) hp) (congrArg (β' ≫ ·) hs) :=
    corrCast_trans k (assocWhisker ha p) (assocWhisker hb s) hl ht
  rw [corrRestrAlong, corrRestrAlong, NatTrans.exchange, corrCast_hcomp, Category.assoc,
    left, ← middle, ← reassoc_of% right]

end CompositionTransport

end TDA.Sheaf
