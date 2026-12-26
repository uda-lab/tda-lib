import TDA.Sheaf.CorrespondenceCompositionTransport

/-! Restriction of derived correspondences around a commuting square. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace TDA.Sheaf

namespace BandConvolution

section Composition

variable (k : Type) [Ring k] {S T X Y Z : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) S)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) T)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]

/-- Postcomposing the output leg commutes with restriction of a correspondence. -/
theorem corrRestr_postcompose_app (j : S ⟶ T) (p : T ⟶ X) (q : T ⟶ Y)
    (s : Y ⟶ Z) (F : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    (pushforwardPlus k s).map ((corrRestr k j p q).app F) ≫
        (pushforwardPlusCompIso k (j ≫ q) s).inv.app ((pullbackPlus k (j ≫ p)).obj F) =
      (pushforwardPlusCompIso k q s).inv.app ((pullbackPlus k p).obj F) ≫
        (corrRestr k j p (q ≫ s)).app F := by
  let u := (derivedUnit k j).app ((pullbackPlus k p).obj F)
  let v := (pullbackPlusCompIso k j p).hom.app F
  let R := pushforwardPlus k s
  let Q := pushforwardPlus k q
  let Qj := pushforwardPlus k (j ≫ q)
  let d := pushforwardPlusCompIso k q s
  let e := pushforwardPlusCompIso k (j ≫ q) s
  have hu := d.inv.naturality u
  have hv := e.inv.naturality v
  change R.map (Q.map u) ≫ d.inv.app _ =
    d.inv.app _ ≫ (pushforwardPlus k (q ≫ s)).map u at hu
  change R.map (Qj.map v) ≫ e.inv.app _ =
    e.inv.app _ ≫ (pushforwardPlus k ((j ≫ q) ≫ s)).map v at hv
  rw [corrRestr_app, corrRestr_app]
  simp only [Functor.map_comp, Category.assoc]
  change R.map (Q.map u) ≫ R.map
      ((pushforwardPlusCompIso k j q).inv.app _) ≫
      R.map (Qj.map v) ≫ e.inv.app _ =
    d.inv.app _ ≫ (pushforwardPlus k (q ≫ s)).map u ≫
      (pushforwardPlusCompIso k j (q ≫ s)).inv.app _ ≫
      (pushforwardPlus k (j ≫ q ≫ s)).map v
  erw [hv, reassoc_of% (pushforwardPlusCompIso_inv_assoc_app k j q s
    ((pullbackPlus k j).obj ((pullbackPlus k p).obj F))), reassoc_of% hu]
  rfl

end Composition

variable (k : Type) [Ring k] {A B C X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) C)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

/-- Two successive restrictions with identified legs equal restriction along the composite. -/
theorem corrRestrAlong_comp (i : A ⟶ B) (j : B ⟶ C)
    (p : C ⟶ X) (q : C ⟶ Y) (p' : B ⟶ X) (q' : B ⟶ Y)
    (p'' : A ⟶ X) (q'' : A ⟶ Y)
    (hp : j ≫ p = p') (hq : j ≫ q = q')
    (hi : i ≫ p' = p'') (hj : i ≫ q' = q'') :
    corrRestrAlong k j p q hp hq ≫ corrRestrAlong k i p' q' hi hj =
      corrRestrAlong k (i ≫ j) p q
        (by rw [Category.assoc, hp, hi]) (by rw [Category.assoc, hq, hj]) := by
  subst p'
  subst q'
  subst p''
  subst q''
  simp only [corrRestrAlong, corrCast, congrIsoOfEq₂_hom, eqToHom_refl, Category.comp_id]
  exact corrRestr_comp k i j p q

/-- Equal maps of correspondences induce equal restrictions after identifying the legs. -/
theorem corrRestrAlong_congr {i j : A ⟶ B} (h : i = j)
    (p : B ⟶ X) (q : B ⟶ Y) (p' : A ⟶ X) (q' : A ⟶ Y)
    (hi : i ≫ p = p') (hj : i ≫ q = q') (ki : j ≫ p = p') (kj : j ≫ q = q') :
    corrRestrAlong k i p q hi hj = corrRestrAlong k j p q ki kj := by
  subst j
  rfl

/-- A commuting square of maps of correspondences gives equal composites of restrictions. -/
theorem corrRestrAlong_comp_eq {D : TopCat.{0}}
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) D)]
    (i : A ⟶ B) (j : B ⟶ D) (i' : A ⟶ C) (j' : C ⟶ D)
    (h : i ≫ j = i' ≫ j') (r : D ⟶ X) (t : D ⟶ Y)
    (p : B ⟶ X) (q : B ⟶ Y) (p' : C ⟶ X) (q' : C ⟶ Y)
    (u : A ⟶ X) (v : A ⟶ Y)
    (hr : j ≫ r = p) (ht : j ≫ t = q)
    (hr' : j' ≫ r = p') (ht' : j' ≫ t = q')
    (hu : i ≫ p = u) (hv : i ≫ q = v)
    (hu' : i' ≫ p' = u) (hv' : i' ≫ q' = v) :
    corrRestrAlong k j r t hr ht ≫ corrRestrAlong k i p q hu hv =
      corrRestrAlong k j' r t hr' ht' ≫ corrRestrAlong k i' p' q' hu' hv' := by
  have h₁ := corrRestrAlong_comp k i j r t p q u v hr ht hu hv
  have h₂ := corrRestrAlong_comp k i' j' r t p' q' u v hr' ht' hu' hv'
  have h₃ := corrRestrAlong_congr k h r t u v
    (by rw [Category.assoc, hr, hu]) (by rw [Category.assoc, ht, hv])
    (by rw [Category.assoc, hr', hu']) (by rw [Category.assoc, ht', hv'])
  exact h₁.trans (h₃.trans h₂.symm)

end BandConvolution

variable (k : Type) [Ring k] {A B C X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) C)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

/-- The derived unit for an invertible pair of equal legs agrees with restriction along a
map of correspondences whose two target legs also agree. -/
theorem corrUnitIso_inv_corrRestrAlong (j : A ⟶ B) (r t : B ⟶ X) (w : r = t)
    (p q : A ⟶ X) (w' : p = q) (hp : j ≫ r = p) (hq : j ≫ t = q)
    [IsIso (derivedUnit k t)] [IsIso (derivedUnit k q)] :
    (corrUnitIso k w).inv ≫ corrRestrAlong k j r t hp hq = (corrUnitIso k w').inv := by
  subst r
  subst hp
  subst hq
  simp only [corrRestrAlong, corrCast, congrIsoOfEq₂_hom, eqToHom_refl, Category.comp_id]
  exact corrUnitIso_inv_corrRestr k j rfl

end TDA.Sheaf
