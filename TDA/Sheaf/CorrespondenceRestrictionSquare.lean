import TDA.Sheaf.CorrespondenceCompositionTransport

/-! Restriction of derived correspondences around a commuting square. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace TDA.Sheaf

variable (k : Type) [Ring k] {A B C X Y : TopCat.{0}}
  [HasDerivedCategory (A.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (B.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (C.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (X.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} k))]

private theorem corrRestrTo_comp (i : A ⟶ B) (j : B ⟶ C)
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
  simp only [corrRestrAlong, corrCast, eqToHom_refl, Category.comp_id]
  exact corrRestr_comp k i j p q

private theorem corrRestrTo_congr {i j : A ⟶ B} (h : i = j)
    (p : B ⟶ X) (q : B ⟶ Y) (p' : A ⟶ X) (q' : A ⟶ Y)
    (hi : i ≫ p = p') (hj : i ≫ q = q') (ki : j ≫ p = p') (kj : j ≫ q = q') :
    corrRestrAlong k i p q hi hj = corrRestrAlong k j p q ki kj := by
  subst j
  rfl

/-- A commuting square of maps of correspondences gives equal composites of restrictions. -/
theorem corrRestrAlong_square {D : TopCat.{0}}
    [HasDerivedCategory (D.Sheaf (ModuleCat.{0} k))]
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
  have h₁ := corrRestrTo_comp k i j r t p q u v hr ht hu hv
  have h₂ := corrRestrTo_comp k i' j' r t p' q' u v hr' ht' hu' hv'
  have h₃ := corrRestrTo_congr k h r t u v
    (by rw [Category.assoc, hr, hu]) (by rw [Category.assoc, ht, hv])
    (by rw [Category.assoc, hr', hu']) (by rw [Category.assoc, ht', hv'])
  exact h₁.trans (h₃.trans h₂.symm)

/-- The derived unit for an invertible pair of equal legs agrees with restriction along a
map of correspondences whose two target legs also agree. -/
theorem corrUnitIso_inv_corrRestrAlong (j : A ⟶ B) (r t : B ⟶ X) (w : r = t)
    (p q : A ⟶ X) (w' : p = q) (hp : j ≫ r = p) (hq : j ≫ t = q)
    [IsIso (derivedUnit k t)] [IsIso (derivedUnit k q)] :
    (corrUnitIso k w).inv ≫ corrRestrAlong k j r t hp hq = (corrUnitIso k w').inv := by
  subst r
  subst hp
  subst hq
  simp only [corrRestrAlong, corrCast, eqToHom_refl, Category.comp_id]
  exact corrUnitIso_inv_corrRestr k j rfl

end TDA.Sheaf
