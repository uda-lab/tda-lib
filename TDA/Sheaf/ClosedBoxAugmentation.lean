import TDA.Sheaf.NormedBandDirectImage

/-! For V = Fin n → ℝ with the sup norm and a field k,
the theorem `band_aug_composite` states that the augmentations at radii r and s
compose through the inverse of `TComp` to the augmentation at radius r + s.
Its proof transports `directImageComparison_comp` and
`directImageComparison_self` for the identity map along the derived unit of the identity. -/

noncomputable section

open CategoryTheory TopCat DerivedCategory
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxConvolution

open NormedBand

attribute [local instance] HasDerivedCategory.standard

variable (n : ℕ) (k : Type) [Field k]
local notation "V" => (Fin n → ℝ)

/-- A componentwise composite identity at one object transfers along an isomorphism to another
object, after replacing the components by the given transformations. -/
private theorem composite_of_iso {C : Type*} [Category* C] {P A B : C ⥤ C}
    (c : P ⟶ A ⋙ B) (a : A ⟶ 𝟭 C) (b : B ⟶ 𝟭 C) (e : P ⟶ 𝟭 C) {X₀ X Y₀ Y : C}
    (d : X₀ ≅ Y₀) (hX : X₀ = X) (hY : Y₀ = Y)
    {fa : A.obj Y ⟶ Y} {fb : B.obj Y ⟶ Y} {fe : P.obj Y ⟶ Y}
    (comp : c.app Y ≫ B.map fa ≫ fb = fe)
    (ha : fa = a.app Y) (hb : fb = b.app Y) (he : fe = e.app Y) :
    c.app X ≫ B.map (a.app X) ≫ b.app X = e.app X := by
  subst hX hY ha hb he
  apply (cancel_mono d.hom).1
  have hb := b.naturality d.hom
  have ha := a.naturality d.hom
  have hc := c.naturality d.hom
  have he := e.naturality d.hom
  simp only [Functor.id_map, Functor.comp_map] at ha hb hc he
  rw [Category.assoc, Category.assoc, ← hb, ← Functor.map_comp_assoc, ← ha,
    Functor.map_comp_assoc,
    ← Category.assoc, ← hc, Category.assoc, comp, he]

/-- The two augmentations compose through the split band to the augmentation at the radius sum. -/
theorem band_aug_composite (r s : ℝ≥0) (X : Plus ((space V).Sheaf (ModuleCat.{0} k))) :
    (TComp k V r.coe_nonneg s.coe_nonneg).inv.app X ≫
      (T k V s).map ((aug k V r.coe_nonneg).app X) ≫ (aug k V s.coe_nonneg).app X =
        (aug k V (add_nonneg r.coe_nonneg s.coe_nonneg)).app X :=
  composite_of_iso (TComp k V r.coe_nonneg s.coe_nonneg).inv (aug k V r.coe_nonneg)
    (aug k V s.coe_nonneg) (aug k V (add_nonneg r.coe_nonneg s.coe_nonneg))
    ((asIso (derivedUnit k (𝟙 (space V)))).app X) (Functor.id_obj X)
    (Functor.comp_obj (pullbackPlus k (𝟙 (space V))) (pushforwardPlus k (𝟙 (space V))) X)
    (directImageComparison_comp k V r.coe_nonneg s.coe_nonneg (𝟙 (space V)) (𝟙 (space V))
      (𝟙 (space V)) (fun _ => (dist_self _).le.trans r.coe_nonneg)
      (fun _ => (dist_self _).le.trans s.coe_nonneg) ((pullbackPlus k (𝟙 (space V))).obj X))
    (directImageComparison_self k V r.coe_nonneg (𝟙 (space V)) _)
    (directImageComparison_self k V s.coe_nonneg (𝟙 (space V)) _)
    (directImageComparison_self k V (add_nonneg r.coe_nonneg s.coe_nonneg) (𝟙 (space V)) _)

end TDA.Sheaf.ClosedBoxConvolution
