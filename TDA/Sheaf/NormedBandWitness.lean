import TDA.Sheaf.NormedBandComposition
import TDA.Sheaf.BandCompositionAssociativity
import TDA.Sheaf.CorrespondenceComposition

/-!
# Radius maps, augmentation and witnesses for the band functors on a normed space

For a normed group `E` in `Type`:

* `incl E h : D E a ⟶ D E b` for `a ≤ b`, with `restr k E h : T k E b ⟶ T k E a` the restriction
  `corrRestr` along it (`restr_refl`, `restr_trans`);
* the zero-band projections agree (`p_zero_eq_q_zero`), and `q E 0` is an isomorphism
  (`isIso_q_zero`). This gives `T0Iso k E : T k E 0 ≅ 𝟭` and, for `0 ≤ a`, the augmentation
  `aug k E ha : T k E a ⟶ 𝟭` (`aug_zero`, `restr_comp_aug`).

On a finite-dimensional real normed space, with the composition isomorphism `TComp`:

* `Witness k E hε F G` consists of maps `T_ε F ⟶ G` and `T_ε G ⟶ F` whose two composites
  through `TComp` are the augmentations at radius `ε + ε`;
* `TComp_hom_app_TCompRestr_eq` writes `TComp` followed by the restriction along `pr₁₃` as the
  restriction along `pr₂₃` followed by the transported counit `TCompCounit`;
* `transportCounit_TComp`: after inverse image along a map `i : V ⟶ Z E a b`, the adjoint of the
  composition isomorphism is the composite of the two transported counits.

Derived categories are instance arguments, as in `TDA.Sheaf.NormedBandComposition`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace

namespace TDA.Sheaf.NormedBand

section spaces

variable (E : Type) [NormedAddCommGroup E]

/-- The closed inclusion `D E a ⟶ D E b` for `a ≤ b`. -/
def incl {a b : ℝ} (h : a ≤ b) : D E a ⟶ D E b :=
  TopCat.ofHom ⟨fun z => ⟨z.1, le_trans z.2 h⟩, by fun_prop⟩

/-- The inclusion commutes with the first projections. -/
lemma incl_p {a b : ℝ} (h : a ≤ b) : incl E h ≫ p E b = p E a := rfl

/-- The inclusion commutes with the second projections. -/
lemma incl_q {a b : ℝ} (h : a ≤ b) : incl E h ≫ q E b = q E a := rfl

/-- On the zero band the two projections agree. -/
lemma p_zero_eq_q_zero : p E 0 = q E 0 :=
  TopCat.ext fun z => dist_le_zero.1 z.2

/-- The diagonal `E ⟶ D E 0`, `x ↦ (x, x)`. -/
def diagonalZero : space E ⟶ D E 0 :=
  TopCat.ofHom ⟨fun x => ⟨(x, x), by show dist x x ≤ 0; simp⟩,
    (continuous_id.prodMk continuous_id).subtype_mk (fun x => show dist x x ≤ 0 by simp)⟩

/-- The diagonal is inverse to `q E 0`: the zero band is homeomorphic to `E`. -/
instance isIso_q_zero : IsIso (q E 0) := by
  refine ⟨⟨diagonalZero E, ?_, ?_⟩⟩
  · refine TopCat.ext fun z => Subtype.ext (Prod.ext ?_ rfl)
    have h : dist (z : E × E).1 (z : E × E).2 ≤ 0 := z.2
    exact (dist_le_zero.1 h).symm
  · exact TopCat.ext fun x => rfl

end spaces

section functor

variable (k : Type) [Ring k] (E : Type) [NormedAddCommGroup E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]

/-- The radius map `T_b ⟶ T_a` for `a ≤ b`: restriction along the closed inclusion of bands. -/
def restr {a b : ℝ} (h : a ≤ b) : T k E b ⟶ T k E a :=
  corrRestr k (incl E h) (p E b) (q E b)

/-- The radius map of `a ≤ a` is the identity. -/
lemma restr_refl (a : ℝ) : restr k E (le_refl a) = 𝟙 _ :=
  corrRestr_id k (p E a) (q E a)

/-- Radius maps compose. -/
lemma restr_trans {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    restr k E hbc ≫ restr k E hab = restr k E (hab.trans hbc) :=
  corrRestr_comp k (incl E hab) (incl E hbc) (p E c) (q E c)

/-- `T_0 ≅ 𝟭`: on the zero band `p E 0 = q E 0` is a homeomorphism. -/
def T0Iso : T k E 0 ≅ 𝟭 _ := by
  letI := isIso_derivedUnit k (q E 0)
  exact corrUnitIso k (p_zero_eq_q_zero E)

/-- The augmentation `T_a ⟶ 𝟭` for `0 ≤ a`: the radius map to `T_0` followed by `T0Iso`. -/
def aug {a : ℝ} (h : 0 ≤ a) : T k E a ⟶ 𝟭 _ :=
  restr k E h ≫ (T0Iso k E).hom

/-- At `a = 0` the augmentation is `T0Iso`. -/
lemma aug_zero : aug k E (le_refl (0 : ℝ)) = (T0Iso k E).hom := by
  rw [aug, restr_refl, Category.id_comp]

/-- The augmentation is compatible with the radius maps. -/
lemma restr_comp_aug {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    restr k E hab ≫ aug k E ha = aug k E (ha.trans hab) := by
  rw [aug, ← Category.assoc, restr_trans, aug]

variable [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]

/-- **The transported counit of the central square.** `pr₂₃⁻¹` of `(p b)⁻¹ T_a M`, rewritten
through the central square, followed by `pr₁₂⁻¹` of the counit of `q a`. -/
def TCompCounit (a b : ℝ) (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    (pullbackPlus k (pr₂₃ E a b ≫ p E b)).obj ((T k E a).obj M) ⟶
      (pullbackPlus k (pr₁₂ E a b ≫ p E a)).obj M :=
  (pullbackPlusCompIso k (pr₂₃ E a b) (p E b)).inv.app ((T k E a).obj M) ≫
    (pullbackPlusSquare k (pr₁₂_q E a b)).app ((T k E a).obj M) ≫
    (pullbackPlus k (pr₁₂ E a b)).map
      ((derivedCounit k (q E a)).app ((pullbackPlus k (p E a)).obj M)) ≫
    (pullbackPlusCompIso k (pr₁₂ E a b) (p E a)).hom.app M

/-- `TCompCounit` is the component of `transportCounit` along `pr₁₂`. -/
lemma transportCounit_pr₁₂_app (a b : ℝ)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    (transportCounit k (pr₁₂ E a b) (p E a) (q E a)).app M = TCompCounit k E a b M := by
  have e₁ : TCompCounit k E a b M =
      (pullbackPlusCongrIso k (pr₁₂_q E a b).symm).hom.app ((T k E a).obj M) ≫
        (pullbackPlusCompIso k (pr₁₂ E a b) (q E a)).inv.app ((T k E a).obj M) ≫
        (pullbackPlus k (pr₁₂ E a b)).map
          ((derivedCounit k (q E a)).app ((pullbackPlus k (p E a)).obj M)) ≫
        (pullbackPlusCompIso k (pr₁₂ E a b) (p E a)).hom.app M := by
    simp only [TCompCounit, pullbackPlusSquare, NatTrans.comp_app, Category.assoc,
      Iso.inv_hom_id_app_assoc]
  rw [transportCounit_app]
  exact (e₁.trans (Category.id_comp _)).symm

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

/-- The two maps of a band witness compose to the augmentations at twice the radius. -/
structure Witness {ε : ℝ} (hε : 0 ≤ ε)
    (F G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) where
  /-- The map from the thickening of `F` to `G`. -/
  hom : (T k E ε).obj F ⟶ G
  /-- The map from the thickening of `G` to `F`. -/
  inv : (T k E ε).obj G ⟶ F
  /-- The comparison from `F` to `G` and back gives the augmentation of `F`. -/
  hom_inv : (TComp k E hε hε).inv.app F ≫ (T k E ε).map hom ≫ inv =
    (aug k E (add_nonneg hε hε)).app F
  /-- The comparison from `G` to `F` and back gives the augmentation of `G`. -/
  inv_hom : (TComp k E hε hε).inv.app G ≫ (T k E ε).map inv ≫ hom =
    (aug k E (add_nonneg hε hε)).app G

variable {k E} in
/-- Exchange the two objects of a witness. -/
def Witness.symm {ε : ℝ} {hε : 0 ≤ ε}
    {F G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))} (w : Witness k E hε F G) :
    Witness k E hε G F :=
  ⟨w.inv, w.hom, w.inv_hom, w.hom_inv⟩

/-- **The composition isomorphism through a restriction and a counit.** At `M`, `TComp` followed
by the restriction `TCompRestr` along `pr₁₃` is the restriction along `pr₂₃` of `T_b` at `T_a M`,
followed by `R(pr₂₃ ≫ q b)_*` of the transported counit `TCompCounit`. -/
@[reassoc]
lemma TComp_hom_app_TCompRestr_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    (TComp k E ha hb).hom.app M ≫ (TCompRestr k E a b).app M =
      (corrRestr k (pr₂₃ E a b) (p E b) (q E b)).app ((T k E a).obj M) ≫
        (pushforwardPlus k (pr₂₃ E a b ≫ q E b)).map (TCompCounit k E a b M) := by
  have n := (pushforwardPlusCompIso k (pr₂₃ E a b) (q E b)).inv.naturality
    ((pullbackPlusSquare k (pr₁₂_q E a b)).app ((T k E a).obj M) ≫
      (pullbackPlus k (pr₁₂ E a b)).map
        ((derivedCounit k (q E a)).app ((pullbackPlus k (p E a)).obj M)))
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, Functor.map_comp,
    Category.assoc] at n
  simp only [TComp_hom_app_TCompRestr, baseChange_app, corrRestr_app, TCompCounit,
    Functor.map_comp, Category.assoc, Functor.comp_obj, reassoc_of% n]
  simp only [← Functor.map_comp, Iso.hom_inv_id_app_assoc]

/-- **Pasting on the chains.** The adjoint of the composition isomorphism along the output map of
`pr₁₃` is the composite of the transported counits along `pr₂₃` and `pr₁₂`. -/
lemma TComp_transportCounit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    (pullbackPlus k (pr₁₃ E a b ≫ q E (a + b))).map ((TComp k E ha hb).hom.app M) ≫
        (transportCounit k (pr₁₃ E a b) (p E (a + b)) (q E (a + b))).app M =
      (transportCounit k (pr₂₃ E a b) (p E b) (q E b)).app ((T k E a).obj M) ≫
        (transportCounit k (pr₁₂ E a b) (p E a) (q E a)).app M := by
  have h := TComp_hom_app_TCompRestr_eq k E ha hb M
  have e := congrArg (fun f =>
    (pullbackPlus k (pr₂₃ E a b ≫ q E b)).map f ≫ (derivedCounit k (pr₂₃ E a b ≫ q E b)).app
      ((pullbackPlus k (pr₁₂ E a b ≫ p E a)).obj M)) h
  change (pullbackPlus k (pr₁₃ E a b ≫ q E (a + b))).map
        ((TComp k E ha hb).hom.app M ≫
          (corrRestr k (pr₁₃ E a b) (p E (a + b)) (q E (a + b))).app M) ≫
      (derivedCounit k (pr₁₃ E a b ≫ q E (a + b))).app
        ((pullbackPlus k (pr₁₃ E a b ≫ p E (a + b))).obj M) = _ at e
  rw [Functor.map_comp, Category.assoc, corrRestr_counit] at e
  have e' := e.trans (BandConvolution.corrRestr_map_adjoint k (pr₂₃ E a b) (p E b) (q E b)
    ((T k E a).obj M) (TCompCounit k E a b M))
  change (pullbackPlus k (pr₁₃ E a b ≫ q E (a + b))).map ((TComp k E ha hb).hom.app M) ≫
    (transportCounit k (pr₁₃ E a b) (p E (a + b)) (q E (a + b))).app M = _
  rw [transportCounit_pr₁₂_app]
  simpa only [transportCounit_app, Functor.comp_obj] using e'

end functor

section pullback

variable (k : Type) [Ring k] {W : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) W)]
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

-- Transport a commuting square along a functor and the endpoint identifications.
private theorem pastePulledBackCounits {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {A B U V : C} {A' B' U' V' : D}
    (s : A' ⟶ P.obj A) (t : B' ⟶ P.obj B) (j : P.obj U ≅ U') (r : P.obj V ⟶ V')
    (m : A ⟶ B) (m' : A' ⟶ B') (u : B ⟶ V) (v : A ⟶ U) (w : U ⟶ V)
    (h : m ≫ u = v ≫ w) (n : m' ≫ t = s ≫ P.map m) :
    m' ≫ t ≫ P.map u ≫ r = (s ≫ P.map v ≫ j.hom) ≫ j.inv ≫ P.map w ≫ r := by
  rw [reassoc_of% n, ← P.map_comp_assoc, h, P.map_comp]
  simp only [Category.assoc, j.hom_inv_id_assoc]

/-- Pulling the chain counit identity back along `i` composes the transported counits of the two
adjacent pairs. -/
lemma transportCounit_TComp {a b : ℝ} (i : W ⟶ Z E a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    (pullbackPlus k ((i ≫ pr₁₃ E a b) ≫ q E (a + b))).map ((TComp k E ha hb).hom.app M) ≫
        (transportCounit k (i ≫ pr₁₃ E a b) (p E (a + b)) (q E (a + b))).app M =
      (transportCounit k (i ≫ pr₂₃ E a b) (p E b) (q E b)).app ((T k E a).obj M) ≫
        (transportCounit k (i ≫ pr₁₂ E a b) (p E a) (q E a)).app M := by
  rw [transportCounit_comp k (pr₁₃ E a b) i, transportCounit_comp k (pr₂₃ E a b) i,
    transportCounit_comp k (pr₁₂ E a b) i]
  have n := (pullbackPlusCompIso k i (pr₁₃ E a b ≫ q E (a + b))).inv.naturality
    ((TComp k E ha hb).hom.app M)
  simp only [Functor.comp_map] at n
  exact pastePulledBackCounits (pullbackPlus k i) _ _
    ((pullbackPlusCompIso k i (pr₂₃ E a b ≫ p E b)).app ((T k E a).obj M)) _ _ _ _ _ _
    (TComp_transportCounit k E ha hb M) n

end pullback

end TDA.Sheaf.NormedBand
