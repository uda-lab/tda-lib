import TDA.Sheaf.NormedBandWitness

/-!
# Stability of derived direct images into a finite-dimensional normed space

Let `E` be a finite-dimensional real normed space in `Type`, `X` a topological space and
`f g : X ⟶ space E` continuous maps with `dist (f x) (g x) ≤ a` for all `x`.

* `directImageGraph f g h : X ⟶ D E a` is `x ↦ (f x, g x)`.
* `directImageComparison k E f g h F : T_a (Rf_* F) ⟶ Rg_* F` is the restriction of the band
  correspondence to the graph, followed by `Rg_*` of the counit of `f`
  (`directImageComparison_adjoint` describes its adjoint).
* `directImageComparison_self`: for `g = f` it is the augmentation.
* `directImageComparison_comp`: two comparisons compose, through the composition isomorphism
  `TComp`, to the comparison of the outer maps with the sum of the radii. The proof restricts to
  the triples `x ↦ (f x, g x, l x)` and uses the pasting `transportCounit_TComp`.
* `TComp_inv_app_aug`: the augmentations at radii `a` and `b` compose through the inverse of
  `TComp` to the augmentation at radius `a + b`.
* `directImageWitness k E ha f g hfg F : Witness k E ha (Rf_* F) (Rg_* F)`: both composites at
  radius `a + a` are augmentations.

The complex `F` is an arbitrary object of `D⁺` of sheaves of `k`-modules on `X`, for a ring `k`,
and `X` is an arbitrary topological space; the direct images are the ordinary derived direct
images `Rf_*`, `Rg_*`.
-/

noncomputable section

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Ring k]

section Restriction

variable {X A B Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

-- Keep the endpoints as named maps when applying the restriction under derived functors.
private def restrictToLegs (i : X ⟶ A) (p q : A ⟶ Y) (f g : X ⟶ Y)
    (hp : i ≫ p = f) (hq : i ≫ q = g) :
    pullbackPlus k p ⋙ pushforwardPlus k q ⟶ pullbackPlus k f ⋙ pushforwardPlus k g := by
  subst f
  subst g
  exact corrRestr k i p q

private theorem restrictToLegs_comp (s : X ⟶ A) (j : A ⟶ B) (t : X ⟶ B)
    (p q : B ⟶ Y) (p₀ q₀ : A ⟶ Y) (f g : X ⟶ Y)
    (hj : s ≫ j = t) (hp : j ≫ p = p₀) (hq : j ≫ q = q₀)
    (hf : s ≫ p₀ = f) (hg : s ≫ q₀ = g) (htf : t ≫ p = f) (htg : t ≫ q = g) :
    restrictToLegs k j p q p₀ q₀ hp hq ≫ restrictToLegs k s p₀ q₀ f g hf hg =
      restrictToLegs k t p q f g htf htg := by
  subst t
  subst p₀
  subst q₀
  subst f
  subst g
  exact corrRestr_comp k s j p q

private theorem restrictToLegs_diagonal (s : X ⟶ A) {p q : A ⟶ Y} (e : p = q)
    [IsIso (derivedUnit k q)] (f : X ⟶ Y) (hp : s ≫ p = f) (hq : s ≫ q = f) :
    (corrUnitIso k e).inv ≫ restrictToLegs k s p q f f hp hq = derivedUnit k f := by
  subst p
  subst f
  simpa only [restrictToLegs, eqToHom_refl, Functor.whiskerRight_id', Category.comp_id] using
    corrUnitIso_inv_corrRestr k s (rfl : q = q)

end Restriction

private theorem compareSelfOfRestriction {C D : Type*} [Category* C] [Category* D]
    {P : C ⥤ D} {R : D ⥤ C} (adj : P ⊣ R) {S U : C ⥤ C}
    (e : U ≅ 𝟭 C) (ρ : S ⟶ U) (d : U ⟶ P ⋙ R) (c : S ⟶ P ⋙ R)
    (hzero : e.inv ≫ d = adj.unit) (hrestrict : ρ ≫ d = c) (F : D) :
    c.app (R.obj F) ≫ R.map (adj.counit.app F) = (ρ ≫ e.hom).app (R.obj F) := by
  have hd : d = e.hom ≫ adj.unit := by
    rw [← hzero, e.hom_inv_id_assoc]
  rw [← hrestrict, hd]
  simp only [NatTrans.comp_app, Category.assoc, adj.right_triangle_components]
  exact congrArg (ρ.app (R.obj F) ≫ ·) (Category.comp_id (e.hom.app (R.obj F)))

-- Keep the augmentation and the input object as separate arguments to the witness equation.
private def isAugmentedComposite {C : Type*} [Category* C] {S U : C ⥤ C}
    (splitMap : U ⟶ S ⋙ S) (augmentation : U ⟶ 𝟭 C) {M N : C}
    (u : S.obj M ⟶ N) (v : S.obj N ⟶ M) : Prop :=
  splitMap.app M ≫ S.map u ≫ v = augmentation.app M

section Graph

variable {E : Type} [NormedAddCommGroup E] {X : TopCat.{0}} {a : ℝ} (f g : X ⟶ space E)

/-- The graph of two maps whose displacement is bounded by the band radius. -/
def directImageGraph (h : ∀ x, dist (f x) (g x) ≤ a) : X ⟶ D E a :=
  TopCat.ofHom ⟨fun x => ⟨(f x, g x), h x⟩, by fun_prop⟩

/-- The first projection of the graph is `f`. -/
lemma directImageGraph_p (h : ∀ x, dist (f x) (g x) ≤ a) :
    directImageGraph f g h ≫ p E a = f := rfl

/-- The second projection of the graph is `g`. -/
lemma directImageGraph_q (h : ∀ x, dist (f x) (g x) ≤ a) :
    directImageGraph f g h ≫ q E a = g := rfl

variable (E)
variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]

local notation "R" => pushforwardPlus k
local notation "P" => pullbackPlus k

/-- If `dist (f x) (g x) ≤ a` everywhere, the restriction of the band correspondence to the graph
of `(f, g)`, followed by `Rg_*` of the counit of `f`, is a map from the thickened direct image
along `f` to the direct image along `g`. -/
def directImageComparison (h : ∀ x, dist (f x) (g x) ≤ a)
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    (T k E a).obj ((R f).obj F) ⟶ (R g).obj F :=
  (restrictToLegs k (directImageGraph f g h) (p E a) (q E a) f g rfl rfl).app ((R f).obj F) ≫
    (R g).map ((derivedCounit k f).app F)

/-- The adjoint of the comparison along `g` is the counit of the band output projection
transported along `x ↦ (f x, g x)`, followed by the counit of `f`. -/
lemma directImageComparison_adjoint (h : ∀ x, dist (f x) (g x) ≤ a)
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    (P g).map (directImageComparison k E f g h F) ≫ (derivedCounit k g).app F =
      (transportCounit k (directImageGraph f g h) (p E a) (q E a)).app ((R f).obj F) ≫
        (derivedCounit k f).app F :=
  BandConvolution.corrRestr_map_adjoint k (directImageGraph f g h) (p E a) (q E a) _ _

end Graph

section Composition

variable (E : Type) [NormedAddCommGroup E] {X : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]

local notation "R" => pushforwardPlus k
local notation "P" => pullbackPlus k

/-- The comparison of a map with itself is the augmentation. -/
theorem directImageComparison_self {a : ℝ} (ha : 0 ≤ a) (f : X ⟶ space E)
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    directImageComparison k E f f (fun x => (dist_self (f x)).le.trans ha) F =
      (aug k E ha).app ((R f).obj F) := by
  letI := isIso_derivedUnit k (q E 0)
  let s := directImageGraph f f (fun x => (dist_self (f x)).le)
  let t := directImageGraph f f (fun x => (dist_self (f x)).le.trans ha)
  exact compareSelfOfRestriction (derivedAdjunction k f) (T0Iso k E) (restr k E ha)
    (restrictToLegs k s (p E 0) (q E 0) f f rfl rfl)
    (restrictToLegs k t (p E a) (q E a) f f rfl rfl)
    (restrictToLegs_diagonal k s (p_zero_eq_q_zero E) f rfl rfl)
    (restrictToLegs_comp k s (incl E ha) t (p E a) (q E a) (p E 0) (q E 0) f f
      rfl rfl rfl rfl rfl rfl rfl) F

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

/-- The triples `x ↦ (f x, g x, l x)` of three maps with bounded successive displacements. -/
def graphChain {a b : ℝ} (f g l : X ⟶ space E) (hfg : ∀ x, dist (f x) (g x) ≤ a)
    (hgl : ∀ x, dist (g x) (l x) ≤ b) : X ⟶ Z E a b :=
  TopCat.ofHom ⟨fun x => ⟨(f x, g x, l x), hfg x, hgl x⟩, by fun_prop⟩

/-- Two graph comparisons compose to the comparison for the outer maps, with the displacement
budget obtained by adding the two radii. -/
theorem directImageComparison_comp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f g l : X ⟶ space E) (hfg : ∀ x, dist (f x) (g x) ≤ a)
    (hgl : ∀ x, dist (g x) (l x) ≤ b) (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    (TComp k E ha hb).inv.app ((R f).obj F) ≫
        (T k E b).map (directImageComparison k E f g hfg F) ≫
          directImageComparison k E g l hgl F =
      directImageComparison k E f l (fun x =>
        (dist_triangle _ (g x) _).trans (add_le_add (hfg x) (hgl x))) F := by
  let M := (R f).obj F
  let N := (R g).obj F
  let A := directImageComparison k E f g hfg F
  let B := directImageComparison k E g l hgl F
  let C := directImageComparison k E f l (fun x =>
    (dist_triangle _ (g x) _).trans (add_le_add (hfg x) (hgl x))) F
  let i := graphChain E f g l hfg hgl
  let c₁₂ : T k E a ⋙ P g ⟶ P f := transportCounit k (i ≫ pr₁₂ E a b) (p E a) (q E a)
  let c₂₃ : T k E b ⋙ P l ⟶ P g := transportCounit k (i ≫ pr₂₃ E a b) (p E b) (q E b)
  let c₁₃ : T k E (a + b) ⋙ P l ⟶ P f :=
    transportCounit k (i ≫ pr₁₃ E a b) (p E (a + b)) (q E (a + b))
  have pasting : (P l).map ((TComp k E ha hb).hom.app M) ≫ c₁₃.app M =
      c₂₃.app ((T k E a).obj M) ≫ c₁₂.app M := transportCounit_TComp k E i ha hb M
  have hA : (P g).map A ≫ (derivedCounit k g).app F = c₁₂.app M ≫
      (derivedCounit k f).app F := directImageComparison_adjoint k E f g hfg F
  have hB : (P l).map B ≫ (derivedCounit k l).app F = c₂₃.app N ≫
      (derivedCounit k g).app F := directImageComparison_adjoint k E g l hgl F
  have hC : (P l).map C ≫ (derivedCounit k l).app F = c₁₃.app M ≫
      (derivedCounit k f).app F := directImageComparison_adjoint k E f l _ F
  have n : (P l).map ((T k E b).map A) ≫ c₂₃.app N =
      c₂₃.app ((T k E a).obj M) ≫ (P g).map A := c₂₃.naturality A
  change (TComp k E ha hb).inv.app M ≫ (T k E b).map A ≫ B = C
  apply (cancel_epi ((TComp k E ha hb).hom.app M)).mp
  simp only [Iso.hom_inv_id_app_assoc]
  apply ((derivedAdjunction k l).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, derivedAdjunction_counit, Functor.map_comp,
    Category.assoc, hB, hC]
  change (P l).map ((R (q E b)).map ((P (p E b)).map A)) ≫
    c₂₃.app N ≫ (derivedCounit k g).app F = _
  rw [reassoc_of% n, hA, reassoc_of% pasting]

private def witnessOfAugmentedComposites {a : ℝ} (ha : 0 ≤ a)
    {M N : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))}
    (u : (T k E a).obj M ⟶ N) (v : (T k E a).obj N ⟶ M)
    (hu : isAugmentedComposite (TComp k E ha ha).inv (aug k E (add_nonneg ha ha)) u v)
    (hv : isAugmentedComposite (TComp k E ha ha).inv (aug k E (add_nonneg ha ha)) v u) :
    Witness k E ha M N :=
  ⟨u, v, hu, hv⟩

-- Compose the graph comparison with the return comparison before packaging the two directions.
private theorem directImageRoundTrip {a : ℝ} (ha : 0 ≤ a) (f g : X ⟶ space E)
    (hfg : ∀ x, dist (f x) (g x) ≤ a) (hgf : ∀ x, dist (g x) (f x) ≤ a)
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    isAugmentedComposite (TComp k E ha ha).inv (aug k E (add_nonneg ha ha))
      (directImageComparison k E f g hfg F) (directImageComparison k E g f hgf F) :=
  (directImageComparison_comp k E ha ha f g f hfg hgf F).trans
    (directImageComparison_self k E (add_nonneg ha ha) f F)

/-- **Stability of derived direct images.** A pointwise displacement bound `dist (f x) (g x) ≤ a`
gives a band witness of radius `a` between `Rf_* F` and `Rg_* F`: the two comparisons compose,
in both orders, to the augmentations at radius `a + a`. -/
def directImageWitness {a : ℝ} (ha : 0 ≤ a) (f g : X ⟶ space E)
    (hfg : ∀ x, dist (f x) (g x) ≤ a) (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    Witness k E ha ((R f).obj F) ((R g).obj F) := by
  have hgf (x : X) : dist (g x) (f x) ≤ a := (dist_comm (g x) (f x)).le.trans (hfg x)
  exact witnessOfAugmentedComposites k E ha
    (directImageComparison k E f g hfg F) (directImageComparison k E g f hgf F)
    (directImageRoundTrip k E ha f g hfg hgf F) (directImageRoundTrip k E ha g f hgf hfg F)

/-- A componentwise composite identity at one object transfers along an isomorphism to another
object, after replacing the components by the given transformations. The equations let callers
supply components whose objects agree only up to `Functor.id_obj` and `Functor.comp_obj`. -/
private theorem composite_app_of_iso {C : Type*} [Category* C] {Q A B : C ⥤ C}
    (c : Q ⟶ A ⋙ B) (a : A ⟶ 𝟭 C) (b : B ⟶ 𝟭 C) (e : Q ⟶ 𝟭 C) {X₀ X Y₀ Y : C}
    (d : X₀ ≅ Y₀) (hX : X₀ = X) (hY : Y₀ = Y)
    {fa : A.obj Y ⟶ Y} {fb : B.obj Y ⟶ Y} {fe : Q.obj Y ⟶ Y}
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

/-- The augmentations at radii `a` and `b` compose through the inverse of `TComp` to the
augmentation at radius `a + b`. -/
theorem TComp_inv_app_aug {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (M : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    (TComp k E ha hb).inv.app M ≫ (T k E b).map ((aug k E ha).app M) ≫
      (aug k E hb).app M = (aug k E (add_nonneg ha hb)).app M := by
  letI := isIso_derivedUnit k (𝟙 (space E))
  exact composite_app_of_iso (TComp k E ha hb).inv (aug k E ha) (aug k E hb)
      (aug k E (add_nonneg ha hb)) ((asIso (derivedUnit k (𝟙 (space E)))).app M)
      (Functor.id_obj M)
      (Functor.comp_obj (pullbackPlus k (𝟙 (space E))) (pushforwardPlus k (𝟙 (space E))) M)
      (directImageComparison_comp k E ha hb (𝟙 (space E)) (𝟙 (space E)) (𝟙 (space E))
        (fun _ => (dist_self _).le.trans ha) (fun _ => (dist_self _).le.trans hb)
        ((pullbackPlus k (𝟙 (space E))).obj M))
      (directImageComparison_self k E ha (𝟙 (space E)) _)
      (directImageComparison_self k E hb (𝟙 (space E)) _)
      (directImageComparison_self k E (add_nonneg ha hb) (𝟙 (space E)) _)

end Composition

end TDA.Sheaf.NormedBand
