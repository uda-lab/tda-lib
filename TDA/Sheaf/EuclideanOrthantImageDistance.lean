import TDA.Sheaf.OrthantBandSourceShift
import TDA.Sheaf.OrthantPullbackFullyFaithful
import TDA.Sheaf.OrthantInverseTranslation
import TDA.Sheaf.NormedBandProperSupport

/-!
# Fixed-radius witness equivalence and distance on Euclidean orthant images

Over a ring, `nonempty_sourceInterleaving_iff` identifies, on any two orthant sheaves, a
fixed-radius source translation with a coordinate interleaving of their sections over strict
orthants.

On Euclidean inverse images with proper positive-orthant closed support:

* `witness_iff_localized`: for presentations `a`, `b` of `X`, `Y`, a band witness at radius `r`
  for `X`, `Y` exists iff a coordinate interleaving at `r` exists for the localized modules
  `B (Q M)`, `B (Q N)`.
* `coordinate_iff_witness_of_unitIso`: when the localization unit is invertible on both `M` and
  `N`, a coordinate interleaving at `r` for `M`, `N` exists iff a band witness at `r` exists for
  `X`, `Y`.
* `iInf_witness_eq_coordinateInterleavingDistance`: the extended infimum of band witness radii
  for `X`, `Y` equals the raw coordinate interleaving distance of `M`, `N`. An empty family of
  witnesses gives `⊤`, by the convention for `iInf` over an empty index set.

The source-shift adjunction identifies the band augmentation equations with the coordinate
composite equations through `NormedBand.TComp_inv_app_aug`, via `bandSourceShiftIso_aug` and
`fullyFaithfulInverseImage`.
-/

noncomputable section

open CategoryTheory

namespace TDA.Sheaf.EuclideanOrthantImage

section

variable {C D : Type*} [Category* C] [Category* D] (I : C ⥤ D)
    (S : C ⥤ C) (T : D ⥤ D) (e : I ⋙ T ≅ S ⋙ I)

private def transportArrow {A B : C} (f : S.obj A ⟶ B) : T.obj (I.obj A) ⟶ I.obj B :=
  e.hom.app A ≫ I.map f

private theorem transportArrow_comp {A B P : C} (f : S.obj A ⟶ B) (g : S.obj B ⟶ P) :
    T.map (transportArrow I S T e f) ≫ transportArrow I S T e g =
      T.map (e.hom.app A) ≫ e.hom.app (S.obj A) ≫ I.map (S.map f ≫ g) := by
  have h : T.map (I.map f) ≫ e.hom.app B = e.hom.app (S.obj A) ≫ I.map (S.map f) :=
    e.hom.naturality f
  simp only [transportArrow, Functor.map_comp, Category.assoc, reassoc_of% h]

variable (z : ∀ A, S.obj A ⟶ A) (α : T ⟶ 𝟭 D)
  (h : ∀ A, e.hom.app A ≫ I.map (z A) = α.app (I.obj A))

include h in
private theorem transportArrow_roundTrip_iff [I.Faithful] {A B : C}
    (f : S.obj A ⟶ B) (g : S.obj B ⟶ A) :
    T.map (transportArrow I S T e f) ≫ transportArrow I S T e g =
        T.map (α.app (I.obj A)) ≫ α.app (I.obj A) ↔ S.map f ≫ g = S.map (z A) ≫ z A := by
  have he : transportArrow I S T e (B := A) (z A) = α.app (I.obj A) := h A
  rw [← he, transportArrow_comp, transportArrow_comp, cancel_epi, cancel_epi]
  exact I.map_injective.eq_iff

end

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

open OrthantSheaf TDA.Persistence
open scoped NNReal

variable (n : ℕ) (k : Type) [Ring k] (r : ℝ≥0)

/-- Fixed-radius source translations on orthant sheaves are equivalent, as an existence
condition, to coordinate interleavings on their sections over strict orthants. -/
theorem nonempty_sourceInterleaving_iff (F G : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace n)) :
    Nonempty (SourceInterleaving r F G) ↔ Nonempty (CoordinateInterleaving r
      (((orthantBasis n).B _).obj F) (((orthantBasis n).B _).obj G)) := by
  constructor
  · rintro ⟨w⟩
    exact ⟨orthantToCoordinateInterleaving ((sourceInterleavingEquiv r F G) w)⟩
  · rintro ⟨w⟩
    let v := (orthantOfCoordinateInterleaving w).congr
      (((orthantBasis n).counitIso _).app F) (((orthantBasis n).counitIso _).app G)
    exact ⟨(sourceInterleavingEquiv r F G).symm v⟩

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat DerivedCategory NormedBand OrthantSheaf
open scoped NNReal

attribute [local instance] HasDerivedCategory.standard

variable (n : ℕ) (k : Type) [Field k]
local notation "V" => (Fin n → ℝ)

/-- Along an isomorphism, equality with a fixed composite is equality with its other factor. -/
private theorem split_eq_iff {C : Type*} [Category* C] {A B D : C} (i : A ≅ B)
    (f a : B ⟶ D) (b : A ⟶ D) (h : i.hom ≫ a = b) : i.hom ≫ f = b ↔ f = a := by
  rw [← h, cancel_epi]

set_option quotPrecheck false in
local notation "C₀" => TopologicalSheaf (ModuleCat.{0} k) (orthantSpace n)

/-- Band round trips through a comparison `e` correspond to source round trips. The band
functor, the composition isomorphism and the augmentations enter as variables typed like their
concrete counterparts, so kernel checking of this lemma never unfolds them. The source side is
stated with `sourceShift` and `sourceTransition` exactly as in `SourceInterleaving`, and `α₂`
has the type of the augmentation at the radius sum given by `add_nonneg`, as in `Witness`.
`hc` is the two-radius augmentation law and `h` the augmentation compatibility of `e`. -/
private theorem roundTrip_iff_abstract (r : ℝ≥0) (I : type_of% (inverseImage n k)) [I.Faithful]
    (T₁ : type_of% (T k V r)) (c : T₁ ⋙ T₁ ≅ T k V ((r : ℝ) + r)) (α₁ : T₁ ⟶ 𝟭 _)
    (α₂ : type_of% (aug k V (add_nonneg r.coe_nonneg r.coe_nonneg)))
    (hc : ∀ M, c.inv.app M ≫ T₁.map (α₁.app M) ≫ α₁.app M = α₂.app M)
    (e : I ⋙ T₁ ≅ sourceShift (ModuleCat.{0} k) r ⋙ I)
    (h : ∀ F, e.hom.app F ≫ I.map (sourceTransition r F) = α₁.app (I.obj F))
    {A B : C₀} (f : (sourceShift (ModuleCat.{0} k) r).obj A ⟶ B)
    (g : (sourceShift (ModuleCat.{0} k) r).obj B ⟶ A)
    (u : T₁.obj (I.obj A) ⟶ I.obj B) (v : T₁.obj (I.obj B) ⟶ I.obj A)
    (hu : e.hom.app A ≫ I.map f = u) (hv : e.hom.app B ≫ I.map g = v) :
    c.inv.app (I.obj A) ≫ T₁.map u ≫ v = α₂.app (I.obj A) ↔
      (sourceShift (ModuleCat.{0} k) r).map f ≫ g =
        (sourceShift (ModuleCat.{0} k) r).map (sourceTransition r A) ≫ sourceTransition r A := by
  subst hu
  subst hv
  exact (split_eq_iff (c.app (I.obj A)).symm _ _ _ (hc (I.obj A))).trans
    (transportArrow_roundTrip_iff I (sourceShift (ModuleCat.{0} k) r) T₁ e (sourceTransition r)
      α₁ h f g)

/-- Existence of source round trips is equivalent to existence of band round trips through the
comparison `e`. As in `roundTrip_iff_abstract`, every large construction is a variable, so
transport and recovery of arrows are checked without unfolding it. -/
private theorem exists_roundTrip_iff_abstract (r : ℝ≥0) (I : type_of% (inverseImage n k))
    [I.Full] [I.Faithful]
    (T₁ : type_of% (T k V r)) (c : T₁ ⋙ T₁ ≅ T k V ((r : ℝ) + r)) (α₁ : T₁ ⟶ 𝟭 _)
    (α₂ : type_of% (aug k V (add_nonneg r.coe_nonneg r.coe_nonneg)))
    (hc : ∀ M, c.inv.app M ≫ T₁.map (α₁.app M) ≫ α₁.app M = α₂.app M)
    (e : I ⋙ T₁ ≅ sourceShift (ModuleCat.{0} k) r ⋙ I)
    (h : ∀ F, e.hom.app F ≫ I.map (sourceTransition r F) = α₁.app (I.obj F)) (F G : C₀) :
    (∃ (a : (sourceShift (ModuleCat.{0} k) r).obj F ⟶ G)
        (b : (sourceShift (ModuleCat.{0} k) r).obj G ⟶ F),
        (sourceShift (ModuleCat.{0} k) r).map a ≫ b =
          (sourceShift (ModuleCat.{0} k) r).map (sourceTransition r F) ≫ sourceTransition r F ∧
        (sourceShift (ModuleCat.{0} k) r).map b ≫ a =
          (sourceShift (ModuleCat.{0} k) r).map (sourceTransition r G) ≫ sourceTransition r G) ↔
      ∃ (u : T₁.obj (I.obj F) ⟶ I.obj G) (v : T₁.obj (I.obj G) ⟶ I.obj F),
        c.inv.app (I.obj F) ≫ T₁.map u ≫ v = α₂.app (I.obj F) ∧
        c.inv.app (I.obj G) ≫ T₁.map v ≫ u = α₂.app (I.obj G) := by
  constructor
  · rintro ⟨a, b, h₁, h₂⟩
    exact ⟨_, _, (roundTrip_iff_abstract n k r I T₁ c α₁ α₂ hc e h a b _ _ rfl rfl).2 h₁,
      (roundTrip_iff_abstract n k r I T₁ c α₁ α₂ hc e h b a _ _ rfl rfl).2 h₂⟩
  · rintro ⟨u, v, h₁, h₂⟩
    obtain ⟨a, ha⟩ : ∃ a, e.hom.app F ≫ I.map a = u :=
      ⟨I.preimage (e.inv.app F ≫ u), by
        rw [I.map_preimage (e.inv.app F ≫ u), Iso.hom_inv_id_app_assoc]⟩
    obtain ⟨b, hb⟩ : ∃ b, e.hom.app G ≫ I.map b = v :=
      ⟨I.preimage (e.inv.app G ≫ v), by
        rw [I.map_preimage (e.inv.app G ≫ v), Iso.hom_inv_id_app_assoc]⟩
    exact ⟨a, b, (roundTrip_iff_abstract n k r I T₁ c α₁ α₂ hc e h a b u v ha hb).1 h₁,
      (roundTrip_iff_abstract n k r I T₁ c α₁ α₂ hc e h b a v u hb ha).1 h₂⟩

/-- A source interleaving is a pair of arrows satisfying its two equations. -/
private theorem nonempty_sourceInterleaving_iff_exists (r : ℝ≥0) (F G : C₀) :
    Nonempty (SourceInterleaving r F G) ↔
      ∃ (a : (sourceShift (ModuleCat.{0} k) r).obj F ⟶ G)
        (b : (sourceShift (ModuleCat.{0} k) r).obj G ⟶ F),
        (sourceShift (ModuleCat.{0} k) r).map a ≫ b =
          (sourceShift (ModuleCat.{0} k) r).map (sourceTransition r F) ≫ sourceTransition r F ∧
        (sourceShift (ModuleCat.{0} k) r).map b ≫ a =
          (sourceShift (ModuleCat.{0} k) r).map (sourceTransition r G) ≫ sourceTransition r G :=
  ⟨fun ⟨w⟩ => ⟨w.hom, w.inv, w.hom_inv, w.inv_hom⟩, fun ⟨a, b, h₁, h₂⟩ => ⟨⟨a, b, h₁, h₂⟩⟩⟩

/-- A band witness is a pair of arrows satisfying its two equations. -/
private theorem nonempty_witness_iff_exists (r : ℝ≥0)
    (X Y : Plus (TopologicalSheaf (ModuleCat.{0} k) (space V))) :
    Nonempty (Witness k V r.coe_nonneg X Y) ↔
      ∃ (u : (T k V r).obj X ⟶ Y) (v : (T k V r).obj Y ⟶ X),
        (TComp k V r.coe_nonneg r.coe_nonneg).inv.app X ≫ (T k V r).map u ≫ v =
            (aug k V (add_nonneg r.coe_nonneg r.coe_nonneg)).app X ∧
          (TComp k V r.coe_nonneg r.coe_nonneg).inv.app Y ≫ (T k V r).map v ≫ u =
            (aug k V (add_nonneg r.coe_nonneg r.coe_nonneg)).app Y := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.hom, w.inv, w.hom_inv, w.inv_hom⟩
  · rintro ⟨u, v, h₁, h₂⟩
    exact ⟨⟨u, v, h₁, h₂⟩⟩

/-- Fixed-radius source translations transport along a fully faithful comparison with the
closed band functor to fixed-radius band witnesses. `I` is bound at the declared type of
`inverseImage`, so that applying the lemma to `inverseImage n k` compares no differently spelled
Euclidean spaces during kernel checking. -/
private theorem source_iff_band_of_comparison (r : ℝ≥0)
    (I : type_of% (inverseImage n k)) [I.Full] [I.Faithful]
    (e : I ⋙ T k V r ≅ sourceShift (ModuleCat.{0} k) r ⋙ I)
    (h : ∀ F, e.hom.app F ≫ I.map (sourceTransition r F) = (aug k V r.coe_nonneg).app (I.obj F))
    (F G : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace n)) :
    Nonempty (SourceInterleaving r F G) ↔
      Nonempty (Witness k V r.coe_nonneg (I.obj F) (I.obj G)) :=
  (nonempty_sourceInterleaving_iff_exists n k r F G).trans
    ((exists_roundTrip_iff_abstract n k r I (T k V r) (TComp k V r.coe_nonneg r.coe_nonneg)
      (aug k V r.coe_nonneg) (aug k V (add_nonneg r.coe_nonneg r.coe_nonneg))
      (TComp_inv_app_aug k V r.coe_nonneg r.coe_nonneg) e h F G).trans
      (nonempty_witness_iff_exists n k r (I.obj F) (I.obj G)).symm)

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat DerivedCategory NormedBand OrthantSheaf TDA.Persistence Set
open scoped NNReal ENNReal

attribute [local instance] HasDerivedCategory.standard

variable (n : ℕ) (k : Type) [Field k]
local notation "V" => (Fin n → ℝ)
set_option quotPrecheck false in
local notation "PMod" => (PModule.{0,0,0} k (Fin n → ℝ))
set_option quotPrecheck false in
local notation "Q" => ((orthantBasis n).Q (ModuleCat.{0} k))
set_option quotPrecheck false in
local notation "B" => ((orthantBasis n).B (ModuleCat.{0} k))

private theorem source_iff_band_of_presentation
    (w : ∀ (M N : PMod) (r : ℝ≥0), Nonempty (SourceInterleaving r ((Q).obj M) ((Q).obj N)) ↔
      Nonempty (Witness k V r.coe_nonneg ((ofModule n k).obj M) ((ofModule n k).obj N)))
    {M N : PMod}
    {X Y : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))}
    (a : (ofModule n k).obj M ≅ X) (b : (ofModule n k).obj N ≅ Y) (r : ℝ≥0) :
    Nonempty (SourceInterleaving r ((Q).obj M) ((Q).obj N)) ↔
      Nonempty (Witness k V r.coe_nonneg X Y) :=
  (w M N r).trans (by
    constructor
    · rintro ⟨v⟩
      exact ⟨NormedBand.Witness.congr v a b⟩
    · rintro ⟨v⟩
      exact ⟨NormedBand.Witness.congr v a.symm b.symm⟩)

private theorem band_iff_localized_of_comparison
    (w : ∀ (M N : PMod) (r : ℝ≥0), Nonempty (SourceInterleaving r ((Q).obj M) ((Q).obj N)) ↔
      Nonempty (Witness k V r.coe_nonneg ((ofModule n k).obj M) ((ofModule n k).obj N)))
    {M N : PMod}
    {X Y : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))}
    (a : (ofModule n k).obj M ≅ X) (b : (ofModule n k).obj N ≅ Y) (r : ℝ≥0) :
    Nonempty (Witness k V r.coe_nonneg X Y) ↔
      Nonempty (CoordinateInterleaving r ((B).obj ((Q).obj M)) ((B).obj ((Q).obj N))) :=
  (source_iff_band_of_presentation n k w a b r).symm.trans
    (nonempty_sourceInterleaving_iff n k r _ _)

private theorem raw_iff_band_of_unitIso
    (w : ∀ (M N : PMod) (r : ℝ≥0), Nonempty (SourceInterleaving r ((Q).obj M) ((Q).obj N)) ↔
      Nonempty (Witness k V r.coe_nonneg ((ofModule n k).obj M) ((ofModule n k).obj N)))
    {M N : PMod}
    {X Y : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))}
    (a : (ofModule n k).obj M ≅ X) (b : (ofModule n k).obj N ≅ Y)
    [IsIso (((orthantBasis n).adjunction (ModuleCat.{0} k)).unit.app M)]
    [IsIso (((orthantBasis n).adjunction (ModuleCat.{0} k)).unit.app N)] (r : ℝ≥0) :
    Nonempty (CoordinateInterleaving r M N) ↔ Nonempty (Witness k V r.coe_nonneg X Y) := by
  let u := asIso (((orthantBasis n).adjunction (ModuleCat.{0} k)).unit.app M)
  let v := asIso (((orthantBasis n).adjunction (ModuleCat.{0} k)).unit.app N)
  rw [band_iff_localized_of_comparison n k w a b r]
  exact ⟨Nonempty.map (fun f => f.congr u v), Nonempty.map (fun f => f.congr u.symm v.symm)⟩

private theorem iInf_band_of_comparison
    (w : ∀ (M N : PMod) (r : ℝ≥0), Nonempty (SourceInterleaving r ((Q).obj M) ((Q).obj N)) ↔
      Nonempty (Witness k V r.coe_nonneg ((ofModule n k).obj M) ((ofModule n k).obj N)))
    {M N : PMod} {X Y : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))}
    (a : (ofModule n k).obj M ≅ X) (b : (ofModule n k).obj N ≅ Y) :
    (⨅ (r : ℝ≥0) (_ : Nonempty (Witness k V r.coe_nonneg X Y)), (r : ℝ≥0∞)) =
      coordinateInterleavingDistance M N := by
  rw [← iInf_sourceInterleaving_orthantQ M N]
  apply le_antisymm
  · exact le_iInf₂ fun r v => iInf₂_le r ((source_iff_band_of_presentation n k w a b r).mp v)
  · exact le_iInf₂ fun r v => iInf₂_le r ((source_iff_band_of_presentation n k w a b r).mpr v)

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat DerivedCategory NormedBand OrthantSheaf TDA.Persistence
open scoped NNReal ENNReal

attribute [local instance] HasDerivedCategory.standard

variable (n : ℕ) (k : Type) [Field k]
local notation "V" => (Fin n → ℝ)
local notation "E" => (TopCat.of (Fin n → ℝ))
set_option quotPrecheck false in
local notation "PMod" => (PModule.{0,0,0} k (Fin n → ℝ))
set_option quotPrecheck false in
local notation "Q" => ((orthantBasis n).Q (ModuleCat.{0} k))
set_option quotPrecheck false in
local notation "B" => ((orthantBasis n).B (ModuleCat.{0} k))

private theorem source_iff_band_image (M N : PMod) (r : ℝ≥0) :
    Nonempty (SourceInterleaving r ((Q).obj M) ((Q).obj N)) ↔ Nonempty (Witness k V r.coe_nonneg
      ((ofModule n k).obj M) ((ofModule n k).obj N)) := by
  let ff := fullyFaithfulInverseImage n k
  have := ff.full
  have := ff.faithful
  exact source_iff_band_of_comparison n k r (inverseImage n k) (bandSourceShiftIso n k r)
    (bandSourceShiftIso_aug n k r) ((Q).obj M) ((Q).obj N)

/-- For objects with proper image presentations the admissible finite band radii are exactly
the coordinate interleaving radii of their localized coordinate modules. Properness of the
presentations defines the image class; the proof uses only the isomorphisms. -/
theorem witness_iff_localized {M N : PMod} {X Y : Plus (TopologicalSheaf (ModuleCat.{0} k) (E))}
    (a : Presentation n k M X) (b : Presentation n k N Y) (r : ℝ≥0) :
    Nonempty (Witness k V r.coe_nonneg X Y) ↔
      Nonempty (CoordinateInterleaving r ((B).obj ((Q).obj M)) ((B).obj ((Q).obj N))) :=
  band_iff_localized_of_comparison n k (source_iff_band_image n k) a.iso b.iso r

/-- An invertible unit for each coordinate representative gives the fixed-radius comparison
directly on those representatives. Properness of the presentations defines the image class;
the proof uses only the isomorphisms. -/
theorem coordinate_iff_witness_of_unitIso {M N : PMod}
    {X Y : Plus (TopologicalSheaf (ModuleCat.{0} k) (E))}
    (a : Presentation n k M X) (b : Presentation n k N Y)
    [IsIso (((orthantBasis n).adjunction (ModuleCat.{0} k)).unit.app M)]
    [IsIso (((orthantBasis n).adjunction (ModuleCat.{0} k)).unit.app N)] (r : ℝ≥0) :
    Nonempty (CoordinateInterleaving r M N) ↔ Nonempty (Witness k V r.coe_nonneg X Y) :=
  raw_iff_band_of_unitIso n k (source_iff_band_image n k) a.iso b.iso r

/-- The extended infimum of Euclidean band radii equals the raw coordinate interleaving
distance of any two representatives with proper image presentations. An empty family of
witnesses (no admissible finite radius) gives `⊤`, the value of `iInf` over an empty index.
Properness of the presentations defines the image class; the proof uses only the
isomorphisms. -/
theorem iInf_witness_eq_coordinateInterleavingDistance {M N : PMod}
    {X Y : Plus (TopologicalSheaf (ModuleCat.{0} k) (E))}
    (a : Presentation n k M X) (b : Presentation n k N Y) :
    (⨅ (r : ℝ≥0) (_ : Nonempty (Witness k V r.coe_nonneg X Y)), (r : ℝ≥0∞)) =
      coordinateInterleavingDistance M N :=
  iInf_band_of_comparison n k (source_iff_band_image n k) a.iso b.iso

end TDA.Sheaf.EuclideanOrthantImage
