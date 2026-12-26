import TDA.Sheaf.AlternatingRecovery
import TDA.Sheaf.RationalPLCoordinates

/-!
# Computed restrictions on the stars of a projected PL height

Cohomology coordinates on rational windows identify the alternating matrix diagram with
sections of the cohomology sheaf of the scaled direct image.
-/

set_option autoImplicit false

open CategoryTheory DerivedCategory Opposite TopologicalSpace
open TDA.Simplicial TDA.Topology TDA.Persistence.Reduction.FiniteInput

namespace TDA.Sheaf.RationalPLBarcode

open RationalPLStars RationalPLNerve AlternatingDiagram RealStratification RealConstructible
open RationalPointProjection (Pt)
open BandConvolution (boundedDirectImageRealizationHeight
  hasConstructibleCohomology_realizationHeight isGE_isLE_directImage_realizationHeight
  isIso_realizationHeight_basicWindow_restrict)

variable {n : ℕ} (X : PL n) (v : Pt) {a : ℝ}

/-- The degree-`d` cohomology diagram on the open stars of a rational projection.
Each arrow restricts from the source window to the nested target window. -/
def stars (d : ℕ) : PathData (orient (cuts X v).length) :=
  let U := fun i => encode X v (win (cuts X v) i)
  { dim := fun i => (activeRepresentatives (U i) d 0).length
    mat := fun {i j} _ => (res (U j) (U i) d).getD 0 }

/-- The dimension at a star is the length of its active homology basis at grade zero. -/
theorem stars_dim (d : ℕ) (i : Fin (2 * (cuts X v).length + 1)) :
    (stars X v d).dim i =
      (activeRepresentatives (encode X v (win (cuts X v) i)) d 0).length := rfl

/-- The restriction algorithm succeeds on every arrow and returns its diagram matrix. -/
theorem stars_mat (d : ℕ) {i j : Fin (2 * (cuts X v).length + 1)}
    (e : Arrow (orient (cuts X v).length) i j) :
    res (encode X v (win (cuts X v) j)) (encode X v (win (cuts X v) i)) d =
      some ((stars X v d).mat e) := by
  dsimp only [stars]
  rw [nested_res X v 1 one_pos (win_le_win X v one_pos e) d]
  rfl

attribute [local irreducible] RationalPLNerve.encode RationalPLNerve.res activeRepresentatives
  RationalPLStars.win RationalPLStars.cuts RationalPLNerve.facets RationalPLStars.generators

private theorem heights_mem (ha : 0 < a) (i : Fin n) :
    hReal X v a i ∈ breakpoints (pReal X v a) := by
  rw [(cuts_ok X v ha).2]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

private noncomputable def transport (G : TopologicalSheaf (ModuleCat.{0} F) realLine) {U U' : Opens realLine}
    (e : U = U') : G.presheaf.obj (op U) ≅ G.presheaf.obj (op U') :=
  G.presheaf.mapIso (eqToIso e).op.symm

private theorem transport_restrict (G : TopologicalSheaf (ModuleCat.{0} F) realLine)
    {U W U' W' : Opens realLine} (eU : U = U') (eW : W = W') (i : W ≤ U) (i' : W' ≤ U') :
    G.presheaf.map (homOfLE i).op ≫ (transport G eW).hom =
      (transport G eU).hom ≫ G.presheaf.map (homOfLE i').op := by
  subst U' W'
  simp [transport]

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) realLine)]
  [HasDerivedCategory.{1} (ModuleCat.{0} F)]

private theorem model_of_windows {m : ℕ} {p : Fin m → ℝ} (hp : StrictMono p)
    (P : Plus (TopologicalSheaf (ModuleCat.{0} F) realLine)) (d : ℤ)
    (E : basicWindowSections F (breakpoints p) P ⋙ Plus.homologyFunctor _ d ≅
      (basicIncl (breakpoints p)).op ⋙ ((Plus.homologyFunctor _ d).obj P).presheaf)
    (M : Diagram F (orient m)) (U : Fin (2 * m + 1) → Opens realLine)
    (hu : ∀ i, U i = star p i)
    (le : ∀ {i j}, Arrow (orient m) i j → U j ≤ U i)
    (c : ∀ i, (Plus.homologyFunctor _ d).obj ((derivedSections F (U i)).obj P) ≅
      M.obj (vtx (orient m) i))
    (hc : ∀ {i j} (e : Arrow (orient m) i j),
      (Plus.homologyFunctor _ d).map ((derivedSectionsRestr F (le e)).app P) ≫ (c j).hom =
        (c i).hom ≫ M.map (gen e)) :
    Nonempty ((TopologicalSheaf.asSource (sections F p)).obj
      ((Plus.homologyFunctor _ d).obj P) ≅ M) := by
  let G := (Plus.homologyFunctor _ d).obj P
  let H := Plus.homologyFunctor (ModuleCat.{0} F) d
  let A (i : Fin (2 * m + 1)) : BasicCat (breakpoints p) :=
    ⟨U i, by rw [hu i]; exact isBasicOpen_star hp i⟩
  let t (i) := transport G (hu i).symm
  let b (i) := (E.app (op (A i))).symm
  refine ⟨AlternatingDiagram.isoMk (F := (TopologicalSheaf.asSource (sections F p)).obj G) (G := M)
    (fun i => t i ≪≫ b i ≪≫ c i) ?_⟩
  intro i j e
  let f : A j ⟶ A i := InducedCategory.homMk (homOfLE (le e))
  have ht := transport_restrict G (hu i).symm (hu j).symm (star_le_star_of_arrow p e) (le e)
  have hb : G.presheaf.map (homOfLE (le e)).op ≫ (b j).hom =
      (b i).hom ≫ H.map ((derivedSectionsRestr F (le e)).app P) := E.inv.naturality f.op
  have hw := ((CommSq.mk ht).vert_comp
    ((CommSq.mk hb).vert_comp (CommSq.mk (hc e)))).w
  exact (eq_whisker (sections_map_gen F p G e) (t j ≪≫ b j ≪≫ c j).hom).trans hw

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (TopCat.of (Realization (K X))))]

private theorem coord_getD (ha : 0 < a) {W U : Win} (i : Ω a W ≤ Ω a U) (d : ℕ) :
    (Plus.homologyFunctor (ModuleCat.{0} F) d).map
        ((derivedSectionsRestr F i).app (imagePlus F X v a)) ≫ (coord X v a ha W d).hom =
      (coord X v a ha U d).hom ≫
        ModuleCat.ofHom ((res (encode X v W) (encode X v U) d).getD 0).mulVecLin := by
  have h := nested_res X v a ha i d
  rw [h, Option.getD_some]
  exact coords_res X v a ha i d h

private noncomputable def starCoord (ha : 0 < a) (d : ℕ)
    (i : Fin (2 * (cuts X v).length + 1)) :
    (Plus.homologyFunctor (ModuleCat.{0} F) d).obj
      ((derivedSections F (Ω a (win (cuts X v) i))).obj (imagePlus F X v a)) ≅
      (stars X v d).model.obj (vtx (orient (cuts X v).length) i) :=
  coord X v a ha (win (cuts X v) i) d

private theorem starCoord_res (ha : 0 < a) (d : ℕ)
    {i j : Fin (2 * (cuts X v).length + 1)} (e : Arrow (orient (cuts X v).length) i j) :
    (Plus.homologyFunctor (ModuleCat.{0} F) d).map
        ((derivedSectionsRestr F (win_le_win X v ha e)).app (imagePlus F X v a)) ≫
      (starCoord X v ha d j).hom =
      (starCoord X v ha d i).hom ≫ (stars X v d).model.map (gen e) := by
  have hm : (stars X v d).model.map (gen e) =
      ModuleCat.ofHom ((stars X v d).mat e).mulVecLin :=
    ModuleCat.hom_ext ((stars X v d).model_map_gen e)
  rw [hm]
  exact coord_getD X v ha (win_le_win X v ha e) d

private theorem basic_comparison (ha : 0 < a) (d : ℕ) :
    Nonempty (basicWindowSections F (breakpoints (pReal X v a)) (imagePlus F X v a) ⋙
      Plus.homologyFunctor _ d ≅ (basicIncl (breakpoints (pReal X v a))).op ⋙
        ((Plus.homologyFunctor _ d).obj (imagePlus F X v a)).presheaf) := by
  let p := pReal X v a
  let P := imagePlus F X v a
  let H := Plus.homologyFunctor (ModuleCat.{0} F) (d : ℤ)
  have hr {U W : BasicCat (breakpoints p)} (f : U ⟶ W)
      (he : (U.1 : Set ℝ) ∩ breakpoints p = (W.1 : Set ℝ) ∩ breakpoints p) :
      IsIso (H.map ((derivedSectionsRestr F f.hom.le).app P)) := by
    have := isIso_realizationHeight_basicWindow_restrict F f.hom.le (K X) (hReal X v a)
      (heights_mem X v ha) U.2 W.2 he
    exact Functor.map_isIso _ _
  exact nonempty_basicWindowCohomologyIso F (breakpoints p) P d @hr

private theorem sections_model (ha : 0 < a) (d : ℕ) :
    Nonempty ((TopologicalSheaf.asSource (sections F (pReal X v a))).obj
      ((Plus.homologyFunctor _ d).obj (imagePlus F X v a)) ≅ (stars X v d).model) := by
  obtain ⟨E⟩ := basic_comparison X v ha d
  exact model_of_windows (cuts_ok X v ha).1 (imagePlus F X v a) d E (stars X v d).model
    (fun i => Ω a (win (cuts X v) i)) (win_ok X v ha) (win_le_win X v ha)
    (starCoord X v ha d) (starCoord_res X v ha d)

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) pt)]
  [∀ l r : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (TopCat.of (Set.Icc l r)))]

/-- The projected direct image is constructible on the computed grid at every positive scale. -/
theorem gridConstructible (ha : 0 < a) :
    HasConstructibleCohomology F (pReal X v a)
      (boundedDirectImageRealizationHeight F (K X) (hReal X v a)).obj :=
  hasConstructibleCohomology_realizationHeight F (K X) _ _ (heights_mem X v ha)

omit [HasDerivedCategory.{1} (ModuleCat.{0} F)] in
/-- The facet cover bounds the cohomology degrees, with upper bound −1 for the empty cover. -/
theorem facetAmplitude (a : ℝ) :
    (boundedDirectImageRealizationHeight F (K X) (hReal X v a)).obj.IsGE 0 ∧
    (boundedDirectImageRealizationHeight F (K X) (hReal X v a)).obj.IsLE
      ((facets X).length - 1 : ℤ) := by
  have h := isGE_isLE_directImage_realizationHeight F (K X) (hReal X v a)
    (facets X).toFinset (fun A hA => ((mem_facets X A).1 (List.mem_toFinset.1 hA)).1) (by
      intro x
      obtain ⟨i, hi, hx⟩ := facet_cover X x
      exact ⟨τ X i, List.mem_toFinset.2 (τ_mem_facets X i hi), hx⟩)
  rw [List.toFinset_card_of_nodup (facets_nodup X)] at h
  exact ⟨(Plus.isGE_ι_obj_iff _ _).2 h.1, (Plus.isLE_ι_obj_iff _ _).2 h.2⟩

/-- Recovery from the restriction matrices gives the index barcode of the actual direct
image of the scaled height in every natural degree. -/
theorem stars_ok (ha : 0 < a) (d : ℕ) :
    (Recovery.recover (stars X v d) : Multiset _) =
      gradedBarcode F (cuts_ok X v ha).1
        (boundedDirectImageRealizationHeight F (K X) (hReal X v a)).obj
        (gridConstructible X v ha) d := by
  obtain ⟨e⟩ := sections_model X v ha d
  rw [Recovery.recover_ok]
  exact (gradedBarcode_eq_of_iso_barcodeDiagram F (cuts_ok X v ha).1
    (gridConstructible X v ha) (i := d) (e ≪≫ barcodeIso _)).symm

end TDA.Sheaf.RationalPLBarcode
