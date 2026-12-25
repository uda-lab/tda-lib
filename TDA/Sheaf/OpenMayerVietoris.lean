import Mathlib.Topology.Sheaves.MayerVietoris
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TDA.Sheaf.OpenDerivedSections

/-!
# Mayer–Vietoris for derived sections on two opens

The order of the opens fixes the difference of restrictions on the intersection.
Sections on the union map to the two pieces by the pair of restrictions.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory DerivedCategory Limits TopologicalSpace HomologicalComplex

namespace TDA.Sheaf

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private abbrev kernelSequence (s : Square C) : ShortComplex C := s.commSq.shortComplex'

private theorem kernelSequence_shortExact (s : Square C) (h : s.IsPullback) [Epi s.f₂₄] :
    (kernelSequence s).ShortExact := by
  have h₁ := (kernelSequence s).exact_and_mono_f_iff_f_is_kernel.2 ⟨h.isLimitKernelFork⟩
  have hg : Epi (biprod.desc s.f₂₄ (-s.f₃₄)) :=
    epi_of_epi_fac (h := s.f₂₄) (biprod.inl_desc s.f₂₄ (-s.f₃₄))
  exact ShortComplex.ShortExact.mk' h₁.1 h₁.2 hg

private def kernelSequenceMapIso (s : Square C) (F : C ⥤ D) [F.Additive] :
    (kernelSequence s).map F ≅ kernelSequence (s.map F) :=
  haveI := preservesBinaryBiproducts_of_preservesBiproducts F
  ShortComplex.isoMk (Iso.refl _) (F.mapBiprod s.X₂ s.X₃) (Iso.refl _)
    (by
      change 𝟙 _ ≫ biprod.lift (F.map s.f₁₂) (F.map s.f₁₃) = _
      rw [Category.id_comp]
      exact (biprod.map_lift_mapBiprod F _ _ s.f₁₂ s.f₁₃).symm)
    (by
      change _ ≫ biprod.desc (F.map s.f₂₄) (- F.map s.f₃₄) = _ ≫ 𝟙 _
      rw [Category.comp_id, ← F.map_neg]
      exact biprod.mapBiprod_hom_desc F _ _ _ _)

private def kernelSequenceMap {s t : Square C} (φ : s ⟶ t) :
    kernelSequence s ⟶ kernelSequence t :=
  ShortComplex.homMk φ.τ₁ (biprod.map φ.τ₂ φ.τ₃) φ.τ₄
    (by apply biprod.hom_ext <;> simp [kernelSequence])
    (by apply biprod.hom_ext' <;> simp [kernelSequence])

variable (k : Type) [Ring k] {X : TopCat.{0}}
set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
set_option quotPrecheck false in
local notation "Sh" => TopologicalSheaf (ModuleCat.{0} k) X

variable {ι : Type*} {c : ComplexShape ι} (U V : Opens X)

private abbrev termRestr {U V : Opens X} (h : V ≤ U) (K : HomologicalComplex Sh c) :=
  ((openSectionsRestr k h).mapHomologicalComplex c).app K

private def sectionsSquare (K : HomologicalComplex Sh c) :
    Square (HomologicalComplex Mod c) where
  f₁₂ := termRestr k (le_sup_left : U ≤ U ⊔ V) K
  f₁₃ := termRestr k (le_sup_right : V ≤ U ⊔ V) K
  f₂₄ := termRestr k (inf_le_left : U ⊓ V ≤ U) K
  f₃₄ := termRestr k (inf_le_right : U ⊓ V ≤ V) K
  fac := by
    ext i : 1
    change (K.X i).obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op ≫
        (K.X i).obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op =
      (K.X i).obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op ≫
        (K.X i).obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- Sections of a complex on the union, the biproduct of the sections on each open,
and the sections on the intersection. The second arrow is left restriction minus right
restriction. -/
def openMVSequence (K : HomologicalComplex Sh c) : ShortComplex (HomologicalComplex Mod c) :=
  kernelSequence (sectionsSquare k U V K)

/-- Termwise flasqueness gives the short exact sequence of sections on two opens. -/
theorem openMVSequence_shortExact (K : HomologicalComplex Sh c)
    [∀ i, TopCat.Sheaf.IsFlasque (K.X i)] : (openMVSequence k U V K).ShortExact := by
  apply (shortExact_iff_degreewise_shortExact _).2
  intro i
  let s := (sectionsSquare k U V K).map (eval Mod c i)
  have h : s.IsPullback := (Opens.mayerVietorisSquare U V).sheafCondition_of_sheaf (K.X i)
  have : Epi s.f₂₄ := inferInstanceAs (Epi ((K.X i).obj.map
    (homOfLE (inf_le_left : U ⊓ V ≤ U)).op))
  exact ShortComplex.shortExact_of_iso (kernelSequenceMapIso _ _).symm
    (kernelSequence_shortExact s h)

private abbrev sectionsMap {K L : HomologicalComplex Sh c} (a : K ⟶ L) (W : Opens X) :=
  ((openSections k W).mapHomologicalComplex c).map a

private theorem termRestr_naturality {A B : Opens X} (h : B ≤ A) {K L : HomologicalComplex Sh c}
    (a : K ⟶ L) :
    termRestr k h K ≫ sectionsMap k a B = sectionsMap k a A ≫ termRestr k h L :=
  (((openSectionsRestr k h).mapHomologicalComplex c).naturality a).symm

private def sectionsSquareMap {K L : HomologicalComplex Sh c} (a : K ⟶ L) :
    sectionsSquare k U V K ⟶ sectionsSquare k U V L where
  τ₁ := sectionsMap k a (U ⊔ V)
  τ₂ := sectionsMap k a U
  τ₃ := sectionsMap k a V
  τ₄ := sectionsMap k a (U ⊓ V)
  comm₁₂ := termRestr_naturality k le_sup_left a
  comm₁₃ := termRestr_naturality k le_sup_right a
  comm₂₄ := termRestr_naturality k inf_le_left a
  comm₃₄ := termRestr_naturality k inf_le_right a

private theorem termRestr_comp {A B W : Opens X} (h : B ≤ A) (h' : W ≤ B)
    (K : HomologicalComplex Sh c) :
    termRestr k h K ≫ termRestr k h' K = termRestr k (h'.trans h) K := by
  ext i : 1
  exact ((K.X i).obj.map_comp (homOfLE h).op (homOfLE h').op).symm

private def swapSequenceMap (K : HomologicalComplex Sh c) :
    openMVSequence k U V K ⟶ openMVSequence k V U K := by
  refine ShortComplex.homMk (termRestr k (le_of_eq (sup_comm V U)) K)
    (biprod.braiding _ _).hom (-termRestr k (le_of_eq (inf_comm V U)) K) ?_ ?_
  · change _ ≫ biprod.lift _ _ = biprod.lift _ _ ≫ _
    apply biprod.hom_ext <;>
      simp [sectionsSquare, biprod.braiding, termRestr_comp]
  · change _ ≫ biprod.desc _ (-_) = biprod.desc _ (-_) ≫ (-_)
    rw [← biprod.braiding'_eq_braiding]
    apply biprod.hom_ext' <;>
      simp [sectionsSquare, biprod.braiding', termRestr_comp]

private theorem modelBoundary_naturality {K L : HomologicalComplex Sh c}
    [∀ i, TopCat.Sheaf.IsFlasque (K.X i)] [∀ i, TopCat.Sheaf.IsFlasque (L.X i)]
    (a : K ⟶ L) (i j : ι) (hij : c.Rel i j) :
    (openMVSequence_shortExact k U V K).δ i j hij ≫ homologyMap (sectionsMap k a (U ⊔ V)) j =
      homologyMap (sectionsMap k a (U ⊓ V)) i ≫ (openMVSequence_shortExact k U V L).δ i j hij :=
  HomologySequence.δ_naturality (kernelSequenceMap (sectionsSquareMap k U V a))
    (openMVSequence_shortExact k U V K) (openMVSequence_shortExact k U V L) i j hij

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (ModuleCat.{0} k)]

/-- Cohomology in degree `i` of derived sections over `U`. -/
abbrev openCohomology (U : Opens X) (i : ℤ) : Plus Sh ⥤ Mod :=
  derivedSections k U ⋙ Plus.homologyFunctor Mod i

/-- The canonical comparison from cohomology of termwise sections to derived-section
cohomology. It is invertible on termwise flasque complexes. -/
def openCohomologyComparison (W : Opens X) (K : CochainComplex.Plus Sh) (i : ℤ) :
    ((openSections k W).mapCochainComplexPlus.obj K).obj.homology i ⟶
      (openCohomology k W i).obj (Plus.Q.obj K) :=
  (DerivedCategory.homologyFunctorFactors Mod i).inv.app _ ≫
    (Plus.homologyFunctor Mod i).map ((openSections k W).rightDerivedFunctorPlusUnit.app K)

/-- Termwise sections compute derived-section cohomology on a flasque model. -/
instance isIso_openCohomologyComparison (W : Opens X) (K : CochainComplex.Plus Sh)
    [∀ i, TopCat.Sheaf.IsFlasque (K.obj.X i)] (i : ℤ) :
    IsIso (openCohomologyComparison k W K i) := by
  have := isIso_derivedSections_comparison_of_isFlasque k W K
  exact ((DerivedCategory.homologyFunctorFactors Mod i).symm.app _ ≪≫
    (Plus.homologyFunctor Mod i).mapIso
      (asIso ((openSections k W).rightDerivedFunctorPlusUnit.app K))).isIso_hom

private theorem comparison_naturality (W : Opens X) {K L : CochainComplex.Plus Sh} (a : K ⟶ L)
    (i : ℤ) :
    homologyMap (sectionsMap k a.hom W) i ≫ openCohomologyComparison k W L i =
      openCohomologyComparison k W K i ≫ (openCohomology k W i).map (Plus.Q.map a) := by
  have s₁ := CommSq.mk ((DerivedCategory.homologyFunctorFactors Mod i).inv.naturality
    (sectionsMap k a.hom W))
  have s₂ := (Plus.homologyFunctor Mod i).map_commSq
    (CommSq.mk ((openSections k W).rightDerivedFunctorPlusUnit.naturality a))
  exact (s₁.vert_comp s₂).w

private theorem comparison_restrict {A B : Opens X} (h : B ≤ A)
    (K : CochainComplex.Plus Sh) (i : ℤ) :
    homologyMap (termRestr k h K.obj) i ≫ openCohomologyComparison k B K i =
      openCohomologyComparison k A K i ≫
        (Plus.homologyFunctor Mod i).map ((derivedSectionsRestr k h).app (Plus.Q.obj K)) := by
  have s₁ := CommSq.mk ((DerivedCategory.homologyFunctorFactors Mod i).inv.naturality
    (termRestr k h K.obj))
  have s₂ := (Plus.homologyFunctor Mod i).map_commSq
    (CommSq.mk (derivedSectionsRestr_fac_app k h K).symm)
  exact (s₁.vert_comp s₂).w

private structure InjectiveModel (F : Plus Sh) where
  complex : CochainComplex.Plus (InjectiveObject Sh)
  iso : Plus.Q.obj ((InjectiveObject.ι Sh).mapCochainComplexPlus.obj complex) ≅ F

private def model (F : Plus Sh) : InjectiveModel k F := Classical.choice (by
  obtain ⟨i, hi⟩ := F.property
  have : F.IsGE i := (F.isGE_ι_obj_iff i).1 hi
  obtain ⟨L, _, ⟨e⟩⟩ := Plus.exists_injective_nonempty_iso F i
  exact ⟨⟨L, e⟩⟩)

private abbrev modelComplex (F : Plus Sh) : CochainComplex.Plus Sh :=
  (InjectiveObject.ι Sh).mapCochainComplexPlus.obj (model k F).complex

private instance (F : Plus Sh) (i : ℤ) : TopCat.Sheaf.IsFlasque ((modelComplex k F).obj.X i) :=
  have : Injective ((modelComplex k F).obj.X i) := ((model k F).complex.obj.X i).property
  isFlasque_of_injective k ((modelComplex k F).obj.X i).toMathlib

omit [HasDerivedCategory (ModuleCat.{0} k)] in
private theorem exists_model_lift (K : CochainComplex.Plus Sh) (F : Plus Sh)
    (a : Plus.Q.obj K ⟶ Plus.Q.obj (modelComplex k F)) :
    ∃ f : K ⟶ modelComplex k F, Plus.Q.map f = a := by
  let e := Plus.quotientCompQhIso Sh
  let q := HomotopyCategory.Plus.quotient Sh
  obtain ⟨b, hb⟩ := (Plus.Qh_map_bijective_of_isKInjective (q.obj K)
    (q.obj (modelComplex k F)) (inferInstanceAs
      (CochainComplex.IsKInjective (((InjectiveObject.ι Sh).mapHomologicalComplex (.up ℤ)).obj
        (model k F).complex.obj)))).surjective
    ((e.app K).hom ≫ a ≫ (e.app _).inv)
  obtain ⟨f, rfl⟩ := q.map_surjective b
  refine ⟨f, ?_⟩
  have h := e.hom.naturality f
  change Plus.Qh.map (q.map f) ≫ (e.app _).hom = (e.app _).hom ≫ Plus.Q.map f at h
  simp only [hb, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact ((cancel_epi _).1 h).symm

private def modelIso (W : Opens X) (F : Plus Sh) (i : ℤ) :
    ((openSections k W).mapCochainComplexPlus.obj (modelComplex k F)).obj.homology i ≅
      (openCohomology k W i).obj F :=
  asIso (openCohomologyComparison k W _ i) ≪≫ (openCohomology k W i).mapIso (model k F).iso

/-- The Mayer–Vietoris boundary from degree `i` on the intersection to degree `i + 1`
on the union, for the difference convention `res_U − res_V`. -/
def openMVδ (F : Plus Sh) (i : ℤ) :
    (openCohomology k (U ⊓ V) i).obj F ⟶ (openCohomology k (U ⊔ V) (i + 1)).obj F :=
  (modelIso k (U ⊓ V) F i).inv ≫
    (openMVSequence_shortExact k U V (modelComplex k F).obj).δ i (i + 1) rfl ≫
    (modelIso k (U ⊔ V) F (i + 1)).hom

private theorem comparison_lift (W : Opens X) {K : CochainComplex.Plus Sh} {F : Plus Sh}
    (f : K ⟶ modelComplex k F) (a : Plus.Q.obj K ⟶ F) (hf : Plus.Q.map f ≫ (model k F).iso.hom = a)
    (i : ℤ) :
    homologyMap (sectionsMap k f.hom W) i ≫ (modelIso k W F i).hom =
      openCohomologyComparison k W K i ≫ (openCohomology k W i).map a := by
  dsimp only [modelIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  rw [← Category.assoc, comparison_naturality, Category.assoc, ← Functor.map_comp, hf]

private theorem boundary_fac {K : CochainComplex.Plus Sh} [∀ i, TopCat.Sheaf.IsFlasque (K.obj.X i)]
    {F : Plus Sh} (a : Plus.Q.obj K ⟶ F) (i : ℤ) :
    (openCohomologyComparison k (U ⊓ V) K i ≫ (openCohomology k (U ⊓ V) i).map a) ≫
        openMVδ k U V F i =
      (openMVSequence_shortExact k U V K.obj).δ i (i + 1) rfl ≫
        openCohomologyComparison k (U ⊔ V) K (i + 1) ≫
        (openCohomology k (U ⊔ V) (i + 1)).map a := by
  obtain ⟨f, h⟩ := exists_model_lift k K F (a ≫ (model k F).iso.inv)
  have hf : Plus.Q.map f ≫ (model k F).iso.hom = a := by simp [h]
  rw [← comparison_lift k (U ⊓ V) f a hf i, ← comparison_lift k (U ⊔ V) f a hf (i + 1), openMVδ,
    Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← modelBoundary_naturality,
    Category.assoc]

/-- On any termwise flasque model the connecting map is Mathlib's boundary of the
short exact sequence of section complexes. -/
@[reassoc]
theorem openMVδ_fac (K : CochainComplex.Plus Sh) [∀ i, TopCat.Sheaf.IsFlasque (K.obj.X i)]
    (i : ℤ) :
    openCohomologyComparison k (U ⊓ V) K i ≫ openMVδ k U V (Plus.Q.obj K) i =
      (openMVSequence_shortExact k U V K.obj).δ i (i + 1) rfl ≫
        openCohomologyComparison k (U ⊔ V) K (i + 1) := by
  simpa using boundary_fac k U V (K := K) (𝟙 _) i

/-- The boundary commutes with morphisms of bounded below derived sheaves. -/
@[reassoc]
theorem openMVδ_naturality {F G : Plus Sh} (a : F ⟶ G) (i : ℤ) :
    (openCohomology k (U ⊓ V) i).map a ≫ openMVδ k U V G i =
      openMVδ k U V F i ≫ (openCohomology k (U ⊔ V) (i + 1)).map a := by
  apply (cancel_epi (modelIso k (U ⊓ V) F i).hom).1
  have h := boundary_fac k U V ((model k F).iso.hom ≫ a) i
  conv_rhs => rw [← Category.assoc, openMVδ, Iso.hom_inv_id_assoc]
  simpa only [Functor.map_comp, Category.assoc, modelIso, Iso.trans_hom, asIso_hom,
    Functor.mapIso_hom] using h

/-- Restriction on open-window cohomology induced by derived restriction. -/
abbrev openCohomologyRestr {A B : Opens X} (h : B ≤ A) (F : Plus Sh) (i : ℤ) :
    (openCohomology k A i).obj F ⟶ (openCohomology k B i).obj F :=
  (Plus.homologyFunctor Mod i).map ((derivedSectionsRestr k h).app F)

/-- The pair of restrictions from the union to its two pieces. -/
def openMVPair (F : Plus Sh) (i : ℤ) :
    (openCohomology k (U ⊔ V) i).obj F ⟶
      (openCohomology k U i).obj F ⊞ (openCohomology k V i).obj F :=
  biprod.lift (openCohomologyRestr k le_sup_left F i) (openCohomologyRestr k le_sup_right F i)

/-- Left restriction minus right restriction from the two pieces to their intersection. -/
def openMVDifference (F : Plus Sh) (i : ℤ) :
    (openCohomology k U i).obj F ⊞ (openCohomology k V i).obj F ⟶
      (openCohomology k (U ⊓ V) i).obj F :=
  biprod.desc (openCohomologyRestr k inf_le_left F i) (-openCohomologyRestr k inf_le_right F i)

private theorem modelIso_restrict {A B : Opens X} (h : B ≤ A) (F : Plus Sh) (i : ℤ) :
    homologyMap (termRestr k h (modelComplex k F).obj) i ≫ (modelIso k B F i).hom =
      (modelIso k A F i).hom ≫ openCohomologyRestr k h F i := by
  have s := (Plus.homologyFunctor Mod i).map_commSq
    (CommSq.mk ((derivedSectionsRestr k h).naturality (model k F).iso.hom).symm)
  exact ((CommSq.mk (comparison_restrict k h (modelComplex k F) i)).vert_comp s).w

private def piecesIso (F : Plus Sh) (i : ℤ) :
    (openMVSequence k U V (modelComplex k F).obj).X₂.homology i ≅
      (openCohomology k U i).obj F ⊞ (openCohomology k V i).obj F :=
  haveI := preservesBinaryBiproducts_of_preservesBiproducts
    (HomologicalComplex.homologyFunctor Mod (.up ℤ) i)
  (HomologicalComplex.homologyFunctor Mod (.up ℤ) i).mapBiprod _ _ ≪≫
    biprod.mapIso (modelIso k U F i) (modelIso k V F i)

private theorem pair_fac (F : Plus Sh) (i : ℤ) :
    homologyMap (openMVSequence k U V (modelComplex k F).obj).f i ≫ (piecesIso k U V F i).hom =
      (modelIso k (U ⊔ V) F i).hom ≫ openMVPair k U V F i := by
  let H := HomologicalComplex.homologyFunctor Mod (.up ℤ) i
  have := preservesBinaryBiproducts_of_preservesBiproducts H
  change H.map (biprod.lift _ _) ≫ (H.mapBiprod _ _ ≪≫ _).hom = _
  rw [Iso.trans_hom, ← Category.assoc, biprod.map_lift_mapBiprod]
  apply biprod.hom_ext <;> simp [openMVPair, H]
  · exact modelIso_restrict k le_sup_left F i
  · exact modelIso_restrict k le_sup_right F i

private theorem difference_fac (F : Plus Sh) (i : ℤ) :
    homologyMap (openMVSequence k U V (modelComplex k F).obj).g i ≫
      (modelIso k (U ⊓ V) F i).hom = (piecesIso k U V F i).hom ≫ openMVDifference k U V F i := by
  let H := HomologicalComplex.homologyFunctor Mod (.up ℤ) i
  have := preservesBinaryBiproducts_of_preservesBiproducts H
  change H.map (biprod.desc _ (-_)) ≫ _ = (H.mapBiprod _ _ ≪≫ _).hom ≫ _
  rw [← biprod.mapBiprod_hom_desc, Iso.trans_hom, Category.assoc, Category.assoc]
  congr 1
  apply biprod.hom_ext' <;> simp [openMVDifference, H]
  · exact modelIso_restrict k inf_le_left F i
  · exact modelIso_restrict k inf_le_right F i

/-- The six consecutive terms in degrees `i` and `i + 1` are exact at both biproducts,
at the intersection in degree `i`, and at the union in degree `i + 1`. -/
theorem openMV_exact (F : Plus Sh) (i : ℤ) :
    (ComposableArrows.mk₅ (openMVPair k U V F i) (openMVDifference k U V F i)
      (openMVδ k U V F i) (openMVPair k U V F (i + 1)) (openMVDifference k U V F (i + 1))).Exact :=
  ComposableArrows.exact_of_iso
    (ComposableArrows.isoMk₅ (modelIso k (U ⊔ V) F i) (piecesIso k U V F i)
      (modelIso k (U ⊓ V) F i) (modelIso k (U ⊔ V) F (i + 1)) (piecesIso k U V F (i + 1))
      (modelIso k (U ⊓ V) F (i + 1)) (pair_fac k U V F i) (difference_fac k U V F i)
      (by change _ = (modelIso k (U ⊓ V) F i).hom ≫ openMVδ k U V F i
          rw [openMVδ, Iso.hom_inv_id_assoc]
          rfl)
      (pair_fac k U V F (i + 1)) (difference_fac k U V F (i + 1)))
    (HomologySequence.composableArrows₅_exact
      (openMVSequence_shortExact k U V (modelComplex k F).obj) i (i + 1) rfl)

/-- Exchanging the opens negates the connecting map after the canonical restrictions
identifying the intersection and the union. -/
@[reassoc]
theorem openMVδ_swap (F : Plus Sh) (i : ℤ) :
    openCohomologyRestr k (le_of_eq (inf_comm V U)) F i ≫ openMVδ k V U F i =
      -(openMVδ k U V F i ≫ openCohomologyRestr k (le_of_eq (sup_comm V U)) F (i + 1)) := by
  let K := (modelComplex k F).obj
  let a := swapSequenceMap k U V K
  let H := HomologicalComplex.homologyFunctor Mod (.up ℤ) i
  have h := HomologySequence.δ_naturality a (openMVSequence_shortExact k U V K)
    (openMVSequence_shortExact k V U K) i (i + 1) rfl
  change _ ≫ homologyMap (termRestr k (le_of_eq (sup_comm V U)) K) _ =
    H.map (-termRestr k (le_of_eq (inf_comm V U)) K) ≫ _ at h
  rw [H.map_neg, Preadditive.neg_comp] at h
  apply (cancel_epi (modelIso k (U ⊓ V) F i).hom).1
  rw [Preadditive.comp_neg, ← Category.assoc, ← modelIso_restrict,
    openMVδ, Category.assoc, Iso.hom_inv_id_assoc, openMVδ,
    ← Category.assoc (modelIso k (U ⊓ V) F i).hom, Iso.hom_inv_id_assoc,
    Category.assoc, ← modelIso_restrict, ← Category.assoc, ← Category.assoc, h,
    Preadditive.neg_comp, neg_neg]
  rfl

end TDA.Sheaf
