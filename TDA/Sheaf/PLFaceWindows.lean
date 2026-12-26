import TDA.Sheaf.OpenDerivedSections
import TDA.Sheaf.PLFaceDirectImage
import TDA.Sheaf.RealIntervalRecognition

/-!
# Sections of a closed face on open windows

The height range of a face has endpoints among its vertex heights. Its intersection with
an order-connected open window controls the derived sections of the face direct image.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace Set Topology
open TDA.Simplicial TDA.Topology TDA.Sheaf.RealStratification

namespace TDA.Sheaf.BandConvolution

variable {V : Type} [Fintype V] {K : PreAbstractSimplicialComplex V} {A : Finset V}

/-- Each vertex height on a face is attained on the closed face. -/
theorem height_mem_range_closedFaceHeight (hA : A ∈ K) (h : V → ℝ) {v : V} (hv : v ∈ A) :
    h v ∈ range (closedFaceHeight K A h) := by
  classical
  let x := SubdivisionRealization.vertexPoint K v
    ((K.isRelLowerSet_faces hA).2 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))
  have hx : x ∈ closedFace K A := by
    change (Convexity.StdSimplex.single v : Convexity.StdSimplex ℝ V).weights.support ⊆ A
    simpa using Finset.singleton_subset_iff.mpr hv
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [closedFaceHeight_apply]
  simp [x, SubdivisionRealization.vertexPoint, Convexity.StdSimplex.weights_single,
    Finsupp.single_apply]

/-- The minimum and maximum heights of vertices of a face are its height-range endpoints. -/
theorem range_closedFaceHeight_eq_Icc_vertexHeights (hA : A ∈ K) (h : V → ℝ) :
    ∃ v ∈ A, ∃ w ∈ A, range (closedFaceHeight K A h) = Icc (h v) (h w) := by
  classical
  have hne := (K.isRelLowerSet_faces hA).1
  obtain ⟨v, hv, hmin⟩ := A.exists_min_image h hne
  obtain ⟨w, hw, hmax⟩ := A.exists_max_image h hne
  refine ⟨v, hv, w, hw, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [closedFaceHeight_apply, ← Finset.sum_subset (Finset.subset_univ x.val.val.weights.support)
      (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
    exact (convex_Icc _ _).sum_mem (fun _ _ => x.val.val.weights_nonneg _) x.val.val.total
      (fun i hi => ⟨hmin _ (x.property hi), hmax _ (x.property hi)⟩)
  · have hv' := height_mem_range_closedFaceHeight hA h hv
    have hw' := height_mem_range_closedFaceHeight hA h hw
    rw [range_closedFaceHeight hA h] at hv' hw' ⊢
    exact Icc_subset_Icc hv'.1 hw'.2

private theorem meets_Icc_of_le {S : Finset ℝ} {I J : Opens realLine} (hIJ : I ≤ J)
    (hI : (I : Set ℝ).Nonempty) (hJ : (J : Set ℝ).OrdConnected)
    (hs : (I : Set ℝ) ∩ S = (J : Set ℝ) ∩ S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    ((I : Set ℝ) ∩ Icc a b).Nonempty ↔ ((J : Set ℝ) ∩ Icc a b).Nonempty := by
  refine ⟨fun ⟨x, hx, hx'⟩ => ⟨x, hIJ hx, hx'⟩, ?_⟩
  rintro ⟨x, hx, hax, hxb⟩
  obtain ⟨y, hy⟩ := hI
  have get {z : ℝ} (hz : z ∈ J) (hzS : z ∈ S) : z ∈ I :=
    (show z ∈ (I : Set ℝ) ∩ S from hs.symm ▸ ⟨hz, hzS⟩).1
  by_cases hay : a ≤ y
  · by_cases hyb : y ≤ b
    · exact ⟨y, hy, hay, hyb⟩
    · exact ⟨b, get (hJ.out hx (hIJ hy) ⟨hxb, le_of_not_ge hyb⟩) hb, hax.trans hxb, le_rfl⟩
  · exact ⟨a, get (hJ.out (hIJ hy) hx ⟨le_of_not_ge hay, hax⟩) ha, le_rfl, hax.trans hxb⟩

/-- A basic window meets the height range of a closed face according to its stratum. -/
theorem inter_heightRange_nonempty_iff_of_tau_eq (hA : A ∈ K) (h : V → ℝ)
    {m : ℕ} {p : Fin m → ℝ} (hp : StrictMono p) (hs : ∀ v ∈ A, h v ∈ breakpoints p)
    {I J : Basic (breakpoints p)} (hτ : tau p I = tau p J) :
    ((I.1 : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty ↔
      ((J.1 : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty := by
  obtain ⟨v, hv, w, hw, hr⟩ := range_closedFaceHeight_eq_Icc_vertexHeights hA h
  rw [hr]
  have aux (U : Basic (breakpoints p)) := meets_Icc_of_le (le_star_tau hp U) U.2.1
    (isBasicOpen_star hp _).2.1 (star_tau_inter hp U).symm (hs _ hv) (hs _ hw)
  exact (aux I).trans (hτ ▸ (aux J).symm)

/-- Nested basic windows with the same breakpoints meet exactly the same face ranges. -/
theorem inter_heightRange_nonempty_iff_of_le (hA : A ∈ K) (h : V → ℝ)
    {S : Finset ℝ} (hs : ∀ v ∈ A, h v ∈ S) {I J : Opens realLine}
    (hIJ : I ≤ J) (hI : IsBasicOpen S I) (hJ : IsBasicOpen S J)
    (he : (I : Set ℝ) ∩ S = (J : Set ℝ) ∩ S) :
    ((I : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty ↔
      ((J : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty := by
  obtain ⟨v, hv, w, hw, hr⟩ := range_closedFaceHeight_eq_Icc_vertexHeights hA h
  rw [hr]
  exact meets_Icc_of_le hIJ hI.1 hJ.2.1 he (hs _ hv) (hs _ hw)

variable (k : Type) [Ring k]
set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (ModuleCat.{0} k)]
variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (closedFace K A)))]

set_option quotPrecheck false in
local notation "P[" h "]" =>
  (pushforwardPlus k (closedFaceHeight K A h)).obj (constantCoefficients k _)

private abbrev rangeSheaf (C : Set ℝ) : TopologicalSheaf Mod realLine :=
  (TopologicalSheaf.pushforward Mod (subspaceInclusion (X := realLine) C)).obj
    (constSh k (TopCat.of C) (pointCoefficients k))

private def faceRangeIso (hA : A ∈ K) (h : V → ℝ) :
    P[h] ≅ (Plus.singleFunctor _ 0).obj (rangeSheaf k (range (closedFaceHeight K A h))) := by
  let : HasDerivedCategory.{1} (TopologicalSheaf Mod pt) := .standard _
  letI (a b : ℝ) : HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (Icc a b))) := .standard _
  exact directImageConstantClosedFaceIso k hA h ≪≫
    eqToIso (congrArg (fun C => (Plus.singleFunctor _ 0).obj (rangeSheaf k C))
      (range_closedFaceHeight hA h).symm)

private def faceH0Iso (hA : A ∈ K) (h : V → ℝ) (U : Opens realLine) :
    (Plus.homologyFunctor Mod 0).obj ((derivedSections k U).obj P[h]) ≅
      (openSections k U).obj (rangeSheaf k (range (closedFaceHeight K A h))) :=
  ((derivedSections k U) ⋙ Plus.homologyFunctor Mod 0).mapIso (faceRangeIso k hA h) ≪≫
    (derivedSectionsH0Iso k U).app _

private theorem range_ordConnected (hA : A ∈ K) (h : V → ℝ) :
    (range (closedFaceHeight K A h)).OrdConnected := by
  rw [range_closedFaceHeight hA h]
  exact ordConnected_Icc

private abbrev relativeWindow (C : Set ℝ) (U : Opens realLine) : Opens (TopCat.of C) :=
  (Opens.map (subspaceInclusion (X := realLine) C)).obj U

private theorem relativeWindow_preconnected {C : Set ℝ} (hC : C.OrdConnected)
    {U : Opens realLine} (hU : (U : Set ℝ).OrdConnected) :
    _root_.IsPreconnected (relativeWindow C U : Set C) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  change _root_.IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' (U : Set ℝ) : Set C))
  rw [image_preimage_eq_inter_range, Subtype.range_coe]
  exact (hU.inter hC).isPreconnected

private theorem relativeWindow_nonempty {C : Set ℝ} {U : Opens realLine}
    (hne : ((U : Set ℝ) ∩ C).Nonempty) : (relativeWindow C U : Set C).Nonempty :=
  let ⟨x, hx, hx'⟩ := hne
  ⟨⟨x, hx'⟩, hx⟩

/-- The unit for the constant sheaf identifies degree-zero sections on a window meeting
the closed face height range with the coefficient module. -/
def closedFaceWindowH0Iso (hA : A ∈ K) (h : V → ℝ) (U : Opens realLine)
    (hU : (U : Set ℝ).OrdConnected)
    (hne : ((U : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty) :
    (Plus.homologyFunctor Mod 0).obj ((derivedSections k U).obj P[h]) ≅ ModuleCat.of k k := by
  let C := range (closedFaceHeight K A h)
  let u := pullbackUnitRes k (toPt (TopCat.of C)) (pointCoefficients k) (B := ⊤)
    (W := relativeWindow C U) le_top
  have : IsIso u := isIso_constSh_unitRes k _ (relativeWindow_nonempty hne)
    (relativeWindow_preconnected (range_ordConnected hA h) hU)
  exact faceH0Iso k hA h U ≪≫ (asIso u).symm ≪≫
    eqToIso (ite_eq_left (show PUnit.unit ∈ (⊤ : Opens pt) from trivial))

/-- Degree-zero sections vanish on each open disjoint from the face height range. -/
theorem isZero_closedFaceWindowH0 (hA : A ∈ K) (h : V → ℝ) (U : Opens realLine)
    (he : ¬ ((U : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty) :
    IsZero ((Plus.homologyFunctor Mod 0).obj ((derivedSections k U).obj P[h])) := by
  let C := range (closedFaceHeight K A h)
  have hbot : relativeWindow C U = ⊥ :=
    le_antisymm (fun x hx => (he ⟨x.val, hx, x.property⟩).elim) bot_le
  let F := constSh k (TopCat.of C) (pointCoefficients k)
  exact (isZero_zero _).of_iso (faceH0Iso k hA h U ≪≫
    (F.isTerminalOfEqEmpty hbot).uniqueUpToIso (isZero_zero _).isTerminal)

/-- Restriction between nested order-connected windows meeting the range of a face is
invertible in degree zero. -/
theorem isIso_closedFaceWindowH0_restrict (hA : A ∈ K) (h : V → ℝ)
    {U W : Opens realLine} (i : U ≤ W) (hU : (U : Set ℝ).OrdConnected)
    (hW : (W : Set ℝ).OrdConnected)
    (hne : ((U : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty) :
    IsIso ((Plus.homologyFunctor Mod 0).map ((derivedSectionsRestr k i).app P[h])) := by
  let C := range (closedFaceHeight K A h)
  let F := rangeSheaf k C
  have hres : IsIso ((openSectionsRestr k i).app F) :=
    isIso_restrict_constSh k _ (show relativeWindow C U ≤ relativeWindow C W from fun _ => @i _)
      (relativeWindow_nonempty hne) (relativeWindow_preconnected (range_ordConnected hA h) hU)
      (relativeWindow_preconnected (range_ordConnected hA h) hW)
  have hsingle : IsIso ((Plus.homologyFunctor Mod 0).map
      ((derivedSectionsRestr k i).app ((Plus.singleFunctor _ 0).obj F))) :=
    IsIso.of_isIso_fac_right (derivedSectionsH0Iso_restrict k i F)
  exact (NatTrans.isIso_app_iff_of_iso
    (Functor.whiskerRight (derivedSectionsRestr k i) (Plus.homologyFunctor Mod 0))
    (faceRangeIso k hA h)).2 hsingle

/-- Under the two unit identifications with the coefficient module, restriction on
degree-zero face sections carries each scalar to itself. -/
@[reassoc]
theorem closedFaceWindowH0Iso_inv_restrict (hA : A ∈ K) (h : V → ℝ)
    {U W : Opens realLine} (i : U ≤ W) (hU : (U : Set ℝ).OrdConnected)
    (hW : (W : Set ℝ).OrdConnected) (hu : ((U : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty)
    (hw : ((W : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty) :
    (closedFaceWindowH0Iso k hA h W hW hw).inv ≫
      (Plus.homologyFunctor Mod 0).map ((derivedSectionsRestr k i).app P[h]) =
        (closedFaceWindowH0Iso k hA h U hU hu).inv := by
  let C := range (closedFaceHeight K A h)
  let F := rangeSheaf k C
  let u (O : Opens realLine) := pullbackUnitRes k (toPt (TopCat.of C)) (pointCoefficients k)
    (B := ⊤) (W := relativeWindow C O) le_top
  have hi : relativeWindow C U ≤ relativeWindow C W := fun _ => @i _
  have hc : u W ≫ (openSectionsRestr k i).app F = u U := by
    change u W ≫ (constSh k (TopCat.of C) _).presheaf.map (homOfLE hi).op = u U
    dsimp only [u]
    rw [pullbackUnitRes_map k _ _ le_top le_top hi le_rfl]
    rw [show (homOfLE (le_rfl : (⊤ : Opens pt) ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _,
      (pointCoefficients k).presheaf.map_id, Category.id_comp]
  let H := Plus.homologyFunctor Mod 0
  let r := Functor.whiskerRight (derivedSectionsRestr k i) H
  let e := faceRangeIso k hA h
  have nat := r.naturality e.hom
  have sq : r.app P[h] ≫ (faceH0Iso k hA h U).hom =
      (faceH0Iso k hA h W).hom ≫ (openSectionsRestr k i).app F := by
    change r.app P[h] ≫ ((derivedSections k U ⋙ H).map e.hom ≫
      (derivedSectionsH0Iso k U).hom.app F) =
      ((derivedSections k W ⋙ H).map e.hom ≫ (derivedSectionsH0Iso k W).hom.app F) ≫ _
    rw [← Category.assoc, ← nat, Category.assoc]
    exact congrArg (_ ≫ ·) (derivedSectionsH0Iso_restrict k i F) |>.trans (Category.assoc ..).symm
  apply (cancel_mono (faceH0Iso k hA h U).hom).mp
  change (_ ≫ r.app P[h]) ≫ _ = _
  rw [Category.assoc, sq]
  simp only [closedFaceWindowH0Iso, Iso.trans_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (_ ≫ ·) hc

private def relativeWindowHomeo (C : Set ℝ) (U : Opens realLine) :
    (relativeWindow C U) ≃ₜ ↥((U : Set ℝ) ∩ C) where
  toFun x := ⟨x.val.val, x.property, x.val.property⟩
  invFun y := ⟨⟨y.val, y.property.2⟩, y.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The derived sections of a face direct image on an order-connected open vanish in
every nonzero degree. -/
theorem isZero_closedFaceWindow_of_ne (hA : A ∈ K) (h : V → ℝ) (U : Opens realLine)
    (hU : (U : Set ℝ).OrdConnected) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((Plus.homologyFunctor Mod n).obj ((derivedSections k U).obj P[h])) := by
  let C := range (closedFaceHeight K A h)
  let F := rangeSheaf k C
  let H := Plus.homologyFunctor Mod n
  let E := derivedSections k U
  let e := (E ⋙ H).mapIso (faceRangeIso k hA h)
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have : (openSections k U).Additive := openSections_additive k U
    have := isGE_rightDerivedFunctorPlus_obj (openSections k U) ((Plus.singleFunctor _ 0).obj F) 0
    exact (Plus.isZero_homology_of_isGE (E.obj ((Plus.singleFunctor _ 0).obj F)) 0 n hneg).of_iso e
  let X := TopCat.of C
  let i := subspaceInclusion (X := realLine) C
  let W := relativeWindow C U
  let Y := (Opens.toTopCat X).obj W
  let Z := TopCat.of ↥((U : Set ℝ) ∩ C)
  let j : Y ≅ Z := TopCat.isoOfHomeo (relativeWindowHomeo C U)
  let : HasDerivedCategory.{1} (TopologicalSheaf Mod X) := .standard _
  let : HasDerivedCategory.{1} (TopologicalSheaf Mod Y) := .standard _
  let : HasDerivedCategory.{1} (TopologicalSheaf Mod Z) := .standard _
  let : HasDerivedCategory.{1} (TopologicalSheaf Mod pt) := .standard _
  have hclosed : IsClosed C := by
    rw [show C = _ from range_closedFaceHeight hA h]
    exact isClosed_Icc
  let : PreservesFiniteColimits (TopologicalSheaf.pushforward Mod i) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k hclosed.isClosedEmbedding_subtypeVal
  let e₁ := (E ⋙ H).mapIso
    (rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pushforward Mod i) 0
      (constSh k X (pointCoefficients k))).symm
  let Q := pushforwardPlus k (toPt Y)
  let G := derivedSections k (⊤ : Opens pt)
  let g := openSections k (⊤ : Opens pt)
  have : g.Additive := openSections_additive k _
  have : PreservesFiniteLimits g := openSections_preservesFiniteLimits k _
  have : PreservesFiniteColimits g := openSections_point_preservesFiniteColimits k
  have w : toPt Y = j.hom ≫ toPt Z := TopCat.ext fun _ => rfl
  let e₂ := (congrIsoOfEq (pushforwardPlus k) w).app (constantCoefficients k Y) ≪≫
    directImageConstantCompIso k j.hom (toPt Z)
  let e₃ := (derivedSectionsPushforwardIso k i U).app (constantCoefficients k X) ≪≫
    (derivedSectionsOpenIso k W).app (constantCoefficients k X) ≪≫
    (Q ⋙ G).mapIso (constantCoefficientsPullbackIso k W.inclusion') ≪≫ G.mapIso e₂
  let e₄ := (rightDerivedFunctorPlusCompHomologyIso g n).app
    ((pushforwardPlus k (toPt Z)).obj (constantCoefficients k Z))
  exact (g.map_isZero (isZero_H_constSh_ordConnected (hU.inter (range_ordConnected hA h))
    (pointCoefficients k) (by omega : 1 ≤ n))).of_iso (e ≪≫ e₁ ≪≫ H.mapIso e₃ ≪≫ e₄)

end TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.BandConvolution

open TDA.Sheaf.RealConstructible TDA.Sheaf.AlternatingDiagram TDA.Persistence

variable (k : Type) [Field k] {V : Type} [Fintype V] {K : PreAbstractSimplicialComplex V}
  {A : Finset V} [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (closedFace K A)))]
  [HasDerivedCategory.{1} (ModuleCat.{0} k)]

/-- If a strata-path interval represents the height range of a closed face, the direct image
is its interval sheaf in degree zero. -/
theorem nonempty_closedFaceIntervalIso (hA : A ∈ K) (h : V → ℝ) {m : ℕ} {p : Fin m → ℝ}
    (hp : StrictMono p) (J : FiniteInterval (2 * m + 1))
    (hJ : intervalSet p J = range (closedFaceHeight K A h)) :
    Nonempty ((pushforwardPlus k (closedFaceHeight K A h)).obj (constantCoefficients k _) ≅
      (Plus.singleFunctor _ 0).obj ((TopologicalSheaf.asTarget (extension k hp)).obj (interval (orient m) J))) := by
  let C := range (closedFaceHeight K A h)
  have hcl : IsClosed C := by rw [show C = _ from range_closedFaceHeight hA h]; exact isClosed_Icc
  have meets (U : Opens realLine) :
      MeetsClosed (intervalSet p J) U ↔ ((U : Set ℝ) ∩ C).Nonempty := by
    rw [MeetsClosed, hJ, hcl.closure_eq]
    exact and_iff_right inter_subset_left
  obtain ⟨e⟩ := nonempty_iso_extension_interval_of_sections hp (rangeSheaf k C) J
    (fun U hU hu => ⟨(faceH0Iso k hA h U).symm ≪≫ closedFaceWindowH0Iso k hA h U hU.2.1
      ((meets U).mp hu)⟩)
    (fun U _ hu => (isZero_closedFaceWindowH0 k hA h U (mt (meets U).mpr hu)).of_iso
      (faceH0Iso k hA h U).symm)
    (fun U W i hU hW hu _ => isIso_restrict_constSh k _
      (show relativeWindow C U ≤ relativeWindow C W from fun _ => @i _)
      (relativeWindow_nonempty ((meets _).mp hu))
      (relativeWindow_preconnected (range_ordConnected hA h) hU.2.1)
      (relativeWindow_preconnected (range_ordConnected hA h) hW.2.1))
  exact ⟨faceRangeIso k hA h ≪≫ (Plus.singleFunctor _ 0).mapIso e⟩

end TDA.Sheaf.BandConvolution
