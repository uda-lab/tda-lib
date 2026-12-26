import TDA.Sheaf.BandIntervalDegreeOne
import TDA.Sheaf.ClosedCover
import TDA.Sheaf.PLFaceDirectImage

/-!
# Bounded derived direct images of real PL heights

For a cover by `N ≥ 1` closed faces, the constant-coefficient direct image has
cohomology in degrees `[0, N - 1]`. The empty realization has zero direct image.
These bounds supply bounded representatives for the band stability inequality.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits Pretriangulated Set Topology
open TDA.Simplicial TDA.Topology
open ZeroObject

namespace TDA.Sheaf.BandConvolution

variable (k : Type) [Ring k]

/-- The derived direct image of a constant sheaf on an empty source is zero. -/
theorem isZero_directImageConstant_of_isEmpty {X Y : TopCat.{0}} [IsEmpty X]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
    (f : X ⟶ Y) :
    IsZero ((pushforwardPlus k f).obj (constantCoefficients k X)) := by
  have h : IsZero (constSh k X (pointCoefficients k)) :=
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 fun x => isEmptyElim x
  exact (pushforwardPlus k f).map_isZero ((Plus.singleFunctor _ 0).map_isZero h)

/-- The direct image of the constant sheaf on a subspace, with value a sheaf on the point. -/
abbrev closedPieceConstant {X : TopCat.{0}} (A : Set X) (N : TopologicalSheaf (ModuleCat.{0} k) pt) :
    TopologicalSheaf (ModuleCat.{0} k) X :=
  (TopologicalSheaf.pushforward (ModuleCat.{0} k) (subspaceInclusion A)).obj (constSh k (TopCat.of A) N)

private def closedPieceConstantIso {X : TopCat.{0}} (A : Set X) (N : TopologicalSheaf (ModuleCat.{0} k) pt) :
    (subspaceRestriction k A).obj (constSh k X N) ≅ closedPieceConstant k A N :=
  (TopologicalSheaf.pushforward (ModuleCat.{0} k) (subspaceInclusion A)).mapIso
    (constShPullbackIso k (subspaceInclusion A) N)

/-- The constant-sheaf sequence for a two-piece cover, with the difference of the restrictions
as the second arrow. -/
def closedCoverConstantSequence {X : TopCat.{0}} (A B : Set X) (N : TopologicalSheaf (ModuleCat.{0} k) pt) :
    ShortComplex (TopologicalSheaf (ModuleCat.{0} k) X) :=
  let S := closedCoverSequence k A B (constSh k X N)
  let e := biprod.mapIso (closedPieceConstantIso k A N) (closedPieceConstantIso k B N)
  let d := closedPieceConstantIso k (A ∩ B) N
  .mk (S.f ≫ e.hom) (e.inv ≫ S.g ≫ d.hom) (by
    erw [Category.assoc, e.hom_inv_id_assoc, S.zero_assoc, zero_comp])

/-- For a closed cover, the augmented sequence of constant sheaves on the two pieces
and their intersection is short exact. -/
theorem closedCoverConstantSequence_shortExact {X : TopCat.{0}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (N : TopologicalSheaf (ModuleCat.{0} k) pt) :
    (closedCoverConstantSequence k A B N).ShortExact := by
  let S := closedCoverSequence k A B (constSh k X N)
  let e := biprod.mapIso (closedPieceConstantIso k A N) (closedPieceConstantIso k B N)
  let d := closedPieceConstantIso k (A ∩ B) N
  have h : S ≅ closedCoverConstantSequence k A B N :=
    ShortComplex.isoMk (Iso.refl _) e d
      (Category.id_comp _)
      (by
        change e.hom ≫ e.inv ≫ S.g ≫ d.hom = S.g ≫ d.hom
        exact e.hom_inv_id_assoc _)
  exact ShortComplex.shortExact_of_iso h (closedCoverSequence_shortExact k hA hB hAB _)

section Cover

variable {X Y : TopCat.{0}} [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) Y)]

/-- The derived direct image of the constant sheaf restricted to a closed subspace and
pushed back to the ambient space agrees with the image along the composite inclusion and map. -/
def directImageRestrictionIso (f : X ⟶ Y) {A : Set X} (hA : IsClosed A)
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))] :
    (pushforwardPlus k f).obj ((Plus.singleFunctor _ 0).obj
      ((subspaceRestriction k A).obj (constSh k X (pointCoefficients k)))) ≅
    (pushforwardPlus k (subspaceInclusion A ≫ f)).obj (constantCoefficients k _) := by
  let i := subspaceInclusion A
  let P := TopologicalSheaf.pushforward (ModuleCat.{0} k) i
  let G := (TopologicalSheaf.pullback (ModuleCat.{0} k) i).obj (constSh k X (pointCoefficients k))
  let : PreservesFiniteColimits P := preservesFiniteColimits_pushforward_of_isClosedEmbedding k
    (show IsClosedEmbedding i from hA.isClosedEmbedding_subtypeVal)
  exact (pushforwardPlus k f).mapIso (rightDerivedFunctorPlusSingleIso P 0 G).symm ≪≫
    ((pushforwardPlusCompIso k i f).app ((Plus.singleFunctor _ 0).obj G)).symm ≪≫
    (pushforwardPlus k (i ≫ f)).mapIso
      ((Plus.singleFunctor _ 0).mapIso (constShPullbackIso k i (pointCoefficients k)))

private theorem isLE_of_distinguished {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (T : Triangle (Plus C)) (hT : T ∈ distTriang _) (n : ℤ)
    (h₂ : ∀ i, n < i → IsZero ((Plus.homologyFunctor C i).obj T.obj₂))
    (h₃ : ∀ i, n < i → IsZero ((Plus.homologyFunctor C i).obj T.obj₃)) :
    T.obj₁.IsLE (n + 1) := by
  rw [← Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  intro i hi
  let U := Plus.ι.mapTriangle.obj T
  have hU : U ∈ distTriang _ := (Plus.ι (C := C)).map_distinguished T hT
  have hex := (DerivedCategory.homologyFunctor C 0).homologySequence_exact₁ U hU
    (i - 1) i (by lia)
  exact hex.isZero_of_both_isZero (h₃ (i - 1) (by lia)) (h₂ i (by lia))

private theorem isLE_directImage_of_closedCover (f : X ⟶ Y) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (n : ℤ)
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of B))]
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (A ∩ B : Set X)))]
    (ha : ((pushforwardPlus k (subspaceInclusion A ≫ f)).obj (constantCoefficients k _)).IsLE n)
    (hb : ((pushforwardPlus k (subspaceInclusion B ≫ f)).obj (constantCoefficients k _)).IsLE n)
    (hc : ((pushforwardPlus k (subspaceInclusion (A ∩ B) ≫ f)).obj
      (constantCoefficients k _)).IsLE n) :
    ((pushforwardPlus k f).obj (constantCoefficients k X)).IsLE (n + 1) := by
  let F := constSh k X (pointCoefficients k)
  let D := TopologicalSheaf (ModuleCat.{0} k) Y
  let hS := closedCoverSequence_shortExact k hA hB hAB F
  let R := pushforwardPlus k f
  let P := R.mapTriangle.obj (singleTrianglePlus hS)
  have hP := R.map_distinguished _ (singleTrianglePlus_distinguished hS)
  change P.obj₁.IsLE (n + 1)
  refine isLE_of_distinguished P hP n ?_ ?_
  · intro i hi
    let H := Plus.singleFunctor (TopologicalSheaf (ModuleCat.{0} k) X) 0 ⋙ R ⋙ Plus.homologyFunctor D i
    let A' := (subspaceRestriction k A).obj F
    let B' := (subspaceRestriction k B).obj F
    have : PreservesFiniteProducts H := Functor.preservesFiniteProductsOfAdditive H
    have : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBinaryProducts H
    have hA' : IsZero (H.obj A') :=
      (Plus.isZero_homology_of_isLE _ n i hi).of_iso
        ((Plus.homologyFunctor D i).mapIso (directImageRestrictionIso k f hA))
    have hB' : IsZero (H.obj B') :=
      (Plus.isZero_homology_of_isLE _ n i hi).of_iso
        ((Plus.homologyFunctor D i).mapIso (directImageRestrictionIso k f hB))
    exact ((biprod_isZero_iff _ _).2 ⟨hA', hB'⟩).of_iso (H.mapBiprod A' B')
  · intro i hi
    exact (Plus.isZero_homology_of_isLE _ n i hi).of_iso
      ((Plus.homologyFunctor D i).mapIso (directImageRestrictionIso k f (hA.inter hB)))

end Cover

section Faces

variable {V : Type} [Fintype V] {K : PreAbstractSimplicialComplex V}
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Icc a b)))]

private theorem isLE_directImage_of_face_range {X : TopCat.{0}}
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) X)]
    (e : X ⟶ TopCat.of (Realization K)) (he : IsEmbedding e) {A : Finset V}
    (hA : A = ∅ ∨ A ∈ K) (hr : range e = closedFace K A) (h : V → ℝ) :
    ((pushforwardPlus k (e ≫ realizationHeight K h)).obj (constantCoefficients k X)).IsLE 0 := by
  rcases hA with rfl | hA
  · have : IsEmpty X := ⟨fun x => (e x).val.support_weights_nonempty.ne_empty
        (Finset.subset_empty.mp (show e x ∈ closedFace K ∅ from hr ▸ mem_range_self x))⟩
    exact Plus.TStructure.t.isLE_of_iso
      (isZero_directImageConstant_of_isEmpty k (e ≫ realizationHeight K h)).isoZero.symm 0
  · let Y := TopCat.of (closedFace K A)
    let : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) Y) := .standard _
    let j : X ≅ Y := TopCat.isoOfHomeo (he.toHomeomorph.trans (Homeomorph.setCongr hr))
    have hcomp : e ≫ realizationHeight K h = j.hom ≫ closedFaceHeight K A h :=
      TopCat.ext fun _ => rfl
    let I := (congrIsoOfEq (pushforwardPlus k) hcomp).app (constantCoefficients k X) ≪≫
      directImageConstantCompIso k j.hom (closedFaceHeight K A h) ≪≫
      directImageConstantClosedFaceIso k hA h
    exact Plus.TStructure.t.isLE_of_iso I.symm 0

private def facesUnion (K : PreAbstractSimplicialComplex V) (L : List (Finset V)) :
    Set (TopCat.of (Realization K)) := {x | ∃ A ∈ L, x ∈ closedFace K A}

omit [Fintype V] in
private theorem facesUnion_cons (A : Finset V) (L : List (Finset V)) :
    facesUnion K (A :: L) = closedFace K A ∪ facesUnion K L := by
  ext x
  simp only [facesUnion, mem_ofPred_eq, List.mem_cons, mem_union]
  constructor
  · rintro ⟨s, (rfl | hs), hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨s, hs, hx⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact ⟨A, Or.inl rfl, h⟩
    · exact ⟨s, Or.inr hs, h⟩

omit [Fintype V] in
private theorem isClosed_facesUnion (L : List (Finset V)) : IsClosed (facesUnion K L) := by
  induction L with
  | nil =>
    have h : facesUnion K [] = ∅ := by ext x; simp [facesUnion]
    rw [h]
    exact isClosed_empty
  | cons A L ih =>
    rw [facesUnion_cons]
    exact (isClosed_closedFace K A).union ih

omit [Fintype V] in
private theorem facesUnion_map_inter [DecidableEq V] (A : Finset V) (L : List (Finset V)) :
    facesUnion K (L.map (A ∩ ·)) = closedFace K A ∩ facesUnion K L := by
  ext x
  simp only [facesUnion, mem_ofPred_eq, List.mem_map, mem_inter_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    rw [closedFace_inter] at hx
    exact ⟨hx.1, s, hs, hx.2⟩
  · rintro ⟨hA, s, hs, hx⟩
    exact ⟨A ∩ s, ⟨s, hs, rfl⟩, (closedFace_inter K A s).symm ▸ ⟨hA, hx⟩⟩

private theorem range_subspaceInclusion_comp {X Y : TopCat.{0}} (e : X ⟶ Y) (S : Set Y) :
    range (subspaceInclusion (e ⁻¹' S) ≫ e) = range e ∩ S := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨mem_range_self x.val, x.property⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem isLE_directImage_of_facesUnion (L : List (Finset V)) (h : V → ℝ) :
    ∀ {X : TopCat.{0}} [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) X)]
      (e : X ⟶ TopCat.of (Realization K)), IsEmbedding e →
      (∀ A ∈ L, A = ∅ ∨ A ∈ K) → range e = facesUnion K L →
      ((pushforwardPlus k (e ≫ realizationHeight K h)).obj
        (constantCoefficients k X)).IsLE ((L.length : ℤ) - 1) := by
  classical
  generalize hN : L.length = N
  induction N using Nat.strong_induction_on generalizing L with
  | ind N ih =>
    cases L with
    | nil =>
      intro X _ e _ _ hr
      have : IsEmpty X := ⟨fun x => by
        have hx : e x ∈ facesUnion K [] := hr ▸ mem_range_self x
        simp [facesUnion] at hx⟩
      exact Plus.TStructure.t.isLE_of_iso
        (isZero_directImageConstant_of_isEmpty k (e ≫ realizationHeight K h)).isoZero.symm _
    | cons A L =>
      intro X _ e he hf hr
      have hA := hf A List.mem_cons_self
      cases L with
      | nil =>
        rw [facesUnion_cons] at hr
        have hnil : facesUnion K [] = ∅ := by ext x; simp [facesUnion]
        rw [hnil, union_empty] at hr
        rw [← hN]
        simpa using isLE_directImage_of_face_range k e he hA hr h
      | cons B L =>
        let M := B :: L
        let n : ℤ := (M.length : ℤ) - 1
        let P : Set X := e ⁻¹' closedFace K A
        let Q : Set X := e ⁻¹' facesUnion K M
        let iP := subspaceInclusion P
        let iQ := subspaceInclusion Q
        let iPQ := subspaceInclusion (P ∩ Q)
        let f := e ≫ realizationHeight K h
        let : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of P)) := .standard _
        let : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of Q)) := .standard _
        let : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (P ∩ Q : Set X))) :=
          .standard _
        have hP := (isClosed_closedFace K A).preimage e.hom.continuous
        have hQ := (isClosed_facesUnion (K := K) M).preimage e.hom.continuous
        have hr' : range e = closedFace K A ∪ facesUnion K M := hr.trans (facesUnion_cons A M)
        have hPQ : P ∪ Q = univ := by
          ext x
          refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
          change e x ∈ closedFace K A ∪ facesUnion K M
          exact hr' ▸ mem_range_self x
        have hrP : range (iP ≫ e) = closedFace K A := by
          rw [range_subspaceInclusion_comp, hr']
          exact inter_eq_right.mpr subset_union_left
        have hrQ : range (iQ ≫ e) = facesUnion K M := by
          rw [range_subspaceInclusion_comp, hr']
          exact inter_eq_right.mpr subset_union_right
        have hrPQ : range (iPQ ≫ e) = facesUnion K (M.map (A ∩ ·)) := by
          change range (subspaceInclusion (e ⁻¹' (closedFace K A ∩ facesUnion K M)) ≫ e) = _
          rw [range_subspaceInclusion_comp, hr', facesUnion_map_inter]
          exact inter_eq_right.mpr (inter_subset_left.trans subset_union_left)
        have hP₀ : ((pushforwardPlus k (iP ≫ f)).obj (constantCoefficients k _)).IsLE 0 := by
          simpa only [Category.assoc] using
            isLE_directImage_of_face_range k (iP ≫ e) (he.comp IsEmbedding.subtypeVal) hA hrP h
        have hz : 0 ≤ n := by simp [n, M]
        have hPn : ((pushforwardPlus k (iP ≫ f)).obj (constantCoefficients k _)).IsLE n :=
          Plus.TStructure.t.isLE_of_le _ 0 n hz
        have hlen : M.length < N := by
          rw [← hN]
          simp [M]
        have hQ' := ih M.length hlen M rfl (iQ ≫ e) (he.comp IsEmbedding.subtypeVal)
          (fun s hs => hf s (List.mem_cons_of_mem _ hs)) hrQ
        have hQn : ((pushforwardPlus k (iQ ≫ f)).obj (constantCoefficients k _)).IsLE n := by
          simpa only [Category.assoc] using hQ'
        -- The overlap has a cover indexed by the same tail, with every face intersected with A.
        have hIntersection (s : Finset V) (hs : s ∈ M) : A ∩ s = ∅ ∨ A ∩ s ∈ K := by
          rcases hf s (List.mem_cons_of_mem _ hs) with rfl | hsK
          · simp
          · by_cases hEmpty : A ∩ s = ∅
            · exact Or.inl hEmpty
            · exact Or.inr ((K.isRelLowerSet_faces hsK).2 Finset.inter_subset_right
                (Finset.nonempty_iff_ne_empty.mpr hEmpty))
        have hmap : (M.map (A ∩ ·)).length < N := by rwa [List.length_map]
        have hover := ih _ hmap (M.map (A ∩ ·)) rfl (iPQ ≫ e)
          (he.comp IsEmbedding.subtypeVal) (fun s hs => by
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
            exact hIntersection t ht) hrPQ
        have hPQn : ((pushforwardPlus k (iPQ ≫ f)).obj (constantCoefficients k _)).IsLE n := by
          simpa only [List.length_map, Category.assoc] using hover
        have hn : n + 1 = (N : ℤ) - 1 := by
          rw [← hN]
          simp [n, M]
        rw [← hn]
        exact isLE_directImage_of_closedCover k f hP hQ hPQ n hPn hQn hPQn

variable (K) [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]

/-- For a cover by `N` closed faces, the derived constant-coefficient direct image is
in degrees `[0, N - 1]`. For an empty cover the realization is empty. -/
theorem isGE_isLE_directImage_realizationHeight (h : V → ℝ) (S : Finset (Finset V))
    (hS : ∀ A ∈ S, A ∈ K)
    (hcover : ∀ x : Realization K, ∃ A ∈ S, x ∈ closedFace K A) :
    let P := (pushforwardPlus k (realizationHeight K h)).obj (constantCoefficients k _)
    P.IsGE 0 ∧ P.IsLE ((S.card : ℤ) - 1) := by
  classical
  let X := TopCat.of (Realization K)
  let F := TopologicalSheaf.ofMathlib (constSh k X (pointCoefficients k))
  have : (constantCoefficients k X).IsGE 0 :=
    inferInstanceAs (((Plus.singleFunctor (TopologicalSheaf (ModuleCat.{0} k) X) 0).obj F).IsGE 0)
  refine ⟨isGE_rightDerivedFunctorPlus_obj _ _ 0, ?_⟩
  have hcover' : range (𝟙 X : X ⟶ X) = facesUnion K S.toList := by
    ext x
    refine ⟨fun _ => ?_, fun _ => mem_range_self x⟩
    obtain ⟨A, hA, hx⟩ := hcover x
    exact ⟨A, Finset.mem_toList.mpr hA, hx⟩
  have hr := isLE_directImage_of_facesUnion k S.toList h (𝟙 X)
    Topology.IsEmbedding.id (fun A hA => Or.inr (hS A (Finset.mem_toList.mp hA))) hcover'
  simpa only [Finset.length_toList, Category.id_comp] using hr

/-- The bounded representative of the constant-coefficient derived direct image of an affine
height on a finite realization. -/
def boundedDirectImageRealizationHeight (h : V → ℝ) :
    Bounded (TopologicalSheaf (ModuleCat.{0} k) realLine) := by
  classical
  let S := K.faces.toFinite.toFinset
  have hS : ∀ A ∈ S, A ∈ K := fun _ hA => K.faces.toFinite.mem_toFinset.mp hA
  have hcover : ∀ x : Realization K, ∃ A ∈ S, x ∈ closedFace K A := fun x =>
    ⟨x.val.weights.support, K.faces.toFinite.mem_toFinset.mpr x.property, Finset.Subset.refl _⟩
  let P := (pushforwardPlus k (realizationHeight K h)).obj (constantCoefficients k _)
  exact ⟨P.obj, P.property, (S.card : ℤ) - 1, (Plus.isLE_ι_obj_iff P _).2
    (isGE_isLE_directImage_realizationHeight k K h S hS hcover).2⟩

/-- The bounded representative has the prescribed derived direct image in the bounded-below
derived category. -/
def boundedDirectImageRealizationHeightIso (h : V → ℝ) :
    (boundedToPlus _).obj (boundedDirectImageRealizationHeight k K h) ≅
      (pushforwardPlus k (realizationHeight K h)).obj (constantCoefficients k _) :=
  Iso.refl _

variable [∀ a : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]

/-- The band distance between the bounded direct images of two affine heights is at most
the extended supremum of their displacement. -/
theorem distanceB_boundedDirectImageRealizationHeight_le (h j : V → ℝ) :
    distanceB (boundedDirectImageRealizationHeight k K h)
      (boundedDirectImageRealizationHeight k K j) ≤
        ⨆ x : Realization K, edist (realizationHeight K h x) (realizationHeight K j x) :=
  distanceB_directImage_realizationHeight_le k K h j
    (boundedDirectImageRealizationHeightIso k K h) (boundedDirectImageRealizationHeightIso k K j)


end Faces

end TDA.Sheaf.BandConvolution
