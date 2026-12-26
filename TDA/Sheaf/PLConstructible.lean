import TDA.Sheaf.BasicWindowCohomology
import TDA.Sheaf.BandMatchingLowerBound
import TDA.Sheaf.PLDirectImageBounded
import TDA.Sheaf.PLFaceWindows
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Finite PL direct images on basic windows

The closed-cover triangle propagates finite-dimensional window cohomology and
invertible restrictions between basic windows in the same stratum.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated Set TopologicalSpace Topology
open TDA.Simplicial TDA.Topology TDA.Sheaf.RealStratification

namespace TDA.Sheaf.BandConvolution

variable (k : Type) {V : Type} [Fintype V]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
set_option quotPrecheck false in
local notation "Sh" => TopologicalSheaf (ModuleCat.{0} k) realLine

section Ring

variable [Ring k] [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
variable {U W : Opens realLine} (i : U ≤ W)

private def windowProperty (P : Plus Sh) : Prop :=
  (IsNoetherianRing k → ∀ n : ℤ, Module.Finite k
      ((Plus.homologyFunctor Mod n).obj ((derivedSections k U).obj P))) ∧
    IsIso ((derivedSectionsRestr k i).app P)

omit [HasDerivedCategory (ModuleCat k)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) realLine)] in
private lemma finite_of_zero {M : Mod} (hM : IsZero M) : Module.Finite k M := by
  have := ModuleCat.isZero_iff_subsingleton.mp hM
  infer_instance

private theorem window_of_iso {P Q : Plus Sh} (e : P ≅ Q) (hQ : windowProperty k i Q) :
    windowProperty k i P := by
  refine ⟨fun hR n => ?_, (NatTrans.isIso_app_iff_of_iso _ e).2 hQ.2⟩
  let H := derivedSections k U ⋙ Plus.homologyFunctor Mod n
  have : Module.Finite k (H.obj Q) := hQ.1 hR n
  exact Module.Finite.equiv (H.mapIso e).toLinearEquiv.symm

private theorem window_of_zero {P : Plus Sh} (hP : IsZero P) : windowProperty k i P := by
  have hz (O : Opens realLine) : IsZero ((derivedSections k O).obj P) := by
    have : (openSections k O).Additive := openSections_additive k O
    exact (derivedSections k O).map_isZero hP
  exact ⟨fun _ n => finite_of_zero k ((Plus.homologyFunctor Mod n).map_isZero (hz U)),
    (hz W).isIso (hz U) _⟩

omit [HasDerivedCategory (ModuleCat k)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) realLine)] in
private theorem finite_of_exact [IsNoetherianRing k] {S : ShortComplex Mod} (h : S.Exact)
    (h₁ : Module.Finite k S.X₁) (h₃ : Module.Finite k S.X₃) :
    Module.Finite k S.X₂ := by
  apply Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom.rangeRestrict) _
    S.g.hom.surjective_rangeRestrict
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp h).symm

private def restrictTriangle (T : Triangle (Plus Sh)) :
    (derivedSections k W).mapTriangle.obj T ⟶ (derivedSections k U).mapTriangle.obj T where
  hom₁ := (derivedSectionsRestr k i).app _
  hom₂ := (derivedSectionsRestr k i).app _
  hom₃ := (derivedSectionsRestr k i).app _
  comm₁ := (derivedSectionsRestr k i).naturality _
  comm₂ := (derivedSectionsRestr k i).naturality _
  comm₃ := by
    let t := derivedSectionsRestr k i
    have : (openSections k W).Additive := openSections_additive k W
    have : (openSections k U).Additive := openSections_additive k U
    have : NatTrans.CommShift t ℤ := inferInstanceAs
      (NatTrans.CommShift (openSectionsRestr k i).rightDerivedFunctorPlus ℤ)
    dsimp
    rw [Category.assoc, NatTrans.shift_app_comm t (1 : ℤ), t.naturality_assoc]

private theorem window_of_triangle (T : Triangle (Plus Sh)) (hT : T ∈ distTriang _)
    (h₂ : windowProperty k i T.obj₂) (h₃ : windowProperty k i T.obj₃) :
    windowProperty k i T.obj₁ := by
  have hd (O : Opens realLine) := (derivedSections k O).map_distinguished T hT
  refine ⟨fun hR n => ?_, isIso₁_of_isIso₂₃ (restrictTriangle k i T) (hd W) (hd U) h₂.2 h₃.2⟩
  let F := derivedSections k U ⋙ Plus.ι
  exact finite_of_exact k ((DerivedCategory.homologyFunctor Mod 0).homologySequence_exact₁
    (F.mapTriangle.obj T) (F.map_distinguished T hT) (n - 1) n (by omega)) (h₃.1 hR _) (h₂.1 hR _)

private theorem window_biprod (P Q : Plus Sh) (hP : windowProperty k i P)
    (hQ : windowProperty k i Q) : windowProperty k i (P ⊞ Q) := by
  let T := binaryProductTriangle P Q
  have hT := binaryProductTriangle_distinguished P Q
  have hd (O : Opens realLine) := (derivedSections k O).map_distinguished T hT
  apply window_of_iso k i (biprod.isoProd P Q)
  refine ⟨fun hR n => ?_, isIso₂_of_isIso₁₃ (restrictTriangle k i T) (hd W) (hd U) hP.2 hQ.2⟩
  let F := derivedSections k U ⋙ Plus.ι
  exact finite_of_exact k ((DerivedCategory.homologyFunctor Mod 0).homologySequence_exact₂
    (F.mapTriangle.obj T) (F.map_distinguished T hT) n) (hP.1 hR _) (hQ.1 hR _)

variable {K : PreAbstractSimplicialComplex V} {A : Finset V}

private theorem finite_window_face (hA : A ∈ K) (h : V → ℝ) (hU : (U : Set ℝ).OrdConnected)
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (closedFace K A)))] (n : ℤ) :
    Module.Finite k ((Plus.homologyFunctor Mod n).obj ((derivedSections k U).obj
      ((pushforwardPlus k (closedFaceHeight K A h)).obj (constantCoefficients k _)))) := by
  by_cases hn : n = 0
  · subst n
    by_cases hu : ((U : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty
    · exact Module.Finite.equiv (closedFaceWindowH0Iso k hA h U hU hu).toLinearEquiv.symm
    · exact finite_of_zero k (isZero_closedFaceWindowH0 k hA h U hu)
  · exact finite_of_zero k (isZero_closedFaceWindow_of_ne k hA h U hU hn)

private theorem window_face (hA : A ∈ K) (h : V → ℝ) {S : Finset ℝ}
    (hs : ∀ v ∈ A, h v ∈ S) (hU : IsBasicOpen S U) (hW : IsBasicOpen S W)
    (he : (U : Set ℝ) ∩ S = (W : Set ℝ) ∩ S)
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (closedFace K A)))] :
    windowProperty k i ((pushforwardPlus k (closedFaceHeight K A h)).obj
      (constantCoefficients k _)) := by
  constructor
  · exact fun _ n => finite_window_face k hA h hU.2.1 n
  · rw [Plus.isIso_iff]
    intro n
    by_cases hn : n = 0
    · subst n
      by_cases hu : ((U : Set ℝ) ∩ range (closedFaceHeight K A h)).Nonempty
      · exact isIso_closedFaceWindowH0_restrict k hA h i hU.2.1 hW.2.1 hu
      · have hw := mt (inter_heightRange_nonempty_iff_of_le hA h hs i hU hW he).2 hu
        exact (isZero_closedFaceWindowH0 k hA h W hw).isIso
          (isZero_closedFaceWindowH0 k hA h U hu) _
    · exact (isZero_closedFaceWindow_of_ne k hA h W hW.2.1 hn).isIso
        (isZero_closedFaceWindow_of_ne k hA h U hU.2.1 hn) _

private theorem window_closedCover {X : TopCat.{0}} [HasDerivedCategory.{1} (TopologicalSheaf Mod X)]
    (f : X ⟶ realLine) {B C : Set X} (hB : IsClosed B) (hC : IsClosed C) (hBC : B ∪ C = univ)
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of B))]
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of C))]
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (B ∩ C : Set X)))]
    (pB : windowProperty k i ((pushforwardPlus k (subspaceInclusion B ≫ f)).obj
      (constantCoefficients k _)))
    (pC : windowProperty k i ((pushforwardPlus k (subspaceInclusion C ≫ f)).obj
      (constantCoefficients k _)))
    (pBC : windowProperty k i ((pushforwardPlus k (subspaceInclusion (B ∩ C) ≫ f)).obj
      (constantCoefficients k _))) :
    windowProperty k i ((pushforwardPlus k f).obj (constantCoefficients k X)) := by
  let R := Plus.singleFunctor (TopologicalSheaf Mod X) 0 ⋙ pushforwardPlus k f
  let N := pointCoefficients k
  have piece (D : Set X) (hc : IsClosed D) [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of D))]
      (hD : windowProperty k i ((pushforwardPlus k (subspaceInclusion D ≫ f)).obj
        (constantCoefficients k _))) : windowProperty k i (R.obj (closedPieceConstant k D N)) := by
    let d := subspaceInclusion (X := X) D
    let : PreservesFiniteColimits (TopologicalSheaf.pushforward Mod d) :=
      preservesFiniteColimits_pushforward_of_isClosedEmbedding k hc.isClosedEmbedding_subtypeVal
    exact window_of_iso k i ((pushforwardPlus k f).mapIso
      (rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pushforward Mod d) 0 _).symm ≪≫
      ((pushforwardPlusCompIso k d f).app _).symm) hD
  let hS := closedCoverConstantSequence_shortExact k hB hC hBC N
  let T := (pushforwardPlus k f).mapTriangle.obj (singleTrianglePlus hS)
  apply window_of_triangle k i T ((pushforwardPlus k f).map_distinguished _
    (singleTrianglePlus_distinguished hS))
  · have : PreservesFiniteProducts R := Functor.preservesFiniteProductsOfAdditive R
    have : PreservesBinaryBiproducts R := preservesBinaryBiproducts_of_preservesBinaryProducts R
    exact window_of_iso k i (R.mapBiprod _ _)
      (window_biprod k i _ _ (piece B hB pB) (piece C hC pC))
  · exact piece _ (hB.inter hC) pBC

/-- A property of closed subsets stable under two-piece closed covers holds on the
realization if it holds on the empty set and all closed faces. -/
theorem closedFace_cover_induction (K : PreAbstractSimplicialComplex V)
    (Q : Set (Realization K) → Prop) (hz : Q ∅) (hf : ∀ A ∈ K, Q (closedFace K A))
    (hu : ∀ B C, IsClosed B → IsClosed C → Q B → Q C → Q (B ∩ C) → Q (B ∪ C)) :
    Q univ := by
  classical
  have piece {A : Finset V} (hA : A = ∅ ∨ A ∈ K) : Q (closedFace K A) := by
    rcases hA with rfl | hfA
    · have he : closedFace K (∅ : Finset V) = ∅ := eq_empty_iff_forall_notMem.mpr
        fun x hx => x.val.support_weights_nonempty.ne_empty (Finset.subset_empty.mp hx)
      exact he ▸ hz
    · exact hf A hfA
  let F (A : Finset V) := closedFace K A
  have aux (L : Finset (Finset V)) (hL : ∀ A ∈ L, A ∈ K) (D : Finset V) :
      Q (F D ∩ ⋃ A ∈ L, F A) := by
    induction L using Finset.induction_on generalizing D with
    | empty => simpa using hz
    | @insert A L hAL ih =>
      have hfL : ∀ B ∈ L, B ∈ K := fun _ hb => hL _ (Finset.mem_insert_of_mem hb)
      have hfA := hL A (Finset.mem_insert_self _ _)
      have hDA : D ∩ A = ∅ ∨ D ∩ A ∈ K := by
        by_cases hd : D ∩ A = ∅
        · exact Or.inl hd
        · exact Or.inr ((K.isRelLowerSet_faces hfA).2 Finset.inter_subset_right
            (Finset.nonempty_iff_ne_empty.mpr hd))
      simp only [Finset.set_biUnion_insert, inter_union_distrib_left]
      apply hu _ _ ((isClosed_closedFace K D).inter (isClosed_closedFace K A))
        ((isClosed_closedFace K D).inter
          (isClosed_biUnion_finset fun B _ => isClosed_closedFace K B))
      · simpa only [F, ← closedFace_inter] using piece hDA
      · exact ih hfL D
      · have eqn : (F D ∩ F A) ∩ (F D ∩ ⋃ B ∈ L, F B) =
            F (D ∩ A) ∩ ⋃ B ∈ L, F B := by
          rw [show F (D ∩ A) = F D ∩ F A from closedFace_inter K D A]
          ext x
          simp only [mem_inter_iff]
          tauto
        exact eqn ▸ ih hfL (D ∩ A)
  let all := K.faces.toFinite.toFinset
  have hull : F Finset.univ ∩ ⋃ A ∈ all, F A = univ := eq_univ_of_forall fun x =>
    ⟨Finset.subset_univ _, mem_iUnion₂.mpr ⟨_, K.faces.toFinite.mem_toFinset.mpr x.property,
      Finset.Subset.refl _⟩⟩
  exact hull ▸ aux all (fun _ ha => K.faces.toFinite.mem_toFinset.mp ha) Finset.univ

private theorem windows_of_faces (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (faces : ∀ A ∈ K, ∀ [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (closedFace K A)))],
      windowProperty k i ((pushforwardPlus k (closedFaceHeight K A h)).obj
        (constantCoefficients k _)))
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (Realization K)))] :
    windowProperty k i ((pushforwardPlus k (realizationHeight K h)).obj
      (constantCoefficients k _)) := by
  let Z := TopCat.of (Realization K)
  let Q (D : Set Z) := ∀ {X : TopCat.{0}} [HasDerivedCategory.{1} (TopologicalSheaf Mod X)]
    (e : X ⟶ Z), IsEmbedding e → range e = D →
    windowProperty k i ((pushforwardPlus k (e ≫ realizationHeight K h)).obj
      (constantCoefficients k X))
  have hall : Q univ := by
    apply closedFace_cover_induction K Q
    · intro X _ e _ hr
      have : IsEmpty X := ⟨fun x => (eq_empty_iff_forall_notMem.mp hr _ (mem_range_self x)).elim⟩
      exact window_of_zero k i (isZero_directImageConstant_of_isEmpty k _)
    · intro A hA X _ e hE hr
      let Y := TopCat.of (closedFace K A)
      let : HasDerivedCategory.{1} (TopologicalSheaf Mod Y) := .standard _
      let j : X ≅ Y := TopCat.isoOfHomeo (hE.toHomeomorph.trans (Homeomorph.setCongr hr))
      have w : e ≫ realizationHeight K h = j.hom ≫ closedFaceHeight K A h := TopCat.ext fun _ => rfl
      exact window_of_iso k i ((congrIsoOfEq (pushforwardPlus k) w).app _ ≪≫
        directImageConstantCompIso k j.hom (closedFaceHeight K A h))
        (faces A hA)
    · intro B C hB hC pB pC pBC X _ e hE hr
      let f := e ≫ realizationHeight K h
      have restrict (D : Set Z) (sub : D ⊆ B ∪ C) (pD : Q D)
          [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (e ⁻¹' D)))] :
          windowProperty k i ((pushforwardPlus k (subspaceInclusion (e ⁻¹' D) ≫ f)).obj
            (constantCoefficients k _)) := by
        apply pD (subspaceInclusion (e ⁻¹' D) ≫ e) (hE.comp IsEmbedding.subtypeVal)
        change range (fun x : e ⁻¹' D => e x.val) = D
        rw [← image_eq_range, image_preimage_eq_range_inter, hr, inter_eq_right.mpr sub]
      let : HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (e ⁻¹' B))) := .standard _
      let : HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (e ⁻¹' C))) := .standard _
      let : HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (e ⁻¹' B ∩ e ⁻¹' C : Set X))) :=
        .standard _
      let : HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (e ⁻¹' (B ∩ C)))) := .standard _
      exact window_closedCover k i f (hB.preimage e.hom.continuous) (hC.preimage e.hom.continuous)
        (eq_univ_of_forall fun x => show e x ∈ B ∪ C from hr ▸ mem_range_self x)
        (restrict B subset_union_left pB) (restrict C subset_union_right pC)
        (restrict (B ∩ C) (inter_subset_left.trans subset_union_left) pBC)
  simpa only [Category.id_comp] using hall (𝟙 Z) IsEmbedding.id (eq_univ_of_forall mem_range_self)

/-- Restriction of the derived sections of the constant-coefficient PL direct image
along `U ≤ W` is invertible when both opens are basic for the same finite set `S`
containing all vertex heights and `U ∩ S = W ∩ S`. -/
theorem isIso_realizationHeight_basicWindow_restrict (K : PreAbstractSimplicialComplex V)
    (h : V → ℝ) {S : Finset ℝ} (hs : ∀ v, h v ∈ S) (hU : IsBasicOpen S U) (hW : IsBasicOpen S W)
    (he : (U : Set ℝ) ∩ S = (W : Set ℝ) ∩ S)
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (Realization K)))] :
    IsIso ((derivedSectionsRestr k i).app
      ((pushforwardPlus k (realizationHeight K h)).obj (constantCoefficients k _))) :=
  (windows_of_faces k i K h (fun _ hA _ =>
    window_face k i hA h (fun v _ => hs v) hU hW he)).2

end Ring

section Field

variable [Field k] [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]

/-- On every order-connected open of the line, the derived sections of a finite PL
direct image have finite-dimensional cohomology in every integer degree. -/
theorem finiteDimensional_realizationHeight_window (K : PreAbstractSimplicialComplex V)
    (h : V → ℝ) {U : Opens realLine} (hU : (U : Set ℝ).OrdConnected)
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (Realization K)))] (n : ℤ) :
    FiniteDimensional k ((Plus.homologyFunctor Mod n).obj ((derivedSections k U).obj
      ((pushforwardPlus k (realizationHeight K h)).obj (constantCoefficients k _)))) := by
  apply (windows_of_faces k (le_refl U) K h ?_).1 inferInstance n
  intro A hA inst
  refine ⟨fun _ j => finite_window_face k hA h hU j, ?_⟩
  rw [derivedSectionsRestr_id]
  infer_instance

/-- The derived sections of the constant-coefficient PL direct image on a basic open for
a finite set containing the vertex heights have finite-dimensional cohomology in each integer
degree. See `finiteDimensional_realizationHeight_window` for arbitrary order-connected opens. -/
theorem finiteDimensional_realizationHeight_basicWindow (K : PreAbstractSimplicialComplex V)
    (h : V → ℝ) {S : Finset ℝ} (hs : ∀ v, h v ∈ S) {U : Opens realLine} (hU : IsBasicOpen S U)
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (Realization K)))] (n : ℤ) :
    FiniteDimensional k ((Plus.homologyFunctor Mod n).obj ((derivedSections k U).obj
      ((pushforwardPlus k (realizationHeight K h)).obj (constantCoefficients k _)))) :=
  (windows_of_faces k (le_refl U) K h (fun _ hA _ =>
    window_face k _ hA h (fun v _ => hs v) hU hU rfl)).1 inferInstance n

open TDA.Sheaf.RealConstructible

/-- The finite set of distinct vertex heights. -/
def vertexHeights (h : V → ℝ) : Finset ℝ := Finset.univ.image h

variable (K : PreAbstractSimplicialComplex V)
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Icc a b)))]

/-- The bounded PL direct image has constructible cohomology for every stratification
containing the vertex heights. -/
theorem hasConstructibleCohomology_realizationHeight (h : V → ℝ) {m : ℕ} (p : Fin m → ℝ)
    (hs : ∀ v, h v ∈ breakpoints p) :
    HasConstructibleCohomology k p (boundedDirectImageRealizationHeight k K h).obj := by
  let P := (pushforwardPlus k (realizationHeight K h)).obj (constantCoefficients k _)
  intro n
  have hr {U W : BasicCat (breakpoints p)} (f : U ⟶ W)
      (he : (U.1 : Set ℝ) ∩ breakpoints p = (W.1 : Set ℝ) ∩ breakpoints p) :
      IsIso ((Plus.homologyFunctor Mod n).map ((derivedSectionsRestr k f.hom.le).app P)) := by
    have := isIso_realizationHeight_basicWindow_restrict k f.hom.le K h hs U.2 W.2 he
    exact Functor.map_isIso _ _
  obtain ⟨e⟩ := nonempty_basicWindowCohomologyIso k (breakpoints p) P n @hr
  apply isConstructible_iff.2
  refine ⟨fun U W i hU hW he => ?_, fun U hU => ?_⟩
  · let A : BasicCat (breakpoints p) := ⟨U, hU⟩
    let B : BasicCat (breakpoints p) := ⟨W, hW⟩
    let f : A ⟶ B := InducedCategory.homMk (homOfLE i)
    exact (NatIso.isIso_map_iff e f.op).mp (hr f he)
  · let u : (BasicCat (breakpoints p))ᵒᵖ := op ⟨U, hU⟩
    have : FiniteDimensional k ((basicWindowSections k (breakpoints p) P ⋙
        Plus.homologyFunctor Mod n).obj u) :=
      finiteDimensional_realizationHeight_basicWindow k K h hs hU n
    exact (e.app u).toLinearEquiv.finiteDimensional

/-- Sorting the distinct vertex heights gives a common stratification in all degrees,
including the empty stratification and a single breakpoint. -/
theorem hasConstructibleCohomology_boundedDirectImageRealizationHeight (h : V → ℝ) :
    HasConstructibleCohomology k (sortedBreakpoints (vertexHeights h))
      (boundedDirectImageRealizationHeight k K h).obj :=
  hasConstructibleCohomology_realizationHeight k K h _ fun v => by
    rw [breakpoints_sortedBreakpoints]
    exact Finset.mem_image_of_mem h (Finset.mem_univ v)

variable [∀ a : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]

/-- For two heights on the same finite complex, the band distance is the matching
distance of the graded barcodes in the amplitude of a finite face cover. -/
theorem distanceB_realizationHeight_eq_matchingDistance (h g : V → ℝ) (C : Finset (Finset V))
    (hf : ∀ A ∈ C, A ∈ K) (hc : ∀ x : Realization K, ∃ A ∈ C, x ∈ closedFace K A) :
    let P (j : V → ℝ) := boundedDirectImageRealizationHeight k K j
    let hp (j : V → ℝ) := strictMono_sortedBreakpoints (vertexHeights j)
    let B (j : V → ℝ) := gradedBarcode k (hp j) (P j).obj
      (hasConstructibleCohomology_boundedDirectImageRealizationHeight k K j)
    let degrees := Finset.Icc (0 : ℤ) ((C.card : ℤ) - 1)
    distanceB (P h) (P g) = matchingDistance
      (fun i => (gradedBarcodeOccurrence degrees (B h) i).obj k (hp h))
      (fun i => (gradedBarcodeOccurrence degrees (B g) i).obj k (hp g)) := by
  dsimp only
  have amp (j : V → ℝ) := isGE_isLE_directImage_realizationHeight k K j C hf hc
  have lo (j : V → ℝ) : (boundedDirectImageRealizationHeight k K j).obj.IsGE 0 :=
    (Plus.isGE_ι_obj_iff _ _).2 (amp j).1
  have hi (j : V → ℝ) : (boundedDirectImageRealizationHeight k K j).obj.IsLE ((C.card : ℤ) - 1) :=
    (Plus.isLE_ι_obj_iff _ _).2 (amp j).2
  exact distanceB_eq_gradedBarcodeMatchingDistance _ _ _ _ _ _ _ _ _ _

/-- For two heights on the same finite complex, the band distance is the matching distance
of graded barcode occurrences in degrees `0` through the number of faces minus one. -/
theorem distanceB_realizationHeight_eq_matchingDistance_allFaces (h g : V → ℝ) :
    let P (j : V → ℝ) := boundedDirectImageRealizationHeight k K j
    let hp (j : V → ℝ) := strictMono_sortedBreakpoints (vertexHeights j)
    let B (j : V → ℝ) := gradedBarcode k (hp j) (P j).obj
      (hasConstructibleCohomology_boundedDirectImageRealizationHeight k K j)
    let C := K.faces.toFinite.toFinset
    let degrees := Finset.Icc (0 : ℤ) ((C.card : ℤ) - 1)
    distanceB (P h) (P g) = matchingDistance
      (fun i => (gradedBarcodeOccurrence degrees (B h) i).obj k (hp h))
      (fun i => (gradedBarcodeOccurrence degrees (B g) i).obj k (hp g)) :=
  distanceB_realizationHeight_eq_matchingDistance k K h g K.faces.toFinite.toFinset
    (fun _ hA => K.faces.toFinite.mem_toFinset.mp hA)
    (fun x => ⟨x.val.weights.support, K.faces.toFinite.mem_toFinset.mpr x.property,
      Finset.Subset.rfl⟩)

end Field

end TDA.Sheaf.BandConvolution
