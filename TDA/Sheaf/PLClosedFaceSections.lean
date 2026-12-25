import TDA.Sheaf.ClosedPieceSections
import TDA.Sheaf.FiniteClosedComparison
import TDA.Sheaf.PLDirectImageBounded
import TDA.Sheaf.PLFaceWindows

/-!
# Coefficients of closed-face resolutions over PL windows

An intersection of closed faces is cut out by the common vertices. On an
order-connected window its ordinary sections have a canonical scalar generator
when the intersection meets the window, and vanish otherwise.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits TopologicalSpace Opposite
open TDA.Simplicial TDA.Topology

namespace TDA.Sheaf.FiniteClosedResolution

open BandConvolution

variable {I : Type}

section Window

variable {X : TopCat.{0}} (A : I → Set X) (f : X ⟶ realLine)

/-- The intersection with labels in `S` meets the preimage of `U`. -/
def hit (S : Finset I) (U : Opens realLine) : Prop :=
  (locus A S ∩ ((Opens.map f).obj U : Set X)).Nonempty

/-- A piece disjoint from the preimage has zero sections for any coefficient sheaf. -/
theorem isZero_sections_of_miss {k : Type} [Ring k] (F : TopologicalSheaf (ModuleCat.{0} k) X)
    {S : Finset I} {U : Opens realLine} (hm : ¬ hit A f S U) :
    IsZero ((openSections k ((Opens.map f).obj U)).obj (piece A F S)) := by
  let j := subspaceInclusion (X := X) (locus A S)
  have he : (Opens.map j).obj ((Opens.map f).obj U) = ⊥ :=
    le_antisymm (fun x hx => (hm ⟨x.val, x.property, hx⟩).elim) bot_le
  exact (TopCat.Sheaf.isTerminalOfEqEmpty
    ((TopologicalSheaf.pullback (ModuleCat.{0} k) j).obj F) he).isZero

end Window

variable (k : Type) [Field k]

section Scalars

variable {X : TopCat.{0}} (A : I → Set X) (f : X ⟶ realLine)

local notation "F₀" => constSh k X (pointCoefficients k)

/-- The ambient constant section restricted to a piece over the window. -/
def u (S : Finset I) (U : Opens realLine) :
    ModuleCat.of k k ⟶ (openSections k ((Opens.map f).obj U)).obj (piece A F₀ S) :=
  pieceUnit k f (locus A S) U

/-- Adding labels restricts a scalar section to the same scalar section. -/
theorem u_face {S T : Finset I} (h : S ⊆ T) (U : Opens realLine) :
    u k A f S U ≫ (openSections k ((Opens.map f).obj U)).map
      ((subspaceRestrictionMap k (A := locus A S) (B := locus A T)
        (fun _ hx j hj => hx j (h hj))).app F₀) = u k A f T U :=
  pieceUnit_comp_piece k f (A := locus A S) (B := locus A T)
    (fun _ hx j hj => hx j (h hj)) U

/-- Shrinking the window restricts a scalar section to the same scalar section. -/
theorem u_res (S : Finset I) {W U : Opens realLine} (i : W ≤ U) :
    u k A f S U ≫ (openSectionsRestr k ((Opens.map f).monotone i)).app
      (piece A F₀ S) = u k A f S W :=
  pieceUnit_comp_res k f (locus A S) i

private theorem mono_u {S : Finset I} {U : Opens realLine} (hh : hit A f S U) :
    Mono (u k A f S U) := by
  obtain ⟨x, hx, hxU⟩ := hh
  let V := (Opens.map f).obj U
  let N := pointCoefficients k
  let t := (subspaceRestrictionUnit k (locus A S)).app F₀
  let p := pullbackUnitRes k (toPt X) N (B := ⊤) (W := V) le_top
  let g := (coeffIso k).hom
  have : IsIso ((st x).map t) := isIso_stalk_subspaceRestrictionUnit k _ F₀ hx
  apply (ModuleCat.mono_iff_injective _).2
  intro a b hab
  change t.hom.app (op V) (p.hom (g a)) = t.hom.app (op V) (p.hom (g b)) at hab
  have hg := congrArg ((piece A F₀ S).presheaf.germ V x hxU) hab
  have he : (F₀).presheaf.germ V x hxU (p.hom (g a)) =
      (F₀).presheaf.germ V x hxU (p.hom (g b)) := by
    apply (ModuleCat.mono_iff_injective ((st x).map t)).1 inferInstance
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxU t.hom _).trans
      (hg.trans (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxU t.hom _).symm)
  apply (ModuleCat.mono_iff_injective g).1 inferInstance
  apply (germ_top_bijective N (toPt X x)).1
  apply (ModuleCat.mono_iff_injective (stalkPullbackSheafIso k (toPt X) N x).hom).1
    inferInstance
  have germ (z : ModuleCat.of k k) :=
    germ_pullbackUnitRes k (toPt X) N (W := V) (B := ⊤) le_top (g z) x hxU
  exact (germ a).symm.trans (he.trans (germ b))

end Scalars

variable {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V)
  (τ : I → Finset V) (h : V → ℝ)

/-- The family of closed faces specified by vertex sets on labels. -/
abbrev faces : I → Set (TopCat.of (Realization K)) := fun i => closedFace K (τ i)

/-- Vertices belonging to every label in `S`, with the whole vertex set for no labels. -/
def commonVertices (S : Finset I) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∀ i ∈ S, v ∈ τ i

/-- Intersecting the closed pieces retains exactly the common vertices. -/
theorem locus_faces (S : Finset I) :
    locus (faces K τ) S = closedFace K (commonVertices τ S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext x
    simp [locus, commonVertices, closedFace]
  | @insert i S _ ih =>
    have he : commonVertices τ (insert i S) = τ i ∩ commonVertices τ S := by
      ext v
      simp [commonVertices]
    rw [he, closedFace_inter, ← ih]
    ext x
    simp [locus, faces]

/-- A hit is equivalent to the window meeting the height range of the common face. -/
theorem hit_faces_iff (S : Finset I) (U : Opens realLine) :
    hit (faces K τ) (realizationHeight K h) S U ↔
      ((U : Set ℝ) ∩ Set.range (closedFaceHeight K (commonVertices τ S) h)).Nonempty := by
  unfold hit
  rw [locus_faces]
  constructor
  · rintro ⟨x, hx, hxU⟩
    exact ⟨_, hxU, ⟨⟨x, hx⟩, rfl⟩⟩
  · rintro ⟨_, hxU, x, rfl⟩
    exact ⟨x.val, x.property, hxU⟩

variable {J : Finset I}

private theorem common_mem (hτ : ∀ i ∈ J, τ i ∈ K) {S : Finset I}
    (hne : S.Nonempty) (hS : S ⊆ J) (hv : (commonVertices τ S).Nonempty) :
    commonVertices τ S ∈ K := by
  classical
  obtain ⟨i, hi⟩ := hne
  exact (K.isRelLowerSet_faces (hτ i (hS hi))).2
    (fun _ hx => (Finset.mem_filter.mp hx).2 i hi) hv

local notation "Xₖ" => TopCat.of (Realization K)
local notation "Fₖ" => constSh k Xₖ (pointCoefficients k)
local notation "fₖ" => realizationHeight K h
set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]
  [HasDerivedCategory.{1} (ModuleCat.{0} k)]

private def faceSectionsIso (σ : Finset V) (U : Opens realLine)
    [HasDerivedCategory.{1} (TopologicalSheaf Mod realLine)]
    [HasDerivedCategory.{1} (TopologicalSheaf Mod (TopCat.of (closedFace K σ)))] :
    (derivedSections k ((Opens.map fₖ).obj U)).obj ((Plus.singleFunctor _ 0).obj
      ((subspaceRestriction k (X := Xₖ) (closedFace K σ)).obj Fₖ)) ≅
    (derivedSections k U).obj ((pushforwardPlus k (closedFaceHeight K σ h)).obj
      (constantCoefficients k _)) :=
  ((derivedSectionsPushforwardIso k fₖ U).app _).symm ≪≫
    (derivedSections k U).mapIso (directImageRestrictionIso k fₖ (isClosed_closedFace K σ))

/-- Every family of faces of a finite complex is adapted to each order-connected open
window for the affine height and constant coefficients. -/
theorem adapted_faces (hτ : ∀ i ∈ J, τ i ∈ K) (U : Opens realLine)
    (hU : (U : Set ℝ).OrdConnected) :
    adapted J (faces K τ) Fₖ fₖ U := by
  intro S hne hS
  by_cases hv : (commonVertices τ S).Nonempty
  · unfold piece
    rw [locus_faces]
    let : HasDerivedCategory.{1} (TopologicalSheaf Mod realLine) := .standard _
    let : HasDerivedCategory.{1}
        (TopologicalSheaf Mod (TopCat.of (closedFace K (commonVertices τ S)))) := .standard _
    intro n hn
    exact (isZero_closedFaceWindow_of_ne k (common_mem K τ hτ hne hS hv) h U hU hn.ne').of_iso
      ((Plus.homologyFunctor Mod n).mapIso (faceSectionsIso k K h (commonVertices τ S) U))
  · have he : locus (faces K τ) S = ∅ := by
      rw [locus_faces]
      exact Set.eq_empty_of_forall_notMem fun x hx =>
        hv (x.val.support_weights_nonempty.mono hx)
    let W : Opens Xₖ := (Opens.map fₖ).obj U
    have : (openSections k W).Additive := openSections_additive k W
    have : PreservesFiniteLimits (openSections k W) := openSections_preservesFiniteLimits k W
    exact (acyclicClass_positive (openSections k W)).zero _ (isZero_piece (faces K τ) Fₖ S he)

/-- On a hit the ambient scalar section identifies the field with the ordinary
sections of the piece over an order-connected open window. -/
theorem isIso_u_faces (hτ : ∀ i ∈ J, τ i ∈ K) {S : Finset I} (hne : S.Nonempty)
    (hS : S ⊆ J) {U : Opens realLine} (hU : (U : Set ℝ).OrdConnected)
    (hh : hit (faces K τ) fₖ S U) :
    IsIso (u k (faces K τ) fₖ S U) := by
  have hv : (commonVertices τ S).Nonempty := by
    obtain ⟨x, hx, _⟩ := hh
    rw [locus_faces] at hx
    exact x.val.support_weights_nonempty.mono hx
  have e : Nonempty ((openSections k ((Opens.map fₖ).obj U)).obj
      (piece (faces K τ) Fₖ S) ≅ ModuleCat.of k k) := by
    unfold piece
    rw [locus_faces]
    let : HasDerivedCategory.{1} (TopologicalSheaf Mod realLine) := .standard _
    let : HasDerivedCategory.{1}
        (TopologicalSheaf Mod (TopCat.of (closedFace K (commonVertices τ S)))) := .standard _
    exact ⟨((derivedSectionsH0Iso k (X := Xₖ) ((Opens.map fₖ).obj U)).app _).symm ≪≫
      (Plus.homologyFunctor Mod 0).mapIso (faceSectionsIso k K h (commonVertices τ S) U) ≪≫
      closedFaceWindowH0Iso k (common_mem K τ hτ hne hS hv) h U hU
        ((hit_faces_iff K τ h S U).mp hh)⟩
  obtain ⟨w⟩ := e
  let a := u k (faces K τ) fₖ S U
  have : Mono a := mono_u k (faces K τ) fₖ hh
  have inj := (ModuleCat.mono_iff_injective (a ≫ w.hom)).1 inferInstance
  have : IsIso (a ≫ w.hom) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨inj, LinearMap.injective_iff_surjective (f := (a ≫ w.hom).hom) |>.mp inj⟩
  exact IsIso.of_isIso_comp_right a w.hom

end TDA.Sheaf.FiniteClosedResolution
