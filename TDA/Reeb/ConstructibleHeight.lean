import TDA.Reeb.ConstructibleQuotient
import TDA.Reeb.RealizationUniverse

/-!
# Constructible heights on spaces in any universe

`IsConstructibleSpace` and the graph objects `RGraph.RGraphCat` live in the real slice
`Over (TopCat.of ℝ)`, whose carriers are types in universe `0`. This module states
constructibility for a height `f : C(X, ℝ)` on a carrier `X : Type u` in any universe and
attaches to it a graph object in universe `0`; a Reeb graph is finite data, so the universe-`0`
target suffices.

* `RGraph.IsConstructibleHeight f`: some presentation `P : CylinderPresentation.{u} n` with
  compact locally path-connected pieces and a homeomorphism `X ≃ₜ P.Realization S` carrying `f`
  to `P.height S`. For `X : Type` it is `IsConstructibleSpace (Over.mk (TopCat.ofHom f))`
  (`RGraph.isConstructibleHeight_iff`).
* `RGraph.HeightPresentation f` packages such a presentation as data;
  `RGraph.IsConstructibleHeight.presentation` chooses one.
* `RGraph.reebGraphOfHeight hf`: the realization over `S` of the path-component data of the
  chosen presentation, moved to universe `0` by `FiniteReebData.shrink`. The Reeb quotient of `f`
  is homeomorphic to it, preserving height (`RGraph.reebQuotientHomeomorphReebGraphOfHeight`).
* A height-compatible homeomorphism between carriers in any two universes gives an isomorphism of
  the graph objects (`RGraph.reebGraphOfHeightIsoOfHomeomorph`); for `X : Type` the graph object
  is isomorphic to `quotientRGraphFunctor.obj` of the constructible space
  (`RGraph.reebGraphOfHeightIso`).
* Constructible heights: realization heights (`RGraph.isConstructibleHeight_height`), lifts along
  `ULift` (`RGraph.IsConstructibleHeight.ulift`) and heights on empty carriers
  (`RGraph.isConstructibleHeight_of_isEmpty`).
-/

open Set Topology CategoryTheory

universe u v w

namespace TDA.Reeb

noncomputable section

namespace ReebQuotient

variable {X : Type u} {Z : Type w} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]

/-- A height-compatible homeomorphism descends to a homeomorphism of the Reeb quotients. The
carrier universes are independent. -/
def mapHomeomorph {f : C(X, Y)} {g : C(Z, Y)} (e : X ≃ₜ Z) (he : ∀ x, g (e x) = f x) :
    ReebQuotient f ≃ₜ ReebQuotient g where
  toFun := map ⟨e, e.continuous⟩ he
  invFun := map ⟨e.symm, e.symm.continuous⟩ fun z =>
    (he (e.symm z)).symm.trans (congrArg g (e.apply_symm_apply z))
  left_inv q := by
    induction q using ReebQuotient.ind with
    | h x => exact congrArg (mk f) (e.symm_apply_apply x)
  right_inv q := by
    induction q using ReebQuotient.ind with
    | h z => exact congrArg (mk g) (e.apply_symm_apply z)
  continuous_toFun := (map _ _).continuous
  continuous_invFun := (map _ _).continuous

@[simp] theorem mapHomeomorph_mk {f : C(X, Y)} {g : C(Z, Y)} (e : X ≃ₜ Z)
    (he : ∀ x, g (e x) = f x) (x : X) : mapHomeomorph e he (mk f x) = mk g (e x) := rfl

/-- The homeomorphism preserves height. -/
theorem height_mapHomeomorph {f : C(X, Y)} {g : C(Z, Y)} (e : X ≃ₜ Z) (he : ∀ x, g (e x) = f x)
    (q : ReebQuotient f) : height g (mapHomeomorph e he q) = height f q :=
  height_map_apply _ he q

end ReebQuotient

namespace RGraph

open CylinderPresentation

section definition

variable {X : Type u} [TopologicalSpace X]

/-- A constructible height on a carrier in any universe: some presentation
`P : CylinderPresentation.{u} n` with compact locally path-connected pieces and a homeomorphism
`X ≃ₜ P.Realization S` carrying `f` to `P.height S`. -/
def IsConstructibleHeight (f : C(X, ℝ)) : Prop :=
  ∃ (n : ℕ) (S : CriticalValues n) (P : CylinderPresentation.{u} n),
    (∀ i, CompactSpace (P.V i)) ∧ (∀ i, LocallyPathConnectedSpace (P.V i)) ∧
      (∀ e, CompactSpace (P.E e)) ∧ (∀ e, LocallyPathConnectedSpace (P.E e)) ∧
        ∃ h : X ≃ₜ P.Realization S, ∀ x, P.height S (h x) = f x

/-- The data of `IsConstructibleHeight f`: a presentation in the universe of `X` with compact
locally path-connected pieces and a height-compatible homeomorphism from `X`. -/
structure HeightPresentation (f : C(X, ℝ)) where
  /-- The number of gaps. -/
  n : ℕ
  /-- The critical values. -/
  S : CriticalValues n
  /-- The presentation. -/
  P : CylinderPresentation.{u} n
  /-- The vertex pieces are compact. -/
  compactSpace_V : ∀ i, CompactSpace (P.V i)
  /-- The vertex pieces are locally path-connected. -/
  locallyPathConnectedSpace_V : ∀ i, LocallyPathConnectedSpace (P.V i)
  /-- The edge pieces are compact. -/
  compactSpace_E : ∀ e, CompactSpace (P.E e)
  /-- The edge pieces are locally path-connected. -/
  locallyPathConnectedSpace_E : ∀ e, LocallyPathConnectedSpace (P.E e)
  /-- The homeomorphism from the carrier to the realization. -/
  homeo : X ≃ₜ P.Realization S
  /-- The homeomorphism carries `f` to the height of the realization. -/
  height_homeo : ∀ x, P.height S (homeo x) = f x

attribute [instance] HeightPresentation.compactSpace_V
  HeightPresentation.locallyPathConnectedSpace_V HeightPresentation.compactSpace_E
  HeightPresentation.locallyPathConnectedSpace_E

theorem isConstructibleHeight_iff_nonempty (f : C(X, ℝ)) :
    IsConstructibleHeight f ↔ Nonempty (HeightPresentation f) :=
  ⟨fun ⟨n, S, P, h₁, h₂, h₃, h₄, e, he⟩ => ⟨⟨n, S, P, h₁, h₂, h₃, h₄, e, he⟩⟩,
    fun ⟨H⟩ => ⟨H.n, H.S, H.P, H.compactSpace_V, H.locallyPathConnectedSpace_V,
      H.compactSpace_E, H.locallyPathConnectedSpace_E, H.homeo, H.height_homeo⟩⟩

/-- A chosen presentation of a constructible height. -/
def IsConstructibleHeight.presentation {f : C(X, ℝ)} (hf : IsConstructibleHeight f) :
    HeightPresentation f :=
  Classical.choice ((isConstructibleHeight_iff_nonempty f).1 hf)

end definition

/-- For a carrier `Z : Type`, a constructible height is exactly a constructible ℝ-space. -/
theorem isConstructibleHeight_iff {Z : Type} [TopologicalSpace Z] (f : C(Z, ℝ)) :
    IsConstructibleHeight f ↔ IsConstructibleSpace (Over.mk (TopCat.ofHom f)) := by
  constructor
  · rintro ⟨n, S, P, h₁, h₂, h₃, h₄, e, he⟩
    exact ⟨n, S, P, h₁, h₂, h₃, h₄,
      ⟨Over.isoMk (TopCat.isoOfHomeo e) (by ext z; exact he z)⟩⟩
  · rintro ⟨n, S, P, h₁, h₂, h₃, h₄, ⟨i⟩⟩
    exact ⟨n, S, P, h₁, h₂, h₃, h₄, TopCat.homeoOfIso ((Over.forget _).mapIso i),
      fun z => overBaseMap_comm i.hom z⟩

/-! ### Constructible heights -/

section examples

variable {X : Type u} [TopologicalSpace X]

/-- The height of a realization with compact locally path-connected pieces is constructible. -/
theorem isConstructibleHeight_height {n : ℕ} (S : CriticalValues n)
    (P : CylinderPresentation.{u} n) [∀ i, CompactSpace (P.V i)]
    [∀ i, LocallyPathConnectedSpace (P.V i)] [∀ e, CompactSpace (P.E e)]
    [∀ e, LocallyPathConnectedSpace (P.E e)] :
    IsConstructibleHeight (P.height S) :=
  ⟨n, S, P, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, Homeomorph.refl _, fun _ => rfl⟩

/-- Lifting the carrier along `ULift` preserves constructibility of the height. -/
theorem IsConstructibleHeight.ulift {f : C(X, ℝ)} (hf : IsConstructibleHeight f) :
    IsConstructibleHeight (f.comp ⟨ULift.down.{v}, continuous_uliftDown⟩) := by
  obtain ⟨n, S, P, h₁, h₂, h₃, h₄, φ, hφ⟩ := hf
  refine ⟨n, S, P.ulift.{u, v}, fun i => ?_, fun i => ?_, fun e => ?_, fun e => ?_,
    Homeomorph.ulift.trans (φ.trans (P.uliftHomeomorph S)), fun x => ?_⟩
  · have := h₁ i
    exact (inferInstance : CompactSpace (ULift.{v} (P.V i)))
  · have := h₂ i
    exact (Homeomorph.ulift.{v} (X := P.V i)).symm.locallyPathConnectedSpace
  · have := h₃ e
    exact (inferInstance : CompactSpace (ULift.{v} (P.E e)))
  · have := h₄ e
    exact (Homeomorph.ulift.{v} (X := P.E e)).symm.locallyPathConnectedSpace
  · exact (P.height_uliftHomeomorph S (φ x.down)).trans (hφ x.down)

/-- Finite data with no vertices and no gaps. -/
private def emptyData : FiniteReebData.{u} 0 where
  V _ := PEmpty
  E e := e.elim0
  finiteV _ := inferInstanceAs (Finite PEmpty)
  finiteE e := e.elim0
  left e := e.elim0
  right e := e.elim0

/-- One critical value. -/
private def oneValue : CriticalValues 0 :=
  ⟨fun i => ((i : ℕ) : ℝ), fun _ _ h => Nat.cast_lt.mpr h⟩

/-- Every height on an empty carrier is constructible. -/
theorem isConstructibleHeight_of_isEmpty [IsEmpty X] (f : C(X, ℝ)) :
    IsConstructibleHeight f := by
  have : ∀ i, IsEmpty ((ofFiniteData emptyData.{u}).V i) :=
    fun _ => inferInstanceAs (IsEmpty PEmpty)
  have := (ofFiniteData emptyData.{u}).isEmpty_realization oneValue
  exact ⟨0, oneValue, ofFiniteData emptyData, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, Homeomorph.empty, fun x => isEmptyElim x⟩

end examples

/-! ### The graph object -/

namespace HeightPresentation

variable {X : Type u} [TopologicalSpace X] {f : C(X, ℝ)} (H : HeightPresentation f)

/-- The path-component data of the presentation, moved to universe `0`. -/
def data : FiniteReebData.{0} H.n := H.P.componentData.shrink

/-- The graph object of the presentation: the realization of `H.data` over `H.S`. -/
def graph : RGraphCat := (toRGraph H.S).obj H.data

/-- The Reeb quotient of the realization is homeomorphic to the realization of `H.data`. -/
def graphHomeomorph :
    ReebQuotient (H.P.height H.S) ≃ₜ (ofFiniteData H.data).Realization H.S :=
  (H.P.quotientComponentGraphHomeomorph H.S).trans
    (FiniteReebData.shrinkHomeomorph H.S H.P.componentData)

theorem height_graphHomeomorph (q : ReebQuotient (H.P.height H.S)) :
    (ofFiniteData H.data).height H.S (H.graphHomeomorph q) =
      ReebQuotient.height (H.P.height H.S) q :=
  (FiniteReebData.height_shrinkHomeomorph H.S H.P.componentData _).trans
    (H.P.height_quotientComponentGraphHomeomorph H.S q)

/-- The Reeb quotient of `f` is homeomorphic to the realization of `H.data`. -/
def quotientHomeomorph : ReebQuotient f ≃ₜ (ofFiniteData H.data).Realization H.S :=
  (ReebQuotient.mapHomeomorph H.homeo H.height_homeo).trans H.graphHomeomorph

theorem height_quotientHomeomorph (q : ReebQuotient f) :
    (ofFiniteData H.data).height H.S (H.quotientHomeomorph q) = ReebQuotient.height f q :=
  (H.height_graphHomeomorph _).trans (ReebQuotient.height_mapHomeomorph H.homeo H.height_homeo q)

end HeightPresentation

section graph

variable {X : Type u} [TopologicalSpace X] {f : C(X, ℝ)}

/-- The Reeb graph of a constructible height, a graph object in universe `0`: the realization of
the path-component data of the chosen presentation, moved to universe `0`. -/
def reebGraphOfHeight (hf : IsConstructibleHeight f) : RGraphCat :=
  hf.presentation.graph

/-- The Reeb quotient of a constructible height is homeomorphic to the total space of its Reeb
graph. -/
def reebQuotientHomeomorphReebGraphOfHeight (hf : IsConstructibleHeight f) :
    ReebQuotient f ≃ₜ (reebGraphOfHeight hf).obj.left :=
  hf.presentation.quotientHomeomorph

/-- The homeomorphism carries the height of the Reeb quotient to the height of the Reeb graph. -/
theorem height_reebQuotientHomeomorphReebGraphOfHeight (hf : IsConstructibleHeight f)
    (q : ReebQuotient f) :
    overBaseMap (reebGraphOfHeight hf).obj (reebQuotientHomeomorphReebGraphOfHeight hf q) =
      ReebQuotient.height f q :=
  hf.presentation.height_quotientHomeomorph q

end graph

/-- A height-compatible homeomorphism between the total spaces of two graph objects is an
isomorphism of graph objects. -/
def isoOfHomeomorph {A B : RGraphCat} (e : A.obj.left ≃ₜ B.obj.left)
    (he : ∀ x, overBaseMap B.obj (e x) = overBaseMap A.obj x) : A ≅ B :=
  ObjectProperty.isoMk _ (Over.isoMk (TopCat.isoOfHomeo e) (by ext x; exact he x))

/-- A height-compatible homeomorphism between carriers in any two universes gives an isomorphism
of the Reeb graphs. -/
def reebGraphOfHeightIsoOfHomeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, ℝ)} {g : C(Y, ℝ)} (hf : IsConstructibleHeight f)
    (hg : IsConstructibleHeight g) (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) :
    reebGraphOfHeight hf ≅ reebGraphOfHeight hg :=
  isoOfHomeomorph (((reebQuotientHomeomorphReebGraphOfHeight hf).symm.trans
      (ReebQuotient.mapHomeomorph e he)).trans (reebQuotientHomeomorphReebGraphOfHeight hg))
    fun q => by
      have h₁ := height_reebQuotientHomeomorphReebGraphOfHeight hf
        ((reebQuotientHomeomorphReebGraphOfHeight hf).symm q)
      rw [Homeomorph.apply_symm_apply] at h₁
      rw [h₁]
      let q' := (reebQuotientHomeomorphReebGraphOfHeight hf).symm q
      exact (height_reebQuotientHomeomorphReebGraphOfHeight hg
        (ReebQuotient.mapHomeomorph e he q')).trans (ReebQuotient.height_mapHomeomorph e he q')

/-- The graph of a supplied height presentation is isomorphic to the graph of the constructible
height obtained from that presentation. -/
def HeightPresentation.reebGraphOfHeightIso {X : Type u} [TopologicalSpace X] {f : C(X, ℝ)}
    (H : HeightPresentation f) :
    reebGraphOfHeight ((isConstructibleHeight_iff_nonempty f).2 ⟨H⟩) ≅ H.graph := by
  let hf : IsConstructibleHeight f := (isConstructibleHeight_iff_nonempty f).2 ⟨H⟩
  let H' : HeightPresentation f := hf.presentation
  let e : (reebGraphOfHeight hf).obj.left ≃ₜ H.graph.obj.left :=
    H'.quotientHomeomorph.symm.trans H.quotientHomeomorph
  refine isoOfHomeomorph e ?_
  intro x
  let q : ReebQuotient f := H'.quotientHomeomorph.symm x
  have hsource : overBaseMap (reebGraphOfHeight hf).obj x = ReebQuotient.height f q := by
    change (height H'.S (ofFiniteData H'.data)) x = ReebQuotient.height f q
    have h := H'.height_quotientHomeomorph q
    have hq : H'.quotientHomeomorph q = x := by
      change H'.quotientHomeomorph (H'.quotientHomeomorph.symm x) = x
      exact H'.quotientHomeomorph.apply_symm_apply x
    rw [hq] at h
    exact h
  have htarget : overBaseMap H.graph.obj (H.quotientHomeomorph q) = ReebQuotient.height f q := by
    change (height H.S (ofFiniteData H.data)) (H.quotientHomeomorph q) = _
    exact H.height_quotientHomeomorph q
  change overBaseMap H.graph.obj (H.quotientHomeomorph q) =
    overBaseMap (reebGraphOfHeight hf).obj x
  exact htarget.trans hsource.symm

/-- For a carrier `Z : Type`, the Reeb graph of a constructible height is the image of the
constructible ℝ-space under `quotientRGraphFunctor`. -/
def reebGraphOfHeightIso {Z : Type} [TopologicalSpace Z] {f : C(Z, ℝ)}
    (hf : IsConstructibleHeight f) :
    reebGraphOfHeight hf ≅ quotientRGraphFunctor.obj ⟨_, (isConstructibleHeight_iff f).1 hf⟩ :=
  isoOfHomeomorph (reebQuotientHomeomorphReebGraphOfHeight hf).symm fun q => by
    have h₁ := height_reebQuotientHomeomorphReebGraphOfHeight hf
      ((reebQuotientHomeomorphReebGraphOfHeight hf).symm q)
    rw [Homeomorph.apply_symm_apply] at h₁
    exact h₁.symm

end RGraph

end

end TDA.Reeb
