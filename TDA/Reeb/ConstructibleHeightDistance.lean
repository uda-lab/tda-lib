import TDA.Reeb.ConstructibleHeight
import TDA.Reeb.InterleavingDistanceULift
import TDA.Reeb.ConstructibleGeometricInterleaving

/-!
# The interleaving distance of constructible heights in any universe

For constructible heights `f : C(X, ℝ)` and `g : C(Y, ℝ)` on carriers `X : Type u` and
`Y : Type u'`, `RGraph.constructibleHeightDistance hf hg` is the geometric interleaving distance of
their Reeb graphs `RGraph.reebGraphOfHeight hf` and `RGraph.reebGraphOfHeight hg`, which are graph
objects in universe `0`.

* `constructibleHeightDistance_eq_geometricInterleavingDistance`: the defining equation.
* `constructibleHeightDistance_congr`: the distance is invariant under height-compatible
  homeomorphisms of both carriers, in any universes.
* `constructibleHeightDistance_eq_constructibleInterleavingDistance`: for carriers in `Type` it is
  the constructible interleaving distance of the constructible ℝ-spaces.
* `constructibleHeightDistance_eq_interleavingDistance`: for carriers in one universe it is the
  interleaving distance of the interval path-component precosheaves of `f` and `g`. The proof
  lifts both sides to universe `u` (`interleavingDistance_comp_uliftFunctor`) and compares them
  through the presentation-level comparison `CylinderPresentation.intervalComponentComparisonIso`.
* `constructibleHeightDistance_le_edist`: for `f g : C(X, ℝ)` on one carrier in any universe the
  distance is at most the uniform extended distance of `f` and `g`.
-/

open Set Topology CategoryTheory
open scoped NNReal ENNReal

universe u u' u₁ u₂

namespace TDA.Reeb

noncomputable section

namespace RGraph

open CylinderPresentation

namespace HeightPresentation

variable {X : Type u} [TopologicalSpace X] {f : C(X, ℝ)} (H : HeightPresentation f)

/-- The interval path components of `f` and of the height of `H.graph`, after lifting both to
universe `u`. -/
def intervalComponentsIso :
    intervalComponents f ⋙ uliftFunctor.{0} ≅
      intervalComponents (overBaseMap H.graph.obj) ⋙ uliftFunctor.{u} :=
  Functor.isoWhiskerRight (intervalComponentsIsoOfHomeomorph H.homeo H.height_homeo ≪≫
      H.P.intervalComponentComparisonIso H.S) uliftFunctor.{0} ≪≫
    intervalComponentsULiftIsoOfHomeomorph H.graphHomeomorph H.height_graphHomeomorph

end HeightPresentation

section distance

variable {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]

/-- The interleaving distance of constructible heights on carriers in any universes: the
geometric interleaving distance of their Reeb graphs. -/
def constructibleHeightDistance {f : C(X, ℝ)} {g : C(Y, ℝ)} (hf : IsConstructibleHeight f)
    (hg : IsConstructibleHeight g) : ℝ≥0∞ :=
  geometricInterleavingDistance (reebGraphOfHeight hf) (reebGraphOfHeight hg)

/-- The distance is the geometric interleaving distance of the selected Reeb graphs. -/
theorem constructibleHeightDistance_eq_geometricInterleavingDistance {f : C(X, ℝ)} {g : C(Y, ℝ)}
    (hf : IsConstructibleHeight f) (hg : IsConstructibleHeight g) :
    constructibleHeightDistance hf hg =
      geometricInterleavingDistance (reebGraphOfHeight hf) (reebGraphOfHeight hg) := rfl

/-- The distance is invariant under height-compatible homeomorphisms of both carriers. -/
theorem constructibleHeightDistance_congr {X' : Type u₁} {Y' : Type u₂} [TopologicalSpace X']
    [TopologicalSpace Y'] {f : C(X, ℝ)} {g : C(Y, ℝ)} {f' : C(X', ℝ)} {g' : C(Y', ℝ)}
    (hf : IsConstructibleHeight f) (hg : IsConstructibleHeight g)
    (hf' : IsConstructibleHeight f') (hg' : IsConstructibleHeight g') (e : X ≃ₜ X')
    (he : ∀ x, f' (e x) = f x) (e' : Y ≃ₜ Y') (he' : ∀ y, g' (e' y) = g y) :
    constructibleHeightDistance hf hg = constructibleHeightDistance hf' hg' :=
  geometricInterleavingDistance_congr (reebGraphOfHeightIsoOfHomeomorph hf hf' e he)
    (reebGraphOfHeightIsoOfHomeomorph hg hg' e' he')

end distance

/-- For carriers in `Type`, the distance is the constructible interleaving distance of the
constructible ℝ-spaces. -/
theorem constructibleHeightDistance_eq_constructibleInterleavingDistance {Z W : Type}
    [TopologicalSpace Z] [TopologicalSpace W] {f : C(Z, ℝ)} {g : C(W, ℝ)}
    (hf : IsConstructibleHeight f) (hg : IsConstructibleHeight g) :
    constructibleHeightDistance hf hg =
      constructibleInterleavingDistance ⟨_, (isConstructibleHeight_iff f).1 hf⟩
        ⟨_, (isConstructibleHeight_iff g).1 hg⟩ := by
  rw [constructibleInterleavingDistance_eq_geometricInterleavingDistance]
  exact geometricInterleavingDistance_congr (reebGraphOfHeightIso hf) (reebGraphOfHeightIso hg)

/-- For carriers in one universe, the distance is the interleaving distance of the interval
path-component precosheaves of the heights. -/
theorem constructibleHeightDistance_eq_interleavingDistance {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, ℝ)} {g : C(Y, ℝ)} (hf : IsConstructibleHeight f)
    (hg : IsConstructibleHeight g) :
    constructibleHeightDistance hf hg =
      interleavingDistance (intervalComponents f) (intervalComponents g) :=
  calc constructibleHeightDistance hf hg
      = interleavingDistance (intervalComponents (overBaseMap (reebGraphOfHeight hf).obj))
          (intervalComponents (overBaseMap (reebGraphOfHeight hg).obj)) :=
        geometricInterleavingDistance_eq_interleavingDistance _ _
    _ = interleavingDistance
          (intervalComponents (overBaseMap (reebGraphOfHeight hf).obj) ⋙ uliftFunctor.{u})
          (intervalComponents (overBaseMap (reebGraphOfHeight hg).obj) ⋙ uliftFunctor.{u}) :=
        (interleavingDistance_comp_uliftFunctor _ _).symm
    _ = interleavingDistance (intervalComponents f ⋙ uliftFunctor.{0})
          (intervalComponents g ⋙ uliftFunctor.{0}) :=
        (interleavingDistance_congr hf.presentation.intervalComponentsIso
          hg.presentation.intervalComponentsIso).symm
    _ = interleavingDistance (intervalComponents f) (intervalComponents g) :=
        interleavingDistance_comp_uliftFunctor _ _

/-- Sup-norm stability on one carrier in any universe: the distance of two constructible heights
`f g : C(X, ℝ)` is at most their uniform extended distance. -/
theorem constructibleHeightDistance_le_edist {X : Type u} [TopologicalSpace X] {f g : C(X, ℝ)}
    (hf : IsConstructibleHeight f) (hg : IsConstructibleHeight g) :
    constructibleHeightDistance hf hg ≤ edist (UniformFun.ofFun ⇑f) (UniformFun.ofFun ⇑g) := by
  rw [constructibleHeightDistance_eq_interleavingDistance]
  exact interleavingDistance_intervalComponents_le_edist f g

/-- The distance of two supplied presentation graphs is the constructible-height distance of
their heights. -/
theorem HeightPresentation.geometricInterleavingDistance_eq_constructibleHeightDistance
    {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (Hf : HeightPresentation f) (Hg : HeightPresentation g) :
    geometricInterleavingDistance Hf.graph Hg.graph =
      constructibleHeightDistance
        ((isConstructibleHeight_iff_nonempty f).2 ⟨Hf⟩)
        ((isConstructibleHeight_iff_nonempty g).2 ⟨Hg⟩) := by
  change geometricInterleavingDistance Hf.graph Hg.graph =
    geometricInterleavingDistance
      (reebGraphOfHeight ((isConstructibleHeight_iff_nonempty f).2 ⟨Hf⟩))
      (reebGraphOfHeight ((isConstructibleHeight_iff_nonempty g).2 ⟨Hg⟩))
  exact (geometricInterleavingDistance_congr Hf.reebGraphOfHeightIso
    Hg.reebGraphOfHeightIso).symm

end RGraph

end

end TDA.Reeb
