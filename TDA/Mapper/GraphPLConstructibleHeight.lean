import TDA.Reeb.ConstructibleHeightDistance
import TDA.Mapper.GraphPLConstructible
import TDA.Mapper.RefinementHomologyDomainMap
import TDA.Reeb.GraphPLVertexPerturbation

/-!
# Graph-PL heights as constructible heights in any universe

For a finite graph `G` on a vertex type `V : Type u` and vertex heights `h : V → ℝ`, the
piecewise-linear height `plHeight G h` on the graph realization is a constructible height
(`GraphPL.isConstructibleHeight_plHeight`), presented by `graphPLPresentation` over a critical
list covering the vertex heights. No equivalence of `V` with a type in universe `0` is used.

* `constructibleHeightDistance_plHeight_le`: a vertex budget `|h v - g v| ≤ ε` bounds the
  distance of the two graph-PL heights.
* `constructibleHeightDistance_plHeight_le_edist`: the distance is at most the uniform extended
  distance of the vertex heights.
* For `V : Type`, the Reeb graph is isomorphic to `graphPLReebGraph G h`
  (`reebGraphOfHeightPlHeightIso`), and the distance is the geometric interleaving distance of the
  graph-PL Reeb graphs (`constructibleHeightDistance_plHeight`).
* For `V : Type u` and an equivalence `e : V ≃ W` with `W : Type`, the distance is that of the
  graph-PL Reeb graphs transported to `W` (`constructibleHeightDistance_plHeight_of_equiv`).
-/

open CategoryTheory
open scoped NNReal ENNReal

universe u

namespace TDA.Mapper.GraphPL

open TDA.Reeb TDA.Reeb.GraphPL TDA.Reeb.GraphRealization TDA.Reeb.RGraph

noncomputable section

section general

variable {V : Type u} [Finite V] (G : SimpleGraph V)

/-- The graph-PL height of a finite graph on a vertex type in any universe is a constructible
height. -/
theorem isConstructibleHeight_plHeight (h : V → ℝ) : IsConstructibleHeight (plHeight G h) := by
  obtain ⟨n, S, hS⟩ := exists_coversVertexHeights h
  refine ⟨n, S, graphPLPresentation G h S, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, (graphPLPresentationHomeomorph G h hS).symm,
    fun x => ?_⟩
  have hx := plHeight_graphPLPresentationMap G h S ((graphPLPresentationHomeomorph G h hS).symm x)
  rw [← graphPLPresentationHomeomorph_apply G h hS, Homeomorph.apply_symm_apply] at hx
  exact hx.symm

/-- A vertex budget `ε` bounds the distance of the graph-PL heights. -/
theorem constructibleHeightDistance_plHeight_le {h g : V → ℝ} {ε : ℝ≥0}
    (hhg : ∀ v, |h v - g v| ≤ ε) :
    constructibleHeightDistance (isConstructibleHeight_plHeight G h)
      (isConstructibleHeight_plHeight G g) ≤ ε :=
  (constructibleHeightDistance_le_edist _ _).trans
    (edist_uniformFun_ofFun_le_coe_iff.2 (abs_plHeight_sub_le G hhg))

/-- The distance of the graph-PL heights is at most the uniform extended distance of the vertex
heights. -/
theorem constructibleHeightDistance_plHeight_le_edist (h g : V → ℝ) :
    constructibleHeightDistance (isConstructibleHeight_plHeight G h)
      (isConstructibleHeight_plHeight G g) ≤ edist (UniformFun.ofFun h) (UniformFun.ofFun g) :=
  (constructibleHeightDistance_le_edist _ _).trans (edist_ofFun_plHeight G h g).le

end general

section slice

variable {V : Type} [Finite V] (G : SimpleGraph V)

/-- For `V : Type`, the Reeb graph of the graph-PL height is the graph-PL Reeb graph. -/
def reebGraphOfHeightPlHeightIso (h : V → ℝ) :
    reebGraphOfHeight (isConstructibleHeight_plHeight G h) ≅ graphPLReebGraph G h :=
  reebGraphOfHeightIso (isConstructibleHeight_plHeight G h)

/-- For `V : Type`, the distance is the geometric interleaving distance of the graph-PL Reeb
graphs. -/
theorem constructibleHeightDistance_plHeight (h g : V → ℝ) :
    constructibleHeightDistance (isConstructibleHeight_plHeight G h)
        (isConstructibleHeight_plHeight G g) =
      geometricInterleavingDistance (graphPLReebGraph G h) (graphPLReebGraph G g) :=
  geometricInterleavingDistance_congr (reebGraphOfHeightPlHeightIso G h)
    (reebGraphOfHeightPlHeightIso G g)

/-- For a vertex type `V` in any universe and an equivalence `e : V ≃ W` with `W : Type`, the
distance is the geometric interleaving distance of the graph-PL Reeb graphs of the graph and
heights transported to `W`. -/
theorem constructibleHeightDistance_plHeight_of_equiv {V : Type u} [Finite V] {W : Type}
    [Finite W] (e : V ≃ W) (G : SimpleGraph V) (h g : V → ℝ) :
    constructibleHeightDistance (isConstructibleHeight_plHeight G h)
        (isConstructibleHeight_plHeight G g) =
      geometricInterleavingDistance (graphPLReebGraph (G.comap e.symm) (h ∘ e.symm))
        (graphPLReebGraph (G.comap e.symm) (g ∘ e.symm)) := by
  let φ := SimpleGraph.Iso.comap e.symm G
  rw [← constructibleHeightDistance_plHeight]
  exact (constructibleHeightDistance_congr _ _ _ _
    (realizationHomeomorph φ) (plHeight_realizationHomeomorph φ fun _ => rfl)
    (realizationHomeomorph φ) (plHeight_realizationHomeomorph φ fun _ => rfl)).symm

end slice

end

end TDA.Mapper.GraphPL
