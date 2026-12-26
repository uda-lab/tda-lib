import TDA.Reeb.ConstructibleHeightDistance
import TDA.Reeb.ComponentsDiscrete
import TDA.Reeb.FunctionalDistortionBand
import TDA.Reeb.FunctionalDistortionComparison
import TDA.Reeb.GraphRealization
import TDA.Mapper.GraphPLConstructibleHeight

open Set
open scoped NNReal ENNReal

universe u v u₁ v₁

namespace TDA.Reeb.GeometricReebClientExamples

noncomputable section

private def lineHeight : C(ℝ, ℝ) := ContinuousMap.id ℝ

private def linePath : Path (0 : ℝ) 1 :=
  Path.ofLine (f := fun t : ℝ => t) (by fun_prop) (by norm_num) (by norm_num)

private def lineBand : HeightBandPath lineHeight 0 1 where
  lower := 0
  upper := 1
  lower_le_upper := by norm_num
  path := linePath
  height_mem := by
    intro t
    exact t.property

theorem line_path_distance_lt_two :
    heightPathDistance (ContinuousMap.id ℝ) 0 1 < (2 : ℝ≥0∞) := by
  apply (heightPathBandDistance_lt_iff (f := lineHeight) (x := 0) (x' := 1) (c := 2)).2
  refine ⟨lineBand, ?_⟩
  norm_num [lineBand]

theorem line_path_distance_eq_band_distance :
    heightPathDistance (ContinuousMap.id ℝ) 0 1 =
      heightPathBandDistance (ContinuousMap.id ℝ) 0 1 :=
  heightPathDistance_eq_heightPathBandDistance (ContinuousMap.id ℝ) 0 1

private inductive ClientVertex where
  | left
  | right
  | isolated
  deriving DecidableEq, Fintype

private instance : TopologicalSpace ClientVertex := ⊥
private instance : DiscreteTopology ClientVertex := discreteTopology_bot _

private def clientDisconnectedHeight : C(ClientVertex, ℝ) :=
  ⟨fun _ => 0, continuous_const⟩

theorem discrete_height_path_distance_eq_top {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] (f : C(X, ℝ)) {x x' : X} (hxx' : x ≠ x') :
    heightPathDistance f x x' = ⊤ := by
  have noPath : IsEmpty (Path x x') := by
    refine ⟨fun γ => ?_⟩
    exact hxx' (TDA.Reeb.joined_eq_of_discrete (A := X) ⟨γ⟩)
  exact heightPathDistance_eq_top_of_noPath f noPath

example :
    heightPathDistance clientDisconnectedHeight ClientVertex.left ClientVertex.right = ⊤ :=
  discrete_height_path_distance_eq_top clientDisconnectedHeight (by decide)

theorem supplied_witness_bounds_geometric_distance {A B : RGraph.RGraphCat} {r : ℝ≥0}
    (w : FunctionalDistortionWitness (overBaseMap A.obj) (overBaseMap B.obj) r) :
    RGraph.geometricInterleavingDistance A B ≤ (r : ℝ≥0∞) :=
  (RGraph.geometricInterleavingDistance_le_dFD A B).trans (RGraph.dFD_le_of_witness w)

theorem reverse_factor_three (A B : RGraph.RGraphCat) :
    RGraph.dFD A B ≤ (3 : ℝ≥0∞) * RGraph.geometricInterleavingDistance A B :=
  RGraph.dFD_le_three_mul_geometricInterleavingDistance A B

theorem presented_height_distance_le_edist {X : Type u} [TopologicalSpace X]
    {f g : C(X, ℝ)} (Hf : RGraph.HeightPresentation f) (Hg : RGraph.HeightPresentation g) :
    RGraph.geometricInterleavingDistance Hf.graph Hg.graph ≤
      edist (UniformFun.ofFun ⇑f) (UniformFun.ofFun ⇑g) := by
  calc
    RGraph.geometricInterleavingDistance Hf.graph Hg.graph =
        RGraph.constructibleHeightDistance
          ((RGraph.isConstructibleHeight_iff_nonempty f).2 ⟨Hf⟩)
          ((RGraph.isConstructibleHeight_iff_nonempty g).2 ⟨Hg⟩) :=
      RGraph.HeightPresentation.geometricInterleavingDistance_eq_constructibleHeightDistance
        Hf Hg
    _ ≤ edist (UniformFun.ofFun ⇑f) (UniformFun.ofFun ⇑g) :=
      RGraph.constructibleHeightDistance_le_edist _ _

def presented_reeb_graphs_iso {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, ℝ)} {g : C(Y, ℝ)}
    (Hf : RGraph.HeightPresentation f) (Hg : RGraph.HeightPresentation g)
    (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) :
    RGraph.reebGraphOfHeight ((RGraph.isConstructibleHeight_iff_nonempty f).2 ⟨Hf⟩) ≅
      RGraph.reebGraphOfHeight ((RGraph.isConstructibleHeight_iff_nonempty g).2 ⟨Hg⟩) :=
  RGraph.reebGraphOfHeightIsoOfHomeomorph
    ((RGraph.isConstructibleHeight_iff_nonempty f).2 ⟨Hf⟩)
    ((RGraph.isConstructibleHeight_iff_nonempty g).2 ⟨Hg⟩) e he

theorem presented_distance_transport {X : Type u} {Y : Type v} {X' : Type u₁} {Y' : Type v₁}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {f' : C(X', ℝ)} {g' : C(Y', ℝ)}
    (Hf : RGraph.HeightPresentation f) (Hg : RGraph.HeightPresentation g)
    (Hf' : RGraph.HeightPresentation f') (Hg' : RGraph.HeightPresentation g')
    (e : X ≃ₜ X') (hef : ∀ x, f' (e x) = f x)
    (e' : Y ≃ₜ Y') (heg : ∀ y, g' (e' y) = g y) :
    RGraph.geometricInterleavingDistance Hf.graph Hg.graph =
      RGraph.geometricInterleavingDistance Hf'.graph Hg'.graph := by
  calc
    RGraph.geometricInterleavingDistance Hf.graph Hg.graph =
        RGraph.constructibleHeightDistance
          ((RGraph.isConstructibleHeight_iff_nonempty f).2 ⟨Hf⟩)
          ((RGraph.isConstructibleHeight_iff_nonempty g).2 ⟨Hg⟩) :=
      RGraph.HeightPresentation.geometricInterleavingDistance_eq_constructibleHeightDistance
        Hf Hg
    _ = RGraph.constructibleHeightDistance
          ((RGraph.isConstructibleHeight_iff_nonempty f').2 ⟨Hf'⟩)
          ((RGraph.isConstructibleHeight_iff_nonempty g').2 ⟨Hg'⟩) :=
      RGraph.constructibleHeightDistance_congr
        ((RGraph.isConstructibleHeight_iff_nonempty f).2 ⟨Hf⟩)
        ((RGraph.isConstructibleHeight_iff_nonempty g).2 ⟨Hg⟩)
        ((RGraph.isConstructibleHeight_iff_nonempty f').2 ⟨Hf'⟩)
        ((RGraph.isConstructibleHeight_iff_nonempty g').2 ⟨Hg'⟩) e hef e' heg
    _ = RGraph.geometricInterleavingDistance Hf'.graph Hg'.graph := by
      exact (RGraph.HeightPresentation.geometricInterleavingDistance_eq_constructibleHeightDistance
        Hf' Hg').symm

theorem graphPL_lifted_presentation_bound {V : Type 1} [Finite V]
    (G : SimpleGraph V) (h g : V → ℝ) :
    let f := TDA.Reeb.GraphPL.plHeight G h
    let g' := TDA.Reeb.GraphPL.plHeight G g
    let fUp := f.comp ⟨ULift.down.{2}, continuous_uliftDown⟩
    let gUp := g'.comp ⟨ULift.down.{2}, continuous_uliftDown⟩
    let hf : RGraph.IsConstructibleHeight f :=
      TDA.Mapper.GraphPL.isConstructibleHeight_plHeight G h
    let hg : RGraph.IsConstructibleHeight g' :=
      TDA.Mapper.GraphPL.isConstructibleHeight_plHeight G g
    let hfUp : RGraph.IsConstructibleHeight fUp := hf.ulift
    let hgUp : RGraph.IsConstructibleHeight gUp := hg.ulift
    let HfUp : RGraph.HeightPresentation fUp := hfUp.presentation
    let HgUp : RGraph.HeightPresentation gUp := hgUp.presentation
    RGraph.geometricInterleavingDistance HfUp.graph HgUp.graph ≤
      edist (UniformFun.ofFun h) (UniformFun.ofFun g) := by
  dsimp only
  let hf := TDA.Mapper.GraphPL.isConstructibleHeight_plHeight G h
  let hg := TDA.Mapper.GraphPL.isConstructibleHeight_plHeight G g
  let hfUp := hf.ulift
  let hgUp := hg.ulift
  let Hf := hf.presentation
  let Hg := hg.presentation
  let HfUp := hfUp.presentation
  let HgUp := hgUp.presentation
  have htransport := presented_distance_transport
    Hf Hg HfUp HgUp
    (Homeomorph.ulift.symm) (by intro x; rfl) (Homeomorph.ulift.symm) (by intro x; rfl)
  calc
    RGraph.geometricInterleavingDistance HfUp.graph HgUp.graph ≤
        edist (UniformFun.ofFun (TDA.Reeb.GraphPL.plHeight G h))
          (UniformFun.ofFun (TDA.Reeb.GraphPL.plHeight G g)) := by
      rw [← htransport]
      exact presented_height_distance_le_edist Hf Hg
    _ = edist (UniformFun.ofFun h) (UniformFun.ofFun g) :=
      TDA.Reeb.GraphPL.edist_ofFun_plHeight G h g

private def clientGraph : SimpleGraph (ULift.{1} (Fin 4)) := ⊤

private def clientGraphHeight (v : ULift.{1} (Fin 4)) : ℝ :=
  ((v.down.val : ℕ) : ℝ) ^ 2

private def clientGraphHeight' (v : ULift.{1} (Fin 4)) : ℝ :=
  3 - ((v.down.val : ℕ) : ℝ)

example :
    heightPathDistance (TDA.Reeb.GraphPL.plHeight clientGraph clientGraphHeight)
      (TDA.Reeb.GraphRealization.vertex clientGraph (ULift.up (0 : Fin 4)))
      (TDA.Reeb.GraphRealization.vertex clientGraph (ULift.up (1 : Fin 4))) <
        (2 : ℝ≥0∞) := by
  let v0 : ULift.{1} (Fin 4) := ULift.up 0
  let v1 : ULift.{1} (Fin 4) := ULift.up 1
  let d : clientGraph.Dart := ⟨(v0, v1), by simp [clientGraph, v0, v1]⟩
  let graphBand : HeightBandPath (TDA.Reeb.GraphPL.plHeight clientGraph clientGraphHeight)
      (TDA.Reeb.GraphRealization.vertex clientGraph v0)
      (TDA.Reeb.GraphRealization.vertex clientGraph v1) := {
    lower := 0
    upper := 1
    lower_le_upper := by norm_num
    path := TDA.Reeb.GraphRealization.edgePath clientGraph d
    height_mem := by
      intro t
      change 0 ≤ TDA.Reeb.GraphPL.plHeight clientGraph clientGraphHeight
          (TDA.Reeb.GraphRealization.edgePath clientGraph d t) ∧
        TDA.Reeb.GraphPL.plHeight clientGraph clientGraphHeight
          (TDA.Reeb.GraphRealization.edgePath clientGraph d t) ≤ 1
      have hpath :
          TDA.Reeb.GraphRealization.edgePath clientGraph d t =
            TDA.Reeb.GraphRealization.edgeSegment clientGraph d 0 1 t := by
        rw [TDA.Reeb.GraphRealization.edgePath_apply,
          TDA.Reeb.GraphRealization.edgeSegment_apply, Set.Icc.convexComb_zero_one]
      rw [hpath]
      have hbounds :=
        TDA.Reeb.GraphPL.plHeight_edgeSegment_bounds clientGraph clientGraphHeight d 0 1 t
      simpa [TDA.Reeb.GraphRealization.edgePoint_zero,
        TDA.Reeb.GraphRealization.edgePoint_one,
        clientGraphHeight, d, v0, v1] using hbounds
  }
  apply (heightPathBandDistance_lt_iff
    (f := TDA.Reeb.GraphPL.plHeight clientGraph clientGraphHeight)
    (x := TDA.Reeb.GraphRealization.vertex clientGraph v0)
    (x' := TDA.Reeb.GraphRealization.vertex clientGraph v1) (c := 2)).2
  refine ⟨graphBand, ?_⟩
  norm_num [graphBand]

example :
    heightPathDistance (TDA.Reeb.GraphPL.plHeight clientGraph clientGraphHeight)
      (TDA.Reeb.GraphRealization.vertex clientGraph (ULift.up (0 : Fin 4)))
      (TDA.Reeb.GraphRealization.vertex clientGraph (ULift.up (1 : Fin 4))) =
    heightPathBandDistance (TDA.Reeb.GraphPL.plHeight clientGraph clientGraphHeight)
      (TDA.Reeb.GraphRealization.vertex clientGraph (ULift.up (0 : Fin 4)))
      (TDA.Reeb.GraphRealization.vertex clientGraph (ULift.up (1 : Fin 4))) :=
  heightPathDistance_eq_heightPathBandDistance _ _ _

example := graphPL_lifted_presentation_bound clientGraph clientGraphHeight clientGraphHeight'

private def clientGraphPresentation : RGraph.HeightPresentation
    (TDA.Reeb.GraphPL.plHeight clientGraph clientGraphHeight) :=
  (TDA.Mapper.GraphPL.isConstructibleHeight_plHeight clientGraph clientGraphHeight).presentation

private def clientGraphReeb : RGraph.RGraphCat := clientGraphPresentation.graph

private def clientGraphIdentityWitness :
    FunctionalDistortionWitness (overBaseMap clientGraphReeb.obj)
      (overBaseMap clientGraphReeb.obj) 0 :=
  FunctionalDistortionWitness.ofHeightPreservingHomeomorph
    (Homeomorph.refl clientGraphReeb.obj.left) (fun _ => rfl)

example :
    RGraph.geometricInterleavingDistance clientGraphReeb clientGraphReeb ≤ (0 : ℝ≥0∞) :=
  supplied_witness_bounds_geometric_distance clientGraphIdentityWitness

example :
    RGraph.dFD clientGraphReeb clientGraphReeb ≤
      (3 : ℝ≥0∞) * RGraph.geometricInterleavingDistance clientGraphReeb clientGraphReeb :=
  reverse_factor_three clientGraphReeb clientGraphReeb

example :
    let hf := TDA.Mapper.GraphPL.isConstructibleHeight_plHeight clientGraph clientGraphHeight
    RGraph.reebGraphOfHeight hf ≅ RGraph.reebGraphOfHeight hf.ulift := by
  dsimp only
  exact RGraph.reebGraphOfHeightIsoOfHomeomorph
    (TDA.Mapper.GraphPL.isConstructibleHeight_plHeight clientGraph clientGraphHeight)
    (TDA.Mapper.GraphPL.isConstructibleHeight_plHeight clientGraph clientGraphHeight).ulift
    Homeomorph.ulift.symm (by intro x; rfl)

end

end TDA.Reeb.GeometricReebClientExamples
