import TDA.Mapper.MapperReebApproximation

universe u_1

namespace ComparatorStatement.TDA.Mapper

open _root_.TDA.Mapper
open Set CategoryTheory Filter
open _root_.TDA.Reeb _root_.TDA.Reeb.OpenInterval _root_.TDA.Reeb.GraphPL
open _root_.TDA.Reeb.GraphRealization
open scoped NNReal ENNReal Topology

variable {ι : Type}
variable [Finite ι]

variable {V : Type} [Finite V] (G : SimpleGraph V) (h : V → ℝ)

theorem geometricInterleavingDistance_mapperReeb_le (a b : ι → ℝ)
    (hcov : ∀ x, ∃ i, plHeight G h x ∈ ioo (a i) (b i)) :
    RGraph.geometricInterleavingDistance (graphPLMapperReconstruction G h a b)
      (GraphPL.graphPLReebGraph G h) ≤ (coverResolution a b : ℝ≥0∞) := by
  exact _root_.TDA.Mapper.geometricInterleavingDistance_mapperReeb_le G h a b hcov

theorem tendsto_geometricInterleavingDistance_mapperReeb
    {α : Type u_1} {l : Filter α} (κ : α → Type) [∀ t, Finite (κ t)]
    (a b : ∀ t, κ t → ℝ)
    (hcov : ∀ t x, ∃ i, plHeight G h x ∈ ioo (a t i) (b t i))
    (hres : Tendsto (fun t => (coverResolution (a t) (b t) : ℝ≥0∞)) l (𝓝 0)) :
    Tendsto (fun t => RGraph.geometricInterleavingDistance
      (graphPLMapperReconstruction G h (a t) (b t))
      (GraphPL.graphPLReebGraph G h)) l (𝓝 0) := by
  exact _root_.TDA.Mapper.tendsto_geometricInterleavingDistance_mapperReeb G h κ a b hcov hres

end ComparatorStatement.TDA.Mapper
