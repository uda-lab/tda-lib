import TDA.Reeb.FiniteReebComponentFollower

/-!
# Finite realization component followers

These fixtures apply the finite-realization follower theorem to a single edge, an isolated
vertex, and a pair of parallel edges.
-/

open scoped NNReal

namespace TDA.Reeb

open CylinderPresentation

/-- One edge between one vertex at each of two levels. -/
def followerSingleEdgeData : FiniteReebData.{0} 1 :=
  ⟨fun _ => Unit, fun _ => Unit, fun _ => inferInstance, fun _ => inferInstance,
    fun _ _ => (), fun _ _ => ()⟩

/-- One vertex and no edges, giving an isolated vertex realization. -/
def followerIsolatedVertexData : FiniteReebData.{0} 0 :=
  ⟨fun _ => Unit, fun _ => Empty, fun _ => inferInstance, fun _ => inferInstance,
    fun _ x => x.elim, fun _ x => x.elim⟩

/-- Two edges with the same endpoints. -/
def followerParallelEdgesData : FiniteReebData.{0} 1 :=
  ⟨fun _ => Unit, fun _ => Bool, fun _ => inferInstance, fun _ => inferInstance,
    fun _ _ => (), fun _ _ => ()⟩

/-- Two increasing critical levels at heights zero and one. -/
def followerTwoLevels : CriticalValues 1 where
  value i := (i.val : ℝ)
  strictMono := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast hij

/-- The single-level critical set for the isolated-vertex fixture. -/
def followerOneLevel : CriticalValues 0 where
  value i := (i.val : ℝ)
  strictMono := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast hij

/-- The public theorem applies to a realization consisting of one edge. -/
theorem singleEdge_component_follower_fixture
    {Y : Type} [TopologicalSpace Y] (g : C(Y, ℝ)) (ε σ : ℝ≥0) (hσ : 0 < σ)
    (α : intervalComponents ((ofFiniteData followerSingleEdgeData).height followerTwoLevels) ⟶
      (smoothing ε).obj (intervalComponents g)) :
    ∃ Φ : C((ofFiniteData followerSingleEdgeData).Realization followerTwoLevels, Y),
      followsWithin α Φ σ :=
  exists_continuous_follower_of_finiteReebData followerTwoLevels followerSingleEdgeData
    g ε σ hσ α

/-- The public theorem applies to a realization consisting of one isolated vertex. -/
theorem isolatedVertex_component_follower_fixture
    {Y : Type} [TopologicalSpace Y] (g : C(Y, ℝ)) (ε σ : ℝ≥0) (hσ : 0 < σ)
    (α : intervalComponents ((ofFiniteData followerIsolatedVertexData).height followerOneLevel) ⟶
      (smoothing ε).obj (intervalComponents g)) :
    ∃ Φ : C((ofFiniteData followerIsolatedVertexData).Realization followerOneLevel, Y),
      followsWithin α Φ σ :=
  exists_continuous_follower_of_finiteReebData followerOneLevel followerIsolatedVertexData
    g ε σ hσ α

/-- The public theorem applies when the realization has two parallel edges. -/
theorem parallelEdges_component_follower_fixture
    {Y : Type} [TopologicalSpace Y] (g : C(Y, ℝ)) (ε σ : ℝ≥0) (hσ : 0 < σ)
    (α : intervalComponents ((ofFiniteData followerParallelEdgesData).height followerTwoLevels) ⟶
      (smoothing ε).obj (intervalComponents g)) :
    ∃ Φ : C((ofFiniteData followerParallelEdgesData).Realization followerTwoLevels, Y),
      followsWithin α Φ σ :=
  exists_continuous_follower_of_finiteReebData followerTwoLevels followerParallelEdgesData
    g ε σ hσ α

end TDA.Reeb
