import TDA.Reeb.GeometricInterleaving
import TDA.Reeb.FiniteReebComponentFollower
import TDA.Reeb.HeightMapPairFromInterleaving
import TDA.Reeb.HeightMapPairFromGeometricInterleavingTransport

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb

noncomputable section

open CylinderPresentation

namespace RGraph

private theorem exists_continuous_follower_of_rgraph
    {ε sigma : ℝ≥0} {A B : RGraphCat}
    (α : intervalComponents (overBaseMap A.obj) ⟶
      (smoothing ε).obj (intervalComponents (overBaseMap B.obj)))
    (hσ : 0 < sigma) :
    ∃ Φ : C(A.obj.left, B.obj.left), followsWithin α Φ sigma := by
  obtain ⟨n, S, D, ⟨i⟩⟩ := A.property
  let e : (ofFiniteData D).Realization S ≃ₜ A.obj.left :=
    (TopCat.homeoOfIso ((Over.forget _).mapIso i)).symm
  have he : ∀ z, overBaseMap A.obj (e z) = (ofFiniteData D).height S z := by
    intro z
    dsimp [e]
    exact overBaseMap_comm i.inv z
  obtain ⟨Φ', hΦ'⟩ :=
    exists_continuous_follower_of_finiteReebData S D (overBaseMap B.obj) ε sigma hσ
      (intervalComponentNatTrans (⟨e, e.continuous⟩ : C(_, _)) he ≫ α)
  refine ⟨Φ'.comp (⟨e.symm, e.symm.continuous⟩), ?_⟩
  exact followsWithin_comp_homeomorph_symm e he α Φ' hΦ'

/-- An actual geometric interleaving of real-graph objects yields a height-map pair at every
strictly larger radius. The pair contains both height bounds and both centred return paths. -/
theorem exists_heightMapPair_of_geometricInterleaving
    {ε : ℝ≥0} {X Y : RGraphCat}
    (i : GeometricInterleaving ε X Y) (sigma : ℝ≥0) (hσ : 0 < sigma) :
    Nonempty
      (HeightMapPair (overBaseMap X.obj) (overBaseMap Y.obj) (ε + sigma)) := by
  let j : Interleaving ε (intervalComponents (overBaseMap X.obj))
      (intervalComponents (overBaseMap Y.obj)) := by
    simpa only [cosheafFunctor_obj_obj] using i.toCosheaf
  obtain ⟨Φ, hΦ⟩ := exists_continuous_follower_of_rgraph j.φ hσ
  obtain ⟨Ψ, hΨ⟩ := exists_continuous_follower_of_rgraph j.ψ hσ
  exact ⟨HeightMapPair.ofInterleavingFollowers j Φ Ψ hΦ hΨ⟩

end RGraph

end

end TDA.Reeb
