import TDA.Topology.RealizationEulerPoincare
import TDA.Topology.VertexCoverExamples

/-!
# Examples for the singular Euler–Poincaré formula of realizations

The boundary of the triangle on `Fin 3` (`TDA.Topology.VertexCoverExamples.triangleBoundary`) has
three vertices and three edges, so its alternating face count is `0`; the filled triangle adds the
face `Finset.univ` and has alternating face count `1`. The singular Euler–Poincaré formula
`TDA.Topology.sum_finrank_singularHomology_realization` turns these counts into the alternating
sums of the dimensions of the singular homology of the realizations over a division ring.
-/

namespace TDA.Topology.RealizationEulerPoincareExamples

open CategoryTheory AlgebraicTopology TDA.Simplicial TDA.Topology.VertexCoverExamples

/-- The filled triangle on `Fin 3`: every nonempty subset is a face. -/
def filledTriangle : PreAbstractSimplicialComplex (Fin 3) where
  faces := {σ | σ.Nonempty}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ, fun _ _ hρ => hρ⟩

theorem mem_filledTriangle {σ : Finset (Fin 3)} : σ ∈ filledTriangle ↔ σ.Nonempty :=
  Iff.rfl

/-- **The boundary of a triangle has singular Euler characteristic `0`.** For a division ring
`k`, the alternating sum of the dimensions of the singular homology of the realization of the
boundary of the triangle with coefficients in `k` over the degrees `0, 1` is `0`. -/
theorem sum_finrank_singularHomology_triangleBoundary (k : Type) [DivisionRing k] :
    ∑ n ∈ Finset.range 2, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (Realization triangleBoundary))) : ℤ) = 0 := by
  have hfaces : triangleBoundary.faces =
      ↑(Finset.univ.filter fun σ : Finset (Fin 3) => σ.Nonempty ∧ σ ≠ Finset.univ) := by
    ext σ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [sum_finrank_singularHomology_realization k triangleBoundary 1 (by
      rw [hfaces]
      decide),
    hfaces, finsum_mem_coe_finset]
  decide

/-- **The filled triangle has singular Euler characteristic `1`.** For a division ring `k`, the
alternating sum of the dimensions of the singular homology of the realization of the filled
triangle with coefficients in `k` over the degrees `0, 1, 2` is `1`. -/
theorem sum_finrank_singularHomology_filledTriangle (k : Type) [DivisionRing k] :
    ∑ n ∈ Finset.range 3, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (Realization filledTriangle))) : ℤ) = 1 := by
  have hfaces : filledTriangle.faces =
      ↑(Finset.univ.filter fun σ : Finset (Fin 3) => σ.Nonempty) := by
    ext σ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [sum_finrank_singularHomology_realization k filledTriangle 2 (by
      rw [hfaces]
      decide),
    hfaces, finsum_mem_coe_finset]
  decide

end TDA.Topology.RealizationEulerPoincareExamples
