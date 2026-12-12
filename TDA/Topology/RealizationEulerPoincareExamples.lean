import TDA.Topology.RealizationEulerPoincare
import TDA.Topology.VertexCoverExamples

/-!
# Examples for the singular Euler–Poincaré formula of realizations

The boundary of the triangle on `Fin 3` (`TDA.Topology.VertexCoverExamples.triangleBoundary`) has
three vertices and three edges, so its alternating face count is `0`; the filled triangle adds the
face `Finset.univ`; it is the top complex `⊤ : PreAbstractSimplicialComplex (Fin 3)`, whose faces
are all nonempty subsets, and has alternating face count `1`. The singular Euler–Poincaré formula
`TDA.Topology.sum_finrank_singularHomology_realization` turns these counts into the alternating
sums of the dimensions of the singular homology of the realizations over a division ring.
-/

namespace TDA.Topology.RealizationEulerPoincareExamples

open CategoryTheory AlgebraicTopology TDA.Simplicial TDA.Topology.VertexCoverExamples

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

private theorem faces_top_fin (n : ℕ) :
    (⊤ : PreAbstractSimplicialComplex (Fin n)).faces =
      ↑(Finset.univ.filter fun σ : Finset (Fin n) => σ.Nonempty) := by
  ext σ
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact Iff.rfl

/-- **The filled triangle has singular Euler characteristic `1`.** For a division ring `k`, the
alternating sum of the dimensions of the singular homology of the realization of the filled
triangle `⊤` on `Fin 3` with coefficients in `k` over the degrees `0, 1, 2` is `1`. -/
theorem sum_finrank_singularHomology_filledTriangle (k : Type) [DivisionRing k] :
    ∑ n ∈ Finset.range 3, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (Realization (⊤ : PreAbstractSimplicialComplex (Fin 3))))) : ℤ) = 1 := by
  rw [sum_finrank_singularHomology_realization k ⊤ 2 (by
      rw [faces_top_fin]
      decide),
    faces_top_fin, finsum_mem_coe_finset]
  decide

/-- The filled edge has singular Euler sum `1` over degrees `0, 1`. Its two vertices
contribute `2`, and its edge contributes `-1`. -/
example (k : Type) [DivisionRing k] :
    ∑ n ∈ Finset.range 2, (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (Realization (⊤ : PreAbstractSimplicialComplex (Fin 2))))) : ℤ) = 1 := by
  have hN : ∀ s ∈ (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces, s.card ≤ 1 + 1 := by
    intro s _
    simpa using Finset.card_le_univ s
  rw [sum_finrank_singularHomology_realization k ⊤ 1 hN, faces_top_fin, finsum_mem_coe_finset]
  decide

end TDA.Topology.RealizationEulerPoincareExamples
