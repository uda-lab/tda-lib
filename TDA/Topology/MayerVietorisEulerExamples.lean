import TDA.Topology.MayerVietorisEuler
import TDA.Topology.SmallChainsQuasiIsoExamples
import Mathlib.Analysis.Convex.Contractible

/-!
# Examples for the Euler characteristic of the singular Mayer–Vietoris sequence

The open rays `(-∞, 1)` and `(0, ∞)` of `TDA.Topology.SingularMayerVietorisExamples` cover the
real line, and the rays and their intersection `(0, 1)` are convex, hence contractible. The
alternating sums of the dimensions of their singular homology over a field are `1`, so the
Mayer–Vietoris Euler identity computes `1 + 1 - 1 = 1` for the line, in every range of degrees.
The discrete space `Bool` is covered by its two open singletons, which are contractible with empty
intersection; the identity computes `1 + 1 - 0 = 2`. The second computation distinguishes the
roles of the two members and of the intersection.
-/

namespace TDA.Topology.MayerVietorisEulerExamples

open CategoryTheory AlgebraicTopology TDA.Topology.SingularMayerVietorisExamples
open TDA.Topology.SmallChainsQuasiIsoExamples

/-- **The Euler characteristic of the line from the cover by two rays.** For a field `k` and every
`N`, the alternating sum of the dimensions of the singular homology of the real line with
coefficients in `k` over the degrees `0, …, N + 1` is `1`, computed from the Mayer–Vietoris
sequence of the rays `(-∞, 1)` and `(0, ∞)`. -/
theorem sum_finrank_singularHomology_line (k : Type) [Field k] (N : ℕ) :
    ∑ n ∈ Finset.range (N + 2), (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj lineSpace) : ℤ) =
      1 := by
  have : ContractibleSpace (TopCat.of ↥lowerRay) :=
    (convex_Iio (1 : ℝ)).contractibleSpace ⟨0, by norm_num⟩
  have : ContractibleSpace (TopCat.of ↥upperRay) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by norm_num⟩
  have : ContractibleSpace (TopCat.of ↥(lowerRay ∩ upperRay)) :=
    ((convex_Iio (1 : ℝ)).inter (convex_Ioi (0 : ℝ))).contractibleSpace
      ⟨1 / 2, by norm_num, by norm_num⟩
  rw [sum_finrank_singularHomology_of_mayerVietoris lowerRay upperRay (ModuleCat.of k k)
      interior_lowerRay_union_interior_upperRay N
      (finiteDimensional_singularHomology_of_contractibleSpace k _)
      (finiteDimensional_singularHomology_of_contractibleSpace k _)
      (finiteDimensional_singularHomology_of_contractibleSpace k _)
      (fun n hn => isZero_singularHomology_of_contractibleSpace _ _ (by omega))
      (fun n hn => isZero_singularHomology_of_contractibleSpace _ _ (by omega)),
    sum_range_finrank_singularHomology_of_contractibleSpace,
    sum_range_finrank_singularHomology_of_contractibleSpace,
    sum_range_finrank_singularHomology_of_contractibleSpace]
  norm_num

/-- **Two points from a cover with empty intersection.** The discrete space `Bool` is covered by
the open singletons `{true}` and `{false}`, which are contractible and have empty intersection. For
a field `k` and every `N`, the alternating sum of the dimensions of the singular homology of `Bool`
with coefficients in `k` over the degrees `0, …, N + 1` is `1 + 1 - 0 = 2`, computed from the
Mayer–Vietoris sequence. -/
theorem sum_finrank_singularHomology_bool (k : Type) [Field k] (N : ℕ) :
    ∑ n ∈ Finset.range (N + 2), (-1 : ℤ) ^ n * (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of Bool)) : ℤ) = 2 := by
  let s : Set (TopCat.of Bool) := {true}
  let t : Set (TopCat.of Bool) := {false}
  have hcov : interior s ∪ interior t = Set.univ := by
    rw [(isOpen_discrete s).interior_eq, (isOpen_discrete t).interior_eq]
    ext b
    cases b <;> simp [s, t]
  have : ContractibleSpace (TopCat.of ↥s) :=
    inferInstanceAs (ContractibleSpace ↥({true} : Set Bool))
  have : ContractibleSpace (TopCat.of ↥t) :=
    inferInstanceAs (ContractibleSpace ↥({false} : Set Bool))
  have : IsEmpty (TopCat.of ↥(s ∩ t)) := ⟨fun x => by simpa [s, t] using x.2⟩
  have hI (n : ℕ) := isZero_singularHomology_of_isEmpty (ModuleCat.of k k) (TopCat.of ↥(s ∩ t)) n
  rw [sum_finrank_singularHomology_of_mayerVietoris s t (ModuleCat.of k k) hcov N
      (finiteDimensional_singularHomology_of_contractibleSpace k _)
      (finiteDimensional_singularHomology_of_contractibleSpace k _)
      (fun n => have := (ModuleCat.isZero_iff_subsingleton).1 (hI n); inferInstance)
      (fun n hn => isZero_singularHomology_of_contractibleSpace _ _ (by omega))
      (fun n hn => isZero_singularHomology_of_contractibleSpace _ _ (by omega)),
    sum_range_finrank_singularHomology_of_contractibleSpace,
    sum_range_finrank_singularHomology_of_contractibleSpace,
    Finset.sum_eq_zero fun n _ => by
      have := (ModuleCat.isZero_iff_subsingleton).1 (hI n)
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]]
  norm_num

end TDA.Topology.MayerVietorisEulerExamples
