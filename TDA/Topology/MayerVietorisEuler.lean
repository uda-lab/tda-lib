import TDA.Topology.SmallChainsQuasiIso
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension statements from the singular Mayer–Vietoris sequence

Let `X` be a topological space, `s` and `t` subsets whose interiors cover `X`, `k` a ring and `M`
a `k`-module. Write `Hₙ(Y)` for the singular homology
`((singularHomologyFunctor (ModuleCat k) n).obj M).obj Y` of `Y = s`, `t`, `s ∩ t` (as subspaces)
or `X`. The exact Mayer–Vietoris sequence

`⋯ ⟶ H_{n+1}(X) ⟶ H_n(s ∩ t) ⟶ H_n(s) ⊞ H_n(t) ⟶ H_n(X) ⟶ H_{n-1}(s ∩ t) ⟶ ⋯ ⟶ H_0(X) ⟶ 0`

of `TDA.Topology.SmallChainsQuasiIso`, which ends with the epimorphism
`epi_mayerVietorisSumMap_zero`, gives the following degreewise statements.

* **Vanishing.** If `Hₙ(s) = 0`, `Hₙ(t) = 0` and (`n = 0` or `Hₙ₋₁(s ∩ t) = 0`), then
  `Hₙ(X) = 0` (`isZero_singularHomology_zero_of_mayerVietoris`,
  `isZero_singularHomology_succ_of_mayerVietoris`).
* **Finiteness**, over a division ring `k`. If `Hₙ(s)` and `Hₙ(t)` are finite-dimensional and
  (`n = 0` or `Hₙ₋₁(s ∩ t)` is finite-dimensional), then `Hₙ(X)` is finite-dimensional
  (`finiteDimensional_singularHomology_zero_of_mayerVietoris`,
  `finiteDimensional_singularHomology_succ_of_mayerVietoris`).
* **Euler characteristic**, over a division ring `k`. If `Hₙ(s)`, `Hₙ(t)` and `Hₙ(s ∩ t)` are
  finite-dimensional for every `n` and zero for every `n > N`, then in `ℤ`
  `∑_{n ≤ N+1} (-1)ⁿ dim Hₙ(X) = ∑_{n ≤ N} (-1)ⁿ (dim Hₙ(s) + dim Hₙ(t) - dim Hₙ(s ∩ t))`
  (`sum_finrank_singularHomology_of_mayerVietoris`); under these hypotheses `Hₙ(X)` is
  finite-dimensional for every `n` and zero for every `n > N + 1`.

The Euler characteristic is expressed as an alternating sum of dimensions over the degrees
`0, …, N`, the form of `TDA.Simplicial.finsum_faces_eq_sum_finrank_simplicialHomology`.
`sum_range_finrank_singularHomology_eq_of_le` shows that the sum does not change when the bound
is enlarged past the degrees in which the homology vanishes.
-/

namespace TDA.Topology

open CategoryTheory Limits AlgebraicTopology

universe u

/-- The alternating sum of the dimensions of the singular homology of a space `Y` over the
degrees `0, …, N` does not change when the bound is enlarged to `N' ≥ N`, provided the homology
vanishes in every degree `n > N`. -/
theorem sum_range_finrank_singularHomology_eq_of_le {k : Type u} [Ring k]
    (M : ModuleCat.{u} k) (Y : TopCat.{u}) {N N' : ℕ} (hNN' : N ≤ N')
    (hY : ∀ n, N < n → IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj Y)) :
    ∑ n ∈ Finset.range (N' + 1), (-1 : ℤ) ^ n *
        (Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj Y) : ℤ) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
        (Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj Y) : ℤ) := by
  sorry

section Vanishing

variable {k : Type u} [Ring k] {X : TopCat.{u}} (s t : Set X) (M : ModuleCat.{u} k)

/-- **Mayer–Vietoris vanishing in degree `0`.** If `H_0(s) = 0` and `H_0(t) = 0`, then
`H_0(X) = 0`. -/
theorem isZero_singularHomology_zero_of_mayerVietoris (h : interior s ∪ interior t = Set.univ)
    (hs : IsZero (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj (TopCat.of s)))
    (ht : IsZero (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj (TopCat.of t))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj X) := by
  sorry

/-- **Mayer–Vietoris vanishing in degree `n + 1`.** If `H_{n+1}(s) = 0`, `H_{n+1}(t) = 0` and
`H_n(s ∩ t) = 0`, then `H_{n+1}(X) = 0`. -/
theorem isZero_singularHomology_succ_of_mayerVietoris (h : interior s ∪ interior t = Set.univ)
    (n : ℕ)
    (hs : IsZero (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj (TopCat.of s)))
    (ht : IsZero (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj (TopCat.of t)))
    (hst : IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of ↥(s ∩ t)))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj X) := by
  sorry

/-- **Mayer–Vietoris vanishing above a degree.** If `H_n(s)`, `H_n(t)` and `H_n(s ∩ t)` vanish
for every `n > N`, then `H_n(X)` vanishes for every `n > N + 1`. -/
theorem isZero_singularHomology_of_mayerVietoris (h : interior s ∪ interior t = Set.univ)
    (N : ℕ)
    (hs : ∀ n, N < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of s)))
    (ht : ∀ n, N < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of t)))
    (hst : ∀ n, N < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of ↥(s ∩ t))))
    (n : ℕ) (hn : N + 1 < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj X) := by
  sorry

end Vanishing

section Field

variable {k : Type u} [DivisionRing k] {X : TopCat.{u}} (s t : Set X) (M : ModuleCat.{u} k)

/-- **Mayer–Vietoris finiteness in degree `0`.** If `H_0(s)` and `H_0(t)` are
finite-dimensional, then so is `H_0(X)`. -/
theorem finiteDimensional_singularHomology_zero_of_mayerVietoris
    (h : interior s ∪ interior t = Set.univ)
    (hs : FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj (TopCat.of s)))
    (ht : FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj (TopCat.of t))) :
    FiniteDimensional k (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj X) := by
  sorry

/-- **Mayer–Vietoris finiteness in degree `n + 1`.** If `H_{n+1}(s)`, `H_{n+1}(t)` and
`H_n(s ∩ t)` are finite-dimensional, then so is `H_{n+1}(X)`. -/
theorem finiteDimensional_singularHomology_succ_of_mayerVietoris
    (h : interior s ∪ interior t = Set.univ) (n : ℕ)
    (hs : FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj (TopCat.of s)))
    (ht : FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj (TopCat.of t)))
    (hst : FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of ↥(s ∩ t)))) :
    FiniteDimensional k (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj X) := by
  sorry

/-- **Mayer–Vietoris finiteness in every degree.** If `H_n(s)`, `H_n(t)` and `H_n(s ∩ t)` are
finite-dimensional for every `n`, then so is `H_n(X)`. -/
theorem finiteDimensional_singularHomology_of_mayerVietoris
    (h : interior s ∪ interior t = Set.univ)
    (hs : ∀ n, FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of s)))
    (ht : ∀ n, FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of t)))
    (hst : ∀ n, FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of ↥(s ∩ t))))
    (n : ℕ) :
    FiniteDimensional k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj X) := by
  sorry

/-- **Euler characteristic from the Mayer–Vietoris sequence.** If `H_n(s)`, `H_n(t)` and
`H_n(s ∩ t)` are finite-dimensional for every `n` and zero for every `n > N`, then the alternating
sum of the dimensions of `H_n(X)` over `n ≤ N + 1` is the alternating sum of
`dim H_n(s) + dim H_n(t) - dim H_n(s ∩ t)` over `n ≤ N`. -/
theorem sum_finrank_singularHomology_of_mayerVietoris
    (h : interior s ∪ interior t = Set.univ) (N : ℕ)
    (hs : ∀ n, FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of s)))
    (ht : ∀ n, FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of t)))
    (hst : ∀ n, FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of ↥(s ∩ t))))
    (hs' : ∀ n, N < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of s)))
    (ht' : ∀ n, N < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of t)))
    (hst' : ∀ n, N < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of ↥(s ∩ t)))) :
    ∑ n ∈ Finset.range (N + 2), (-1 : ℤ) ^ n *
        (Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj X) : ℤ) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
          (Module.finrank k
            (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of s)) : ℤ) +
        ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
          (Module.finrank k
            (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of t)) : ℤ) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
          (Module.finrank k
            (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj
              (TopCat.of ↥(s ∩ t))) : ℤ) := by
  sorry

end Field

end TDA.Topology
