import TDA.Topology.SmallChainsQuasiIso
import TDA.Topology.SingularHomologyBasic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Dimension statements from the singular Mayer–Vietoris sequence

Let `X` be a topological space, `s` and `t` subsets of `X` whose interiors cover `X`, `k` a ring
and `M` a `k`-module. Write `Hₙ(Y)` for the singular homology
`((singularHomologyFunctor (ModuleCat k) n).obj M).obj Y` with coefficients in `M`, of
`Y = s`, `t`, `s ∩ t` (with the subspace topology) or `X`. The exact Mayer–Vietoris sequence

`⋯ ⟶ H_{n+1}(X) ⟶ H_n(s ∩ t) ⟶ H_n(s) ⊞ H_n(t) ⟶ H_n(X) ⟶ H_{n-1}(s ∩ t) ⟶ ⋯ ⟶ H_0(X) ⟶ 0`

of `TDA.Topology.SmallChainsQuasiIso`, which ends with the epimorphism
`epi_mayerVietorisSumMap_zero`, gives the following statements.

* **Vanishing.** If `Hₙ(s) = 0`, `Hₙ(t) = 0` and (`n = 0` or `Hₙ₋₁(s ∩ t) = 0`), then
  `Hₙ(X) = 0` (`isZero_singularHomology_zero_of_mayerVietoris`,
  `isZero_singularHomology_succ_of_mayerVietoris`). Hence if `Hₙ(s)` and `Hₙ(t)` vanish for
  `n > N` and `Hₙ(s ∩ t)` vanishes for `n ≥ N`, then `Hₙ(X)` vanishes for `n > N`
  (`isZero_singularHomology_of_mayerVietoris`).
* **Finiteness**, over a division ring `k`. If `Hₙ(s)` and `Hₙ(t)` are finite-dimensional and
  (`n = 0` or `Hₙ₋₁(s ∩ t)` is finite-dimensional), then `Hₙ(X)` is finite-dimensional
  (`finiteDimensional_singularHomology_zero_of_mayerVietoris`,
  `finiteDimensional_singularHomology_succ_of_mayerVietoris`,
  `finiteDimensional_singularHomology_of_mayerVietoris` for all degrees at once).
* **Euler characteristic**, over a division ring `k`. If `Hₙ(s)`, `Hₙ(t)` and `Hₙ(s ∩ t)` are
  finite-dimensional for every `n` and `Hₙ(s)`, `Hₙ(t)` vanish for every `n > N`, then in `ℤ`
  `∑_{n ≤ N+1} (-1)ⁿ dim Hₙ(X) = ∑_{n ≤ N} (-1)ⁿ dim Hₙ(s) + ∑_{n ≤ N} (-1)ⁿ dim Hₙ(t)
  - ∑_{n ≤ N} (-1)ⁿ dim Hₙ(s ∩ t)` (`sum_finrank_singularHomology_of_mayerVietoris`). If
  moreover `Hₙ(s ∩ t)` vanishes for every `n > N`, then `Hₙ(X)` vanishes for every `n > N + 1`,
  so the left side is the alternating sum over all degrees in which `Hₙ(X)` can be nonzero.

Euler characteristics are expressed as alternating sums of dimensions over the degrees
`0, …, N`, the form of `TDA.Simplicial.finsum_faces_eq_sum_finrank_simplicialHomology`.
Such a sum does not change when the bound is enlarged past the degrees in which the homology
vanishes (`sum_range_finrank_singularHomology_eq_of_le`); for a contractible space and
coefficients in a division ring `k` it is `1` for every bound
(`sum_range_finrank_singularHomology_of_contractibleSpace`).
-/

namespace TDA.Topology

open CategoryTheory Limits AlgebraicTopology

universe u

/-- A zero module has rank `0`. -/
private theorem finrank_eq_zero_of_isZero {k : Type u} [Ring k] [Nontrivial k]
    {A : ModuleCat.{u} k} (hA : IsZero A) : Module.finrank k A = 0 := by
  have := (ModuleCat.isZero_iff_subsingleton).1 hA
  rw [Module.finrank, rank_subsingleton', map_zero]

/-- The biproduct of two zero modules is zero. -/
private theorem isZero_biprod {k : Type u} [Ring k] {A B : ModuleCat.{u} k} (hA : IsZero A)
    (hB : IsZero B) : IsZero (A ⊞ B) :=
  (IsZero.iff_id_eq_zero _).2 (biprod.hom_ext _ _ (hA.eq_of_tgt _ _) (hB.eq_of_tgt _ _))

/-- The biproduct of two finite modules is finite. -/
private theorem finite_biprod {k : Type u} [Ring k] {A B : ModuleCat.{u} k}
    (hA : Module.Finite k A) (hB : Module.Finite k B) : Module.Finite k ↑(A ⊞ B) := by
  have := hA
  have := hB
  exact Module.Finite.equiv (M := ↑A × ↑B) (ModuleCat.biprodIsoProd A B).toLinearEquiv.symm

/-- The rank of a biproduct of finite-dimensional modules is the sum of the ranks. -/
private theorem finrank_biprod {k : Type u} [DivisionRing k] {A B : ModuleCat.{u} k}
    [Module.Finite k A] [Module.Finite k B] :
    Module.finrank k ↑(A ⊞ B) = Module.finrank k A + Module.finrank k B :=
  (ModuleCat.biprodIsoProd A B).toLinearEquiv.finrank_eq.trans Module.finrank_prod

/-- In an exact sequence `A ⟶ B ⟶ C` of modules over a division ring with `B`
finite-dimensional, the rank of `B` is the sum of the ranks of the two maps. -/
private theorem finrank_eq_add_of_exact {k : Type u} [DivisionRing k]
    {A B C : ModuleCat.{u} k} {φ : A ⟶ B} {ψ : B ⟶ C} {w : φ ≫ ψ = 0}
    (hS : (ShortComplex.mk φ ψ w).Exact) [Module.Finite k B] :
    Module.finrank k B =
      Module.finrank k (LinearMap.range φ.hom) + Module.finrank k (LinearMap.range ψ.hom) := by
  rw [hS.moduleCat_range_eq_ker, add_comm]
  exact (LinearMap.finrank_range_add_finrank_ker ψ.hom).symm

/-- The alternating sum of a sequence `c` with `c 0 = g 0` and `c (n + 1) = g (n + 1) + d n`. -/
private theorem sum_alternating_of_eq_add (c g d : ℕ → ℤ) (hc0 : c 0 = g 0)
    (hc : ∀ n, c (n + 1) = g (n + 1) + d n) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 2), (-1 : ℤ) ^ n * c n =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (g n - d n) + (-1) ^ (N + 1) * g (N + 1) := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, hc]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N + 1), hc]
    ring


/-- The alternating sum of the dimensions of the singular homology of a space `Y` over the
degrees `0, …, N` does not change when the bound is enlarged to `N' ≥ N`, provided the homology
vanishes in every degree `n > N`. -/
theorem sum_range_finrank_singularHomology_eq_of_le {k : Type u} [Ring k] [Nontrivial k]
    (M : ModuleCat.{u} k) (Y : TopCat.{u}) {N N' : ℕ} (hNN' : N ≤ N')
    (hY : ∀ n, N < n → IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj Y)) :
    ∑ n ∈ Finset.range (N' + 1), (-1 : ℤ) ^ n *
        (Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj Y) : ℤ) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
        (Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj Y) : ℤ) := by
  induction N', hNN' using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih, finrank_eq_zero_of_isZero (hY _ (by omega)), Nat.cast_zero,
      mul_zero, add_zero]

/-- The alternating sum of the dimensions of the singular homology of a contractible space with
coefficients in a division ring `k` over the degrees `0, …, N` is `1`. -/
theorem sum_range_finrank_singularHomology_of_contractibleSpace (k : Type u) [DivisionRing k]
    (Y : TopCat.{u}) [ContractibleSpace Y] (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (Module.finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj Y) : ℤ) =
      1 := by
  rw [sum_range_finrank_singularHomology_eq_of_le (ModuleCat.of k k) Y (Nat.zero_le N)
    fun n hn => isZero_singularHomology_of_contractibleSpace _ Y (Nat.pos_iff_ne_zero.1 hn)]
  simp [finrank_singularHomology_zero_of_contractibleSpace]

section Vanishing

variable {k : Type u} [Ring k] {X : TopCat.{u}} (s t : Set X) (M : ModuleCat.{u} k)

/-- **Mayer–Vietoris vanishing in degree `0`.** If `H_0(s) = 0` and `H_0(t) = 0`, then
`H_0(X) = 0`. -/
theorem isZero_singularHomology_zero_of_mayerVietoris (h : interior s ∪ interior t = Set.univ)
    (hs : IsZero (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj (TopCat.of s)))
    (ht : IsZero (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj (TopCat.of t))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj X) := by
  have := epi_mayerVietorisSumMap_zero s t M h
  exact IsZero.of_epi (mayerVietorisSumMap s t M 0) (isZero_biprod hs ht)

/-- **Mayer–Vietoris vanishing in degree `n + 1`.** If `H_{n+1}(s) = 0`, `H_{n+1}(t) = 0` and
`H_n(s ∩ t) = 0`, then `H_{n+1}(X) = 0`. -/
theorem isZero_singularHomology_succ_of_mayerVietoris (h : interior s ∪ interior t = Set.univ)
    (n : ℕ)
    (hs : IsZero (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj (TopCat.of s)))
    (ht : IsZero (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj (TopCat.of t)))
    (hst : IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of ↥(s ∩ t)))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj X) :=
  (mayerVietoris_exact_space s t M h n).isZero_X₂_iff.2
    ⟨(isZero_biprod hs ht).eq_of_src _ _, hst.eq_of_tgt _ _⟩

/-- **Mayer–Vietoris vanishing above a degree.** If `H_n(s)` and `H_n(t)` vanish for every
`n > N` and `H_n(s ∩ t)` vanishes for every `n ≥ N`, then `H_n(X)` vanishes for every `n > N`. -/
theorem isZero_singularHomology_of_mayerVietoris (h : interior s ∪ interior t = Set.univ)
    (N : ℕ)
    (hs : ∀ n, N < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of s)))
    (ht : ∀ n, N < n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of t)))
    (hst : ∀ n, N ≤ n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of ↥(s ∩ t))))
    (n : ℕ) (hn : N < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj X) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isZero_singularHomology_succ_of_mayerVietoris s t M h m (hs _ hn) (ht _ hn)
    (hst _ (by omega))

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
  have := finite_biprod hs ht
  exact Module.Finite.of_surjective (mayerVietorisSumMap s t M 0).hom
    ((ModuleCat.epi_iff_surjective _).1 (epi_mayerVietorisSumMap_zero s t M h))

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
  have := finite_biprod hs ht
  let g := (mayerVietorisδ s t M h n).hom
  have : Module.Finite k (LinearMap.ker g) := by
    rw [← (mayerVietoris_exact_space s t M h n).moduleCat_range_eq_ker]
    infer_instance
  have : Module.Finite k (_ ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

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
  cases n with
  | zero => exact finiteDimensional_singularHomology_zero_of_mayerVietoris s t M h (hs 0) (ht 0)
  | succ n =>
    exact finiteDimensional_singularHomology_succ_of_mayerVietoris s t M h n (hs _) (ht _) (hst n)

/-- **Euler characteristic from the Mayer–Vietoris sequence.** If `H_n(s)`, `H_n(t)` and
`H_n(s ∩ t)` are finite-dimensional for every `n` and `H_n(s)`, `H_n(t)` vanish for every
`n > N`, then the alternating sum of the dimensions of `H_n(X)` over `n ≤ N + 1` is the sum of
the alternating sums of the dimensions of `H_n(s)` and of `H_n(t)` over `n ≤ N`, minus that of
`H_n(s ∩ t)` over `n ≤ N`. -/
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
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of t))) :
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
  have hX := finiteDimensional_singularHomology_of_mayerVietoris s t M h hs ht hst
  let g : ℕ → ℤ := fun n => Module.finrank k (LinearMap.range (mayerVietorisSumMap s t M n).hom)
  let d : ℕ → ℤ := fun n => Module.finrank k (LinearMap.range (mayerVietorisδ s t M h n).hom)
  let f : ℕ → ℤ := fun n =>
    Module.finrank k (LinearMap.range (mayerVietorisInterMap s t M n).hom)
  -- Exactness at `H_n(s ∩ t)`, at `H_n(s) ⊞ H_n(t)` and at `H_{n+1}(X)`.
  have hI (n : ℕ) : (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of ↥(s ∩ t))) : ℤ) =
      d n + f n := by
    have := hst n
    simp only [d, f]
    exact_mod_cast finrank_eq_add_of_exact (mayerVietoris_exact_inter s t M h n)
  have hB (n : ℕ) : (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of s)) : ℤ) +
      Module.finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of t)) =
      f n + g n := by
    have := hs n
    have := ht n
    have := finite_biprod (hs n) (ht n)
    have := finrank_eq_add_of_exact (mayerVietoris_exact_sum s t M h n)
    rw [finrank_biprod] at this
    simp only [f, g]
    exact_mod_cast this
  have hc (n : ℕ) : (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj M).obj X) : ℤ) =
      g (n + 1) + d n := by
    have := hX (n + 1)
    simp only [g, d]
    exact_mod_cast finrank_eq_add_of_exact (mayerVietoris_exact_space s t M h n)
  -- `H_0(s) ⊞ H_0(t) ⟶ H_0(X)` is surjective.
  have hc0 : (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj M).obj X) : ℤ) = g 0 := by
    have hsurj := (ModuleCat.epi_iff_surjective _).1 (epi_mayerVietorisSumMap_zero s t M h)
    have htop : LinearMap.range (mayerVietorisSumMap s t M 0).hom = ⊤ :=
      LinearMap.range_eq_top.2 hsurj
    simp only [g]
    rw [htop, finrank_top]
  -- `H_{N+1}(s) ⊞ H_{N+1}(t) = 0`.
  have hg : g (N + 1) = 0 := by
    have := finite_biprod (hs (N + 1)) (ht (N + 1))
    have hle := LinearMap.finrank_range_le (mayerVietorisSumMap s t M (N + 1)).hom
    rw [finrank_eq_zero_of_isZero (isZero_biprod (hs' _ N.lt_succ_self) (ht' _ N.lt_succ_self)),
      Nat.le_zero] at hle
    simp only [g, hle, Nat.cast_zero]
  refine (sum_alternating_of_eq_add _ g d hc0 hc N).trans ?_
  rw [hg, mul_zero, add_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  linear_combination (-1 : ℤ) ^ n * hI n - (-1 : ℤ) ^ n * hB n

end Field

end TDA.Topology
