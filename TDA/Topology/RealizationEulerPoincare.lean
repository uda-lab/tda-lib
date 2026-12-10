import TDA.Topology.MayerVietorisEuler
import TDA.Topology.VertexCover
import TDA.Simplicial.EulerPoincare

/-!
# The singular Euler–Poincaré formula for realizations of finite complexes

Let `V` be a finite type, `K` a preabstract simplicial complex on `V` (it has finitely many
faces) and `N` a natural number such that every face of `K` has at most `N + 1` vertices. Write `Hₙ(Realization K; M)` for the
singular homology `((singularHomologyFunctor (ModuleCat k) n).obj M).obj (TopCat.of
(Realization K))` of the realization with coefficients in a `k`-module `M`, where the ring `k`
lies in the universe of `V`.

* `Hₙ(Realization K; M) = 0` for every `n > N`
  (`isZero_singularHomology_realization`).
* Over a division ring `k`, `Hₙ(Realization K; k)` is finite-dimensional for every `n`
  (`finiteDimensional_singularHomology_realization`), and in `ℤ`
  `∑_{n ≤ N} (-1)ⁿ dim Hₙ(Realization K; k) = ∑ᶠ s ∈ K.faces, (-1) ^ (s.card - 1)`
  (`sum_finrank_singularHomology_realization`).
* Over a field `k`, the alternating sums over the degrees `0, …, N` of the dimensions of the
  singular homology of the realization and of the simplicial homology
  `TDA.Simplicial.simplicialHomologyOrderFree K k n` agree
  (`sum_finrank_singularHomology_realization_eq_sum_finrank_simplicialHomologyOrderFree`). This
  is an equality of alternating sums only.

The complex with no faces is included: its realization is empty. The proofs induct on a finite set
of vertices containing every face. For a vertex `v` with `{v} ∈ K`, the realization is covered by
the open sets `vertexComplement K v` and `coordinateStar K v`
(`TDA.Topology.Realization.interior_vertexComplement_union_interior_coordinateStar`); the first is
homotopy equivalent to the realization of `deletion K {v}`, the second is contractible, and their
intersection is homotopy equivalent to the realization of `link K v`, whose faces have at most
`N` vertices. The Mayer–Vietoris statements of `TDA.Topology.MayerVietorisEuler` and the recursion
`TDA.Simplicial.finsum_faces_eq_deletion_add_one_sub_link` of the alternating face count complete
the induction.
-/

namespace TDA.Topology

open CategoryTheory Limits AlgebraicTopology TDA.Simplicial

universe u

variable {V : Type u} [Finite V]

/-- Induction over complexes on a finite type: a property that holds for every complex with no
faces, and that holds for `K` whenever `{v} ∈ K` and it holds for `deletion K {v}` and
`link K v`, holds for every complex. -/
private theorem induction_deletion_link [DecidableEq V]
    {P : PreAbstractSimplicialComplex V → Prop}
    (empty : ∀ K : PreAbstractSimplicialComplex V, (∀ s, s ∉ K) → P K)
    (step : ∀ (K : PreAbstractSimplicialComplex V) (v : V), ({v} : Finset V) ∈ K →
      P (deletion K {v}) → P (link K v) → P K)
    (K : PreAbstractSimplicialComplex V) : P K := by
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (S : Finset V) (K : PreAbstractSimplicialComplex V), (∀ s ∈ K, s ⊆ S) → P K from
    h Finset.univ K fun s _ => Finset.subset_univ s
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro K hK
    exact empty K fun s hs =>
      (K.isRelLowerSet_faces hs).1.ne_empty (Finset.subset_empty.mp (hK s hs))
  | insert v S hvS ih =>
    intro K hK
    by_cases hv : ({v} : Finset V) ∈ K
    · refine step K v hv (ih _ fun s hs w hw => ?_) (ih _ fun s hs w hw => ?_)
      · rcases Finset.mem_insert.mp (hK s hs.1 hw) with rfl | h
        · exact absurd (Finset.singleton_subset_iff.mpr hw) hs.2
        · exact h
      · rcases Finset.mem_insert.mp (hK _ hs.2.2 (Finset.mem_insert_of_mem hw)) with rfl | h
        · exact absurd hw hs.2.1
        · exact h
    · refine ih K fun s hs w hw => ?_
      rcases Finset.mem_insert.mp (hK s hs hw) with rfl | h
      · exact absurd ((K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hw)
          (Finset.singleton_nonempty _)) hv
      · exact h

omit [Finite V] in
/-- A complex with no faces has an empty realization. -/
private theorem isEmpty_realization_of_forall_notMem {K : PreAbstractSimplicialComplex V}
    (hK : ∀ s, s ∉ K) : IsEmpty (TopCat.of (Realization K)) :=
  ⟨fun p => hK _ p.property⟩

omit [Finite V] in
/-- If every face of `K` has at most `N + 1` vertices, every face of `link K v` has at most `N`
vertices. -/
private theorem card_le_of_mem_link [DecidableEq V] {K : PreAbstractSimplicialComplex V} {v : V}
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) {s : Finset V} (hs : s ∈ link K v) :
    s.card ≤ N := by
  have := hN _ hs.2.2
  rw [Finset.card_insert_of_notMem hs.2.1] at this
  omega

/-- Vanishing in the form used by the induction: if every face has at most `N` vertices, the
homology vanishes in every degree `n ≥ N`. -/
private theorem isZero_singularHomology_realization_aux {k : Type u} [Ring k]
    (M : ModuleCat.{u} k) (K : PreAbstractSimplicialComplex V) :
    ∀ N, (∀ s ∈ K.faces, s.card ≤ N) → ∀ n, N ≤ n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj
        (TopCat.of (Realization K))) := by
  classical
  refine induction_deletion_link (P := fun K => ∀ N, (∀ s ∈ K.faces, s.card ≤ N) → ∀ n, N ≤ n →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj
        (TopCat.of (Realization K)))) ?_ ?_ K
  · intro K hK N _ n _
    have := isEmpty_realization_of_forall_notMem hK
    exact isZero_singularHomology_of_isEmpty M _ n
  · intro K v hv hdel hlink N hN n hn
    obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := hN _ hv; simp at this; omega⟩
    have hstar : ContractibleSpace (TopCat.of ↥(Realization.coordinateStar K v)) :=
      Realization.contractibleSpace_coordinateStar hv
    refine isZero_singularHomology_of_mayerVietoris (X := TopCat.of (Realization K))
      (Realization.vertexComplement K v) (Realization.coordinateStar K v) M
      (Realization.interior_vertexComplement_union_interior_coordinateStar v) N
      (fun n hn => ?_) (fun n hn => ?_) (fun n hn => ?_) n (by omega)
    · exact (hdel (N + 1) (fun s hs => hN s hs.1) n hn).of_iso
        (singularHomologyIsoOfHomotopyEquiv M n (Realization.deletionHomotopyEquiv K v))
    · exact isZero_singularHomology_of_contractibleSpace M _ (by omega)
    · exact (hlink N (fun s hs => card_le_of_mem_link hN hs) n hn).of_iso
        (singularHomologyIsoOfHomotopyEquiv M n (Realization.linkHomotopyEquiv K v))

/-- **Vanishing above the dimension.** For a finite type `V`, a complex `K` on `V` whose faces
have at most `N + 1` vertices, a ring `k` in the universe of `V` and a `k`-module `M`, the singular
homology of `Realization K` with coefficients in `M` vanishes in every degree `n > N`. -/
theorem isZero_singularHomology_realization {k : Type u} [Ring k] (M : ModuleCat.{u} k)
    (K : PreAbstractSimplicialComplex V) (N : ℕ) (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    (n : ℕ) (hn : N < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj
      (TopCat.of (Realization K))) :=
  isZero_singularHomology_realization_aux M K (N + 1) hN n hn

/-- **Finiteness.** For a finite type `V`, a complex `K` on `V` and a division ring `k` in the
universe of `V`, the singular homology of `Realization K` with coefficients in `k` is
finite-dimensional in every degree. -/
theorem finiteDimensional_singularHomology_realization (k : Type u) [DivisionRing k]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    FiniteDimensional k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k)).obj (TopCat.of (Realization K))) := by
  classical
  revert n
  refine induction_deletion_link (P := fun K => ∀ n, FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (Realization K)))) ?_ ?_ K
  · intro K hK n
    have := isEmpty_realization_of_forall_notMem hK
    have := (ModuleCat.isZero_iff_subsingleton).1
      (isZero_singularHomology_of_isEmpty (ModuleCat.of k k) (TopCat.of (Realization K)) n)
    infer_instance
  · intro K v hv hdel hlink n
    have hstar : ContractibleSpace (TopCat.of ↥(Realization.coordinateStar K v)) :=
      Realization.contractibleSpace_coordinateStar hv
    refine finiteDimensional_singularHomology_of_mayerVietoris (X := TopCat.of (Realization K))
      (Realization.vertexComplement K v) (Realization.coordinateStar K v) (ModuleCat.of k k)
      (Realization.interior_vertexComplement_union_interior_coordinateStar v)
      (fun n => ?_) (fun n => ?_) (fun n => ?_) n
    · have := hdel n
      exact Module.Finite.equiv (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of k k) n
        (Realization.deletionHomotopyEquiv K v)).toLinearEquiv.symm
    · exact finiteDimensional_singularHomology_of_contractibleSpace k _ n
    · have := hlink n
      exact Module.Finite.equiv (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of k k) n
        (Realization.linkHomotopyEquiv K v)).toLinearEquiv.symm

/-- **Singular Euler–Poincaré formula.** For a finite type `V`, a complex `K` on `V` whose faces
have at most `N + 1` vertices and a division ring `k` in the universe of `V`, the alternating sum
over the degrees `0, …, N` of the dimensions of the singular homology of `Realization K` with
coefficients in `k` is the alternating face count of `K`. -/
theorem sum_finrank_singularHomology_realization (k : Type u) [DivisionRing k]
    (K : PreAbstractSimplicialComplex V) (N : ℕ) (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
        (Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
          (ModuleCat.of k k)).obj (TopCat.of (Realization K))) : ℤ) =
      ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card - 1) := by
  classical
  revert N
  refine induction_deletion_link (P := fun K => ∀ N, (∀ s ∈ K.faces, s.card ≤ N + 1) →
      ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
        (Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
          (ModuleCat.of k k)).obj (TopCat.of (Realization K))) : ℤ) =
      ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card - 1)) ?_ ?_ K
  · intro K hK N _
    have := isEmpty_realization_of_forall_notMem hK
    have hfaces : K.faces = ∅ := Set.eq_empty_of_forall_notMem hK
    rw [hfaces, finsum_mem_empty]
    refine Finset.sum_eq_zero fun n _ => ?_
    have := (ModuleCat.isZero_iff_subsingleton).1
      (isZero_singularHomology_of_isEmpty (ModuleCat.of k k) (TopCat.of (Realization K)) n)
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  · intro K v hv hdel hlink N hN
    have hstar : ContractibleSpace (TopCat.of ↥(Realization.coordinateStar K v)) :=
      Realization.contractibleSpace_coordinateStar hv
    have hdelN : ∀ s ∈ (deletion K {v}).faces, s.card ≤ N + 1 := fun s hs => hN s hs.1
    have hs : ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (Module.finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
          (TopCat.of ↥(Realization.vertexComplement K v))) : ℤ) =
        ∑ᶠ s ∈ (deletion K {v}).faces, (-1 : ℤ) ^ (s.card - 1) := by
      rw [← hdel N hdelN]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [finrank_singularHomology_eq_of_homotopyEquiv (ModuleCat.of k k) n
        (Realization.deletionHomotopyEquiv K v)]
    have hst : ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (Module.finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
          (TopCat.of ↥(Realization.vertexComplement K v ∩ Realization.coordinateStar K v))) :
          ℤ) =
        ∑ᶠ s ∈ (link K v).faces, (-1 : ℤ) ^ (s.card - 1) := by
      rw [← hlink N fun s hs => (card_le_of_mem_link hN hs).trans N.le_succ]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [finrank_singularHomology_eq_of_homotopyEquiv (ModuleCat.of k k) n
        (Realization.linkHomotopyEquiv K v)]
    have hMV := sum_finrank_singularHomology_of_mayerVietoris (X := TopCat.of (Realization K))
      (Realization.vertexComplement K v) (Realization.coordinateStar K v) (ModuleCat.of k k)
      (Realization.interior_vertexComplement_union_interior_coordinateStar v) N
      (fun n => finiteDimensional_singularHomology_realization (V := V) k _ n |>.equiv
        (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of k k) n
          (Realization.deletionHomotopyEquiv K v)).toLinearEquiv.symm)
      (fun n => finiteDimensional_singularHomology_of_contractibleSpace k _ n)
      (fun n => finiteDimensional_singularHomology_realization (V := V) k _ n |>.equiv
        (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of k k) n
          (Realization.linkHomotopyEquiv K v)).toLinearEquiv.symm)
      (fun n hn => (isZero_singularHomology_realization (ModuleCat.of k k) _ N hdelN n hn).of_iso
        (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of k k) n
          (Realization.deletionHomotopyEquiv K v)))
      (fun n hn => isZero_singularHomology_of_contractibleSpace (ModuleCat.of k k) _ (by omega))
    rw [hs, hst, sum_range_finrank_singularHomology_of_contractibleSpace k
        (TopCat.of ↥(Realization.coordinateStar K v)) N,
      sum_range_finrank_singularHomology_eq_of_le (ModuleCat.of k k) _ N.le_succ
        (isZero_singularHomology_realization (ModuleCat.of k k) K N hN)] at hMV
    rw [hMV, finsum_faces_eq_deletion_add_one_sub_link (Set.toFinite _) hv]

/-- **Singular and simplicial Euler characteristics agree.** For a finite type `V`, a complex
`K` on `V` whose faces have at most `N + 1` vertices and a field `k` in the universe of `V`, the
alternating sum over the degrees `0, …, N` of the dimensions of the singular homology of
`Realization K` with coefficients in `k` equals that of the simplicial homology
`simplicialHomologyOrderFree K k n`. Only the alternating sums are compared. -/
theorem sum_finrank_singularHomology_realization_eq_sum_finrank_simplicialHomologyOrderFree
    (k : Type u) [Field k] (K : PreAbstractSimplicialComplex V) (N : ℕ)
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
        (Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
          (ModuleCat.of k k)).obj (TopCat.of (Realization K))) : ℤ) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
        (Module.finrank k (simplicialHomologyOrderFree K k n) : ℤ) := by
  rw [sum_finrank_singularHomology_realization k K N hN]
  exact finsum_faces_eq_sum_finrank_simplicialHomologyOrderFree K k (Set.toFinite _) N hN

end TDA.Topology
