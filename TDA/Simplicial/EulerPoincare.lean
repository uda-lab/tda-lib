import TDA.Simplicial.HomologyOrderFree
import TDA.Simplicial.FiniteDimensionalHomology

set_option autoImplicit false

/-!
# The Euler–Poincaré formula for finite simplicial complexes

For a preabstract simplicial complex `K` with finitely many faces and a field `k`, the alternating
face count `∑ᶠ s ∈ K.faces, (-1) ^ (s.card - 1)` equals the alternating sum of the dimensions of
the unreduced simplicial homology `simplicialHomology K k n` in degrees `0, …, N`, for every `N`
with `s.card ≤ N + 1` for all faces `s`. The empty complex is included: both sides are `0`.

With `bₙ` the rank of the boundary `Cₙ₊₁ → Cₙ` and `b₋₁ = 0`, rank–nullity gives
`dim Cₙ = dim Hₙ + bₙ + bₙ₋₁`; the terms `bₙ` cancel in the alternating sum up to `b_N`, which is
`0` because `K` has no face with `N + 2` vertices. `dim Cₙ` is the number of faces with `n + 1`
vertices.

`finsum_faces_eq_sum_finrank_simplicialHomologyOrderFree` states the same formula for
`simplicialHomologyOrderFree`, for an arbitrary vertex type.
-/

namespace TDA.Simplicial

open CategoryTheory Module

universe u v

section Ordered

variable {V : Type u} [LinearOrder V] (K : PreAbstractSimplicialComplex V)
  (k : Type v) [Field k]

omit [LinearOrder V] in
private theorem finite_totalFace (hK : K.faces.Finite) : Finite (TotalFace K) :=
  hK.to_subtype

omit [LinearOrder V] in
/-- The faces with `n + 1` vertices are counted by the finite face set. -/
private theorem natCard_face (hK : K.faces.Finite) (n : ℕ) :
    Nat.card (Face K n) = (hK.toFinset.filter fun s => s.card = n + 1).card := by
  classical
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact Iff.rfl

omit [LinearOrder V] in
/-- The chains in degree `n` have dimension the number of faces with `n + 1` vertices. -/
private theorem finrank_chain (hK : K.faces.Finite) (n : ℕ) :
    finrank k (Chain K k n) = Nat.card (Face K n) := by
  have := finite_totalFace K hK
  have : Fintype (Face K n) := Fintype.ofFinite _
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

set_option backward.isDefEq.respectTransparency false in
/-- The homology in degree `n` and the boundaries of degree `n + 1` chains fill the cycles. -/
private theorem finrank_homology_add (hK : K.faces.Finite) (n : ℕ) :
    finrank k (simplicialHomology K k n) +
        finrank k (LinearMap.range (boundary K k n)) =
      finrank k (simplicialCycles K k n) := by
  have := finite_totalFace K hK
  have hhom := (homologyKernelQuotient.{v,u,v} k
    (simplicialChainComplex K k) n).toLinearEquiv.finrank_eq
  change finrank k (simplicialHomology K k n) =
    finrank k (simplicialCycles K k n ⧸ simplicialBoundaries K k n) at hhom
  have hmap : (simplicialBoundaries K k n).map (simplicialCycles K k n).subtype =
      LinearMap.range (boundary K k n) := by
    ext x
    rw [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_simplicialBoundaries_iff k K n z).1 hz
    · rintro ⟨c, rfl⟩
      have hz : boundary K k n c ∈ simplicialCycles K k n := by
        rcases n with _ | m
        · rw [simplicialCycles_zero]
          trivial
        · rw [simplicialCycles_succ, LinearMap.mem_ker]
          exact congrArg (fun f => f c) (boundary_comp_boundary K k m)
      exact ⟨⟨_, hz⟩, (mem_simplicialBoundaries_iff k K n _).2 ⟨c, rfl⟩, rfl⟩
  rw [hhom, ← hmap, Submodule.finrank_map_subtype_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- Rank–nullity for the boundary `C (n + 1) → C n`. -/
private theorem finrank_cycles_succ_add (hK : K.faces.Finite) (n : ℕ) :
    finrank k (simplicialCycles K k (n + 1)) +
        finrank k (LinearMap.range (boundary K k n)) =
      Nat.card (Face K (n + 1)) := by
  have := finite_totalFace K hK
  rw [simplicialCycles_succ, add_comm, LinearMap.finrank_range_add_finrank_ker,
    finrank_chain K k hK]

private theorem finrank_cycles_zero (hK : K.faces.Finite) :
    finrank k (simplicialCycles K k 0) = Nat.card (Face K 0) := by
  have := finite_totalFace K hK
  rw [simplicialCycles_zero, finrank_top, finrank_chain K k hK]

/-- The alternating sum of the boundary ranks `bₙ + bₙ₋₁` telescopes to `(-1) ^ N * b_N`. -/
private theorem sum_telescope (r : ℕ → ℤ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ n * (r n + Nat.rec (motive := fun _ => ℤ) 0 (fun m _ => r m) n) =
      (-1) ^ N * r N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [pow_succ]
    ring

/-- **Euler–Poincaré formula.** For a preabstract simplicial complex `K` with finitely many faces,
a field `k` and a degree `N` such that every face has at most `N + 1` vertices, the alternating
face count of `K` is the alternating sum of the dimensions of its unreduced simplicial homology
over `k` in degrees `0, …, N`. -/
theorem finsum_faces_eq_sum_finrank_simplicialHomology (hK : K.faces.Finite) (N : ℕ)
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card - 1) =
      ∑ n ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ n * (finrank k (simplicialHomology K k n) : ℤ) := by
  classical
  let r : ℕ → ℤ := fun n => finrank k (LinearMap.range (boundary K k n))
  -- `dim Cₙ = dim Hₙ + bₙ + bₙ₋₁`.
  have hdeg : ∀ n, (Nat.card (Face K n) : ℤ) =
      finrank k (simplicialHomology K k n) +
        (r n + Nat.rec (motive := fun _ => ℤ) 0 (fun m _ => r m) n) := by
    intro n
    have h1 := finrank_homology_add K k hK n
    rcases n with _ | m
    · rw [← finrank_cycles_zero K k hK, ← h1]
      push_cast
      simp [r]
    · rw [← finrank_cycles_succ_add K k hK m, ← h1]
      push_cast
      simp [r]
      ring
  -- No face has `N + 2` vertices, so `b_N = 0`.
  have hrN : r N = 0 := by
    have : IsEmpty (Face K (N + 1)) :=
      ⟨fun s => by have := hN s.1 s.2.1; omega⟩
    simp [r, LinearMap.range_eq_bot.2 (Subsingleton.elim _ _)]
  -- The alternating face count.
  have hfaces : ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card - 1) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (Nat.card (Face K n) : ℤ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hK]
    rw [← Finset.sum_fiberwise_of_maps_to (s := hK.toFinset) (t := Finset.range (N + 1))
      (g := fun s : Finset V => s.card - 1) (f := fun s => (-1 : ℤ) ^ (s.card - 1))
      fun s hs => by
        rw [Set.Finite.mem_toFinset] at hs
        have := hN s hs
        rw [Finset.mem_range]
        omega]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hset : hK.toFinset.filter (fun s => s.card - 1 = n) =
        hK.toFinset.filter (fun s => s.card = n + 1) := by
      refine Finset.filter_congr fun s hs => ?_
      rw [Set.Finite.mem_toFinset] at hs
      have := (K.isRelLowerSet_faces hs).1.card_pos
      omega
    rw [hset, natCard_face K hK n, Finset.sum_congr rfl fun s hs =>
      show (-1 : ℤ) ^ (s.card - 1) = (-1) ^ n by
        rw [(Finset.mem_filter.1 hs).2, Nat.add_sub_cancel],
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hfaces, Finset.sum_congr rfl fun n _ => by rw [hdeg n, mul_add],
    Finset.sum_add_distrib, sum_telescope r N, hrN, mul_zero, add_zero]

end Ordered

section OrderFree

variable {V : Type u} (K : PreAbstractSimplicialComplex V) (k : Type v) [Field k]

/-- **Euler–Poincaré formula** for the homology with the vertex order chosen internally: for a
preabstract simplicial complex `K` on an arbitrary vertex type with finitely many faces and every
face having at most `N + 1` vertices, the alternating face count is the alternating sum of the
dimensions of `simplicialHomologyOrderFree K k n` in degrees `0, …, N`. -/
theorem finsum_faces_eq_sum_finrank_simplicialHomologyOrderFree (hK : K.faces.Finite) (N : ℕ)
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card - 1) =
      ∑ n ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ n * (finrank k (simplicialHomologyOrderFree K k n) : ℤ) := by
  let _ : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  simp only [finrank_simplicialHomologyOrderFree_eq]
  exact finsum_faces_eq_sum_finrank_simplicialHomology K k hK N hN

end OrderFree

end TDA.Simplicial
