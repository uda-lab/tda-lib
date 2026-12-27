import TDA.Simplicial.FiniteCycles
import Mathlib.Data.ZMod.Defs

set_option autoImplicit false

/-!
# Boundary coordinates over the binary field

Over `F = ZMod 2` the boundary matrix of `TDA.Simplicial.FiniteCoordinates` is the incidence
matrix of faces (`boundaryMatrix_binary`). The boundary of a binary `(d + 1)`-chain at a `d`-face
is therefore the sum of its values over the `(d + 1)`-faces containing that face
(`boundary_apply_binary`), and a chain is a cycle exactly when all these sums vanish
(`mem_coordinateCycles_binary`).
-/

open scoped Matrix

namespace TDA.Simplicial

/-- The binary coefficient field. -/
abbrev Localization.F : Type := ZMod 2

open TDA.Simplicial.Localization

section Binary

variable {V : Type*} [LinearOrder V] (K : PreAbstractSimplicialComplex V) (d : ℕ)
  [Fintype (Face K (d + 1))] [DecidableEq (Face K (d + 1))] [Finite (Face K d)]

/-- Over `F` the boundary matrix is the incidence matrix of faces. -/
theorem boundaryMatrix_binary (τ : Face K d) (σ : Face K (d + 1)) :
    boundaryMatrix K F d τ σ = if τ.1 ⊆ σ.1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨v, hvσ, hvτ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := τ.1) (t := σ.1) (by rw [τ.2.2, σ.2.2]; omega)
    have hv : v ∈ Set.range (σ.1.orderEmbOfFin σ.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hvσ
    obtain ⟨i, hi⟩ := hv
    have hdel : deletedFace K d σ i = τ := by
      apply Subtype.ext
      change σ.1.erase (σ.1.orderEmbOfFin σ.2.2 i) = τ.1
      rw [hi]
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        exact Finset.mem_erase.mpr ⟨fun hav => hvτ (hav ▸ ha), h ha⟩
      · rw [Finset.card_erase_of_mem hvσ, τ.2.2, σ.2.2]
        omega
    rw [← hdel, boundaryMatrix_deletedFace]
    have hneg : (-1 : F) = 1 := rfl
    rw [hneg, one_pow]
  · apply boundaryMatrix_eq_zero_of_not_deletedFace
    intro i hi
    apply h
    rw [← hi]
    exact Finset.erase_subset _ _

/-- Over `F` the boundary of a `(d + 1)`-chain at a `d`-face is the sum of its values over the
`(d + 1)`-faces containing that face. -/
theorem boundary_apply_binary (x : Face K (d + 1) → F) (τ : Face K d) :
    (coordinateBoundaryToCycles K F d x : Face K d → F) τ =
      ∑ σ, if τ.1 ⊆ σ.1 then x σ else 0 := by
  rw [coordinateBoundaryToCycles_coe]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [boundaryMatrix_binary]
  split_ifs <;> simp

omit [DecidableEq (Face K (d + 1))] in
/-- Over `F` a `(d + 1)`-chain is a cycle exactly when, at each `d`-face, its values over the
`(d + 1)`-faces containing that face sum to zero. -/
theorem mem_coordinateCycles_binary (x : Face K (d + 1) → F) :
    x ∈ coordinateCycles K F (d + 1) ↔
      ∀ τ : Face K d, ∑ σ : Face K (d + 1), (if τ.1 ⊆ σ.1 then x σ else 0) = 0 := by
  classical
  rw [mem_coordinateCycles_succ_iff, funext_iff]
  refine forall_congr' fun τ => ?_
  rw [← boundary_apply_binary, coordinateBoundaryToCycles_coe, Pi.zero_apply]

end Binary

end TDA.Simplicial
