import TDA.Simplicial.Patch.Boundary
import TDA.Simplicial.FiniteHomology
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

open TDA.Simplicial
open scoped Matrix

namespace TDA.Simplicial.Patch

variable {r c : ℕ}

private theorem loop_zero (P : Ports r c) : loop P (0 : Fin r → F) = 0 := by
  funext e
  cases e with
  | inl row => rfl
  | inr rest => cases rest <;> rfl

private theorem coordinateBoundaries_bot (P : Ports r c)
    [Fintype (Face (K P) 3)] [DecidableEq (Face (K P) 3)] :
    coordinateBoundaries (K P) F 2 = ⊥ := by
  classical
  have hEmpty : IsEmpty (Face (K P) 3) := ⟨fun f => by
    have hle := card_le_three_of_mem P f.2.1
    have hcard := f.2.2
    omega⟩
  ext z
  simp only [Submodule.mem_bot]
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := (mem_coordinateBoundaries_iff (K P) F 2 z).mp hz
    have hxzero : x = 0 := by
      funext f
      exact False.elim (hEmpty.false f)
    apply Subtype.ext
    simpa [hxzero] using hx.symm
  · intro hz
    subst z
    exact (coordinateBoundaries (K P) F 2).zero_mem

private noncomputable def kernelCycles (P : Ports r c) :
    LinearMap.ker (Matrix.toLin' (mat P)) ≃ₗ[F]
      coordinateCycles (K P) F 2 := by
  classical
  letI : Fintype (Face (K P) 2) := faceFintypeOfTotalFinite (K P) 2
  letI : Fintype (Face (K P) 3) := faceFintypeOfTotalFinite (K P) 3
  let reindex : (Tri P → F) ≃ₗ[F] (Face (K P) 2 → F) :=
    LinearEquiv.funCongrLeft F F (triEquiv P).symm
  let fillCoords : (Fin c → F) →ₗ[F] (Face (K P) 2 → F) :=
    reindex.toLinearMap.comp (fillLinear P)
  let fillCycles : LinearMap.ker (Matrix.toLin' (mat P)) →ₗ[F]
      coordinateCycles (K P) F 2 :=
    (fillCoords.comp (LinearMap.ker (Matrix.toLin' (mat P))).subtype).codRestrict
      (coordinateCycles (K P) F 2) (by
        intro v
        rw [coordinateCycles_succ (K P) F 1]
        change Matrix.toLin' (boundaryMatrix (K P) F 1) (fillCoords v.1) = 0
        apply (LinearEquiv.funCongrLeft F F (edgeEquiv P)).injective
        funext e
        change
          ((boundaryMatrix (K P) F 1 *ᵥ
            (fill P v.1 ∘ (triEquiv P).symm)) (edgeEquiv P e)) = 0
        have hv : mat P *ᵥ v.1 = 0 := by
          simpa only [Matrix.toLin'_apply] using LinearMap.mem_ker.mp v.2
        rw [boundaryMatrix_mulVec_eq_delta, boundary_fill, hv]
        rw [loop_zero]
        rfl)
  refine LinearEquiv.ofBijective fillCycles ⟨?_, ?_⟩
  · intro v w h
    apply Subtype.ext
    apply fill_injective P
    apply reindex.injective
    exact congrArg Subtype.val h
  · intro z
    have hz :
        z.1 ∈ LinearMap.ker (Matrix.toLin' (boundaryMatrix (K P) F 1)) := by
      rw [← coordinateCycles_succ (K P) F 1]
      exact z.2
    have hmul : boundaryMatrix (K P) F 1 *ᵥ z.1 = 0 := by
      change Matrix.toLin' (boundaryMatrix (K P) F 1) z.1 = 0 at hz
      simpa only [Matrix.toLin'_apply] using hz
    let x : Tri P → F := reindex.symm z.1
    have hx : x ∘ (triEquiv P).symm = z.1 := by
      change reindex x = z.1
      exact reindex.apply_symm_apply z.1
    have hdelta : δ P x = 0 := by
      funext e
      rw [← boundaryMatrix_mulVec_eq_delta P x e, hx]
      exact congrFun hmul (edgeEquiv P e)
    have hboundary : δ P x = loop P 0 := by
      simpa only [loop_zero] using hdelta
    obtain ⟨v, hxv, hv⟩ := (supported_iff P x 0).mp hboundary
    refine ⟨⟨v, ?_⟩, ?_⟩
    · simpa only [Matrix.toLin'_apply] using LinearMap.mem_ker.mpr hv
    · apply Subtype.ext
      change reindex (fill P v) = z.1
      rw [← hxv]
      exact reindex.apply_symm_apply z.1

noncomputable def kernelHomology (P : Ports r c) :
    LinearMap.ker (Matrix.toLin' (mat P)) ≃ₗ[F]
      simplicialHomology (K P) F 2 := by
  classical
  letI : Fintype (Face (K P) 2) := faceFintypeOfTotalFinite (K P) 2
  letI : Fintype (Face (K P) 3) := faceFintypeOfTotalFinite (K P) 3
  exact (kernelCycles P).trans
    ((coordinateBoundaries (K P) F 2).quotEquivOfEqBot
      (coordinateBoundaries_bot P)).symm |>.trans
        (simplicialHomologyCoordinates (K P) F 2).symm

noncomputable def beta2 (P : Ports r c) : ℕ :=
  Module.finrank F (simplicialHomology (K P) F 2)

theorem rank_add_beta2 (P : Ports r c) :
    (mat P).rank + beta2 P = c := by
  calc
    (mat P).rank + beta2 P =
        Module.finrank F (LinearMap.range (Matrix.toLin' (mat P))) +
          Module.finrank F (LinearMap.ker (Matrix.toLin' (mat P))) := by
        rw [← Matrix.finrank_range_mulVecLin (mat P), ← Matrix.toLin'_apply', beta2,
          ← (kernelHomology P).finrank_eq]
    _ = Module.finrank F (Fin c → F) :=
      LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (mat P))
    _ = c := Module.finrank_fin_fun F

theorem recover_rank (P : Ports r c) :
    c - beta2 P = (mat P).rank := by
  have h := rank_add_beta2 P
  omega

end TDA.Simplicial.Patch
