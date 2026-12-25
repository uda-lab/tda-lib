import TDA.Persistence.InterleavingComplexity.Expand
import TDA.Persistence.InterleavingComplexity.Equivalence
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

private def boundarySource : Family 1 2 := fun _ t _ => if t = 0 then 0 else 2

private def boundaryTarget : Family 1 2 := fun _ _ _ => 1

private theorem boundaryPair : MatrixPair 1 boundarySource boundaryTarget := by
  refine ⟨1, 1, ?_, ?_, by simp, by simp⟩
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    fin_cases t <;> norm_num [boundarySource, boundaryTarget, realBirth,
      CoordinateShift.translation]
  · intro j i hij t
    refine ⟨t, ?_⟩
    intro d
    fin_cases t <;> norm_num [boundarySource, boundaryTarget, realBirth,
      CoordinateShift.translation]

private def boundaryA : Matrix (G (presentation boundaryTarget))
    (G (presentation boundarySource)) F := fun y _ =>
  if y.val = 0 then 1 else 0

private def boundaryB : Matrix (G (presentation boundarySource))
    (G (presentation boundaryTarget)) F := fun x _ =>
  if x.val = 1 then 1 else 0

private def boundaryH : Matrix (R (presentation boundarySource))
    (G (presentation boundarySource)) F := fun r x =>
  if r.val = 1 ∧ x.val = 0 then 1 else 0

example : sumSlots boundaryTarget * boundaryA =
    (1 : Matrix (Fin 1) (Fin 1) F) * sumSlots boundarySource := by
  decide

example : sumSlots boundarySource * boundaryB =
    (1 : Matrix (Fin 1) (Fin 1) F) * sumSlots boundaryTarget := by
  decide

example : boundaryB * boundaryA + 1 = D (presentation boundarySource) * boundaryH := by
  decide

example : fits (1 + 1) (gen (presentation boundarySource))
    (rel (presentation boundarySource)) boundaryH := by
  intro r x hrx
  by_cases hr : r.val = 1
  · by_cases hx : x.val = 0
    · have hridx : r = ridx 0 0 1 := by
        apply Fin.ext
        simpa [ridx_value] using hr
      have hxidx : x = idx 0 0 := by
        apply Fin.ext
        simpa [idx_value] using hx
      subst r
      subst x
      intro d
      fin_cases d <;> norm_num [gen_presentation_idx, rel_presentation_ridx,
        boundarySource, realBirth, CoordinateShift.translation]
    · have hz : boundaryH r x = 0 := by simp [boundaryH, hr, hx]
      exact (hrx hz).elim
  · have hz : boundaryH r x = 0 := by simp [boundaryH, hr]
    exact (hrx hz).elim

example : ¬ (rel (presentation boundarySource) (ridx 0 0 1) ≤
    translation 1 (gen (presentation boundarySource) (idx 0 0))) := by
  intro h
  have hc := h 0
  norm_num [rel_presentation_ridx, gen_presentation_idx, boundarySource,
    realBirth, CoordinateShift.translation] at hc

example : rel (presentation boundarySource) (ridx 0 0 1) ≤
    translation (1 + 1) (gen (presentation boundarySource) (idx 0 0)) := by
  intro d
  fin_cases d <;> norm_num [rel_presentation_ridx, gen_presentation_idx,
    boundarySource, realBirth, CoordinateShift.translation]

example : D (presentation boundarySource) (idx 0 0) (ridx 0 0 1) = 1 ∧
    D (presentation boundarySource) (idx 0 1) (ridx 0 0 1) = 1 := by
  constructor <;> simp [D_presentation_apply]

example : Nonempty (CoordinateInterleaving 1
    (presentation boundarySource).presentedModule
    (presentation boundaryTarget).presentedModule) :=
  expand 1 (by norm_num) boundaryPair

private def zeroSlotFamily : Family 1 0 := fun _ t _ => Fin.elim0 t

private theorem zeroSlotPair : MatrixPair 1 zeroSlotFamily zeroSlotFamily := by
  refine ⟨1, 1, ?_, ?_, by simp, by simp⟩
  · intro j i hij t
    exact Fin.elim0 t
  · intro j i hij t
    exact Fin.elim0 t

example : MatrixPair 1 zeroSlotFamily zeroSlotFamily := zeroSlotPair

private def zeroSlotCert : Cert (presentation zeroSlotFamily) (presentation zeroSlotFamily) where
  A := 1
  B := 1
  U := 1
  V := 1
  H := 0
  K := 0

private theorem zeroSlotCert_valid :
    ValidAt 1 (presentation zeroSlotFamily) (presentation zeroSlotFamily) zeroSlotCert := by
  refine ValidAt.intro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij d
    exact Fin.elim0 i
  · intro i j hij d
    exact Fin.elim0 i
  · intro i j hij d
    exact Fin.elim0 i
  · intro i j hij d
    exact Fin.elim0 i
  · intro i j hij d
    exact Fin.elim0 i
  · intro i j hij d
    exact Fin.elim0 i
  · ext i j
    exact Fin.elim0 i
  · ext i j
    exact Fin.elim0 i
  · ext i j
    exact Fin.elim0 i
  · ext i j
    exact Fin.elim0 i

example : Nonempty (CoordinateInterleaving 1
    (presentation zeroSlotFamily).presentedModule
    (presentation zeroSlotFamily).presentedModule) :=
  (cert_iff 1 (presentation zeroSlotFamily) (presentation zeroSlotFamily)).mp
    ⟨zeroSlotCert, zeroSlotCert_valid⟩

end TDA.Persistence.InterleavingComplexity.Examples
