import TDA.Persistence.InterleavingComplexity.Slots
import TDA.Persistence.RationalPresentationInput
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput
open scoped Matrix

variable {n s : ℕ}

/-- The row-major index equivalence for staircase generators. -/
def idxEquiv (n s : ℕ) : Fin n × Fin s ≃ Fin (n * s) :=
  finProdFinEquiv

/-- The row-major index equivalence for within-summand difference rows. -/
def ridxEquiv (n s : ℕ) : Fin n × (Fin s × Fin s) ≃ Fin (n * (s * s)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The generator occurrence for summand `i` and slot `t`. -/
def idx (i : Fin n) (t : Fin s) : Fin (n * s) :=
  idxEquiv n s (i, t)

/-- The difference-row occurrence for summand `i` and ordered slots `t`, `u`. -/
def ridx (i : Fin n) (t u : Fin s) : Fin (n * (s * s)) :=
  ridxEquiv n s (i, (t, u))

private def decodeIdx (j : Fin (n * s)) : Fin n × Fin s :=
  (idxEquiv n s).symm j

private def decodeRidx (r : Fin (n * (s * s))) : Fin n × (Fin s × Fin s) :=
  (ridxEquiv n s).symm r

/-- A validated presentation with one generator per birth and one row per ordered
within-summand pair of slots. Repeated births retain separate indices. -/
def presentation (L : Family n s) : ValidatedPresentation := by
  let raw : RawPresentation := {
    generatorCount := n * s
    relationCount := n * (s * s)
    generatorGrade := fun j c => L (decodeIdx j).1 (decodeIdx j).2 c
    relationGrade := fun r c =>
      max (L (decodeRidx r).1 (decodeRidx r).2.1 c)
        (L (decodeRidx r).1 (decodeRidx r).2.2 c)
    coefficients := fun r j =>
      if (decodeRidx r).1 = (decodeIdx j).1 then
        (if (decodeIdx j).2 = (decodeRidx r).2.1 then (1 : F) else 0) +
          (if (decodeIdx j).2 = (decodeRidx r).2.2 then (1 : F) else 0)
      else 0
  }
  refine ⟨raw, ?_⟩
  intro r j hne c
  let ri := decodeRidx r
  let gj := decodeIdx j
  by_cases hsame : ri.1 = gj.1
  · have hcoeff :
        (if gj.2 = ri.2.1 then (1 : F) else 0) +
          (if gj.2 = ri.2.2 then (1 : F) else 0) ≠ 0 := by
      simpa [raw, ri, gj, hsame] using hne
    have hendpoint : gj.2 = ri.2.1 ∨ gj.2 = ri.2.2 := by
      by_cases hleft : gj.2 = ri.2.1
      · exact Or.inl hleft
      · by_cases hright : gj.2 = ri.2.2
        · exact Or.inr hright
        · simp [hleft, hright] at hcoeff
    rcases hendpoint with hleft | hright
    · change L gj.1 gj.2 c ≤ max (L ri.1 ri.2.1 c) (L ri.1 ri.2.2 c)
      rw [← hsame, hleft]
      exact le_max_left _ _
    · change L gj.1 gj.2 c ≤ max (L ri.1 ri.2.1 c) (L ri.1 ri.2.2 c)
      rw [← hsame, hright]
      exact le_max_right _ _
  · simp [raw, ri, gj, hsame] at hne

@[simp] theorem idx_value (i : Fin n) (t : Fin s) :
    (idx i t).val = s * i.val + t.val := by
  simp [idx, idxEquiv]
  omega

@[simp] theorem ridx_value (i : Fin n) (t u : Fin s) :
    (ridx i t u).val = s * s * i.val + s * t.val + u.val := by
  simp [ridx, ridxEquiv, Nat.mul_assoc]
  omega

@[simp] theorem presentation_generatorGrade_apply (L : Family n s) (i : Fin n)
    (t : Fin s) (c : Fin 2) :
    (presentation L).raw.generatorGrade (idx i t) c = L i t c := by
  simp [presentation, idx, decodeIdx]

@[simp] theorem presentation_relationGrade_apply (L : Family n s) (i : Fin n)
    (t u : Fin s) (c : Fin 2) :
    (presentation L).raw.relationGrade (ridx i t u) c = max (L i t c) (L i u c) := by
  simp [presentation, ridx, decodeRidx]

/-- The matrix with one row per summand recording every slot coefficient. -/
def sumSlots (L : Family n s) : Matrix (Fin n) (G (presentation L)) F :=
  fun i j => if (decodeIdx j).1 = i then 1 else 0

@[simp] theorem presentation_coefficients_apply (L : Family n s) (i j : Fin n)
    (t u v : Fin s) :
    (presentation L).raw.coefficients (ridx i t u) (idx j v) =
      if i = j then (if v = t then 1 else 0) + (if v = u then 1 else 0) else 0 := by
  simp [presentation, ridx, idx, decodeRidx, decodeIdx, eq_comm]

@[simp] theorem gen_presentation_idx (L : Family n s) (i : Fin n) (t : Fin s) :
    gen (presentation L) (idx i t) = realBirth L i t := by
  funext c
  change ((presentation L).raw.generatorGrade (idx i t) c : ℝ) = (L i t c : ℝ)
  rw [presentation_generatorGrade_apply]

@[simp] theorem rel_presentation_ridx (L : Family n s) (i : Fin n)
    (t u : Fin s) :
    rel (presentation L) (ridx i t u) =
      fun c => max (realBirth L i t c) (realBirth L i u c) := by
  funext c
  change ((presentation L).raw.relationGrade (ridx i t u) c : ℝ) =
    max (L i t c : ℝ) (L i u c : ℝ)
  rw [presentation_relationGrade_apply]
  exact Rat.cast_max _ _

@[simp] theorem D_presentation_apply (L : Family n s) (i j : Fin n)
    (t u v : Fin s) :
    D (presentation L) (idx j v) (ridx i t u) =
      if i = j then (if v = t then 1 else 0) + (if v = u then 1 else 0) else 0 := by
  change (presentation L).raw.coefficients (ridx i t u) (idx j v) = _
  exact presentation_coefficients_apply L i j t u v

@[simp] theorem sumSlots_apply (L : Family n s) (i j : Fin n) (t : Fin s) :
    sumSlots L i (idx j t) = if i = j then 1 else 0 := by
  simp [sumSlots, idx, decodeIdx, eq_comm]

end TDA.Persistence.InterleavingComplexity
