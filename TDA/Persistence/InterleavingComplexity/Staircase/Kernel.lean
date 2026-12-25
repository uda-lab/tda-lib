import TDA.Persistence.InterleavingComplexity.Staircase.Presentation
import TDA.Persistence.InterleavingComplexity.Fiber

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput
open scoped Matrix

variable {n s : ℕ}

/-- Each endpoint occurs once in a finite sum, so two endpoints cancel in `F₂`. -/
private theorem sum_two_singletons {s : ℕ} (t u : Fin s) :
    Finset.univ.sum (fun x : Fin s =>
      (if x = t then (1 : F) else 0) + (if x = u then 1 else 0)) = 0 := by
  classical
  rw [Finset.sum_add_distrib]
  simp [CharTwo.add_self_eq_zero]

private theorem sumSlots_mulVec_apply {n s : ℕ} (L : Family n s)
    (v : G (presentation L) → F) (i : Fin n) :
    (sumSlots L *ᵥ v) i = ∑ t : Fin s, v (idx i t) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  change (∑ g : Fin (n * s), sumSlots L i g * v g) =
    ∑ t : Fin s, v (idx i t)
  rw [← Equiv.sum_comp (idxEquiv n s)
    (fun g => sumSlots L i g * v g)]
  rw [Fintype.sum_prod_type]
  change (∑ j : Fin n, ∑ t : Fin s,
    sumSlots L i (idx j t) * v (idx j t)) = _
  simp only [sumSlots_apply]
  rw [Finset.sum_eq_single_of_mem (a := i) (by simp)
    (fun j _ hji => by
      by_cases hij : i = j
      · exact (hji hij.symm).elim
      · simp [hij])]
  simp

private theorem sum_anchor {s : ℕ} (a t : Fin s) (f : Fin s → F)
    (hsum : ∑ x : Fin s, f x = 0) :
    ∑ x : Fin s, ((if x = t then (1 : F) else 0) +
      (if t = a then 1 else 0)) * f x = f t := by
  classical
  simp only [add_mul]
  rw [Finset.sum_add_distrib]
  have hdelta : ∑ x : Fin s, (if x = t then (1 : F) else 0) * f x = f t := by
    rw [Finset.sum_eq_single_of_mem (a := t) (by simp)
      (fun x _ hxt => by simp [hxt])]
    simp
  have hconstant : ∑ x : Fin s, (if t = a then (1 : F) else 0) * f x = 0 := by
    by_cases hta : t = a
    · simp [hta, hsum]
    · simp [hta]
  rw [hdelta, hconstant]
  simp

/-- Every within-summand difference is annihilated by the slot-sum matrix. -/
theorem sumSlots_mul_D (L : Family n s) :
    sumSlots L * D (presentation L) = 0 := by
  classical
  ext i r
  let q := (ridxEquiv n s).symm r
  have hr : r = ridx q.1 q.2.1 q.2.2 := by
    change r = ridxEquiv n s q
    exact (ridxEquiv n s).apply_symm_apply r |>.symm
  rw [hr]
  change (∑ g : Fin (n * s),
    sumSlots L i g * D (presentation L) g (ridx q.1 q.2.1 q.2.2)) = 0
  rw [← Equiv.sum_comp (idxEquiv n s)
    (fun g => sumSlots L i g * D (presentation L) g (ridx q.1 q.2.1 q.2.2))]
  rw [Fintype.sum_prod_type]
  change (∑ j : Fin n, ∑ t : Fin s,
    sumSlots L i (idx j t) * D (presentation L) (idx j t) (ridx q.1 q.2.1 q.2.2)) = 0
  simp only [sumSlots_apply, D_presentation_apply]
  by_cases hik : i = q.1
  · rw [Finset.sum_eq_single_of_mem (a := i) (by simp)
      (fun j _ hji => by
        by_cases hq : q.1 = j
        · by_cases hij : i = j
          · exact (hji hij.symm).elim
          · simp [hij]
        · simp [hq])]
    simpa [hik, eq_comm] using sum_two_singletons q.2.1 q.2.2
  · rw [Finset.sum_eq_single_of_mem (a := i) (by simp)
      (fun j _ hji => by
        by_cases hq : q.1 = j
        · by_cases hij : i = j
          · exact (hji hij.symm).elim
          · simp [hij]
        · simp [hq])]
    simp [hik, eq_comm]

/-- A live generator column is a boundary exactly when its coefficient sum vanishes
within each staircase summand. -/
theorem live_kernel (L : Family n s) (p : Grade)
    (v : G (presentation L) → F)
    (hv : live (gen (presentation L)) p v) :
    sumSlots L *ᵥ v = 0 ↔
      ∃ w : R (presentation L) → F,
        live (rel (presentation L)) p w ∧ D (presentation L) *ᵥ w = v := by
  classical
  constructor
  · intro hsum
    have hslot (i : Fin n) : ∑ t : Fin s, v (idx i t) = 0 := by
      have hi := congrFun hsum i
      rw [sumSlots_mulVec_apply] at hi
      simpa using hi
    let anchor : Fin n → Option (Fin s) := fun i =>
      if h : ∃ t : Fin s, v (idx i t) ≠ 0 then some (Classical.choose h) else none
    have anchor_some (i : Fin n) (a : Fin s) (ha : anchor i = some a) :
        v (idx i a) ≠ 0 := by
      dsimp [anchor] at ha
      split at ha
      · rename_i hex
        cases ha
        exact Classical.choose_spec hex
      · contradiction
    have anchor_none (i : Fin n) (ha : anchor i = none) (t : Fin s) :
        v (idx i t) = 0 := by
      by_contra hne
      dsimp [anchor] at ha
      rw [dite_eq_left ⟨t, hne⟩] at ha
      cases ha
    let w : R (presentation L) → F := fun r =>
      let q := (ridxEquiv n s).symm r
      match anchor q.1 with
      | none => 0
      | some a => if q.2.2 = a then v (idx q.1 q.2.1) else 0
    refine ⟨w, ?_, ?_⟩
    · intro r hwr
      let q := (ridxEquiv n s).symm r
      change (match anchor q.1 with
        | none => 0
        | some a => if q.2.2 = a then v (idx q.1 q.2.1) else 0) ≠ 0 at hwr
      cases hanc : anchor q.1 with
      | none => simp [hanc] at hwr
      | some a =>
        have hua : q.2.2 = a := by
          by_contra hne
          simp [hanc, hne] at hwr
        have hvt : v (idx q.1 q.2.1) ≠ 0 := by
          simpa [hanc, hua] using hwr
        have hr : r = ridx q.1 q.2.1 q.2.2 := by
          change r = ridxEquiv n s q
          exact (ridxEquiv n s).apply_symm_apply r |>.symm
        rw [hr, rel_presentation_ridx]
        have hleft : realBirth L q.1 q.2.1 ≤ p := by
          simpa only [gen_presentation_idx] using hv (idx q.1 q.2.1) hvt
        have hright : realBirth L q.1 a ≤ p := by
          simpa only [gen_presentation_idx] using hv (idx q.1 a) (anchor_some q.1 a hanc)
        change ∀ c : Fin 2,
          max (realBirth L q.1 q.2.1 c) (realBirth L q.1 q.2.2 c) ≤ p c
        intro c
        exact max_le (hleft c) (by simpa [hua] using hright c)
    · ext j
      let q := (idxEquiv n s).symm j
      have hj : j = idx q.1 q.2 := by
        change j = idxEquiv n s q
        exact ((idxEquiv n s).apply_symm_apply j).symm
      rw [hj]
      change (∑ r : Fin (n * (s * s)),
        D (presentation L) (idx q.1 q.2) r * w r) = v (idx q.1 q.2)
      rw [← Equiv.sum_comp (ridxEquiv n s)
        (fun r => D (presentation L) (idx q.1 q.2) r * w r)]
      simp only [Fintype.sum_prod_type]
      change (∑ k : Fin n, ∑ t : Fin s, ∑ u : Fin s,
        D (presentation L) (idx q.1 q.2) (ridx k t u) * w (ridx k t u)) =
        v (idx q.1 q.2)
      have houter :
          (∑ k : Fin n, ∑ t : Fin s, ∑ u : Fin s,
            D (presentation L) (idx q.1 q.2) (ridx k t u) * w (ridx k t u)) =
          ∑ t : Fin s, ∑ u : Fin s,
            D (presentation L) (idx q.1 q.2) (ridx q.1 t u) * w (ridx q.1 t u) := by
        rw [Finset.sum_eq_single_of_mem (a := q.1) (by simp)
          (fun k _ hk => by simp [D_presentation_apply, hk])]
      rw [houter]
      cases hanc : anchor q.1 with
      | none =>
        have hzero := anchor_none q.1 hanc q.2
        simp [w, ridx, ridxEquiv, hanc, hzero]
      | some a =>
        have hcollapse (t : Fin s) :
            ∑ u : Fin s,
              D (presentation L) (idx q.1 q.2) (ridx q.1 t u) *
                w (ridx q.1 t u) =
              ((if q.2 = t then (1 : F) else 0) +
                (if q.2 = a then 1 else 0)) * v (idx q.1 t) := by
          have hD : D (presentation L) (idx q.1 q.2) (ridx q.1 t a) =
              (if q.2 = t then (1 : F) else 0) + (if q.2 = a then 1 else 0) := by
            simp
          rw [Finset.sum_eq_single_of_mem (a := a) (by simp)
            (fun u _ hua => by
              simp [w, ridx, ridxEquiv, hua, hanc])]
          rw [hD]
          simp [w, ridx, ridxEquiv, hanc]
        calc
          (∑ t : Fin s, ∑ u : Fin s,
              D (presentation L) (idx q.1 q.2) (ridx q.1 t u) *
                w (ridx q.1 t u)) =
              ∑ t : Fin s,
                ((if q.2 = t then (1 : F) else 0) +
                  (if q.2 = a then 1 else 0)) * v (idx q.1 t) := by
              apply Finset.sum_congr rfl
              intro t ht
              exact hcollapse t
          _ = v (idx q.1 q.2) := by
              simpa only [eq_comm] using (sum_anchor a q.2 _ (hslot q.1))
  · rintro ⟨w, hw, hDw⟩
    calc
      sumSlots L *ᵥ v = sumSlots L *ᵥ (D (presentation L) *ᵥ w) := by rw [hDw]
      _ = (sumSlots L * D (presentation L)) *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [sumSlots_mul_D, Matrix.zero_mulVec]

end TDA.Persistence.InterleavingComplexity
