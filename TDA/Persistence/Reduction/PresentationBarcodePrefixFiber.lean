import TDA.Persistence.Reduction.PresentationBarcodePrefixCycles

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction

variable {g r : ℕ}
variable {k : Type*} [Field k] [DecidableEq k]
variable {P : Type*} [Preorder P]

namespace Internal

/-- Identify degree-zero cycles in the event prefix with generators available by height `a`.
The support hypothesis is required by the stated equivalence. -/
noncomputable def cycleFiberEquiv
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (_hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ) :
    originalCycleSpace (eventDegree hg hr) (blockDifferential X.coefficients hg hr)
        0 (eventStage hg hr a) ≃ₗ[k]
      (GradedFree.module (R := k) (realGeneratorFamily hg)).obj a := by
  let pos := eventPositionEquiv hg hr
  letI : Finite (Fin g) := inferInstance
  refine
    { toFun := fun x =>
        ⟨(Finsupp.linearEquivFunOnFinite k k (Fin g)).symm
            (fun j => x.1 (pos (Sum.inl j))), by
          change (Finsupp.linearEquivFunOnFinite k k (Fin g)).symm
              (fun j => x.1 (pos (Sum.inl j))) ∈
            Finsupp.supported k k {j : Fin g | (hg j : ℝ) ≤ a}
          rw [Finsupp.mem_supported']
          intro j hj
          change ¬ (hg j : ℝ) ≤ a at hj
          have hgt : a < (hg j : ℝ) := lt_of_not_ge hj
          have hnot : ¬ ((hg j : ℚ) : ℝ) ≤ a := fun hle =>
            (not_lt_of_ge hle) hgt
          have hpos : eventStage hg hr a ≤ (pos (Sum.inl j)).val := by
            apply Nat.le_of_not_gt
            intro hlt
            have hbefore := (eventRealGrade_le_iff_lt_stage hg hr a
              (pos (Sum.inl j))).2 hlt
            have hgrade : ((hg j : ℚ) : ℝ) ≤ a := by
              simpa [eventRealGrade, eventHeight, pos] using hbefore
            exact hnot hgrade
          have hx := x.2.1 (pos (Sum.inl j)) hpos
          have hcoord : (Finsupp.linearEquivFunOnFinite k k (Fin g)).symm
              (fun j : Fin g => x.1 (pos (Sum.inl j))) j = x.1 (pos (Sum.inl j)) := by
            simp only [Finsupp.linearEquivFunOnFinite_symm_apply]
          rw [hcoord]
          exact hx⟩
      invFun := fun y =>
        ⟨generatorChain hg hr y.1, by
          change OriginalCycle (eventDegree hg hr)
            (blockDifferential X.coefficients hg hr) 0 (eventStage hg hr a)
            (generatorChain hg hr y.1)
          refine ⟨?_, ?_, ?_⟩
          · intro p hp
            cases h : pos.symm p with
            | inl j =>
              have hpos : p = pos (Sum.inl j) := by
                have hh := congrArg pos h
                simpa [pos] using hh
              have hnot : ¬ (hg j : ℝ) ≤ a := by
                intro hgrade
                have hreal : eventRealGrade hg hr (pos (Sum.inl j)) ≤ a := by
                  change (hg j : ℝ) ≤ a at hgrade
                  simpa [eventRealGrade, eventHeight, pos] using hgrade
                have hbefore := (eventRealGrade_le_iff_lt_stage hg hr a
                  (pos (Sum.inl j))).mp hreal
                rw [hpos] at hp
                omega
              have hyMem := y.2
              simp only [GradedFree.fiber, realGeneratorFamily] at hyMem
              rw [Finsupp.mem_supported'] at hyMem
              have hy := hyMem j (by change ¬ (hg j : ℝ) ≤ a; exact hnot)
              simpa [generatorChain, pos, h] using hy
            | inr i => simp [generatorChain, pos, h]
          · intro p hp
            cases h : pos.symm p with
            | inl j => simp [eventDegree, pos, h] at hp
            | inr i => simp [generatorChain, pos, h]
          · ext p
            rw [Matrix.mulVec_apply_eq_sum]
            apply Finset.sum_eq_zero
            intro q _
            cases h : pos.symm q with
            | inl j => simp [blockDifferential, generatorChain, pos, h]
            | inr i => simp [generatorChain, pos, h]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext p
        cases h : pos.symm p with
        | inl j =>
          have hp : p = pos (Sum.inl j) := by
            have hh := congrArg pos h
            simpa [pos] using hh
          subst p
          simp [generatorChain, pos]
        | inr i =>
          have hx := x.2.2.1 p (by simp [eventDegree, pos, h])
          simpa [generatorChain, pos, h] using hx.symm
      right_inv := by
        intro y
        apply Subtype.ext
        let e := Finsupp.linearEquivFunOnFinite k k (Fin g)
        change e.symm
          (fun j : Fin g => generatorChain hg hr y.1 (pos (Sum.inl j))) = y.1
        have hfun : (fun j : Fin g => generatorChain hg hr y.1 (pos (Sum.inl j))) = e y.1 := by
          ext j
          simp [generatorChain, pos, e]
        rw [hfun]
        exact e.symm_apply_apply y.1
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Finsupp.ext
        intro j
        let e := Finsupp.linearEquivFunOnFinite k k (Fin g)
        change (e.symm (fun j : Fin g => (x + y).1 (pos (Sum.inl j)))) j =
          (e.symm (fun j : Fin g => x.1 (pos (Sum.inl j))) +
            e.symm (fun j : Fin g => y.1 (pos (Sum.inl j)))) j
        have hfun : (fun j : Fin g => (x + y).1 (pos (Sum.inl j))) =
            (fun j => x.1 (pos (Sum.inl j))) + (fun j => y.1 (pos (Sum.inl j))) := by
          ext j
          rfl
        rw [hfun, e.symm.map_add]
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply Finsupp.ext
        intro j
        let e := Finsupp.linearEquivFunOnFinite k k (Fin g)
        change (e.symm (fun j : Fin g => (c • x).1 (pos (Sum.inl j)))) j =
          (c • e.symm (fun j : Fin g => x.1 (pos (Sum.inl j)))) j
        have hfun : (fun j : Fin g => (c • x).1 (pos (Sum.inl j))) =
            c • (fun j => x.1 (pos (Sum.inl j))) := by
          ext j
          rfl
        rw [hfun, e.symm.map_smul] }

end Internal

end TDA.Persistence.Reduction.PresentationBarcode
