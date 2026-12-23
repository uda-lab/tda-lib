import TDA.Persistence.Reduction.PresentationBarcodePrefixFiber

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction

variable {g r : ℕ}
variable {k : Type*} [Field k] [DecidableEq k]
variable {P : Type*} [Preorder P]

namespace Internal

/-- Embed relation coefficients at relation events and put zero at generator events. -/
def relationChain (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (z : Fin r →₀ k) : Fin (g + r) → k := fun p =>
  match (eventPositionEquiv hg hr).symm p with
  | .inl _ => 0
  | .inr i => z i

/-- Map a relation fiber at `a` to its boundary in the degree-zero event prefix.
The support hypothesis ensures the matrix defines a strict boundary. -/
noncomputable def boundaryAt
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ) :
    (GradedFree.module (R := k) (realRelationFamily hr)).obj a →ₗ[k]
      originalCycleSpace (eventDegree hg hr) (blockDifferential X.coefficients hg hr)
        0 (eventStage hg hr a) := by
  let pos := eventPositionEquiv hg hr
  let D := blockDifferential X.coefficients hg hr
  let degree := eventDegree hg hr
  have hDsq : D * D = 0 := blockDifferential_sq_zero X.coefficients hg hr
  have hDdegree : LowersDegree degree D :=
    blockDifferential_lowersDegree X.coefficients hg hr
  have hDstrict : StrictBoundary D :=
    blockDifferential_strictBoundary X.coefficients hg hr hsupport
  refine
    { toFun := fun z => ⟨D.mulVec (relationChain hg hr z.1), ?_⟩
      map_add' := ?_
      map_smul' := ?_ }
  · change OriginalCycle degree D 0 (eventStage hg hr a) (D.mulVec (relationChain hg hr z.1))
    refine ⟨?_, ?_, ?_⟩
    · apply strict_boundary_prefix D hDstrict (eventStage hg hr a) (relationChain hg hr z.1)
      intro p hp
      cases h : pos.symm p with
      | inl j => simp [relationChain, pos, h]
      | inr i =>
        have hpos : p = pos (Sum.inr i) := by
          have hh := congrArg pos h
          simpa [pos] using hh
        have hnot : ¬ (hr i : ℝ) ≤ a := by
          intro hle
          have hreal : eventRealGrade hg hr (pos (Sum.inr i)) ≤ a := by
            simpa [eventRealGrade, eventHeight, pos] using hle
          have hbefore := (eventRealGrade_le_iff_lt_stage hg hr a
            (pos (Sum.inr i))).mp hreal
          rw [hpos] at hp
          omega
        have hzMem := z.2
        simp only [GradedFree.fiber, realRelationFamily] at hzMem
        rw [Finsupp.mem_supported'] at hzMem
        have hz := hzMem i (by change ¬ (hr i : ℝ) ≤ a; exact hnot)
        simpa [relationChain, pos, h] using hz
    · intro p hp
      rw [Matrix.mulVec_apply_eq_sum]
      apply Finset.sum_eq_zero
      intro q _
      cases h : pos.symm q with
      | inl j => simp [relationChain, pos, h]
      | inr i =>
        by_cases hDq : D p q = 0
        · simp [hDq]
        · have hdegree' := hDdegree p q hDq
          have hq : q = pos (Sum.inr i) := by
            have hh := congrArg pos h
            simpa [pos] using hh
          have hqdegree : degree q = 1 := by
            rw [hq]
            change eventDegree hg hr (pos (Sum.inr i)) = 1
            simp [eventDegree, pos]
          have : degree p + 1 = 1 := hdegree'.symm.trans hqdegree
          have hpdegree : degree p ≠ 0 := hp
          omega
    · rw [Matrix.mulVec_mulVec, hDsq, Matrix.zero_mulVec]
  · intro z w
    have hfun : relationChain hg hr (z.1 + w.1) =
        relationChain hg hr z.1 + relationChain hg hr w.1 := by
      funext p
      cases h : pos.symm p <;> simp [relationChain, pos, h]
    apply Subtype.ext
    change D.mulVec (relationChain hg hr (z.1 + w.1)) =
      D.mulVec (relationChain hg hr z.1) + D.mulVec (relationChain hg hr w.1)
    rw [hfun, Matrix.mulVec_add]
  · intro c z
    have hfun : relationChain hg hr (c • z.1) =
        c • relationChain hg hr z.1 := by
      funext p
      cases h : pos.symm p <;> simp [relationChain, pos, h]
    apply Subtype.ext
    change D.mulVec (relationChain hg hr (c • z.1)) =
      c • D.mulVec (relationChain hg hr z.1)
    rw [hfun, Matrix.mulVec_smul]

/-- For a supported `X`, a degree-zero prefix cycle `x` at `a` is a boundary exactly when it is
in the range of `boundaryAt X hg hr hsupport a`. -/
theorem originalBoundary_iff_mem_range
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ)
    (x : originalCycleSpace (eventDegree hg hr)
      (blockDifferential X.coefficients hg hr) 0 (eventStage hg hr a)) :
    OriginalBoundary (eventDegree hg hr) (blockDifferential X.coefficients hg hr)
        0 (eventStage hg hr a) x.1 ↔
      x ∈ LinearMap.range (boundaryAt X hg hr hsupport a) := by
  let pos := eventPositionEquiv hg hr
  let degree := eventDegree hg hr
  let D := blockDifferential X.coefficients hg hr
  constructor
  · rintro ⟨y, hyPrefix, hyDegree, hboundary⟩
    let e := Finsupp.linearEquivFunOnFinite k k (Fin r)
    let zval := e.symm (fun i => y (pos (Sum.inr i)))
    have hzval (i : Fin r) : zval i = y (pos (Sum.inr i)) := by
      simp [zval, e]
    have hzsupport : zval ∈ Finsupp.supported k k {i : Fin r | (hr i : ℝ) ≤ a} := by
      rw [Finsupp.mem_supported']
      intro i hi
      have hnot : ¬ (pos (Sum.inr i)).val < eventStage hg hr a := by
        intro hlt
        have hgrade := (eventRealGrade_le_iff_lt_stage hg hr a
          (pos (Sum.inr i))).mpr hlt
        have hreal : (hr i : ℝ) ≤ a := by
          simpa [eventRealGrade, eventHeight, pos] using hgrade
        exact hi hreal
      rw [hzval]
      have hafter : eventStage hg hr a ≤ (pos (Sum.inr i)).val := by omega
      exact hyPrefix (pos (Sum.inr i)) hafter
    let z : (GradedFree.module (R := k) (realRelationFamily hr)).obj a :=
      ⟨zval, hzsupport⟩
    have hchain : relationChain hg hr z.1 = y := by
      funext p
      cases h : pos.symm p with
      | inl j =>
        have hdegree : degree p = 0 := by simp [degree, eventDegree, pos, h]
        have hne : degree p ≠ 0 + 1 := by rw [hdegree]; omega
        simpa [relationChain, pos, h] using (hyDegree p hne).symm
      | inr i =>
        have hp : p = pos (Sum.inr i) := by
          have hh := congrArg pos h
          simpa [pos] using hh
        rw [hp]
        simpa [relationChain, pos] using hzval i
    have hvalue : boundaryAt X hg hr hsupport a z = x := by
      apply Subtype.ext
      change D.mulVec (relationChain hg hr z.1) = x.1
      rw [hchain, hboundary]
    rw [LinearMap.mem_range]
    exact ⟨z, hvalue⟩
  · rw [LinearMap.mem_range]
    rintro ⟨z, hz⟩
    refine ⟨relationChain hg hr z.1, ?_, ?_, ?_⟩
    · intro p hp
      cases h : pos.symm p with
      | inl j => simp [relationChain, pos, h]
      | inr i =>
        have hpos : p = pos (Sum.inr i) := by
          have hh := congrArg pos h
          simpa [pos] using hh
        have hnot : ¬ (hr i : ℝ) ≤ a := by
          intro hle
          have hreal : eventRealGrade hg hr (pos (Sum.inr i)) ≤ a := by
            simpa [eventRealGrade, eventHeight, pos] using hle
          have hbefore := (eventRealGrade_le_iff_lt_stage hg hr a
            (pos (Sum.inr i))).mp hreal
          rw [hpos] at hp
          omega
        have hzMem := z.2
        simp only [GradedFree.fiber, realRelationFamily] at hzMem
        rw [Finsupp.mem_supported'] at hzMem
        have hzero := hzMem i (by change ¬ (hr i : ℝ) ≤ a; exact hnot)
        simpa [relationChain, pos, h] using hzero
    · intro p hp
      cases h : pos.symm p with
      | inl j => simp [relationChain, pos, h]
      | inr i => simp [eventDegree, pos, h] at hp
    · have hzval := congrArg Subtype.val hz
      change D.mulVec (relationChain hg hr z.1) = x.1 at hzval
      exact hzval

end Internal

end TDA.Persistence.Reduction.PresentationBarcode
