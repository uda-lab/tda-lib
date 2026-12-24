import TDA.Persistence.Reduction.PresentationBarcodePrefixBoundary
import TDA.Persistence.MatrixPresentationEssentialCountRelationMap

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction

variable {g r : ℕ}
variable {k : Type*} [Field k] [DecidableEq k]
variable {P : Type*} [Preorder P]

namespace Internal

/-- For supported `X` and a relation `i` with `hr i ≤ a`, its event-prefix boundary corresponds
to the regraded relation vector. -/
theorem cycleBoundaryAt_generator
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ)
    (i : Fin r) (hi : (hr i : ℝ) ≤ a) :
    cycleFiberEquiv X hg hr hsupport a
      (boundaryAt X hg hr hsupport a
        (GradedFree.generator (R := k) (realRelationFamily hr) i hi)) =
      structureMapLinear
        (GradedFree.module (R := k) (realGeneratorFamily hg)) hi
        ((realPresentation X hg hr hsupport).relationVector i) := by
  let pos := eventPositionEquiv hg hr
  let D := blockDifferential X.coefficients hg hr
  apply Subtype.ext
  apply Finsupp.ext
  intro j
  change (Finsupp.linearEquivFunOnFinite k k (Fin g)).symm
      (fun j => D.mulVec
        (relationChain hg hr
          (GradedFree.generator (R := k) (realRelationFamily hr) i hi).val)
        (pos (Sum.inl j))) j =
    (structureMapLinear
      (GradedFree.module (R := k) (realGeneratorFamily hg)) hi
      ((realPresentation X hg hr hsupport).relationVector i)).val j
  rw [Finsupp.linearEquivFunOnFinite_symm_apply]
  have hmul : D.mulVec
      (relationChain hg hr
        (GradedFree.generator (R := k) (realRelationFamily hr) i hi).val)
      (pos (Sum.inl j)) = X.coefficients i j := by
    rw [Matrix.mulVec_apply_eq_sum]
    classical
    rw [Finset.sum_eq_single (pos (Sum.inr i))]
    · simp [D, blockDifferential, relationChain, pos, GradedFree.generator]
    · intro q hq hne
      cases hq' : pos.symm q with
      | inl j' => simp [D, blockDifferential, relationChain, pos, hq']
      | inr i' =>
        have hne' : i' ≠ i := by
          intro heq
          have hqpos : q = pos (Sum.inr i') := by
            have hh := congrArg pos hq'
            simpa [pos] using hh
          apply hne
          simpa [heq] using hqpos
        simp [D, blockDifferential, relationChain, pos, hq', hne', GradedFree.generator]
    · simp
  exact hmul

/-- For supported `X`, the regraded relation map at `a` is the transported event-prefix boundary
map. -/
theorem relationMapAt_eq
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ) :
    TDA.Persistence.MatrixPresentation.Internal.relationMapAt
        (realPresentation X hg hr hsupport) a =
      (cycleFiberEquiv X hg hr hsupport a).toLinearMap.comp
        (boundaryAt X hg hr hsupport a) := by
  let Y := realPresentation X hg hr hsupport
  let f : GradedFree.fiber (R := k) (realRelationFamily hr) a →ₗ[k]
      GradedFree.fiber (R := k) (realGeneratorFamily hg) a :=
    TDA.Persistence.MatrixPresentation.Internal.relationMapAt Y a
  let g : GradedFree.fiber (R := k) (realRelationFamily hr) a →ₗ[k]
      GradedFree.fiber (R := k) (realGeneratorFamily hg) a :=
    (cycleFiberEquiv X hg hr hsupport a).toLinearMap.comp
      (boundaryAt X hg hr hsupport a)
  let v : {i : Fin r // (hr i : ℝ) ≤ a} →
      GradedFree.fiber (R := k) (realGeneratorFamily hg) a :=
    fun i => f (GradedFree.generator (R := k) (realRelationFamily hr) i.1 i.2)
  have hf : f = GradedFree.fiberLift (R := k) (realRelationFamily hr) a v :=
    GradedFree.fiberLift_unique (R := k) (realRelationFamily hr) a v f (by
      intro i hi
      rfl)
  have hright : g = GradedFree.fiberLift (R := k) (realRelationFamily hr) a v :=
    GradedFree.fiberLift_unique (R := k) (realRelationFamily hr) a v g (by
      intro i hi
      have hgen : g (GradedFree.generator (R := k) (realRelationFamily hr) i hi) =
          f (GradedFree.generator (R := k) (realRelationFamily hr) i hi) := by
        change cycleFiberEquiv X hg hr hsupport a
            (boundaryAt X hg hr hsupport a
              (GradedFree.generator (R := k) (realRelationFamily hr) i hi)) =
          TDA.Persistence.MatrixPresentation.Internal.relationMapAt Y a
            (GradedFree.generator (R := k) (realRelationFamily hr) i hi)
        rw [cycleBoundaryAt_generator X hg hr hsupport a i hi]
        exact (TDA.Persistence.MatrixPresentation.Internal.relationMapAt_generator
          Y a i hi).symm
      exact hgen
      )
  change f = g
  rw [hf, hright]

end Internal

end TDA.Persistence.Reduction.PresentationBarcode
