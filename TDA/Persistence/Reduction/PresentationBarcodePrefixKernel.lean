import TDA.Persistence.Reduction.PresentationBarcodePrefixRelationMap
import TDA.Persistence.Morse.ReducerDiagram
import TDA.Persistence.FinitePresentationComparison

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction
open CategoryTheory

variable {g r : ℕ}
variable {k : Type*} [Field k] [DecidableEq k]
variable {P : Type*} [Preorder P]

namespace Internal

/-- For supported `X`, if `D² = 0`, `R = D * V`, `(V, W)` has a trace-change certificate, `R`
lowers degree and has distinct pivots, the mapped live-map kernel equals the transported
event-prefix boundary range at `a`. Here `D` is the block differential of `X`. -/
theorem mapKernel_eq_relationRange
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ)
    (R V W : Matrix (Fin (g + r)) (Fin (g + r)) k)
    (hD2 : blockDifferential X.coefficients hg hr *
        blockDifferential X.coefficients hg hr = 0)
    (hR : R = blockDifferential X.coefficients hg hr * V)
    (hcert : TraceChangeCertificate (eventDegree hg hr) V W)
    (hRdegree : LowersDegree (eventDegree hg hr) R)
    (hpiv : DistinctPivots R) :
    (LinearMap.ker (originalLiveMap (eventDegree hg hr)
      (blockDifferential X.coefficients hg hr) R V W hD2 hR hcert hRdegree hpiv
      0 (eventStage hg hr a))).map
        (cycleFiberEquiv X hg hr hsupport a).toLinearMap =
      LinearMap.range ((cycleFiberEquiv X hg hr hsupport a).toLinearMap.comp
        (boundaryAt X hg hr hsupport a)) := by
  let Y := realPresentation X hg hr hsupport
  ext y
  constructor
  · intro hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
    have hboundary := (originalHomology_kernel_eq_boundaries
      (eventDegree hg hr) (blockDifferential X.coefficients hg hr) R V W
      hD2 hR hcert hRdegree hpiv 0 (eventStage hg hr a) x).mp hx
    rcases (originalBoundary_iff_mem_range X hg hr hsupport a x).mp hboundary with
      ⟨z, hz⟩
    rw [LinearMap.mem_range]
    refine ⟨z, ?_⟩
    change cycleFiberEquiv X hg hr hsupport a
      (boundaryAt X hg hr hsupport a z) = y
    change cycleFiberEquiv X hg hr hsupport a x = y at hxy
    rw [hz, hxy]
  · intro hy
    rcases LinearMap.mem_range.mp hy with ⟨z, hz⟩
    apply Submodule.mem_map.mpr
    refine ⟨boundaryAt X hg hr hsupport a z, ?_, ?_⟩
    · apply (originalHomology_kernel_eq_boundaries
        (eventDegree hg hr) (blockDifferential X.coefficients hg hr) R V W
        hD2 hR hcert hRdegree hpiv 0 (eventStage hg hr a)
        (boundaryAt X hg hr hsupport a z)).mpr
      exact (originalBoundary_iff_mem_range X hg hr hsupport a
        (boundaryAt X hg hr hsupport a z)).2 ⟨z, rfl⟩
    · change cycleFiberEquiv X hg hr hsupport a
        (boundaryAt X hg hr hsupport a z) = y
      exact hz


end Internal

end TDA.Persistence.Reduction.PresentationBarcode
