import TDA.Filtration.SupportRelabel
import TDA.Persistence.FiniteFilterStability

set_option autoImplicit false

universe u v w

namespace TDA.Persistence

open TDA.Simplicial TDA.Filtration

variable {V : Type u} {α : Type w} [LinearOrder α]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]

/-- The value-labelled rank diagram of a finite-face filter, with its vertex support
internally relabelled into the coefficient field's universe. -/
noncomputable def dgmOrderFree (k : Type v) [Field k] (f : FilterFunction K α) (n : ℕ) :
    Diagram α :=
  dgm k f.toSupport n

/-- An order-free sublevel diagram is positive in every degree. -/
theorem dgmOrderFree_isPositive (k : Type v) [Field k] (f : FilterFunction K α) (n : ℕ) :
    (dgmOrderFree k f n).IsPositive := by
  exact dgm_isPositive k f.toSupport n

/-- If a finite-face complex has no faces, its order-free sublevel diagram has no points. -/
theorem dgmOrderFree_empty_faces (k : Type v) [Field k]
    [IsEmpty (TotalFace K)] (f : FilterFunction K ℝ) (n : ℕ) :
    (dgmOrderFree k f n).points = 0 := by
  letI : IsEmpty (TotalFace (supportComplex.{u, v} K)) :=
    ⟨fun s => isEmptyElim ((totalFaceRelabelEquiv.{u, v} K).symm s)⟩
  exact dgm_empty_faces k f.toSupport n

end TDA.Persistence
