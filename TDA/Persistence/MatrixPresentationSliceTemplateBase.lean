import TDA.Persistence.MatrixPresentation
import TDA.Persistence.Diagram
import TDA.Persistence.PositiveAffineSlice

set_option autoImplicit false

universe u

namespace TDA.Persistence

namespace MatrixPresentation

variable {k : Type u} [Field k] {g r : ℕ}

/-- The set of paired generator and relation grades used by the affine-switch
arrangement for this presentation. -/
noncomputable def affineGradeSet (X : MatrixPresentation k (Fin 2 → ℝ) g r) : Finset (ℝ × ℝ) :=
  (Finset.univ.image fun j => (X.generatorGrade j 0, X.generatorGrade j 1)) ∪
    (Finset.univ.image fun i => (X.relationGrade i 0, X.relationGrade i 1))

/-- One occurrence for each finite generator-to-relation bar and each essential
generator bar. Repeated labels remain repeated occurrences. -/
structure SliceBarcodeTemplate (g r : ℕ) where
  finiteTokens : Multiset (Fin g × Fin r)
  essentialLabels : Multiset (Fin g)

namespace SliceBarcodeTemplate

/-- Evaluate the label tokens as a diagram on a positive affine line. A finite
token is retained exactly when its endpoints are strictly ordered. -/
noncomputable def toDiagram (T : SliceBarcodeTemplate g r)
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) (L : PositiveAffineLine 2) : Diagram ℝ where
  points :=
    T.finiteTokens.filterMap (fun e =>
      if h : L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)
      then some (L.entrance (X.generatorGrade e.1),
        (L.entrance (X.relationGrade e.2) : WithTop ℝ)) else none) +
      T.essentialLabels.map (fun j =>
        (L.entrance (X.generatorGrade j), ⊤))
  offDiagonal := by
    intro z hz
    rw [Multiset.mem_add] at hz
    rcases hz with hz | hz
    · obtain ⟨e, he, heq⟩ := (Multiset.mem_filterMap _ _).mp hz
      by_cases hp : L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)
      · rw [dif_pos hp] at heq
        injection heq with hz'
        subst z
        exact ne_of_lt (WithTop.coe_lt_coe.mpr hp)
      · rw [dif_neg hp] at heq
        contradiction
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hz
      exact ne_of_lt (WithTop.coe_lt_top _)

end SliceBarcodeTemplate

end MatrixPresentation

end TDA.Persistence
