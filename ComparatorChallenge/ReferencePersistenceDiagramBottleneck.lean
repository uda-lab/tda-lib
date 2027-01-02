import ComparatorChallenge.ReferencePersistenceDiagramLaws
import Mathlib

namespace TDA.Persistence

open scoped ENNReal

-- Every-matching estimate, the half-persistence cost of each unmatched occurrence.
noncomputable def diagonalCost (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (|p.2 - p.1| / 2)

-- Every-matching estimate, the maximum-norm cost of each matched pair.
def finitePairCost (p q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max |p.1 - q.1| |p.2 - q.2|)

def essentialPairCost (b c : ℝ) : ℝ≥0∞ := ENNReal.ofReal |b - c|

-- Every-matching estimate, “any partial injection of their occurrence labels” (essential types are empty in the estimate).
structure OccurrenceMatching (F₁ F₂ E₁ E₂ : Type*) where
  finite : F₁ → Option F₂
  finite_injective : ∀ i i' j, finite i = some j → finite i' = some j → i = i'
  essential : E₁ ≃ E₂

namespace OccurrenceMatching

variable {F₁ F₂ E₁ E₂ : Type*}
variable [Fintype F₁] [Fintype F₂] [Fintype E₁] [Fintype E₂]

noncomputable def cost (M : OccurrenceMatching F₁ F₂ E₁ E₂)
    (x : F₁ → ℝ × ℝ) (y : F₂ → ℝ × ℝ)
    (b : E₁ → ℝ) (c : E₂ → ℝ) : ℝ≥0∞ :=
  letI := Classical.decEq F₁
  letI := Classical.decEq F₂
  max ((Finset.univ : Finset F₁).sup fun i =>
      match M.finite i with
      | some j => finitePairCost (x i) (y j)
      | none => diagonalCost (x i))
    (max ((Finset.univ : Finset F₂).sup fun j =>
      if ∃ i, M.finite i = some j then 0 else diagonalCost (y j))
      ((Finset.univ : Finset E₁).sup fun k => essentialPairCost (b k) (c (M.essential k))))

end OccurrenceMatching

noncomputable def presentationBottleneck {F₁ F₂ E₁ E₂ : Type*}
    [Fintype F₁] [Fintype F₂] [Fintype E₁] [Fintype E₂]
    (x : F₁ → ℝ × ℝ) (y : F₂ → ℝ × ℝ)
    (b : E₁ → ℝ) (c : E₂ → ℝ) : ℝ≥0∞ :=
  ⨅ M : OccurrenceMatching F₁ F₂ E₁ E₂, M.cost x y b c

abbrev Diagram.finiteOccurrences (D : Diagram ℝ) : Type := finitePart D.points

abbrev Diagram.essentialOccurrences (D : Diagram ℝ) : Type := essentialPart D.points

noncomputable instance (D : Diagram ℝ) : Fintype D.finiteOccurrences := by
  unfold Diagram.finiteOccurrences
  infer_instance

noncomputable instance (D : Diagram ℝ) : Fintype D.essentialOccurrences := by
  unfold Diagram.essentialOccurrences
  infer_instance

noncomputable def bottleneck (D E : Diagram ℝ) : ℝ≥0∞ :=
  presentationBottleneck
    (fun p : D.finiteOccurrences => p.1)
    (fun p : E.finiteOccurrences => p.1)
    (fun b : D.essentialOccurrences => b.1)
    (fun b : E.essentialOccurrences => b.1)

end TDA.Persistence
