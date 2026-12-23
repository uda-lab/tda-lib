import TDA.Persistence.Reduction.PresentationBarcode
import TDA.Persistence.Morse.ReducerDiagram
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction

variable {g r : ℕ}

/-- The real-valued height of a reducer position. -/
def eventRealGrade (hg : Fin g → ℚ) (hr : Fin r → ℚ) (p : Fin (g + r)) : ℝ :=
  (eventHeight hg hr ((eventPositionEquiv hg hr).symm p) : ℚ)

/-- The number of generator and relation events available by a real parameter. -/
noncomputable def eventStage (hg : Fin g → ℚ) (hr : Fin r → ℚ) (a : ℝ) : ℕ :=
  (Finset.univ.filter fun p : Fin (g + r) => eventRealGrade hg hr p ≤ a).card

/-- Event grades are monotone in the reducer's lexicographic event order. -/
theorem eventRealGrade_monotone (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    Monotone (eventRealGrade hg hr) := by
  intro p q hpq
  have hpos : eventPositionEquiv hg hr ((eventPositionEquiv hg hr).symm p) ≤
      eventPositionEquiv hg hr ((eventPositionEquiv hg hr).symm q) := by
    simpa using hpq
  have hkey := (eventPositionEquiv_le_iff hg hr
    ((eventPositionEquiv hg hr).symm p) ((eventPositionEquiv hg hr).symm q)).mp hpos
  change toLex (eventHeight hg hr ((eventPositionEquiv hg hr).symm p),
      finSumFinEquiv ((eventPositionEquiv hg hr).symm p)) ≤
    toLex (eventHeight hg hr ((eventPositionEquiv hg hr).symm q),
      finSumFinEquiv ((eventPositionEquiv hg hr).symm q)) at hkey
  change ((eventHeight hg hr ((eventPositionEquiv hg hr).symm p) : ℚ) : ℝ) ≤
    ((eventHeight hg hr ((eventPositionEquiv hg hr).symm q) : ℚ) : ℝ)
  rcases Prod.Lex.toLex_le_toLex.mp hkey with hlt | ⟨heq, _⟩
  · exact_mod_cast le_of_lt hlt
  · exact_mod_cast le_of_eq heq

/-- A height cut is exactly the reducer prefix ending after every event at that height. -/
theorem eventRealGrade_le_iff_lt_stage (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (a : ℝ) (p : Fin (g + r)) :
    eventRealGrade hg hr p ≤ a ↔ p.val < eventStage hg hr a := by
  constructor
  · intro hp
    have hsub : Finset.Iic p ⊆ Finset.univ.filter fun q : Fin (g + r) =>
        eventRealGrade hg hr q ≤ a := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (eventRealGrade_monotone hg hr (Finset.mem_Iic.mp hq)).trans hp
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact hcard
  · intro hp
    by_contra hnot
    have hsub : (Finset.univ.filter fun q : Fin (g + r) =>
        eventRealGrade hg hr q ≤ a) ⊆ Finset.Iio p := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine Finset.mem_Iio.mpr (lt_of_not_ge fun hpq => hnot ?_)
      exact (eventRealGrade_monotone hg hr hpq).trans hq
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    exact (not_lt_of_ge hcard) hp

/-- The event prefix grows with the real parameter. -/
theorem eventStage_mono (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    {a b : ℝ} (hab : a ≤ b) : eventStage hg hr a ≤ eventStage hg hr b := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.trans hab

variable {k : Type*} [Field k] [DecidableEq k]
variable {P : Type*} [Preorder P]

namespace Internal

/-- Given `hsupport`, regrade `X` to the real generator and relation heights cast from `hg` and
`hr`. -/
abbrev realPresentation
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) :
    MatrixPresentation k ℝ g r :=
  X.regradeLabels (fun j => (hg j : ℝ)) (fun i => (hr i : ℝ)) fun i j hij => by
    exact_mod_cast hsupport i j hij

/-- The real graded family of generator indices with grades cast from `hg`. -/
abbrev realGeneratorFamily (hg : Fin g → ℚ) :
    GradedFree.GradedGenerators.{0,0} ℝ where
  Carrier := Fin g
  grade j := (hg j : ℝ)

/-- The real graded family of relation indices with grades cast from `hr`. -/
abbrev realRelationFamily (hr : Fin r → ℚ) :
    GradedFree.GradedGenerators.{0,0} ℝ where
  Carrier := Fin r
  grade i := (hr i : ℝ)

/-- Embed generator coefficients at generator events and put zero at relation events. -/
def generatorChain (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (z : Fin g →₀ k) : Fin (g + r) → k := fun p =>
  match (eventPositionEquiv hg hr).symm p with
  | .inl j => z j
  | .inr _ => 0

end Internal

end TDA.Persistence.Reduction.PresentationBarcode
