import TDA.Persistence.InterleavingComplexity.Certificate

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- Each clause has three literal occurrences, each labelled by a variable and its true value. -/
abbrev Formula (n m : ℕ) := Fin m → Fin 3 → Fin n × Bool

/-- An ordinary satisfying assignment makes at least one occurrence true in each clause. -/
def Sat {n m : ℕ} (φ : Formula n m) : Prop :=
  ∃ σ : Fin n → Bool, ∀ c, ∃ j, σ (φ c j).1 = (φ c j).2

/-- Support masks for a product of binary matrices, with selected entries prescribed to be one. -/
structure OneTest (a d b : ℕ) where
  /-- Allowed entries of the left matrix. -/
  allowA : Fin a → Fin d → Bool
  /-- Allowed entries of the right matrix. -/
  allowB : Fin d → Fin b → Bool
  /-- Entries of the product required to equal one. -/
  must : Fin a → Fin b → Bool

/-- Two binary matrices respect the support masks and attain one at every prescribed entry. -/
def Feasible {a d b : ℕ} (T : OneTest a d b) : Prop :=
  ∃ (A : Matrix (Fin a) (Fin d) F) (B : Matrix (Fin d) (Fin b) F),
    (∀ i k, T.allowA i k = false → A i k = 0) ∧
    (∀ k j, T.allowB k j = false → B k j = 0) ∧
    (∀ i j, T.must i j = true → (A * B) i j = 1)

end TDA.Persistence.InterleavingComplexity
