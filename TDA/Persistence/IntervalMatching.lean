import TDA.Persistence.SupportInterval
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.NNReal.Basic

/-!
# Set-level matching data for real interval supports

The relations in this file express exactly the overlap conditions used to
construct interleavings of sums of support modules.
-/

set_option autoImplicit false

namespace TDA.Persistence.IntervalMatching

open scoped NNReal

/-- The conditions for a coefficient-preserving map from `S` to the
`ε`-translate of `T` to be natural and to compose to the structure map. -/
def directedClose (ε : ℝ≥0) (S T : Set ℝ) : Prop :=
  (∀ p q : ℝ, p ≤ q → p ∈ S → q + (ε : ℝ) ∈ T →
    q ∈ S ∧ p + (ε : ℝ) ∈ T) ∧
  (∀ t : ℝ, t ∈ S → t + (ε : ℝ) + (ε : ℝ) ∈ S →
    t + (ε : ℝ) ∈ T)

/-- Symmetric `ε`-closeness of two supports, including the overlap needed for
both composite equations. -/
def epsilonClose (ε : ℝ≥0) (S T : Set ℝ) : Prop :=
  directedClose ε S T ∧ directedClose ε T S

/-- Every structure map of length `2ε` on the support module is zero. -/
def twoThin (ε : ℝ≥0) (S : Set ℝ) : Prop :=
  ∀ t : ℝ, t ∈ S → t + (ε : ℝ) + (ε : ℝ) ∉ S

/-- A partial bijection between two support families, with close matched
supports and `2ε`-thin unmatched supports. No restriction is imposed on either
index type. -/
structure MatchingDatum {ι κ : Type} (ε : ℝ≥0)
    (S : ι → Set ℝ) (T : κ → Set ℝ) where
  /-- The partner, when present, of each left index. -/
  forward : ι → Option κ
  /-- The partner, when present, of each right index. -/
  backward : κ → Option ι
  /-- The two partial maps describe the same pairs. -/
  matches_iff : ∀ i j, forward i = some j ↔ backward j = some i
  /-- Matched supports satisfy the symmetric overlap conditions. -/
  close_of_forward : ∀ {i j}, forward i = some j → epsilonClose ε (S i) (T j)
  /-- An unmatched left support has zero `2ε` structure maps. -/
  thin_of_forward_none : ∀ i, forward i = none → twoThin ε (S i)
  /-- An unmatched right support has zero `2ε` structure maps. -/
  thin_of_backward_none : ∀ j, backward j = none → twoThin ε (T j)

end TDA.Persistence.IntervalMatching
