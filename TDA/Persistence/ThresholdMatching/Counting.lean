import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

universe u

/-- A deficient set of neighbors rules out a perfect matching in any finite relation. -/
theorem noPerfectMatching_of_small_neighborSet
    {L R : Type u} [Fintype L] [Fintype R]
    (edge : L → R → Prop) (S : Finset L) (Rset : Finset R)
    (hcard : Rset.card < S.card)
    (hneighbors : ∀ l ∈ S, ∀ r, edge l r → r ∈ Rset) :
    ¬ ∃ e : L ≃ R, ∀ l, edge l (e l) := by
  intro hmatching
  rcases hmatching with ⟨e, hedge⟩
  let f : S → Rset := fun l =>
    ⟨e l, hneighbors l l.property (e l) (hedge l)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hab)
  have hcard' : Fintype.card S ≤ Fintype.card Rset :=
    Fintype.card_le_of_injective f hinj
  have hcontra : S.card ≤ Rset.card := by simpa using hcard'
  exact (not_le_of_gt hcard) hcontra

end TDA.Persistence.ThresholdMatching
