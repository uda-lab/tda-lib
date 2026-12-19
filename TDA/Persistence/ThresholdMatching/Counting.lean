import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

universe u v

/-- A deficient set of neighbors rules out a perfect matching in any finite relation. -/
theorem noPerfectMatching_of_small_neighborSet
    {L : Type u} {R : Type v} [DecidableEq L] [DecidableEq R]
    (edge : L → R → Prop) (S : Finset L) (Rset : Finset R)
    (hcard : Rset.card < S.card)
    (hneighbors : ∀ l ∈ S, ∀ r, edge l r → r ∈ Rset) :
    ¬ ∃ e : L ≃ R, ∀ l, edge l (e l) := by
  intro hmatching
  rcases hmatching with ⟨e, hedge⟩
  let f : S → Rset := fun l =>
    ⟨e l, hneighbors l l.property (e l) (hedge l)⟩
  have hmaps : Set.MapsTo e S Rset := by
    intro l hl
    exact hneighbors l hl (e l) (hedge l)
  have hinj : (S : Set L).InjOn e := by
    intro l hl l' hl' heq
    exact e.injective heq
  have hcontra : S.card ≤ Rset.card := Finset.card_le_card_of_injOn e hmaps hinj
  exact (not_le_of_gt hcard) hcontra

end TDA.Persistence.ThresholdMatching
