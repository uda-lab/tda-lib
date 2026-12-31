import ComparatorChallenge.ReferenceReebConstructibleSpace
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.LocallyPathConnected

open CategoryTheory

namespace TDA.Reeb

noncomputable section

def IsConstructibleSpace : ObjectProperty (Over (TopCat.of ℝ)) := fun A =>
  ∃ (n : ℕ) (S : CriticalValues n) (P : CylinderPresentation.{0} n),
    (∀ i, CompactSpace (P.V i)) ∧ (∀ i, LocallyPathConnectedSpace (P.V i)) ∧
      (∀ e, CompactSpace (P.E e)) ∧ (∀ e, LocallyPathConnectedSpace (P.E e)) ∧
        Nonempty (A ≅ Over.mk (TopCat.ofHom (P.height S)))

end

end TDA.Reeb
