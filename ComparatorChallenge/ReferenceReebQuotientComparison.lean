import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.Category.TopCat.Basic

open CategoryTheory

universe u

namespace TDA.Reeb

def overBaseMap {Y : Type u} [TopologicalSpace Y] (A : Over (TopCat.of Y)) : C(A.left, Y) :=
  A.hom.hom

theorem overBaseMap_comm {Y : Type u} [TopologicalSpace Y] {A B : Over (TopCat.of Y)}
    (φ : A ⟶ B) (x : A.left) : overBaseMap B (φ.left.hom x) = overBaseMap A x := by
  rw [overBaseMap, overBaseMap, ← Over.w φ]
  rfl

end TDA.Reeb
