import ComparatorChallenge.ReferencePersistenceCoordinateGrid
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

set_option autoImplicit false

universe u w

namespace TDA.Persistence.CoordinateGrid

open CategoryTheory CategoryTheory.Limits
open scoped TDA.Persistence

variable {n : ℕ} (G : CoordinateGrid n)

noncomputable abbrev floorArrow (a : Fin n → ℝ) (ha : G.HasLowerPoint a) :
    CostructuredArrow G.embedding.monotone.functor a :=
  CostructuredArrow.mk (Y := G.floor a ha) (homOfLE (G.floor_le a ha))

variable {R : Type u} [Ring R]

noncomputable abbrev lan :
    PModule.{u,0,w} R G.Point ⥤ PModule.{u,0,w} R (Fin n → ℝ) :=
  G.embedding.monotone.functor.lan

end TDA.Persistence.CoordinateGrid
