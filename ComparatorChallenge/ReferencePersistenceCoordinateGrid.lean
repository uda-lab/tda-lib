import ComparatorChallenge.ReferencePersistenceRealCoordinates
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

set_option autoImplicit false

namespace TDA.Persistence

open CategoryTheory
open scoped TDA.Persistence

abbrev CoordinateGrid (n : ℕ) := Fin n → Finset ℝ

namespace CoordinateGrid

variable {n : ℕ} (G : CoordinateGrid n)

abbrev Point := ∀ i : Fin n, {x : ℝ // x ∈ G i}

def embedding : G.Point ↪o (Fin n → ℝ) where
  toFun x i := (x i).val
  inj' := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun h i)
  map_rel_iff' := Iff.rfl

def HasLowerPoint (a : Fin n → ℝ) : Prop := ∃ p : G.Point, G.embedding p ≤ a

private theorem coordinateBelow_nonempty (a : Fin n → ℝ) (ha : G.HasLowerPoint a) (i : Fin n) :
    ((G i).filter (fun x => x ≤ a i)).Nonempty := by
  classical
  obtain ⟨p, hp⟩ := ha
  exact ⟨(p i).val, Finset.mem_filter.mpr ⟨(p i).property, hp i⟩⟩

noncomputable def floor (a : Fin n → ℝ) (ha : G.HasLowerPoint a) : G.Point := by
  classical
  exact fun i => ⟨((G i).filter (fun x => x ≤ a i)).max' (coordinateBelow_nonempty G a ha i),
    (Finset.mem_filter.mp (Finset.max'_mem _ (coordinateBelow_nonempty G a ha i))).1⟩

theorem floor_le (a : Fin n → ℝ) (ha : G.HasLowerPoint a) :
    G.embedding (G.floor a ha) ≤ a := by
  classical
  intro i
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (coordinateBelow_nonempty G a ha i))).2

end CoordinateGrid

scoped instance (priority := 10000) coordinateGridPreorderCategory {n : ℕ}
    (G : CoordinateGrid n) : SmallCategory G.Point := Preorder.smallCategory _

open scoped TDA.Persistence

end TDA.Persistence
