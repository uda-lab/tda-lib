import ComparatorChallenge.ReferencePersistenceRankErosion
import ComparatorChallenge.ReferencePersistenceCoordinateGridKan
import ComparatorChallenge.ReferencePersistenceReductionF2MatrixRank
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace TDA.Persistence

open CategoryTheory
open scoped TDA.Persistence
open TDA.Persistence.Reduction

abbrev RatGrid (n : ℕ) := Fin n → List ℚ

namespace RatGrid

variable {n : ℕ}

def realGrade (x : Fin n → ℚ) : Fin n → ℝ := fun i => (x i : ℝ)

theorem realGrade_le_iff {x y : Fin n → ℚ} : realGrade x ≤ realGrade y ↔ x ≤ y :=
  ⟨fun h i => Rat.cast_le.mp (h i), fun h i => Rat.cast_le.mpr (h i)⟩

variable (V : RatGrid n)

def points : Finset (Fin n → ℚ) := Fintype.piFinset fun i => (V i).toFinset

theorem mem_points {a : Fin n → ℚ} : a ∈ V.points ↔ ∀ i, a i ∈ V i := by
  simp [points]

noncomputable def grid : CoordinateGrid n :=
  fun i => (V i).toFinset.image (fun x : ℚ => (x : ℝ))

theorem mem_grid {i : Fin n} {c : ℝ} : c ∈ V.grid i ↔ ∃ q ∈ V i, (q : ℝ) = c := by
  simp [grid]

noncomputable def ratPoint (p : V.grid.Point) : Fin n → ℚ :=
  fun i => Classical.choose (V.mem_grid.mp (p i).property)

theorem ratPoint_mem (p : V.grid.Point) (i : Fin n) : V.ratPoint p i ∈ V i :=
  (Classical.choose_spec (V.mem_grid.mp (p i).property)).1

theorem ratPoint_cast (p : V.grid.Point) (i : Fin n) :
    ((V.ratPoint p i : ℚ) : ℝ) = (p i).val :=
  (Classical.choose_spec (V.mem_grid.mp (p i).property)).2

theorem realGrade_ratPoint (p : V.grid.Point) :
    realGrade (V.ratPoint p) = V.grid.embedding p :=
  funext fun i => V.ratPoint_cast p i

theorem ratPoint_mem_points (p : V.grid.Point) : V.ratPoint p ∈ V.points :=
  V.mem_points.mpr (V.ratPoint_mem p)

theorem ratPoint_le_iff {p q : V.grid.Point} : V.ratPoint p ≤ V.ratPoint q ↔ p ≤ q := by
  rw [← realGrade_le_iff, V.realGrade_ratPoint, V.realGrade_ratPoint]
  exact V.grid.embedding.le_iff_le

def hasLower (x : Fin n → ℚ) : Bool := decide (∀ i, ∃ g ∈ V i, g ≤ x i)

def floorCoord (l : List ℚ) (x : ℚ) : ℚ := ((l.filter (· ≤ x)).max?).getD x

def floor (x : Fin n → ℚ) : Fin n → ℚ := fun i => floorCoord (V i) (x i)

end RatGrid

structure F2GridRep (n : ℕ) where
  values : RatGrid n
  dim : (Fin n → ℚ) → ℕ
  map : (a b : Fin n → ℚ) → Matrix (Fin (dim b)) (Fin (dim a)) (ZMod 2)

namespace F2GridRep

open RatGrid

variable {n : ℕ} (R : F2GridRep n)

def Valid : Prop :=
  (∀ a ∈ R.values.points, R.map a a = 1) ∧
    ∀ a ∈ R.values.points, ∀ b ∈ R.values.points, ∀ c ∈ R.values.points, a ≤ b → b ≤ c →
      R.map b c * R.map a b = R.map a c

instance : Decidable R.Valid := by
  unfold Valid
  infer_instance

noncomputable abbrev grid : CoordinateGrid n := R.values.grid

noncomputable def toModule (h : R.Valid) : PModule.{0,0,0} (ZMod 2) R.grid.Point where
  obj p := ModuleCat.of (ZMod 2) (Fin (R.dim (R.values.ratPoint p)) → ZMod 2)
  map {p q} _ := ModuleCat.ofHom (R.map (R.values.ratPoint p) (R.values.ratPoint q)).mulVecLin
  map_id p := by
    ext1
    simp [h.1 _ (R.values.ratPoint_mem_points p)]
  map_comp {p q r} f g := by
    ext1
    rw [← h.2 _ (R.values.ratPoint_mem_points p) _ (R.values.ratPoint_mem_points q) _
      (R.values.ratPoint_mem_points r) (R.values.ratPoint_le_iff.mpr (leOfHom f))
      (R.values.ratPoint_le_iff.mpr (leOfHom g)), Matrix.mulVecLin_mul]
    rfl

def rankAt (x y : Fin n → ℚ) : ℕ :=
  if R.values.hasLower x then F2Matrix.rank (R.map (R.values.floor x) (R.values.floor y)) else 0

end F2GridRep

end TDA.Persistence
