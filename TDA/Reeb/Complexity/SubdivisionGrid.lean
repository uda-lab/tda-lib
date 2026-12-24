import Mathlib.Data.List.Dedup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import TDA.Reeb.Complexity.Layers

namespace TDA.Reeb.Complexity

variable {n m : ℕ}

/-- Every rational level of the first grid occurs in the second grid. -/
def Extends (g : Grid n) (t : Grid m) : Prop :=
  Set.range g.q ⊆ Set.range t.q

private def levelCandidates (g : Grid n) (t : Grid m) : List ℚ :=
  List.ofFn g.q ++ List.ofFn t.q

private def unionLevels (g : Grid n) (t : Grid m) : List ℚ :=
  (levelCandidates g t).dedup.insertionSort (· ≤ ·)

private theorem mem_unionLevels (g : Grid n) (t : Grid m) (q : ℚ) :
    q ∈ unionLevels g t ↔ q ∈ Set.range g.q ∪ Set.range t.q := by
  simp only [unionLevels, List.mem_insertionSort, List.mem_dedup, levelCandidates,
    List.mem_append, List.mem_ofFn', Set.mem_union]

private theorem unionLevels_sorted (g : Grid n) (t : Grid m) :
    (unionLevels g t).SortedLT :=
  List.sortedLE_insertionSort.sortedLT_of_nodup
    ((List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _))

private theorem unionLevels_count (g : Grid n) (t : Grid m) :
    (unionLevels g t).length - 1 + 1 = (unionLevels g t).length := by
  have hp := List.length_pos_of_mem
    ((mem_unionLevels g t (g.q 0)).2 (Or.inl ⟨0, rfl⟩))
  omega

/-- The strictly increasing grid of distinct rational levels from both inputs. -/
def unionGrid (g : Grid n) (t : Grid m) : Σ k : ℕ, Grid k :=
  ⟨(unionLevels g t).length - 1,
    ⟨fun i => (unionLevels g t).get (i.cast (unionLevels_count g t)),
      fun _ _ hij => (unionLevels_sorted g t).strictMono_get hij⟩⟩

/-- The union grid contains exactly the levels of the two inputs. -/
theorem unionGrid_range (g : Grid n) (t : Grid m) :
    Set.range (unionGrid g t).2.q = Set.range g.q ∪ Set.range t.q := by
  ext q
  rw [← mem_unionLevels g t q, List.mem_iff_get]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.cast (unionLevels_count g t), rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.cast (unionLevels_count g t).symm, hi⟩

/-- The union grid extends the first input grid. -/
theorem unionGrid_extends_left (g : Grid n) (t : Grid m) :
    Extends g (unionGrid g t).2 := by
  rw [Extends, unionGrid_range]
  exact Set.subset_union_left

/-- The union grid extends the second input grid. -/
theorem unionGrid_extends_right (g : Grid n) (t : Grid m) :
    Extends t (unionGrid g t).2 := by
  rw [Extends, unionGrid_range]
  exact Set.subset_union_right

/-- The union grid has at most the sum of the input level counts. -/
theorem unionGrid_length_le (g : Grid n) (t : Grid m) :
    (unionGrid g t).1 + 1 ≤ n + m + 2 := by
  change (unionLevels g t).length - 1 + 1 ≤ _
  rw [unionLevels_count, unionLevels, List.length_insertionSort]
  simpa [levelCandidates, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (levelCandidates g t).dedup_sublist.length_le

/-- Casting exact rational levels preserves grid extension. -/
theorem Extends.real {g : Grid n} {t : Grid m} (h : Extends g t) :
    Set.range g.real.value ⊆ Set.range t.real.value := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := h ⟨i, rfl⟩
  exact ⟨j, congrArg (fun q : ℚ => (q : ℝ)) hj⟩

end TDA.Reeb.Complexity
