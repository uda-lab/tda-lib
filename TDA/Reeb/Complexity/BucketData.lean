import TDA.Reeb.Complexity.Merge

namespace TDA.Reeb.Complexity

/-- Atoms at positions `Fin atoms`, each assigned to one of the group positions `Fin groups`. -/
structure Buckets where
  /-- The number of atom positions. -/
  atoms : ℕ
  /-- The number of group positions. -/
  groups : ℕ
  /-- The group position of each atom position. -/
  group : Fin atoms → Fin groups

/-- A bijection of atom positions and a map of group positions commuting with the group
assignments. -/
def Fits (A B : Buckets) : Prop :=
  ∃ p : Fin A.atoms ≃ Fin B.atoms, ∃ h : Fin A.groups → Fin B.groups,
    ∀ i, B.group (p i) = h (A.group i)

/-- The rational grid with the heights `0, 3, 4, 5`. -/
def levels0345 : Grid 3 where
  q := ![0, 3, 4, 5]
  increasing := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i <;> simp <;> norm_num

/-- The merge tree with the atoms of `A` at height `0`, its groups at heights `3` and `4`, and one
label at height `5`. -/
def early (A : Buckets) : Merge 3 where
  size := ![A.atoms, A.groups, A.groups, 1]
  step
    | ⟨0, _⟩ => A.group
    | ⟨1, _⟩ => id
    | ⟨2, _⟩ => fun _ => ⟨0, Nat.one_pos⟩
    | ⟨_ + 3, h⟩ => absurd h (by omega)
  root := rfl

/-- The merge tree with the atoms of `B` at heights `0` and `3`, its groups at height `4`, and one
label at height `5`. -/
def late (B : Buckets) : Merge 3 where
  size := ![B.atoms, B.atoms, B.groups, 1]
  step
    | ⟨0, _⟩ => id
    | ⟨1, _⟩ => B.group
    | ⟨2, _⟩ => fun _ => ⟨0, Nat.one_pos⟩
    | ⟨_ + 3, h⟩ => absurd h (by omega)
  root := rfl

end TDA.Reeb.Complexity
