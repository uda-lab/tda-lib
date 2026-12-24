import TDA.Reeb.Complexity.BucketCoordinates

/-!
# Atom evaluations in the strict bucket trees

At positive times each atom determines a label in the strict fibre. The structure maps
preserve these labels, including the two transitions that leave the coordinates unchanged.
-/

open CategoryTheory

namespace TDA.Reeb.Complexity

variable {A B : Buckets}

/-- The label of the atom `i` in the strict fibre of `early A` at a positive time `u`: the atom
up to `3`, its group up to `5`, the top label afterwards. -/
noncomputable def earlyEval (A : Buckets) {u : ℝ} (hu : 0 < u) (i : Fin A.atoms) :
    (tree levels0345 (early A) .strict).obj u :=
  if h₃ : u ≤ 3 then (earlyAtoms A hu h₃).symm i
  else if h₅ : u ≤ 5 then (earlyGroups A (not_le.mp h₃) h₅).symm (A.group i)
  else (rootEquiv (early A) (not_le.mp h₅)).symm 0

/-- The label of the atom `j` in the strict fibre of `late B` at a positive time `u`: the atom
up to `4`, its group up to `5`, the top label afterwards. -/
noncomputable def lateEval (B : Buckets) {u : ℝ} (hu : 0 < u) (j : Fin B.atoms) :
    (tree levels0345 (late B) .strict).obj u :=
  if h₄ : u ≤ 4 then (lateAtoms B hu h₄).symm j
  else if h₅ : u ≤ 5 then (lateGroups B (not_le.mp h₄) h₅).symm (B.group j)
  else (rootEquiv (late B) (not_le.mp h₅)).symm 0

/-- On `(0, 3]` the early label of an atom is its atom position. -/
theorem earlyEval_atoms {u : ℝ} (hu : 0 < u) (h₃ : u ≤ 3) (i : Fin A.atoms) :
    earlyEval A hu i = (earlyAtoms A hu h₃).symm i :=
  dite_eq_left h₃

/-- After time 3 and through time 5 the early label of an atom is its group position. -/
theorem earlyEval_groups {u : ℝ} (hu : 0 < u) (h₃ : 3 < u) (h₅ : u ≤ 5) (i : Fin A.atoms) :
    earlyEval A hu i = (earlyGroups A h₃ h₅).symm (A.group i) := by
  rw [earlyEval, dite_eq_right (not_le.mpr h₃), dite_eq_left h₅]

/-- On `(0, 4]` the late label of an atom is its atom position. -/
theorem lateEval_atoms {u : ℝ} (hu : 0 < u) (h₄ : u ≤ 4) (j : Fin B.atoms) :
    lateEval B hu j = (lateAtoms B hu h₄).symm j :=
  dite_eq_left h₄

/-- After time 4 and through time 5 the late label of an atom is its group position. -/
theorem lateEval_groups {u : ℝ} (hu : 0 < u) (h₄ : 4 < u) (h₅ : u ≤ 5) (j : Fin B.atoms) :
    lateEval B hu j = (lateGroups B h₄ h₅).symm (B.group j) := by
  rw [lateEval, dite_eq_right (not_le.mpr h₄), dite_eq_left h₅]

/-- Above height 5 every atom of the early tree evaluates to the root. -/
theorem earlyEval_root {u : ℝ} (hu : 0 < u) (h₅ : 5 < u) (i : Fin A.atoms) :
    earlyEval A hu i = (rootEquiv (early A) h₅).symm 0 := by
  rw [earlyEval, dite_eq_right (show ¬ u ≤ 3 by linarith), dite_eq_right (not_le.mpr h₅)]

/-- Above height 5 every atom of the late tree evaluates to the root. -/
theorem lateEval_root {u : ℝ} (hu : 0 < u) (h₅ : 5 < u) (j : Fin B.atoms) :
    lateEval B hu j = (rootEquiv (late B) h₅).symm 0 := by
  rw [lateEval, dite_eq_right (show ¬ u ≤ 4 by linarith), dite_eq_right (not_le.mpr h₅)]

/-- The maps of `early A` send atom labels to atom labels. -/
theorem earlyEval_map {s t : ℝ} (h : s ≤ t) (hs : 0 < s) (i : Fin A.atoms) :
    (tree levels0345 (early A) .strict).map (homOfLE h) (earlyEval A hs i) =
      earlyEval A (hs.trans_le h) i := by
  have ht := hs.trans_le h
  rcases le_or_gt t 5 with ht₅ | ht₅
  · rcases le_or_gt t 3 with ht₃ | ht₃
    · apply (earlyAtoms A ht ht₃).injective
      simp only [earlyEval_atoms hs (h.trans ht₃), earlyAtoms_map A h hs (h.trans ht₃) ht ht₃,
        earlyEval_atoms ht ht₃, Equiv.apply_symm_apply]
    · apply (earlyGroups A ht₃ ht₅).injective
      rw [earlyEval_groups ht ht₃ ht₅, Equiv.apply_symm_apply]
      rcases le_or_gt s 3 with hs₃ | hs₃
      · rw [earlyEval_atoms hs hs₃, earlyGroups_map_earlyAtoms A h hs hs₃ ht₃ ht₅,
          Equiv.apply_symm_apply]
      · rw [earlyEval_groups hs hs₃ (h.trans ht₅),
          earlyGroups_map A h hs₃ (h.trans ht₅) ht₃ ht₅, Equiv.apply_symm_apply]
  · apply (rootEquiv _ ht₅).injective
    rw [root_map _ h ht₅, earlyEval_root ht ht₅, Equiv.apply_symm_apply]

/-- The maps of `late B` send atom labels to atom labels. -/
theorem lateEval_map {s t : ℝ} (h : s ≤ t) (hs : 0 < s) (j : Fin B.atoms) :
    (tree levels0345 (late B) .strict).map (homOfLE h) (lateEval B hs j) =
      lateEval B (hs.trans_le h) j := by
  have ht := hs.trans_le h
  rcases le_or_gt t 5 with ht₅ | ht₅
  · rcases le_or_gt t 4 with ht₄ | ht₄
    · apply (lateAtoms B ht ht₄).injective
      simp only [lateEval_atoms hs (h.trans ht₄), lateAtoms_map B h hs (h.trans ht₄) ht ht₄,
        lateEval_atoms ht ht₄, Equiv.apply_symm_apply]
    · apply (lateGroups B ht₄ ht₅).injective
      rw [lateEval_groups ht ht₄ ht₅, Equiv.apply_symm_apply]
      rcases le_or_gt s 4 with hs₄ | hs₄
      · rw [lateEval_atoms hs hs₄, lateGroups_map_lateAtoms B h hs hs₄ ht₄ ht₅,
          Equiv.apply_symm_apply]
      · rw [lateEval_groups hs hs₄ (h.trans ht₅),
          lateGroups_map B h hs₄ (h.trans ht₅) ht₄ ht₅, Equiv.apply_symm_apply]
  · apply (rootEquiv _ ht₅).injective
    rw [root_map _ h ht₅, lateEval_root ht ht₅, Equiv.apply_symm_apply]

end TDA.Reeb.Complexity
