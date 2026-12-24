import TDA.Reeb.Complexity.Buckets
import TDA.Reeb.Complexity.BucketEvaluation

/-!
# Unit interleavings of strict bucket trees

For filled bucket data, every positive-time label is the evaluation of an atom. A commuting
atom bijection defines the two interleaving maps by descent along these evaluations.
-/

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

/-- A positive number of atom positions, and every group position assigned to an atom. -/
def Filled (A : Buckets) : Prop :=
  0 < A.atoms ∧ Function.Surjective A.group

variable {A B : Buckets}

/-- Every label of `early A` at a positive time is an atom label. -/
theorem earlyEval_surjective (a : Filled A) {u : ℝ} (hu : 0 < u) :
    Function.Surjective (earlyEval A hu) := by
  intro x
  rcases le_or_gt u 3 with h₃ | h₃
  · exact ⟨earlyAtoms A hu h₃ x, by rw [earlyEval_atoms hu h₃, Equiv.symm_apply_apply]⟩
  rcases le_or_gt u 5 with h₅ | h₅
  · obtain ⟨i, hi⟩ := a.2 (earlyGroups A h₃ h₅ x)
    exact ⟨i, by rw [earlyEval_groups hu h₃ h₅, hi, Equiv.symm_apply_apply]⟩
  · refine ⟨⟨0, a.1⟩, (rootEquiv (early A) h₅).injective ?_⟩
    exact Subsingleton.elim _ _

/-- Every label of `late B` at a positive time is an atom label. -/
theorem lateEval_surjective (b : Filled B) {u : ℝ} (hu : 0 < u) :
    Function.Surjective (lateEval B hu) := by
  intro y
  rcases le_or_gt u 4 with h₄ | h₄
  · exact ⟨lateAtoms B hu h₄ y, by rw [lateEval_atoms hu h₄, Equiv.symm_apply_apply]⟩
  rcases le_or_gt u 5 with h₅ | h₅
  · obtain ⟨j, hj⟩ := b.2 (lateGroups B h₄ h₅ y)
    exact ⟨j, by rw [lateEval_groups hu h₄ h₅, hj, Equiv.symm_apply_apply]⟩
  · refine ⟨⟨0, b.1⟩, (rootEquiv (late B) h₅).injective ?_⟩
    exact Subsingleton.elim _ _

/-! ### The two maps -/

private theorem shift_pos {t : ℝ} (ht : 0 < t) : 0 < t + ((1 : ℝ≥0) : ℝ) :=
  ht.trans_le (le_add_of_nonneg_right (1 : ℝ≥0).coe_nonneg)

/-- Equal early labels at `t` have equal late labels of their `p`-images at `t + 1`. -/
private theorem fwd_descends (p : Fin A.atoms ≃ Fin B.atoms) (h : Fin A.groups → Fin B.groups)
    (hc : ∀ i, B.group (p i) = h (A.group i)) {t : ℝ} (ht : 0 < t) (i i' : Fin A.atoms)
    (he : earlyEval A ht i = earlyEval A ht i') :
    lateEval B (shift_pos ht) (p i) = lateEval B (shift_pos ht) (p i') := by
  have h1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  rcases le_or_gt t 3 with h₃ | h₃
  · simp only [earlyEval_atoms ht h₃] at he
    rw [(earlyAtoms A ht h₃).symm.injective he]
  rcases le_or_gt (t + ((1 : ℝ≥0) : ℝ)) 5 with h₅ | h₅
  · have ht₅ : t ≤ 5 := by linarith
    simp only [earlyEval_groups ht h₃ ht₅] at he
    have hg := (earlyGroups A h₃ ht₅).symm.injective he
    have h₄ : 4 < t + ((1 : ℝ≥0) : ℝ) := by rw [h1]; linarith
    simp only [lateEval_groups _ h₄ h₅, hc, hg]
  · simp only [lateEval_root _ h₅]

/-- Equal late labels at `t` have equal early labels of their `p.symm`-images at `t + 1`. -/
private theorem bwd_descends (p : Fin A.atoms ≃ Fin B.atoms) {t : ℝ} (ht : 0 < t)
    (j j' : Fin B.atoms) (he : lateEval B ht j = lateEval B ht j') :
    earlyEval A (shift_pos ht) (p.symm j) = earlyEval A (shift_pos ht) (p.symm j') := by
  have h1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  rcases le_or_gt t 4 with h₄ | h₄
  · simp only [lateEval_atoms ht h₄] at he
    rw [(lateAtoms B ht h₄).symm.injective he]
  · have h₅ : 5 < t + ((1 : ℝ≥0) : ℝ) := by rw [h1]; linarith
    simp only [earlyEval_root _ h₅]

/-- The first map of `ofFits` at the time `t`. -/
private noncomputable def fwd (a : Filled A) (p : Fin A.atoms ≃ Fin B.atoms) (t : ℝ) :
    (tree levels0345 (early A) .strict).obj t →
      (tree levels0345 (late B) .strict).obj (t + ((1 : ℝ≥0) : ℝ)) :=
  if ht : 0 < t then
    fun x => lateEval B (shift_pos ht) (p (Function.surjInv (earlyEval_surjective a ht) x))
  else fun x => Fin.elim0 (emptyEquiv (early A) (not_lt.mp ht) x)

/-- The second map of `ofFits` at the time `t`. -/
private noncomputable def bwd (b : Filled B) (p : Fin A.atoms ≃ Fin B.atoms) (t : ℝ) :
    (tree levels0345 (late B) .strict).obj t →
      (tree levels0345 (early A) .strict).obj (t + ((1 : ℝ≥0) : ℝ)) :=
  if ht : 0 < t then
    fun y => earlyEval A (shift_pos ht) (p.symm (Function.surjInv (lateEval_surjective b ht) y))
  else fun y => Fin.elim0 (emptyEquiv (late B) (not_lt.mp ht) y)

private theorem fwd_apply (a : Filled A) (p : Fin A.atoms ≃ Fin B.atoms)
    (h : Fin A.groups → Fin B.groups) (hc : ∀ i, B.group (p i) = h (A.group i)) {t : ℝ}
    (ht : 0 < t) (i : Fin A.atoms) :
    fwd a p t (earlyEval A ht i) = lateEval B (shift_pos ht) (p i) := by
  rw [fwd, dite_eq_left ht]
  exact fwd_descends p h hc ht _ i (Function.surjInv_eq (earlyEval_surjective a ht) _)

private theorem bwd_apply (b : Filled B) (p : Fin A.atoms ≃ Fin B.atoms) {t : ℝ} (ht : 0 < t)
    (j : Fin B.atoms) :
    bwd (A := A) b p t (lateEval B ht j) = earlyEval A (shift_pos ht) (p.symm j) := by
  rw [bwd, dite_eq_left ht]
  exact bwd_descends p ht _ j (Function.surjInv_eq (lateEval_surjective b ht) _)

/-- For filled buckets `A` and `B`, a radius-one interleaving of their strict early and late
trees from a bijection `p` and group function `h` commuting with the group assignments.
At positive times, the two maps send atom labels one unit later along `p` and `p.symm`. -/
noncomputable def ofFits (a : Filled A) (b : Filled B) (p : Fin A.atoms ≃ Fin B.atoms)
    (h : Fin A.groups → Fin B.groups) (hc : ∀ i, B.group (p i) = h (A.group i)) :
    SetInterleaving 1 (tree levels0345 (early A) .strict) (tree levels0345 (late B) .strict) :=
  SetInterleaving.ofPointwise (fwd a p) (bwd b p)
    (fun {s t} hst x => by
      by_cases hs : 0 < s
      · obtain ⟨i, rfl⟩ := earlyEval_surjective a hs x
        rw [earlyEval_map hst hs, fwd_apply a p h hc, fwd_apply a p h hc hs, lateEval_map]
      · exact Fin.elim0 (emptyEquiv (early A) (not_lt.mp hs) x))
    (fun {s t} hst y => by
      by_cases hs : 0 < s
      · obtain ⟨j, rfl⟩ := lateEval_surjective b hs y
        rw [lateEval_map hst hs, bwd_apply b p, bwd_apply b p hs, earlyEval_map]
      · exact Fin.elim0 (emptyEquiv (late B) (not_lt.mp hs) y))
    (fun t x => by
      by_cases ht : 0 < t
      · obtain ⟨i, rfl⟩ := earlyEval_surjective a ht x
        rw [fwd_apply a p h hc ht, bwd_apply b p, Equiv.symm_apply_apply, earlyEval_map]
      · exact Fin.elim0 (emptyEquiv (early A) (not_lt.mp ht) x))
    (fun t y => by
      by_cases ht : 0 < t
      · obtain ⟨j, rfl⟩ := lateEval_surjective b ht y
        rw [bwd_apply b p ht, fwd_apply a p h hc, Equiv.apply_symm_apply, lateEval_map]
      · exact Fin.elim0 (emptyEquiv (late B) (not_lt.mp ht) y))

/-- The first map of `ofFits` sends the label of `i` at a positive time to the label of `p i`
one unit later. -/
theorem ofFits_toFun (a : Filled A) (b : Filled B) (p : Fin A.atoms ≃ Fin B.atoms)
    (h : Fin A.groups → Fin B.groups) (hc : ∀ i, B.group (p i) = h (A.group i)) {t : ℝ}
    (ht : 0 < t) (i : Fin A.atoms) :
    (ofFits a b p h hc).toFun t (earlyEval A ht i) =
      lateEval B (ht.trans_le (le_add_of_nonneg_right (1 : ℝ≥0).coe_nonneg)) (p i) :=
  fwd_apply a p h hc ht i

/-- The second map of `ofFits` sends the label of `j` at a positive time to the label of
`p.symm j` one unit later. -/
theorem ofFits_invFun (a : Filled A) (b : Filled B) (p : Fin A.atoms ≃ Fin B.atoms)
    (h : Fin A.groups → Fin B.groups) (hc : ∀ i, B.group (p i) = h (A.group i)) {t : ℝ}
    (ht : 0 < t) (j : Fin B.atoms) :
    (ofFits a b p h hc).invFun t (lateEval B ht j) =
      earlyEval A (ht.trans_le (le_add_of_nonneg_right (1 : ℝ≥0).coe_nonneg)) (p.symm j) :=
  bwd_apply b p ht j

/-- Two filled buckets that fit have radius-one interleaved strict early and late trees. -/
theorem treeAt_of_fits (a : Filled A) (b : Filled B) (h : Fits A B) :
    TreeAt levels0345 (early A) (late B) .strict 1 :=
  let ⟨p, f, hc⟩ := h
  ⟨ofFits a b p f hc⟩

/-- For filled bucket data, the strict trees of `early A` and `late B` are radius-one
interleaved exactly when the bucket data fit. -/
theorem bucket_iff (a : Filled A) (b : Filled B) :
    TreeAt levels0345 (early A) (late B) .strict 1 ↔ Fits A B :=
  ⟨fits_of_treeAt, treeAt_of_fits a b⟩

end TDA.Reeb.Complexity
