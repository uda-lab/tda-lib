import TDA.Persistence.Reduction.CountedReduction
import TDA.Persistence.Reduction.StoredReduction
import TDA.Persistence.Morse.ReducerDiagram
import Init.Data.Vector.OfFn
import Init.Data.Vector.Lemmas

set_option autoImplicit false

namespace TDA.Persistence.Reduction.Counted

variable {m : ℕ} {k : Type*} [Field k] [DecidableEq k]

private theorem scanColumnPivotStep_eq_argAux (c : Vector k m) (i : Fin m)
    (best : Option (Fin m)) :
    (scanColumnPivotStep c i best).1 =
      if c.get i ≠ 0 then
        List.argAux (fun (a b : Fin m) => b < a) best i
      else best := by
  by_cases h : c.get i = 0
  · simp [scanColumnPivotStep, h]
  · cases best <;> simp [scanColumnPivotStep, h, List.argAux]

private theorem scanColumnPivotAux_eq_fold (c : Vector k m) :
    ∀ (xs : List (Fin m)) (best : Option (Fin m)),
      (scanColumnPivotAux c xs best).1 =
        (xs.filter fun i => decide (c.get i ≠ 0)).foldl
          (List.argAux fun (a b : Fin m) => b < a) best := by
  intro xs
  induction xs with
  | nil =>
      intro best
      rfl
  | cons i is ih =>
      intro best
      simp only [scanColumnPivotAux]
      rw [scanColumnPivotStep_eq_argAux]
      by_cases h : c.get i = 0
      · simp [h, ih]
      · simp [h, ih]

/-- The counted vector scan returns the pivot of the stored-row kernel. -/
theorem scanColumnPivot_eq_stored (c : Vector k m) :
    (scanColumnPivot c).1 = columnPivotStored (fun i => c.get i) := by
  unfold scanColumnPivot columnPivotStored
  rw [scanColumnPivotAux_eq_fold]
  simp only [List.argmax, id_eq]

/-- The counted vector scan returns the pivot of the reference column kernel. -/
theorem scanColumnPivot_eq (c : Vector k m) :
    (scanColumnPivot c).1 = columnPivot (fun i => c.get i) := by
  rw [scanColumnPivot_eq_stored]
  exact columnPivotStored_eq (fun i => c.get i)

omit [DecidableEq k] in
/-- The target entry of the counted column addition has the stated value. -/
theorem addScaledColumn_apply (target source : Vector k m) (a : k) (i : Fin m) :
    (addScaledColumn target source a).1[i] = target.get i + a * source.get i := by
  simp [addScaledColumn]

omit [DecidableEq k] in
private theorem read_addScaledColumn (d : Columns m k) (i j : Fin m) (a : k) :
    readColumns (d.set j (addScaledColumn (d.get j) (d.get i) a).1) =
      readColumns d * Matrix.transvection i j a := by
  ext r c
  by_cases h : c = j
  · subst c
    simp [readColumns, addScaledColumn, Vector.get, Fin.cast]
  · have hval : (c : Nat) ≠ j := by
      intro h'
      exact h (Fin.ext h')
    have hval' : (j : Nat) ≠ c := Ne.symm hval
    simp [readColumns, addScaledColumn, h, hval', Vector.get, Fin.cast]

private def rowsOfColumns (d : Columns m k) : Rows m k :=
  Vector.ofFn fun i => Vector.ofFn fun j => (d.get j).get i

/-- Reading index `i` of `Vector.ofFn f` returns `f i`. -/
theorem vector_get_ofFn {n : Nat} {α : Type*} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get, Fin.cast]

private theorem vector_get_eq_getElem {n : Nat} {α : Type*} (d : Vector α n) (i : Fin n) :
    d.get i = d[i.val] := rfl

private theorem vector_get_set_same {n : Nat} {α : Type*} (d : Vector α n) (i : Fin n)
    (a : α) : (d.set i.val a).get i = a := by
  rw [vector_get_eq_getElem]
  exact Vector.getElem_set_self i.isLt

private theorem vector_get_set_ne {n : Nat} {α : Type*} (d : Vector α n) (i j : Fin n)
    (h : i ≠ j) (a : α) : (d.set i.val a).get j = d.get j := by
  rw [vector_get_eq_getElem, vector_get_eq_getElem]
  have hval : i.val ≠ j.val := by
    intro h'
    exact h (Fin.ext h')
  exact Vector.getElem_set_ne i.isLt j.isLt hval

omit [Field k] [DecidableEq k] in
private theorem readRows_rowsOfColumns (d : Columns m k) :
    readRows (rowsOfColumns d) = readColumns d := by
  ext i j
  change ((rowsOfColumns d).get i).get j = (d.get j).get i
  simp only [rowsOfColumns, vector_get_ofFn]

omit [Field k] [DecidableEq k] in
private theorem rowsOfColumns_readRows (d : Rows m k) :
  rowsOfColumns (Vector.ofFn fun j => Vector.ofFn fun i => (d.get i).get j) = d := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [rowsOfColumns, vector_get_ofFn, Vector.getElem_ofFn]
  rfl

private theorem scanColumnPivot_readColumns (d : Columns m k) (j : Fin m) :
    (scanColumnPivot (d.get j)).1 = columnPivot ((readColumns d).col j) := by
  rw [scanColumnPivot_eq]
  rfl

omit [Field k] [DecidableEq k] in
private theorem readColumns_setColumn (d : Columns m k) (j : Fin m) (c : Vector k m) :
    (readColumns (d.set j c)).col j = fun r => c.get r := by
  ext r
  simp [readColumns, vector_get_set_same]

omit [DecidableEq k] in
private theorem read_addColumn (d : Rows m k) (i j : Fin m) (a : k) :
    readRows (addColumn d i j a) = readRows d * Matrix.transvection i j a := by
  ext r c
  by_cases h : c = j
  · subst c
    simp [readRows, addColumn, Fin.getElem_fin]
  · simp [readRows, addColumn, Fin.getElem_fin, h]

omit [Field k] [DecidableEq k] in
private theorem readRows_injective {d e : Rows m k} (h : readRows d = readRows e) : d = e := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  have he := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
  simpa [readRows] using he

omit [DecidableEq k] in
private theorem rowsOfColumns_addScaledColumn (d : Columns m k) (i j : Fin m) (a : k) :
    rowsOfColumns (d.set j (addScaledColumn (d.get j) (d.get i) a).1) =
      addColumn (rowsOfColumns d) i j a := by
  apply readRows_injective
  rw [readRows_rowsOfColumns, read_addScaledColumn, read_addColumn,
    readRows_rowsOfColumns]

private theorem addScaledColumn_pivot_height_lt (d : Columns m k) (i j p : Fin m)
    (hij : i < j)
    (hi : (scanColumnPivot (d.get i)).1 = some p)
    (hj : (scanColumnPivot (d.get j)).1 = some p) :
    pivotHeight (scanColumnPivot
      (addScaledColumn (d.get j) (d.get i)
        (-((d.get j).get p / (d.get i).get p))).1).1 < pivotHeight (some p) := by
  let c : k := -((d.get j).get p / (d.get i).get p)
  let next := addScaledColumn (d.get j) (d.get i) c
  have hsource : columnPivot ((readColumns d).col i) = some p := by
    rw [← scanColumnPivot_readColumns]
    exact hi
  have htarget : columnPivot ((readColumns d).col j) = some p := by
    rw [← scanColumnPivot_readColumns]
    exact hj
  have hmatrix : readColumns (d.set j next.1) =
      readColumns d * Matrix.transvection i j c := by
    exact read_addScaledColumn d i j c
  have hcolumn : (fun r => next.1.get r) = (readColumns d *
      Matrix.transvection i j c).col j := by
    calc
      (fun r => next.1.get r) = (readColumns (d.set j next.1)).col j :=
        (readColumns_setColumn d j next.1).symm
      _ = (readColumns d * Matrix.transvection i j c).col j := by rw [hmatrix]
  have hpivot : (scanColumnPivot next.1).1 =
      columnPivot ((readColumns d * Matrix.transvection i j c).col j) := by
    rw [scanColumnPivot_eq]
    exact congrArg columnPivot hcolumn
  rw [hpivot]
  have hlt := pivotHeight_mul_transvection_lt (readColumns d) i j p hij hsource htarget
  rw [htarget] at hlt
  exact hlt

/-- The owner table records precisely the pivots in the already reduced prefix. -/
private def OwnerInvariant (d : Columns m k) (owner : PivotOwners m) (bound : ℕ) : Prop :=
  ∀ p i, owner.get p = some i ↔
    i.val < bound ∧ (scanColumnPivot (d.get i)).1 = some p

private theorem ownerInvariant_empty (d : Columns m k) :
    OwnerInvariant d (Vector.replicate m none) 0 := by
  intro p i
  simp [vector_get_eq_getElem]

private theorem ownerInvariant_setColumn (d : Columns m k) (owner : PivotOwners m)
    (bound : ℕ) (howner : OwnerInvariant d owner bound) (j : Fin m)
    (hj : j.val = bound) (col : Vector k m) :
    OwnerInvariant (d.set j col) owner bound := by
  intro p i
  by_cases hEq : i = j
  · subst i
    rw [howner p j]
    simp [hj]
  · have hne : j ≠ i := fun h => hEq h.symm
    rw [vector_get_set_ne d j i hne col]
    exact howner p i

private theorem ownerInvariant_extend_zero (d : Columns m k) (owner : PivotOwners m)
    (bound : ℕ) (howner : OwnerInvariant d owner bound) (j : Fin m)
    (hj : j.val = bound) (hpivot : (scanColumnPivot (d.get j)).1 = none) :
    OwnerInvariant d owner (bound + 1) := by
  intro p i
  by_cases hij : i = j
  · subst i
    rw [howner p j]
    simp [hj, hpivot]
  · have hbound : i.val < bound + 1 ↔ i.val < bound := by
      constructor
      · intro hi
        by_contra hn
        have hv : i.val = bound := by omega
        exact hij (Fin.ext (by simpa [hj] using hv))
      · exact Nat.lt_succ_of_lt
    rw [howner p i]
    simp [hbound]

private theorem ownerInvariant_record (d : Columns m k) (owner : PivotOwners m)
    (bound : ℕ) (howner : OwnerInvariant d owner bound) (j p : Fin m)
    (hj : j.val = bound) (hpivot : (scanColumnPivot (d.get j)).1 = some p)
    (hfree : owner.get p = none) :
    OwnerInvariant d (owner.set p.val (some j)) (bound + 1) := by
  intro q i
  by_cases hij : i = j
  · subst i
    by_cases hqp : q = p
    · subst q
      rw [vector_get_set_same owner p (some j)]
      simp [hj, hpivot]
    · rw [vector_get_set_ne owner p q (Ne.symm hqp) (some j)]
      rw [howner q j]
      have hpq : p ≠ q := Ne.symm hqp
      simp [hj, hpivot, hpq]
  · have hbound : i.val < bound + 1 ↔ i.val < bound := by
      constructor
      · intro hi
        by_contra hn
        have hv : i.val = bound := by omega
        exact hij (Fin.ext (by simpa [hj] using hv))
      · exact Nat.lt_succ_of_lt
    by_cases hqp : q = p
    · subst q
      rw [vector_get_set_same owner p (some j)]
      have hfalse : ¬(i.val < bound ∧ (scanColumnPivot (d.get i)).1 = some p) := by
        intro h
        have : owner.get p = some i := (howner p i).2 h
        rw [hfree] at this
        cases this
      have hji : j ≠ i := Ne.symm hij
      simp [hji, hbound, hfalse]
    · rw [vector_get_set_ne owner p q (Ne.symm hqp) (some j)]
      rw [howner q i]
      simp [hbound]

private theorem columnPivotStored_rowsOfColumns (d : Columns m k) (j : Fin m) :
    columnPivotStored ((readRows (rowsOfColumns d)).col j) =
      (scanColumnPivot (d.get j)).1 := by
  have hcol : (readColumns d).col j = fun i => (d.get j).get i := by
    ext i
    rfl
  rw [readRows_rowsOfColumns, hcol, ← scanColumnPivot_eq_stored]

private theorem argmin_eq_some_of_unique (xs : List (Fin m)) (i : Fin m)
    (hi : i ∈ xs) (hunique : ∀ a ∈ xs, a = i) : xs.argmin id = some i := by
  apply (List.argmin_eq_some_iff).2
  refine ⟨hi, ?_, ?_⟩
  · intro a ha
    rw [hunique a ha]
  · intro a ha _
    rw [hunique a ha]

private def priorPivotCandidates (d : Columns m k) (j p : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun i =>
    decide (i < j ∧ columnPivotStored ((readRows (rowsOfColumns d)).col i) = some p)

private theorem priorPivotCandidate_iff_owner (d : Columns m k) (owner : PivotOwners m)
    (bound : ℕ) (howner : OwnerInvariant d owner bound) (j p i : Fin m)
    (hj : j.val = bound) :
    i ∈ priorPivotCandidates d j p ↔ owner.get p = some i := by
  simp [priorPivotCandidates, columnPivotStored_rowsOfColumns, howner p i, hj, Fin.lt_def]

private theorem cancelStep_owner_some (d : Columns m k) (owner : PivotOwners m)
    (bound : ℕ) (howner : OwnerInvariant d owner bound) (j p i : Fin m)
    (hj : j.val = bound) (hpivot : (scanColumnPivot (d.get j)).1 = some p)
    (hsource : owner.get p = some i) :
    cancelStep j (rowsOfColumns d) =
      rowsOfColumns (d.set j
        (addScaledColumn (d.get j) (d.get i)
          (-((d.get j).get p / (d.get i).get p))).1) := by
  have hcandidate (a : Fin m) :
      a ∈ priorPivotCandidates d j p ↔ owner.get p = some a :=
    priorPivotCandidate_iff_owner d owner bound howner j p a hj
  have hi : i ∈ priorPivotCandidates d j p := hcandidate i |>.2 hsource
  have hunique : ∀ a ∈ priorPivotCandidates d j p, a = i := by
    intro a ha
    have hownerA := hcandidate a |>.1 ha
    exact Option.some.inj (hownerA.symm.trans hsource)
  have hargmin : (priorPivotCandidates d j p).argmin id = some i :=
    argmin_eq_some_of_unique _ _ hi hunique
  have hfactor : -((rowsOfColumns d)[p][j] / (rowsOfColumns d)[p][i]) =
        -((d.get j).get p / (d.get i).get p) := by
    simp [rowsOfColumns, Vector.getElem_ofFn]
  have hstored : columnPivotStored ((readRows (rowsOfColumns d)).col j) = some p :=
    (columnPivotStored_rowsOfColumns d j).trans hpivot
  unfold cancelStep
  rw [hstored]
  change (match (priorPivotCandidates d j p).argmin id with
    | none => rowsOfColumns d
    | some a => addColumn (rowsOfColumns d) a j
        (-((rowsOfColumns d)[p][j] / (rowsOfColumns d)[p][a]))) = _
  rw [hargmin]
  change addColumn (rowsOfColumns d) i j
    (-((rowsOfColumns d)[p][j] / (rowsOfColumns d)[p][i])) = _
  rw [hfactor]
  exact (rowsOfColumns_addScaledColumn d i j
    (-((d.get j).get p / (d.get i).get p))).symm

private theorem cancelStep_owner_none (d : Columns m k) (owner : PivotOwners m)
    (bound : ℕ) (howner : OwnerInvariant d owner bound) (j p : Fin m)
    (hj : j.val = bound) (hpivot : (scanColumnPivot (d.get j)).1 = some p)
    (hfree : owner.get p = none) :
    cancelStep j (rowsOfColumns d) = rowsOfColumns d := by
  have hcandidate (a : Fin m) :
      a ∈ priorPivotCandidates d j p ↔ owner.get p = some a :=
    priorPivotCandidate_iff_owner d owner bound howner j p a hj
  have hempty : priorPivotCandidates d j p = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have haowner := (hcandidate a).mp ha
    rw [hfree] at haowner
    cases haowner
  have hargmin : (priorPivotCandidates d j p).argmin id = none := by
    simp [hempty]
  have hstored : columnPivotStored ((readRows (rowsOfColumns d)).col j) = some p :=
    (columnPivotStored_rowsOfColumns d j).trans hpivot
  unfold cancelStep
  rw [hstored]
  change (match (priorPivotCandidates d j p).argmin id with
    | none => rowsOfColumns d
    | some a => addColumn (rowsOfColumns d) a j
        (-((rowsOfColumns d)[p][j] / (rowsOfColumns d)[p][a]))) = _
  rw [hargmin]

private theorem reduceOwnedColumn_correct (j : Fin m) (bound : ℕ) (hj : j.val = bound) :
    ∀ (fuel : ℕ) (d : Columns m k) (owner : PivotOwners m)
      (col : Vector k m) (pivot : Option (Fin m)),
      OwnerInvariant d owner bound → col = d.get j →
      pivot = (scanColumnPivot col).1 → pivotHeight pivot ≤ fuel →
      rowsOfColumns (reduceOwnedColumn j fuel d owner col pivot).1 =
          (cancelStep j)^[fuel] (rowsOfColumns d) ∧
        OwnerInvariant (reduceOwnedColumn j fuel d owner col pivot).1
          (reduceOwnedColumn j fuel d owner col pivot).2.1 (bound + 1) := by
  intro fuel
  induction fuel with
  | zero =>
      intro d owner col pivot howner hcol hpivot hbudget
      subst col
      cases pivot with
      | none =>
          have hscan : (scanColumnPivot (d.get j)).1 = none := hpivot.symm
          constructor
          · rfl
          · exact ownerInvariant_extend_zero d owner bound howner j hj hscan
      | some p =>
          simp [pivotHeight] at hbudget
  | succ fuel ih =>
      intro d owner col pivot howner hcol hpivot hbudget
      subst col
      cases pivot with
      | none =>
          have hscan : (scanColumnPivot (d.get j)).1 = none := hpivot.symm
          have hcancel : cancelStep j (rowsOfColumns d) = rowsOfColumns d := by
            simp [cancelStep, columnPivotStored_rowsOfColumns, hscan]
          constructor
          · change rowsOfColumns d = (cancelStep j)^[fuel + 1] (rowsOfColumns d)
            rw [Function.iterate_succ_apply, hcancel, Function.iterate_fixed hcancel]
          · exact ownerInvariant_extend_zero d owner bound howner j hj hscan
      | some p =>
          cases hsource : owner.get p with
          | none =>
              have hcancel := cancelStep_owner_none d owner bound howner j p hj hpivot.symm
                hsource
              simp only [reduceOwnedColumn, hsource]
              constructor
              · rw [Function.iterate_succ_apply, hcancel,
                  Function.iterate_fixed hcancel]
              · exact ownerInvariant_record d owner bound howner j p hj hpivot.symm hsource
          | some i =>
              have hsourceInfo := (howner p i).mp hsource
              have hsourceLt : i.val < bound := hsourceInfo.1
              have hsourcePivot : (scanColumnPivot (d.get i)).1 = some p := hsourceInfo.2
              have hij : i < j := Fin.lt_def.mpr (by omega)
              let factor := -((d.get j).get p / (d.get i).get p)
              let nextCol := (addScaledColumn (d.get j) (d.get i) factor).1
              let nextData := d.set j nextCol
              let nextPivot := (scanColumnPivot nextCol).1
              have hstrict : pivotHeight nextPivot < pivotHeight (some p) := by
                simpa [nextPivot, nextCol, factor] using
                  addScaledColumn_pivot_height_lt d i j p hij hsourcePivot hpivot.symm
              have hbudget' : pivotHeight nextPivot ≤ fuel := by
                exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hstrict hbudget)
              have howner' : OwnerInvariant nextData owner bound :=
                ownerInvariant_setColumn d owner bound howner j hj nextCol
              have hcol' : nextCol = nextData.get j :=
                (vector_get_set_same d j nextCol).symm
              have hrec := ih nextData owner nextCol nextPivot howner' hcol' rfl hbudget'
              have hcancel : cancelStep j (rowsOfColumns d) = rowsOfColumns nextData := by
                simpa [factor, nextData, nextCol] using
                  cancelStep_owner_some d owner bound howner j p i hj hpivot.symm hsource
              constructor
              · simp only [reduceOwnedColumn, hsource]
                change rowsOfColumns (reduceOwnedColumn j fuel nextData owner nextCol
                  nextPivot).1 = (cancelStep j)^[fuel + 1] (rowsOfColumns d)
                rw [Function.iterate_succ_apply, hcancel]
                exact hrec.1
              · simp only [reduceOwnedColumn, hsource]
                exact hrec.2

private theorem foldRowsTake_succ (d : Rows m k) (t : ℕ) (ht : t < m) :
    ((List.finRange m).take (t + 1)).foldl reduceColumn d =
      reduceColumn (((List.finRange m).take t).foldl reduceColumn d) ⟨t, ht⟩ := by
  have hindex : t < (List.finRange m).length := by simpa using ht
  rw [List.take_succ_eq_append_getElem hindex, List.foldl_append]
  simp [List.getElem_finRange]

private theorem reduceColumnsPrefix_correct (d : Columns m k) :
    ∀ (t : ℕ) (ht : t ≤ m),
      rowsOfColumns (reduceColumnsPrefix d (Vector.replicate m none) t ht).1 =
          ((List.finRange m).take t).foldl reduceColumn (rowsOfColumns d) ∧
        OwnerInvariant (reduceColumnsPrefix d (Vector.replicate m none) t ht).1
          (reduceColumnsPrefix d (Vector.replicate m none) t ht).2.1 t := by
  intro t
  induction t with
  | zero =>
      intro ht
      simp only [reduceColumnsPrefix]
      exact ⟨rfl, ownerInvariant_empty d⟩
  | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let before := reduceColumnsPrefix d (Vector.replicate m none) t (by omega)
      let j : Fin m := ⟨t, by omega⟩
      let col := before.1.get j
      let pivotScan := scanColumnPivot col
      let pivot := pivotScan.1
      have hinner := reduceOwnedColumn_correct j t rfl (pivotHeight pivot)
        before.1 before.2.1 col pivot hprev.2 rfl rfl (by omega)
      have hstored : columnPivotStored ((readRows (rowsOfColumns before.1)).col j) = pivot := by
        rw [columnPivotStored_rowsOfColumns]
      have hheight : (columnPivotStored ((readRows (rowsOfColumns before.1)).col j)).elim
          0 (·.val + 1) = pivotHeight pivot := by
        rw [hstored]
        cases pivot <;> rfl
      have hstep : rowsOfColumns (reduceOwnedColumn j (pivotHeight pivot) before.1
          before.2.1 col pivot).1 = reduceColumn (rowsOfColumns before.1) j := by
        rw [hinner.1, reduceColumn, hheight]
      constructor
      · calc
          rowsOfColumns (reduceColumnsPrefix d (Vector.replicate m none) (t + 1) ht).1 =
              rowsOfColumns (reduceOwnedColumn j (pivotHeight pivot) before.1
                before.2.1 col pivot).1 := rfl
          _ = reduceColumn (rowsOfColumns before.1) j := hstep
          _ = reduceColumn (((List.finRange m).take t).foldl reduceColumn
                (rowsOfColumns d)) j := by rw [← hprev.1]
          _ = ((List.finRange m).take (t + 1)).foldl reduceColumn
                (rowsOfColumns d) := (foldRowsTake_succ (rowsOfColumns d) t (by omega)).symm
      · exact hinner.2

private theorem rowsOfColumns_reduceColumns_eq_reduceRows (d : Columns m k) :
    rowsOfColumns (reduceColumns d) = reduceRows (rowsOfColumns d) := by
  change rowsOfColumns
      (reduceColumnsPrefix d (Vector.replicate m none) m (le_refl m)).1 = _
  have hp := (reduceColumnsPrefix_correct d m (le_refl m)).1
  rw [hp]
  have htake : (List.finRange m).take m = List.finRange m :=
    List.take_of_length_le (by simp)
  rw [htake]
  rfl

omit [Field k] [DecidableEq k] in
private theorem readColumns_storeColumns (M : Matrix (Fin m) (Fin m) k) :
    readColumns (storeColumns M) = M := by
  ext i j
  simp [readColumns, storeColumns, vector_get_ofFn]

/-- Reading the counted column reduction gives the reference reduced matrix for every square
matrix over a field with decidable equality. -/
theorem countedReduceColumns_read_eq_reduced (M : Matrix (Fin m) (Fin m) k) :
    readColumns (countedReduceColumns (storeColumns M)).1 =
      TDA.Persistence.Morse.ReducerDiagram.reduced M := by
  have hrows : rowsOfColumns (countedReduceColumns (storeColumns M)).1 =
      reduceRows (rowsOfColumns (storeColumns M)) := by
    rw [← reduceColumns_eq_counted_projection]
    exact rowsOfColumns_reduceColumns_eq_reduceRows (storeColumns M)
  calc
    readColumns (countedReduceColumns (storeColumns M)).1 =
        readRows (rowsOfColumns (countedReduceColumns (storeColumns M)).1) :=
      (readRows_rowsOfColumns _).symm
    _ = readRows (reduceRows (rowsOfColumns (storeColumns M))) := by rw [hrows]
    _ = TDA.Persistence.Morse.ReducerDiagram.reduced
        (readRows (rowsOfColumns (storeColumns M))) := reduceRows_eq _
    _ = TDA.Persistence.Morse.ReducerDiagram.reduced M := by
      rw [readRows_rowsOfColumns, readColumns_storeColumns]

private theorem countedPivotData_data_eq_stored (d : Columns m k) :
    (countedPivotData d).1 = pivotDataStored (rowsOfColumns d) := by
  have hred := rowsOfColumns_reduceColumns_eq_reduceRows d
  unfold countedPivotData pivotDataStored
  dsimp only
  rw [← reduceColumns_eq_counted_projection, ← hred]
  simp only [columnPivotStored_rowsOfColumns, pivotDataFromPivots]
  congr 1

/-- Counted pivot pairs and essential indices agree with the reference reducer on every input. -/
theorem countedPivotData_eq_reference (d : Columns m k) :
    (countedPivotData d).1 =
      (TDA.Persistence.Morse.ReducerDiagram.pivotPairs (readColumns d),
        TDA.Persistence.Morse.ReducerDiagram.essentialIndices (readColumns d)) := by
  rw [countedPivotData_data_eq_stored]
  apply Prod.ext
  · simpa only [readRows_rowsOfColumns] using pivotPairsStored_eq (rowsOfColumns d)
  · simpa only [readRows_rowsOfColumns] using essentialIndicesStored_eq (rowsOfColumns d)

end TDA.Persistence.Reduction.Counted
