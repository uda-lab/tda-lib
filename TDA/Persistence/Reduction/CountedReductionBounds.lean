import TDA.Persistence.Reduction.CountedReduction
import TDA.Persistence.Reduction.CountedPresentationBarcode
import Mathlib.Tactic

set_option autoImplicit false

namespace TDA.Persistence.Reduction.Counted

variable {m : ℕ} {k : Type*} [Field k] [DecidableEq k]

private theorem scanColumnPivotStep_count_le (c : Vector k m) (i : Fin m)
    (p : Option (Fin m)) : (scanColumnPivotStep c i p).2 ≤ 1 := by
  by_cases h : c.get i ≠ 0
  · cases p <;> simp [scanColumnPivotStep, h]
  · simp [scanColumnPivotStep, h]

private theorem scanColumnPivotAux_count_le (c : Vector k m) :
    ∀ (xs : List (Fin m)) (p : Option (Fin m)),
      (scanColumnPivotAux c xs p).2 ≤ 4 * xs.length := by
  intro xs
  induction xs with
  | nil => intro p; rfl
  | cons i is ih =>
      intro p
      simp only [scanColumnPivotAux, List.length_cons]
      have hstep := scanColumnPivotStep_count_le c i p
      have htail := ih (scanColumnPivotStep c i p).1
      omega

private theorem scanColumnPivot_count_le (c : Vector k m) :
    (scanColumnPivot c).2 ≤ 5 * m := by
  unfold scanColumnPivot
  dsimp only
  have haux := scanColumnPivotAux_count_le c (List.finRange m) none
  have hlen : (List.finRange m).length = m := by simp
  omega

private theorem scanCount_fold_le (d : Columns m k) (xs : List (Fin m)) :
    ∀ acc : ℕ,
      xs.foldl (fun n j => n + (scanColumnPivot (d.get j)).2) acc ≤
        acc + 5 * m * xs.length := by
  induction xs with
  | nil => intro acc; simp
  | cons j js ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hscan := scanColumnPivot_count_le (d.get j)
      have htail := ih (acc + (scanColumnPivot (d.get j)).2)
      have hfactor : 5 * m * (js.length + 1) = 5 * m * js.length + 5 * m := by
        rw [Nat.mul_add]
        simp
      rw [hfactor]
      omega

private theorem scanCount_finRange_le (d : Columns m k) :
    (List.finRange m).foldl (fun n j => n + (scanColumnPivot (d.get j)).2) 0 ≤
      5 * m * m := by
  have h := scanCount_fold_le d (List.finRange m) 0
  simpa using h

private theorem reduceOwnedColumn_count_le (j : Fin m) :
    ∀ (fuel : ℕ) (d : Columns m k) (owner : PivotOwners m)
      (col : Vector k m) (pivot : Option (Fin m)),
      (reduceOwnedColumn j fuel d owner col pivot).2.2 ≤ fuel * (11 * m + 8) := by
  intro fuel
  induction fuel with
  | zero => intro d owner col pivot; simp [reduceOwnedColumn]
  | succ fuel ih =>
      intro d owner col pivot
      cases pivot with
      | none => simp [reduceOwnedColumn]; nlinarith
      | some p =>
          cases howner : owner.get p with
          | none => simp [reduceOwnedColumn, howner]; nlinarith
          | some i =>
              let source := d.get i
              let factor := -((col.get p) / (source.get p))
              let scaled := addScaledColumn col source factor
              let nextScan := scanColumnPivot scaled.1
              have hscan := scanColumnPivot_count_le scaled.1
              have htail := ih (d.set j scaled.1) owner scaled.1 nextScan.1
              have hdecomp :
                  (reduceOwnedColumn j (fuel + 1) d owner col (some p)).2.2 =
                    (reduceOwnedColumn j fuel (d.set j scaled.1) owner
                      scaled.1 nextScan.1).2.2 + nextScan.2 + scaled.2 + 8 := by
                simp [reduceOwnedColumn, howner, source, factor, scaled, nextScan]
              have hadd : scaled.2 = 6 * m := by
                simp [scaled, addScaledColumn]
              rw [hdecomp, hadd]
              nlinarith [htail, hscan]

private theorem pivotHeight_le (p : Option (Fin m)) : pivotHeight p ≤ m := by
  cases p with
  | none => simp [pivotHeight]
  | some i => simp [pivotHeight]

private theorem reduceColumnsPrefix_count_le (d : Columns m k)
    (owner : PivotOwners m) :
    ∀ (t : ℕ) (ht : t ≤ m),
      (reduceColumnsPrefix d owner t ht).2.2 ≤
        t * (m * (11 * m + 8) + 5 * m + 2) := by
  intro t
  induction t with
  | zero => intro ht; simp [reduceColumnsPrefix]
  | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let beforeState := reduceColumnsPrefix d owner t (by omega)
      let before := beforeState.1
      let beforeOwner := beforeState.2.1
      let j : Fin m := ⟨t, by omega⟩
      let col := before.get j
      let pivotScan := scanColumnPivot col
      let pivot := pivotScan.1
      have hscan := scanColumnPivot_count_le col
      have hprev' : beforeState.2.2 ≤
          t * (m * (11 * m + 8) + 5 * m + 2) := by
        simpa [beforeState] using hprev
      have hinner := reduceOwnedColumn_count_le j (pivotHeight pivot)
        before beforeOwner col pivot
      have hheight := pivotHeight_le pivot
      have hinner' :
          (reduceOwnedColumn j (pivotHeight pivot) before beforeOwner col pivot).2.2 ≤
            m * (11 * m + 8) := by
        exact le_trans hinner (Nat.mul_le_mul_right (11 * m + 8) hheight)
      have hscan' : pivotScan.2 ≤ 5 * m := by
        simpa [pivotScan] using hscan
      have hfactor :
          (t + 1) * (m * (11 * m + 8) + 5 * m + 2) =
            t * (m * (11 * m + 8) + 5 * m + 2) +
              (m * (11 * m + 8) + 5 * m + 2) := by
        rw [Nat.add_mul, one_mul]
      change beforeState.2.2 +
        (reduceOwnedColumn j (pivotHeight pivot) before beforeOwner col pivot).2.2 +
        pivotScan.2 + 2 ≤
        (t + 1) * (m * (11 * m + 8) + 5 * m + 2)
      rw [hfactor]
      omega

/-- The counted matrix-reduction counter is at most `64 * (m + 1)^3`. -/
theorem countedReduceColumns_count_le (d : Columns m k) :
    (countedReduceColumns d).2 ≤ 64 * (m + 1) ^ 3 := by
  unfold countedReduceColumns
  dsimp only
  have hprefix := reduceColumnsPrefix_count_le d (Vector.replicate m none)
    m (le_rfl)
  nlinarith [hprefix]

/-- The counted pivot-data counter is at most `96 * (m + 1)^3`. -/
theorem countedPivotData_count_le (d : Columns m k) :
    (countedPivotData d).2 ≤ 96 * (m + 1) ^ 3 := by
  unfold countedPivotData
  dsimp only
  have hred := countedReduceColumns_count_le d
  have hscan := scanCount_finRange_le (countedReduceColumns d).1
  change (countedReduceColumns d).2 + 2 *
      (List.finRange m).foldl
        (fun n j => n + (scanColumnPivot
          (Vector.get ((countedReduceColumns d).1) j)).2) 0 +
        6 * m * m + 20 * m ≤ 96 * (m + 1) ^ 3
  nlinarith [hred, hscan]

namespace PresentationBarcode

variable {g r : ℕ} {k : Type*} [Field k] [DecidableEq k]

/-- The counted presentation output counter is at most `256 * (g + r + 1)^3`. -/
theorem countedBarcodeOutput_count_le
    (A : RectColumns g r k) (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (countedBarcodeOutput A hg hr).2 ≤ 256 * (g + r + 1) ^ 3 := by
  let n := g + r
  let eventResult :=
    TDA.Persistence.Reduction.Counted.PresentationBarcode.countedEventOrder hg hr
  let blockResult :=
    TDA.Persistence.Reduction.Counted.PresentationBarcode.countedBlockTable A eventResult.1
  let dataResult := countedPivotData blockResult.1
  have hevent := TDA.Persistence.Reduction.Counted.PresentationBarcode.countedEventOrder_count_le
    hg hr
  have hblock := TDA.Persistence.Reduction.Counted.PresentationBarcode.countedBlockTable_count_le
    A eventResult.1
  have hdata := countedPivotData_count_le blockResult.1
  change eventResult.2 + blockResult.2 + dataResult.2 + 16 * n ≤ 256 * (n + 1) ^ 3
  have hevent' : eventResult.2 ≤ 32 * (n + 1) ^ 2 := by
    simpa [eventResult, n] using hevent
  have hblock' : blockResult.2 ≤ 32 * (n + 1) ^ 2 := by
    simpa [blockResult, n] using hblock
  have hdata' : dataResult.2 ≤ 96 * (n + 1) ^ 3 := by
    simpa [dataResult, blockResult] using hdata
  nlinarith [hevent', hblock', hdata']

end PresentationBarcode

end TDA.Persistence.Reduction.Counted
