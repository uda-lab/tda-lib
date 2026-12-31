import TDA.Simplicial.Patch.WordCost.Correctness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Simplicial.Patch.WordCostExamples

open TDA.Simplicial.Patch

private def emptyInput : Sparse := ⟨0, []⟩

private def twoEmptyColumns : Sparse := ⟨0, [[], []]⟩

private def mixedInput : Sparse := ⟨2, [[], [0], [0, 0]]⟩

private def isolatedRows (r : ℕ) : Sparse := ⟨r, []⟩

private def emptyColumns (c : ℕ) : Sparse := ⟨0, List.replicate c []⟩

private def repeatedColumn (k : ℕ) : Sparse := ⟨1, [List.replicate k 0]⟩

example : (emitColumnCounted 0 0 ([] : List (Fin 0))).value =
    emitColumn 0 0 ([] : List (Fin 0)) rfl :=
  by decide

example : (emitColumnCounted 5 0 ([] : List (Fin 0))).value =
    emitColumn 5 0 ([] : List (Fin 0)) rfl :=
  by decide

example : (emitColumnCounted 11 1 ([0] : List (Fin 2))).value =
    emitColumn 11 1 ([0] : List (Fin 2)) rfl :=
  by decide

example : (emitColumnCounted 20 2 ([0, 0] : List (Fin 2))).value =
    emitColumn 20 2 ([0, 0] : List (Fin 2)) rfl :=
  by decide

example : (emitColumnCounted 20 2 ([1, 0] : List (Fin 2))).value =
    emitColumn 20 2 ([1, 0] : List (Fin 2)) rfl := by
  decide

example : (run emptyInput).1 =
    [.v 0, .v 1, .v 2, .e 0 1, .e 0 2, .e 1 2, .t 0 1 2] := by
  decide

example : (run emptyInput).1 = emit emptyInput := run_fst emptyInput

example : (runEval emptyInput).columnCount = 0 := by
  simpa [emptyInput] using run_columnCount emptyInput

example : (runEval emptyInput).wire.length = 19 := by
  have hm : mass emptyInput.ports = 0 := by decide
  rw [run_wire_length, hm]
  change 15 * 0 + 114 * 0 + 61 * 0 + 19 = 19
  norm_num

example : scale emptyInput = 2 := by
  decide

example : (run emptyInput).2 = 490 := by
  have hm : mass emptyInput.ports = 0 := by decide
  rw [run_work_exact]
  rw [hm]
  change 476 * 0 + 2483 * 0 + 5592 * 0 + 490 = 490
  norm_num

example : (run emptyInput).1.length = 7 := by
  decide

private theorem emptyInput_pair :
    ((mat emptyInput.ports).rank, beta2 emptyInput.ports) = (0, 0) := by
  have hmat : mat emptyInput.ports = 0 := by
    ext i j
    exact Fin.elim0 i
  have hr : (mat emptyInput.ports).rank = 0 := by rw [hmat]; simp
  have h : (mat emptyInput.ports).rank + beta2 emptyInput.ports = 0 := by
    simpa [emptyInput] using rank_add_beta2 emptyInput.ports
  have hb : beta2 emptyInput.ports = 0 := by omega
  simp [hr, hb]

example : ((mat emptyInput.ports).rank, beta2 emptyInput.ports) = (0, 0) :=
  emptyInput_pair

example : parseWire (runEval emptyInput).wire = some (run emptyInput).1 :=
  run_wire_roundtrip emptyInput

example : (runEval twoEmptyColumns).columnCount = 2 := by
  simpa [twoEmptyColumns] using run_columnCount twoEmptyColumns

example : (runEval twoEmptyColumns).wire.length = 141 := by
  have hm : mass twoEmptyColumns.ports = 0 := by decide
  rw [run_wire_length, hm]
  change 15 * 0 + 114 * 0 + 61 * 2 + 19 = 141
  norm_num

example : scale twoEmptyColumns = 4 := by
  decide

example : (run twoEmptyColumns).2 = 5456 := by
  have hm : mass twoEmptyColumns.ports = 0 := by decide
  rw [run_work_exact, hm]
  change 476 * 0 + 2483 * 2 + 5592 * 0 + 490 = 5456
  norm_num

example : (run twoEmptyColumns).1.length = 47 := by
  have hm : mass twoEmptyColumns.ports = 0 := by decide
  have hc : twoEmptyColumns.cols.length = 2 := rfl
  rw [run_fst, emit_length]
  rw [hm]
  rw [hc]
  norm_num [twoEmptyColumns]

example : (run twoEmptyColumns).1 = emit twoEmptyColumns := run_fst twoEmptyColumns

private theorem twoEmptyColumns_pair :
    ((mat twoEmptyColumns.ports).rank, beta2 twoEmptyColumns.ports) = (0, 2) := by
  have hmat : mat twoEmptyColumns.ports = 0 := by
    ext i j
    exact Fin.elim0 i
  have hr : (mat twoEmptyColumns.ports).rank = 0 := by rw [hmat]; simp
  have h : (mat twoEmptyColumns.ports).rank + beta2 twoEmptyColumns.ports = 2 := by
    simpa [twoEmptyColumns] using rank_add_beta2 twoEmptyColumns.ports
  have hb : beta2 twoEmptyColumns.ports = 2 := by omega
  simp [hr, hb]

example : ((mat twoEmptyColumns.ports).rank, beta2 twoEmptyColumns.ports) = (0, 2) :=
  twoEmptyColumns_pair

example : parseWire (runEval twoEmptyColumns).wire = some (run twoEmptyColumns).1 :=
  run_wire_roundtrip twoEmptyColumns

example : mass mixedInput.ports = 3 := by
  decide

example : (runEval mixedInput).wire.length = 574 := by
  have hm : mass mixedInput.ports = 3 := by decide
  rw [run_wire_length, hm]
  change 15 * 2 + 114 * 3 + 61 * 3 + 19 = 574
  norm_num

example : scale mixedInput = 10 := by
  decide

example : (run mixedInput).2 = 25667 := by
  have hm : mass mixedInput.ports = 3 := by decide
  rw [run_work_exact, hm]
  change 476 * 2 + 2483 * 3 + 5592 * 3 + 490 = 25667
  norm_num

example : (run mixedInput).1.length = 184 := by
  have hm : mass mixedInput.ports = 3 := by decide
  have hc : mixedInput.cols.length = 3 := rfl
  rw [run_fst, emit_length]
  rw [hm]
  rw [hc]
  norm_num [mixedInput]

private def mixedPorts : Ports 2 3 :=
  ⟨fun j => if j.val = 0 then [] else if j.val = 1 then [0] else [0, 0]⟩

private theorem mixedInput_rows : mixedInput.ports.rows = mixedPorts.rows := by
  funext j
  fin_cases j <;> rfl

private def mixedColumnVector : Fin 2 → ZMod 2 :=
  fun i => if i = 0 then 1 else 0

private def mixedMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) := mat mixedPorts

private theorem mixedPorts_rank : (mat mixedPorts).rank = 1 := by
  rw [← Matrix.finrank_span_range_col]
  have hcol0 : mixedMatrix.col 0 = 0 := by
    ext i
    fin_cases i <;> norm_num [mixedMatrix, mat, mixedPorts]
  have hcol1 : mixedMatrix.col 1 = mixedColumnVector := by
    ext i
    fin_cases i <;> norm_num [mixedMatrix, mat, mixedPorts, mixedColumnVector]
  have hcol2 : mixedMatrix.col 2 = 0 := by
    ext i
    fin_cases i
    · change ((List.replicate 2 (0 : Fin 2)).count (0 : Fin 2) : ZMod 2) = 0
      rw [List.count_replicate_self]
      decide
    · change ((List.replicate 2 (0 : Fin 2)).count (1 : Fin 2) : ZMod 2) = 0
      rw [List.count_replicate]
      decide
  have hrange :
      Set.range mixedMatrix.col = {0, mixedColumnVector} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · simp [hcol0]
      · simp [hcol1]
      · simp [hcol2]
    · intro hx
      rcases hx with hx | hx
      · subst x
        exact ⟨(0 : Fin 3), by simpa using hcol0⟩
      · subst x
        exact ⟨(1 : Fin 3), by simpa using hcol1⟩
  have hnonzero : mixedColumnVector ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [mixedColumnVector] at h0
  change Module.finrank (ZMod 2) ↥
      (Submodule.span (ZMod 2) (Set.range mixedMatrix.col)) = 1
  rw [hrange]
  have hspan :
      Submodule.span (ZMod 2) ({0, mixedColumnVector} : Set (Fin 2 → ZMod 2)) =
        (ZMod 2) ∙ mixedColumnVector := by
    calc
      Submodule.span (ZMod 2) ({0, mixedColumnVector} : Set (Fin 2 → ZMod 2)) =
          Submodule.span (ZMod 2) ({mixedColumnVector} : Set (Fin 2 → ZMod 2)) := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          intro x hx
          rcases Set.mem_insert_iff.mp hx with hx | hx
          · subst x
            exact Submodule.zero_mem _
          · rw [Set.mem_singleton_iff] at hx
            subst x
            exact Submodule.subset_span (by simp)
        · apply Submodule.span_mono
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst x
          simp
      _ = (ZMod 2) ∙ mixedColumnVector := by
        rw [← LinearMap.range_toSpanSingleton (R := ZMod 2)
          (M := Fin 2 → ZMod 2) mixedColumnVector]
  rw [hspan]
  exact finrank_span_singleton hnonzero

private theorem mixedInput_rank : (mat mixedInput.ports).rank = 1 := by
  have hmat : mat mixedInput.ports = mat mixedPorts := by
    ext i j
    change ((mixedInput.ports.rows j).count i : ZMod 2) =
      ((mixedPorts.rows j).count i : ZMod 2)
    rw [mixedInput_rows]
  rw [hmat]
  exact mixedPorts_rank

private theorem mixedInput_pair :
    ((mat mixedInput.ports).rank, beta2 mixedInput.ports) = (1, 2) := by
  have hr := mixedInput_rank
  have h : (mat mixedInput.ports).rank + beta2 mixedInput.ports = 3 := by
    simpa [mixedInput] using rank_add_beta2 mixedInput.ports
  rw [hr] at h
  have hb : beta2 mixedInput.ports = 2 := by omega
  simp [hr, hb]

example : ((mat mixedInput.ports).rank, beta2 mixedInput.ports) = (1, 2) :=
  mixedInput_pair

example : (run mixedInput).1 = emit mixedInput := run_fst mixedInput

example : parseWire (runEval mixedInput).wire = some (run mixedInput).1 :=
  run_wire_roundtrip mixedInput

example (r : ℕ) : (runEval (isolatedRows r)).wire.length = 15 * r + 19 := by
  rw [run_wire_length]
  simp [isolatedRows, mass, Sparse.ports]

example (r : ℕ) : scale (isolatedRows r) = r + 2 := by
  change 2 + 0 + 0 + r = r + 2
  omega

example (r : ℕ) : (run (isolatedRows r)).1.length = 6 * r + 7 := by
  rw [run_fst, emit_length]
  simp [isolatedRows, mass, Sparse.ports]

example (r : ℕ) : (run (isolatedRows r)).2 = 476 * r + 490 := by
  rw [run_work_exact]
  simp [isolatedRows, mass, Sparse.ports]

example (r : ℕ) :
    ((mat (isolatedRows r).ports).rank, beta2 (isolatedRows r).ports) = (0, 0) := by
  have hmat : mat (isolatedRows r).ports = 0 := by
    ext i j
    exact Fin.elim0 j
  have hr : (mat (isolatedRows r).ports).rank = 0 := by rw [hmat]; simp
  have h : (mat (isolatedRows r).ports).rank + beta2 (isolatedRows r).ports = 0 := by
    simpa [isolatedRows] using rank_add_beta2 (isolatedRows r).ports
  have hb : beta2 (isolatedRows r).ports = 0 := by omega
  simp [hr, hb]

example (r : ℕ) :
    (run (isolatedRows r)).2 +
      (decodeRankCounted (runEval (isolatedRows r)).columnCount 0).work ≤
        16384 * scale (isolatedRows r) := by
  rw [run_work_exact, decodeRankCounted_work]
  simp [scale, inputWords, isolatedRows, mass, Sparse.ports]
  omega

example (c : ℕ) : (runEval (emptyColumns c)).columnCount = c := by
  simpa [emptyColumns] using run_columnCount (emptyColumns c)

example (c : ℕ) : (runEval (emptyColumns c)).wire.length = 61 * c + 19 := by
  rw [run_wire_length]
  simp [emptyColumns, mass, Sparse.ports]

example (c : ℕ) : scale (emptyColumns c) = c + 2 := by
  simp [scale, inputWords, emptyColumns, mass, Sparse.ports]
  omega

example (c : ℕ) : (run (emptyColumns c)).1.length = 20 * c + 7 := by
  rw [run_fst, emit_length]
  simp [emptyColumns, mass, Sparse.ports]

example (c : ℕ) : (run (emptyColumns c)).2 = 2483 * c + 490 := by
  rw [run_work_exact]
  simp [emptyColumns, mass, Sparse.ports]

private theorem repeatedColumn_mass (k : ℕ) : mass (repeatedColumn k).ports = k := by
  change (∑ j : Fin 1,
      (([List.replicate k (0 : Fin 1)] : List (List (Fin 1))).get j).length) = k
  rw [Fin.sum_univ_one]
  simp

example (k : ℕ) : mass (repeatedColumn k).ports = k := repeatedColumn_mass k

private theorem repeatedColumn_even_entry (k : ℕ) (h : k % 2 = 0) :
    ((List.replicate k (0 : Fin 1)).count (0 : Fin 1) : ZMod 2) = 0 := by
  rw [List.count_replicate_self]
  have hk : k = 2 * (k / 2) := by omega
  rw [hk]
  push_cast
  rw [show (2 : ZMod 2) = 0 by decide]
  simp

private theorem repeatedColumn_odd_entry (k : ℕ) (h : k % 2 = 1) :
    ((List.replicate k (0 : Fin 1)).count (0 : Fin 1) : ZMod 2) = 1 := by
  rw [List.count_replicate_self]
  have hk : k = 2 * (k / 2) + 1 := by omega
  rw [hk]
  push_cast
  rw [show (2 : ZMod 2) = 0 by decide]
  simp

private theorem repeatedColumn_rank (k : ℕ) :
    (mat (repeatedColumn k).ports).rank = k % 2 := by
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hzero | hone
  · have hmat :
        (mat (repeatedColumn k).ports : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      change ((List.replicate k (0 : Fin 1)).count (0 : Fin 1) : ZMod 2) = 0
      exact repeatedColumn_even_entry k hzero
    change ((mat (repeatedColumn k).ports : Matrix (Fin 1) (Fin 1) (ZMod 2))).rank = k % 2
    rw [hmat, hzero]
    simp
  · have hmat :
        (mat (repeatedColumn k).ports : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      change ((List.replicate k (0 : Fin 1)).count (0 : Fin 1) : ZMod 2) = 1
      exact repeatedColumn_odd_entry k hone
    change ((mat (repeatedColumn k).ports : Matrix (Fin 1) (Fin 1) (ZMod 2))).rank = k % 2
    rw [hmat, hone]
    simp

private theorem repeatedColumn_beta2 (k : ℕ) :
    beta2 (repeatedColumn k).ports = 1 - k % 2 := by
  have hrank := repeatedColumn_rank k
  have h : (mat (repeatedColumn k).ports).rank + beta2 (repeatedColumn k).ports = 1 := by
    simpa [repeatedColumn] using rank_add_beta2 (repeatedColumn k).ports
  rw [hrank] at h
  omega

example (k : ℕ) : (mat (repeatedColumn k).ports).rank = k % 2 := repeatedColumn_rank k

example (k : ℕ) : beta2 (repeatedColumn k).ports = 1 - k % 2 := repeatedColumn_beta2 k

private theorem repeatedColumn_wire_length (k : ℕ) :
    (runEval (repeatedColumn k)).wire.length = 114 * k + 95 := by
  rw [run_wire_length, repeatedColumn_mass]
  simp [repeatedColumn]
  omega

example (k : ℕ) : scale (repeatedColumn k) = k + 4 := by
  change 2 + 1 + mass (repeatedColumn k).ports + 1 = k + 4
  rw [repeatedColumn_mass]
  omega

example (k : ℕ) : (run (repeatedColumn k)).1.length = 35 * k + 33 := by
  rw [run_fst, emit_length, repeatedColumn_mass]
  simp [repeatedColumn]
  omega

example (k : ℕ) : (run (repeatedColumn k)).2 = 5592 * k + 3449 := by
  rw [run_work_exact, repeatedColumn_mass]
  simp [repeatedColumn]
  omega

example : (run (repeatedColumn 20)).2 = 115289 := by
  rw [run_work_exact, repeatedColumn_mass]
  change 476 * 1 + 2483 * 1 + 5592 * 20 + 490 = 115289
  norm_num

example : (run (repeatedColumn 21)).2 = 120881 := by
  rw [run_work_exact, repeatedColumn_mass]
  change 476 * 1 + 2483 * 1 + 5592 * 21 + 490 = 120881
  norm_num

example (k : ℕ) :
    (run (repeatedColumn k)).2 +
      (decodeRankCounted (runEval (repeatedColumn k)).columnCount 0).work ≤
        16384 * scale (repeatedColumn k) := by
  rw [run_work_exact, decodeRankCounted_work]
  simp [scale, inputWords, repeatedColumn, mass, Sparse.ports]
  omega

example : (run (repeatedColumn 20)).1 = emit (repeatedColumn 20) :=
  run_fst (repeatedColumn 20)

example : (emitColumnCounted 3 4 (List.replicate 4 (0 : Fin 1))).value =
    emitColumn 3 4 (List.replicate 4 (0 : Fin 1)) (by simp) := by
  decide

example : (emitColumnCounted 3 5 (List.replicate 5 (0 : Fin 1))).value =
    emitColumn 3 5 (List.replicate 5 (0 : Fin 1)) (by simp) := by
  decide

example : (emitColumnCounted 3 20 (List.replicate 20 (0 : Fin 1))).value =
    emitColumn 3 20 (List.replicate 20 (0 : Fin 1)) (by simp) := by
  decide +kernel

example : (emitColumnCounted 3 20 (List.replicate 20 (0 : Fin 1))).work =
    3333 * 20 + 1217 := by
  exact emitColumnCounted_work 3 20 _ (by simp)

example : (emitColumnCounted 3 21 (List.replicate 21 (0 : Fin 1))).work =
    3333 * 21 + 1217 := by
  exact emitColumnCounted_work 3 21 _ (by simp)

example : (emitColumnCounted 3 20 (List.replicate 20 (0 : Fin 1))).work =
    3333 * 20 + 1217 := by
  decide +kernel

example : (emitColumnCounted 3 21 (List.replicate 21 (0 : Fin 1))).work =
    3333 * 21 + 1217 := by
  decide +kernel

example : parseRecord (encodeRecord (.e 7 4) ++ [9, 10]) =
    some (.e 7 4, [9, 10]) := by
  decide

example : (run (repeatedColumn 20)).2 +
    (decodeRankCounted (runEval (repeatedColumn 20)).columnCount 0).work = 115293 ∧
    4096 * scale (repeatedColumn 20) = 98304 ∧
    115293 > 4096 * scale (repeatedColumn 20) := by
  have hwork :
      (run (repeatedColumn 20)).2 +
        (decodeRankCounted (runEval (repeatedColumn 20)).columnCount 0).work = 115293 := by
    rw [run_work_exact, repeatedColumn_mass, decodeRankCounted_work]
    change 476 * 1 + 2483 * 1 + 5592 * 20 + 490 + 4 = 115293
    norm_num
  have hscale : scale (repeatedColumn 20) = 24 := by
    change 2 + 1 + mass (repeatedColumn 20).ports + 1 = 24
    rw [repeatedColumn_mass]
  rw [hwork, hscale]
  norm_num

example : (runEval (repeatedColumn 4)).wire.length = 551 := by
  simpa using repeatedColumn_wire_length 4

example : (runEval (repeatedColumn 5)).wire.length = 665 := by
  simpa using repeatedColumn_wire_length 5

example : rimNext 4 6 = 0 := rfl

example : nextThree 2 = 0 := rfl

example : parseWire [3] = none := rfl

example : parseWire [1, 0] = none := rfl

private theorem evenRepeated_mat :
    (mat (repeatedColumn 4).ports : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  change ((List.replicate 4 (0 : Fin 1)).count (0 : Fin 1) : ZMod 2) = 0
  rw [List.count_replicate_self]
  decide

private theorem oddRepeated_mat :
    (mat (repeatedColumn 5).ports : Matrix (Fin 1) (Fin 1) (ZMod 2)) =
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
  ext i j
  fin_cases i
  fin_cases j
  change ((List.replicate 5 (0 : Fin 1)).count (0 : Fin 1) : ZMod 2) = 1
  rw [List.count_replicate_self]
  decide

private theorem evenRepeated_rank : (mat (repeatedColumn 4).ports).rank = 0 := by
  change ((mat (repeatedColumn 4).ports : Matrix (Fin 1) (Fin 1) (ZMod 2))).rank = 0
  rw [evenRepeated_mat]
  simp

private theorem oddRepeated_rank : (mat (repeatedColumn 5).ports).rank = 1 := by
  change ((mat (repeatedColumn 5).ports : Matrix (Fin 1) (Fin 1) (ZMod 2))).rank = 1
  rw [oddRepeated_mat]
  simp

private theorem evenRepeated_beta2 : beta2 (repeatedColumn 4).ports = 1 := by
  have h : (mat (repeatedColumn 4).ports).rank + beta2 (repeatedColumn 4).ports = 1 := by
    simpa [repeatedColumn] using rank_add_beta2 (repeatedColumn 4).ports
  rw [evenRepeated_rank] at h
  omega

private theorem oddRepeated_beta2 : beta2 (repeatedColumn 5).ports = 0 := by
  have h : (mat (repeatedColumn 5).ports).rank + beta2 (repeatedColumn 5).ports = 1 := by
    simpa [repeatedColumn] using rank_add_beta2 (repeatedColumn 5).ports
  rw [oddRepeated_rank] at h
  omega

example : decodeRank (runEval (repeatedColumn 4)).columnCount 1 =
    (mat (repeatedColumn 4).ports).rank :=
  oracle_decode (repeatedColumn 4) 1 evenRepeated_beta2.symm

example : decodeRank (runEval (repeatedColumn 5)).columnCount 0 =
    (mat (repeatedColumn 5).ports).rank :=
  oracle_decode (repeatedColumn 5) 0 oddRepeated_beta2.symm

example : (run (repeatedColumn 2)).1 = emit (repeatedColumn 2) :=
  run_fst (repeatedColumn 2)

example (ans : ℕ) (h : ans = beta2 twoEmptyColumns.ports) :
    decodeRank (runEval twoEmptyColumns).columnCount ans =
      (mat twoEmptyColumns.ports).rank :=
  oracle_decode twoEmptyColumns ans h

example (oracle : List ℕ → ℕ) :
    let e := runEval mixedInput
    let ans := oracle e.wire
    (((run mixedInput).1.map vertices).Nodup) ∧
      (((run mixedInput).1.map vertices).toFinset =
        (complex mixedInput.ports).faces.image (fun f => f.image Fin.val)) ∧
      (parseWire e.wire = some (run mixedInput).1) ∧
      ((run mixedInput).2 + (decodeRankCounted e.columnCount ans).work ≤
        16384 * scale mixedInput) ∧
      (ans = beta2 mixedInput.ports →
        decodeRank e.columnCount ans = (mat mixedInput.ports).rank) :=
  run_correctness mixedInput oracle

end TDA.Simplicial.Patch.WordCostExamples
