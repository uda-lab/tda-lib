import TDA.Simplicial.Localization.Wire
import TDA.Simplicial.Localization.TransferExamples
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace TDA.Simplicial.Localization

open scoped Matrix

open private equationValidBits sparseColumns wireSyntax wireFaceSet wireComplex
  from TDA.Simplicial.Localization.Wire
open private wireEdges wireRecords wireRecords_bits wireRecords_edges edgeRecords edgeRecords_asLists
  pathBits collarEdgeCount
  wireRecords_faces vertexCount triangleRecords edgeRecords_length_each triangleRecords_length_each
  from TDA.Simplicial.Localization.Wire
open private unsupported repeatedZeroOccurrences bOne
  from TDA.Simplicial.Localization.TransferExamples

private abbrev zeroSource : EquationWire := (0, [], [], 0)
private abbrev inconsistentSource : EquationWire := (1, [], [true], 0)
private abbrev repeatedSource : EquationWire := (1, [[0, 0]], [true], 0)

private def retarget (w : CycleWire) (t : ℕ) : CycleWire := (w.1, w.2.1, t)

private def recordsOfLength (w : CycleWire) (n : ℕ) : List (List ℕ) :=
  w.1.filter fun q => q.length == n

private theorem emit_valid (s : EquationWire) (hs : equationValid s) :
    emitUnit s = wireRecords ⟨s.1, sparseColumns s hs⟩ s.2.2.1 s.2.2.2 := by
  simp only [emitUnit, dite_eq_left hs]

private theorem filterLength (l : List (List ℕ)) (n d : ℕ) (h : ∀ q ∈ l, q.length = d) :
    l.filter (fun q => q.length == n) = if d = n then l else [] := by
  by_cases he : d = n
  · rw [ite_eq_left he]
    exact List.filter_eq_self.mpr fun q hq => beq_iff_eq.mpr ((h q hq).trans he)
  · rw [ite_eq_right he]
    exact List.filter_eq_nil_iff.mpr fun q hq heq => he ((h q hq).symm.trans (beq_iff_eq.mp heq))

private theorem wireRecords_ofLength (P : Patch.Sparse) (target : List Bool) (k n : ℕ) :
    recordsOfLength (wireRecords P target k) n =
      (if 1 = n then (List.range (vertexCount P)).map (fun v => [v]) else []) ++
      (if 2 = n then edgeRecords P else []) ++
      (if 3 = n then triangleRecords P else []) := by
  rw [recordsOfLength, wireRecords_faces, List.filter_append, List.filter_append,
    filterLength _ n 1, filterLength _ n 2 (edgeRecords_length_each P),
    filterLength _ n 3 (triangleRecords_length_each P)]
  intro q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  rfl

private theorem emptySource_emitted :
    (recordsOfLength (emitUnit zeroSource) 1).length = 7 ∧
      (recordsOfLength (emitUnit zeroSource) 2).length = 15 ∧
      (recordsOfLength (emitUnit zeroSource) 3).length = 9 ∧
      (emitUnit zeroSource).2.1 = List.replicate 15 false := by
  rw [emit_valid zeroSource rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wireRecords_ofLength]
    decide +kernel
  · rw [wireRecords_ofLength]
    decide +kernel
  · rw [wireRecords_ofLength]
    decide +kernel
  · rw [wireRecords_bits]
    decide +kernel

private theorem emptySource_yes : emitUnit zeroSource ∈ cycleYes := by
  apply (emitUnit_iff zeroSource).mp
  refine ⟨by rfl, ⟨0, ?_⟩⟩
  have hzero : decodeTarget zeroSource (by rfl) +
      Patch.mat (decodePorts zeroSource (by rfl)) *ᵥ 0 = 0 := by
    funext i
    exact Fin.elim0 i
  rw [hzero]
  simp [wt]

private theorem inconsistentSource_bits :
    (emitUnit inconsistentSource).2.1 = [true, true, true] ++ List.replicate 168 false := by
  let P : Patch.Sparse := ⟨1, sparseColumns inconsistentSource rfl⟩
  have hp : pathBits P [true] = [true, true, true] ++ List.replicate 12 false := by decide +kernel
  have hc : collarEdgeCount P = 156 := by decide +kernel
  rw [emit_valid inconsistentSource rfl, wireRecords_bits]
  change pathBits P [true] ++ List.replicate (collarEdgeCount P) false = _
  rw [hp, hc, List.append_assoc, ← List.replicate_add]

private theorem repeatedSource_preserves_occurrences :
    ∃ hs : equationValid repeatedSource,
      (decodePorts repeatedSource hs).rows (0 : Fin 1) = [0, 0] :=
  ⟨by rfl, rfl⟩

private theorem repeatedSource_bits :
    (emitUnit repeatedSource).2.1 = [true, true, true] ++ List.replicate 5106 false := by
  let P : Patch.Sparse := ⟨1, sparseColumns repeatedSource rfl⟩
  have hp : pathBits P [true] = [true, true, true] ++ List.replicate 192 false := by decide +kernel
  have hc : collarEdgeCount P = 4914 := by decide +kernel
  rw [emit_valid repeatedSource rfl, wireRecords_bits]
  change pathBits P [true] ++ List.replicate (collarEdgeCount P) false = _
  rw [hp, hc, List.append_assoc, ← List.replicate_add]

private theorem inconsistentSource_minimum :
    ¬ retarget (emitUnit inconsistentSource) 2 ∈ cycleYes ∧
      retarget (emitUnit inconsistentSource) 3 ∈ cycleYes := by
  have hs : equationValid inconsistentSource := by rfl
  have hp : decodePorts inconsistentSource hs = unsupported := by
    cases h : decodePorts inconsistentSource hs with
    | mk rows =>
      exact congrArg Patch.Ports.mk (funext fun i => Fin.elim0 i)
  have hb : decodeTarget inconsistentSource hs = bOne := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h := (emitUnit_decode inconsistentSource hs).2.2
  rw [hp, hb] at h
  exact ⟨fun hy => InternalTransferExamples.unsupported_row_unit_minimum.1 ((h 2).mp hy),
    (h 3).mpr InternalTransferExamples.unsupported_row_unit_minimum.2⟩

private theorem repeatedSource_minimum :
    ¬ retarget (emitUnit repeatedSource) 2 ∈ cycleYes ∧
      retarget (emitUnit repeatedSource) 3 ∈ cycleYes := by
  have hs : equationValid repeatedSource := by rfl
  have hp : decodePorts repeatedSource hs = repeatedZeroOccurrences := by
    cases h : decodePorts repeatedSource hs with
    | mk rows =>
      apply congrArg Patch.Ports.mk
      funext i
      change Fin 1 at i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have he := congrArg (fun p : Patch.Ports 1 1 => p.rows 0) h
      change [0, 0] = rows 0 at he
      exact he.symm
  have hb : decodeTarget repeatedSource hs = bOne := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h := (emitUnit_decode repeatedSource hs).2.2
  rw [hp, hb] at h
  exact ⟨fun hy => InternalTransferExamples.repeated_occurrences_unit_minimum.1 ((h 2).mp hy),
    (h 3).mpr InternalTransferExamples.repeated_occurrences_unit_minimum.2⟩

private theorem selectedRow_edge_order :
    (recordsOfLength (emitUnit inconsistentSource) 2).take 3 = [[0, 1], [1, 2], [0, 2]] ∧
      (recordsOfLength (emitUnit repeatedSource) 2).take 3 = [[0, 1], [1, 2], [0, 2]] := by
  change (wireEdges (emitUnit inconsistentSource)).take 3 = _ ∧
    (wireEdges (emitUnit repeatedSource)).take 3 = _
  rw [emit_valid inconsistentSource rfl, emit_valid repeatedSource rfl,
    wireRecords_edges, wireRecords_edges, edgeRecords_asLists, edgeRecords_asLists]
  constructor <;> rw [← List.map_take] <;> decide +kernel

private theorem repeatedSource_shared_path :
    ((recordsOfLength (emitUnit repeatedSource) 2).drop 47).take 4 =
      [[4, 52], [52, 53], [53, 54], [6, 54]] := by
  change ((wireEdges (emitUnit repeatedSource)).drop 47).take 4 = _
  rw [emit_valid repeatedSource rfl, wireRecords_edges, edgeRecords_asLists]
  rw [← List.map_drop, ← List.map_take]
  decide +kernel

-- The radial edges in the first band read the shared path in opposite directions.
private theorem repeatedSource_reversed_perimeters :
    ((recordsOfLength (emitUnit repeatedSource) 2).drop 215).take 4 =
      [[6, 171], [54, 172], [53, 173], [52, 174]] ∧
    ((recordsOfLength (emitUnit repeatedSource) 2).drop 363).take 5 =
      [[4, 212], [52, 213], [53, 214], [54, 215], [6, 216]] := by
  change ((wireEdges (emitUnit repeatedSource)).drop 215).take 4 = _ ∧
    ((wireEdges (emitUnit repeatedSource)).drop 363).take 5 = _
  rw [emit_valid repeatedSource rfl, wireRecords_edges, edgeRecords_asLists]
  constructor <;> rw [← List.map_drop, ← List.map_take] <;> decide +kernel

private theorem shortTarget_invalid : ¬ equationValid (1, [], [], 0) := by
  simp [equationValid, equationValidBits]

private theorem outOfRangeSource_invalid : ¬ equationValid (1, [[1]], [false], 0) := by
  simp [equationValid, equationValidBits]

private theorem invalidSources_emit_sentinel :
    emitUnit (1, [], [], 0) = ([[]], [], 0) ∧
      emitUnit (1, [[1]], [false], 0) = ([[]], [], 0) :=
  ⟨rfl, rfl⟩

private theorem duplicateFace_rejected :
    ¬ cycleValid ([[0], [0]], [], 0) := by
  intro h
  exact (List.nodup_cons.mp h.1.2.1).1 (by simp)

private theorem emptyFace_rejected :
    ¬ cycleValid ([[]], [], 0) := by
  intro h
  have hlen := (h.1.1 [] (by simp)).1
  simp at hlen

private theorem repeatedVertex_rejected :
    ¬ cycleValid ([[0, 0]], [false], 0) := by
  intro h
  have hsorted := (h.1.1 [0, 0] (by simp)).2
  simp at hsorted

private theorem missingSingleton_rejected :
    ¬ cycleValid ([[0, 1]], [false], 0) := by
  intro h
  have hsub : ({0} : Finset ℕ) ∈ ({0, 1} : Finset ℕ).powerset.erase ∅ := by simp
  obtain ⟨q, hq, hqeq⟩ := h.1.2.2.1 [0, 1] (by simp) {0} hsub
  have hq' : q = [0, 1] := by simpa using hq
  subst q
  have hcard := congrArg Finset.card hqeq
  norm_num at hcard

private theorem noncycle_rejected :
    ¬ cycleValid ([[0], [1], [0, 1]], [true], 0) := by
  intro h
  have hdegree := h.2 0 (by simp)
  change 1 % 2 = 0 at hdegree
  norm_num at hdegree

private theorem emptyTarget_valid : cycleValid ([], [], 0) := by
  simp [cycleValid, wireSyntax, wireEdges]

private theorem emptyTarget_yes : ([], [], 0) ∈ cycleYes := by
  refine ⟨emptyTarget_valid, (attainable_iff_filling _ _ _ _).mpr ⟨0, ?_⟩⟩
  have hempty (e : EdgeOf (wireComplex ([], [], 0) emptyTarget_valid.1)) : False := by
    have h := (FiniteComplex.mem_toPre _ _).mp e.2.1
    simp [wireComplex, wireFaceSet] at h
  have hzero (z : Chain1 (wireComplex ([], [], 0) emptyTarget_valid.1)) : z = 0 := by
    funext e
    exact (hempty e).elim
  calc
    _ = cost (wireComplex _ emptyTarget_valid.1) (fun _ => 1) 0 := congrArg (cost _ _) (hzero _)
    _ = 0 := cost_zero _ _
    _ ≤ _ := le_rfl

end TDA.Simplicial.Localization
