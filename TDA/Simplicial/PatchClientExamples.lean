import TDA.Simplicial.Patch.DecodedHomology
import TDA.Simplicial.Patch.Incidence
import TDA.Simplicial.Patch.WordCost

/-!
# Using port complexes and their simplex stream from outside the library

The input has three rows and four columns; its first column lists one row three times and its last
column lists one row twice. The boundaries of filled vectors are computed from the matrix, in the
tags of the port complex and in the coordinates of the abstract complex, and a chain with a
prescribed boundary gives back a solution of the linear system. An oracle that sees only the wire
parses it, forms the complex of the parsed records and returns its second Betti number; its answer
decodes to the rank of the matrix.
-/

set_option autoImplicit false

open scoped Matrix

namespace TDA.Simplicial.PatchClientExamples

open TDA.Simplicial TDA.Simplicial.Patch

/-! ### The input and its matrix -/

/-- Four columns on three rows. The first lists row `0` three times and the last lists row `2`
twice. -/
private abbrev input : Sparse := ⟨3, [[0, 1, 0, 0], [1, 2], [0, 2], [2, 2]]⟩

private theorem mat_input : mat input.ports = !![1, 0, 1, 0; 1, 1, 0, 0; 0, 1, 1, 0] := by
  ext i j
  rw [mat_apply]
  fin_cases i <;> fin_cases j <;> rfl

private theorem mass_input : mass input.ports = 10 := by decide

/-- Repeated rows are summed with multiplicity: row `0` receives the first coefficient three
times and row `2` receives the last one twice. -/
private theorem occurrence_sums (x : Fin 4 → F) :
    (mat input.ports *ᵥ x) 0 = x 0 + x 0 + x 0 + x 2 ∧
      (mat input.ports *ᵥ x) 2 = x 1 + x 2 + (x 3 + x 3) := by
  constructor
  · rw [mat_mulVec_eq_sum_occurrences]
    revert x
    decide
  · rw [mat_mulVec_eq_sum_occurrences]
    revert x
    decide

private theorem rank_input : (mat input.ports).rank = 2 := by
  apply le_antisymm
  · have h : mat input.ports =
        (!![1, 0; 1, 1; 0, 1] : Matrix (Fin 3) (Fin 2) F) *
          (!![1, 0, 1, 0; 0, 1, 1, 0] : Matrix (Fin 2) (Fin 4) F) := by
      rw [mat_input]
      decide
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · have h : (!![1, 0, 0; 0, 0, 1] : Matrix (Fin 2) (Fin 3) F) * mat input.ports *
        (!![1, 0; 0, 1; 0, 0; 0, 0] : Matrix (Fin 4) (Fin 2) F) = 1 := by
      rw [mat_input]
      decide
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) F).rank := by simp
      _ ≤ (mat input.ports).rank := by
        rw [← h]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-! ### Workflow 1: boundaries of filled vectors -/

section Boundary

/-- The patches of the first two columns bound the loops of the rows `0` and `2`. -/
private theorem boundary_two :
    δ input.ports (fill input.ports ![1, 1, 0, 0]) = loop input.ports ![1, 0, 1] := by
  rw [boundary_fill]
  congr 1
  rw [mat_input]
  decide

/-- The patch of the last column is a cycle, although it has two ports. -/
private theorem boundary_repeated :
    δ input.ports (fill input.ports ![0, 0, 0, 1]) = loop input.ports 0 := by
  rw [boundary_fill]
  congr 1
  rw [mat_input]
  decide

/-- The same boundary in the coordinates of the abstract complex, at each row edge. -/
private theorem boundary_face (i : Fin 3) (h : Fin 3)
    (e : Face (K input.ports) 1) (he : e.1 = rowEdge input.ports i h) :
    (boundaryMatrix (K input.ports) F 1 *ᵥ
      (fill input.ports ![1, 1, 0, 0] ∘ (triEquiv input.ports).symm)) e =
        (![1, 0, 1] : Fin 3 → F) i := by
  obtain rfl : edgeEquiv input.ports (.inl (i, h)) = e :=
    Subtype.ext (by rw [edgeEquiv_val, edge_row, he])
  rw [boundaryMatrix_mulVec_eq_delta, boundary_two, loop_row]

/-- A 2-chain of the abstract complex whose boundary is a combination of row loops comes from a
vector, and that vector solves the linear system. -/
private theorem source_of_boundary
    (y : Face (K input.ports) 2 → F) (b : Fin 3 → F)
    (hy : ∀ e, (boundaryMatrix (K input.ports) F 1 *ᵥ y) (edgeEquiv input.ports e) =
      loop input.ports b e) :
    ∃ v, y ∘ triEquiv input.ports = fill input.ports v ∧ mat input.ports *ᵥ v = b := by
  refine (supported_iff _ _ _).mp (funext fun e => ?_)
  rw [← boundaryMatrix_mulVec_eq_delta, ← hy, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id]

/-- The source vector is the value of the chain on any triangle of each patch. -/
private theorem source_value {x : Tri input.ports → F} {v : Fin 4 → F}
    (hx : x = fill input.ports v) (j : Fin 4) (t : PatchTri input.ports j) :
    x (.inl ⟨j, t⟩) = v j := by
  rw [hx, fill_patch]

/-- The loop of row `0` alone bounds no chain: every column has an even number of ports. -/
private theorem loop_not_boundary (x : Tri input.ports → F) :
    δ input.ports x ≠ loop input.ports ![1, 0, 0] := by
  intro h
  obtain ⟨v, -, hv⟩ := (supported_iff _ _ _).mp h
  rw [mat_input] at hv
  revert v
  decide

/-- The rank `2` leaves the second Betti number `4 - 2`. -/
private theorem beta2_input : beta2 input.ports = 2 := by
  have h := rank_add_beta2 input.ports
  rw [rank_input] at h
  exact Nat.add_left_cancel h

private theorem rank_recovered : 4 - beta2 input.ports = (mat input.ports).rank :=
  recover_rank input.ports

end Boundary

/-! ### Workflow 2: an oracle that sees only the wire -/

/-- The complex on `ℕ` whose faces are the vertex sets of a closed list of records. -/
private def recordComplex (q : List Record)
    (hne : ∀ t ∈ q.map vertices, t.Nonempty)
    (hq : ∀ t ∈ q.map vertices, ∀ u ⊆ t, u.Nonempty → u ∈ q.map vertices) :
    PreAbstractSimplicialComplex ℕ where
  faces := {t | t ∈ q.map vertices}
  isRelLowerSet_faces := fun t ht => ⟨hne t ht, fun _ hu h => hq t ht _ hu h⟩

/-- Parse a wire and return the second Betti number of the complex of its records, or `0` if the
wire is malformed or the records are not the faces of a complex. -/
private noncomputable def oracle (w : List ℕ) : ℕ :=
  match parseWire w with
  | none => 0
  | some q =>
    if h : (∀ t ∈ q.map vertices, t.Nonempty) ∧
        ∀ t ∈ q.map vertices, ∀ u ⊆ t, u.Nonempty → u ∈ q.map vertices then
      Module.finrank F (simplicialHomology (recordComplex q h.1 h.2) F 2)
    else 0

/-- On the wire of any input the oracle answers the second Betti number of the port complex. -/
private theorem oracle_wire (s : Sparse) : oracle (runEval s).wire = beta2 s.ports := by
  have hq : ∀ t, t ∈ (run s).1.map vertices ↔ t ∈ decoded s := fun t => by
    rw [← List.mem_toFinset, (run_correctness s oracle).2.1, mem_decoded_iff, Finset.mem_image]
    rfl
  have h : (∀ t ∈ (run s).1.map vertices, t.Nonempty) ∧
      ∀ t ∈ (run s).1.map vertices, ∀ u ⊆ t, u.Nonempty → u ∈ (run s).1.map vertices :=
    ⟨fun t ht => by
      obtain ⟨f, hf, rfl⟩ := (mem_decoded_iff s t).mp ((hq t).mp ht)
      exact ((complex s.ports).nonempty f hf).image _,
    fun t ht u hu hne => (hq u).mpr (decoded_downClosed s ((hq t).mp ht) hne hu)⟩
  rw [oracle, run_wire_roundtrip]
  exact (dite_eq_left h).trans (finrank_homology_eq_beta2 s _ hq)

/-- The rank of the input matrix, decoded from the oracle's answer on the wire. -/
private theorem decoded_rank :
    decodeRank (runEval input).columnCount (oracle (runEval input).wire) = 2 :=
  ((run_correctness input oracle).2.2.2.2 (oracle_wire input)).trans rank_input

/-- The oracle's answer on this wire is `2`. -/
private theorem oracle_input : oracle (runEval input).wire = 2 :=
  (oracle_wire input).trans beta2_input

/-- The parsed records are the faces of the port complex. -/
private theorem parsed_faces : ∃ q, parseWire (runEval input).wire = some q ∧
    (q.map vertices).Nodup ∧ (q.map vertices).toFinset =
      (complex input.ports).faces.image fun f => f.image Fin.val :=
  ⟨(run input).1, (run_correctness input oracle).2.2.1, (run_correctness input oracle).1,
    (run_correctness input oracle).2.1⟩

private theorem scale_input : scale input = 19 := by decide

/-- The charged work is within the linear bound. -/
private theorem work_input :
    (run input).2 +
      (decodeRankCounted (runEval input).columnCount (oracle (runEval input).wire)).work ≤
        16384 * 19 := by
  rw [run_work_exact, mass_input, decodeRankCounted_work]
  norm_num [input]

private theorem work_input_exact :
    (run input).2 +
      (decodeRankCounted (runEval input).columnCount (oracle (runEval input).wire)).work =
        67774 := by
  rw [run_work_exact, mass_input, decodeRankCounted_work]
  norm_num [input]

/-- The numbers of records and of wire words. -/
private theorem lengths_input :
    (emit input).length = 455 ∧ (runEval input).wire.length = 1448 := by
  constructor
  · rw [emit_length, mass_input]
    rfl
  · rw [run_wire_length, mass_input]
    rfl

/-- Malformed wires are rejected: an unknown tag and a triangle with a missing vertex. -/
private theorem rejected : parseWire [0, 7, 3, 1] = none ∧ parseWire [1, 0, 1, 2, 0, 1] = none :=
  ⟨rfl, rfl⟩

/-- On a malformed wire the oracle's answer is `0`. -/
private theorem oracle_rejected : oracle [0, 7, 3, 1] = 0 := by
  rw [oracle, rejected.1]

-- Valid input: the wire has 1448 words and parses to 455 records.
#guard (runEval input).wire.length = 1448
#guard (parseWire (runEval input).wire).map List.length = some 455
#guard (runEval input).columnCount = 4
-- Invalid input: a truncated wire and a wire followed by an unknown tag.
#guard parseWire (runEval input).wire.dropLast = none
#guard parseWire ((runEval input).wire ++ [3]) = none

end TDA.Simplicial.PatchClientExamples
