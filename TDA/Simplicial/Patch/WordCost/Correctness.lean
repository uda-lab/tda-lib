import TDA.Simplicial.Patch.WordCost.Run

set_option autoImplicit false

namespace TDA.Simplicial.Patch

/-- One oracle call on the serialized emitted stream recovers the same complex's rank. -/
theorem run_correctness (s : Sparse) (oracle : List ℕ → ℕ) :
    let e := runEval s
    let ans := oracle e.wire
    ans = beta2 s.ports →
      (((run s).1.map vertices).Nodup) ∧
      (((run s).1.map vertices).toFinset =
        (complex s.ports).faces.image (fun f => f.image Fin.val)) ∧
      (parseWire e.wire = some (run s).1) ∧
      ((run s).2 + 1 ≤ 4096 * scale s) ∧
      (decodeRank e.columnCount ans = (mat s.ports).rank) := by
  dsimp
  intro h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [run_fst]
    exact decoded_nodup s
  · rw [run_fst]
    exact decoded_faces s
  · exact run_wire_roundtrip s
  · exact run_work_bound s
  · exact oracle_decode s _ h

end TDA.Simplicial.Patch
