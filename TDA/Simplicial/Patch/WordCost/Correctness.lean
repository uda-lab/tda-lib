import TDA.Simplicial.Patch.WordCost.Run

set_option autoImplicit false

namespace TDA.Simplicial.Patch

/-- The parser, face-set and work facts are unconditional; the single oracle answer on the
serialized stream yields the rank when it is the ordinary F₂ second Betti number of the same
complex, identified by the face-set equality `decoded_faces`. -/
theorem run_correctness (s : Sparse) (oracle : List ℕ → ℕ) :
    let e := runEval s
    let ans := oracle e.wire
    (((run s).1.map vertices).Nodup) ∧
      (((run s).1.map vertices).toFinset =
        (complex s.ports).faces.image (fun f => f.image Fin.val)) ∧
      (parseWire e.wire = some (run s).1) ∧
      ((run s).2 + (decodeRankCounted e.columnCount ans).work ≤
        16384 * scale s) ∧
      (ans = beta2 s.ports → decodeRank e.columnCount ans = (mat s.ports).rank) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [run_fst]
    exact decoded_nodup s
  · rw [run_fst]
    exact decoded_faces s
  · exact run_wire_roundtrip s
  · rw [run_work_exact, decodeRankCounted_work]
    simp only [scale, inputWords, mass]
    omega
  · intro h
    exact oracle_decode s _ h

end TDA.Simplicial.Patch
