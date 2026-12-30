import TDA.Persistence.Morse.Optimal.Wire

set_option autoImplicit false

namespace TDA.Persistence.Morse.Optimal.WireParserExamples

open TDA.Persistence.Morse.MatchingInput
open TDA.Persistence.Morse.Optimal

/-- The empty finite-input face list is valid and has an accepted zero-pair certificate. -/
theorem empty_list_parses_and_accepts_zero :
    decodeFaces [] = some [] ∧ (([], 0) : MorseWire) ∈ morseYes := by
  have hvalid : TDA.Persistence.Reduction.FiniteInput.Valid [] := by decide +kernel
  constructor
  · simp [decodeFaces, hvalid]
  · refine ⟨[], ?_, [], ?_, fun i => 0, ?_⟩
    · simp [decodeFaces, hvalid]
    · simp
    · decide +kernel

/-- The empty face list parses at threshold one but has too few matching pairs. -/
theorem empty_list_threshold_one_rejected :
    (([], 1) : MorseWire) ∉ morseYes := by
  intro h
  rcases h with ⟨xs, hdecode, ps, hthreshold, rank, hcheck⟩
  have hvalid : TDA.Persistence.Reduction.FiniteInput.Valid [] := by decide +kernel
  have hxs : xs = [] := by simpa [decodeFaces, hvalid] using hdecode
  subst xs
  cases ps with
  | nil => simp at hthreshold
  | cons p ps => exact Fin.elim0 p.1

/-- Repeated labels, duplicate faces and the empty simplex all fail the decoder. -/
theorem malformed_faces_rejected :
    decodeFaces [[0, 0]] = none ∧ decodeFaces [[0], [0]] = none ∧
      decodeFaces [[]] = none := by
  decide +kernel

/-- Missing nonempty subfaces and a face order that reverses inclusion fail validity. -/
theorem closure_and_order_failures_rejected :
    decodeFaces [[0, 1]] = none ∧ decodeFaces [[0, 1], [0], [1]] = none := by
  decide +kernel

/-- The fixed malformed wire is never accepted by the matching predicate. -/
theorem fixed_malformed_wire_not_yes : (([[]], 0) : MorseWire) ∉ morseYes := by
  simp [morseYes, decodeFaces]

/-- A reversed edge passed directly to `toWireRaw` produces its malformed-wire fallback. -/
example : toWireRaw 2 [(1, 0)] 0 = ([[]], 0) := by
  decide

end TDA.Persistence.Morse.Optimal.WireParserExamples
