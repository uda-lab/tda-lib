import TDA.Persistence.Morse.Optimal.Threshold
import TDA.Persistence.Morse.Optimal.WireCore
import TDA.Persistence.Morse.Optimal.WireCounts
import TDA.Persistence.Morse.Optimal.WireRaw
import TDAFrontier.Persistence.Morse.Optimal.Hardness
import TDAFrontier.Persistence.Morse.Optimal.HardnessReduction

/-!
# Example: a client graph through the certified vertex-cover reduction

The path on four vertices, once as a local graph and once as a source instance with declared
vertices `10, 20, 30, 40`. The reduction sends the source instance to the wire `toWire` of the
local graph; the wire is accepted at budget `2` and rejected at budget `1`. The source encoding
lists every declared vertex, so the certificate for `reduceVC` bounds both the running time and
the length of the emitted wire by polynomials in the encoded source length.
-/

set_option autoImplicit false

namespace TDA.Persistence.Morse.Optimal.HardnessClientExamples

open Cslib.Complexity Turing.MultiTapeTM

/-- The path `0 - 1 - 2 - 3` as a local graph. -/
private def path : Optimal.Graph where
  n := 4
  edges := [(0, 1), (1, 2), (2, 3)]
  lt := by decide
  unique := by decide

/-- The same path with declared vertices `10, 20, 30, 40`. -/
private def source (k : ℕ) : VertexCoverInstance :=
  ⟨⟨[10, 20, 30, 40], [(10, 20), (20, 30), (30, 40)]⟩, k⟩

/-- Within the budget guard the reduction emits the wire of the local path. -/
private theorem reduceVC_source (k : ℕ) (hk : k ≤ 4) : reduceVC (source k) = toWire path k := by
  have hcard : (source k).graph.vertices.toFinset.card = 4 := by
    change ([10, 20, 30, 40] : List ℕ).toFinset.card = 4
    decide
  rw [reduceVC, ite_eq_left (hcard ▸ hk), ← toWireRaw_eq_toWire]
  have hn : (source k).graph.distinctVertices.length = 4 := by
    rw [Cslib.Complexity.Graph.length_distinctVertices, hcard]
  have he : denseEdges (source k).graph = [(0, 1), (1, 2), (2, 3)] := by
    change denseEdges ⟨[10, 20, 30, 40], [(10, 20), (20, 30), (30, 40)]⟩ = _
    decide
  rw [hn, he]
  rfl

/-- The two inner vertices cover the path. -/
private theorem path_cover : covers path ({1, 2} : Finset (Fin 4)) := by
  change ∀ e ∈ ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)),
    e.1 ∈ ({1, 2} : Finset (Fin 4)) ∨ e.2 ∈ ({1, 2} : Finset (Fin 4))
  decide

/-- The wire has `73 * 4 + 433 * 3 + 11` face records. -/
example : (toWire path 2).1.length = 1602 := toWire_record_count path 2

example : toWire path 2 ∈ morseYes :=
  (toWire_iff path 2).mpr ⟨_, path_cover, by decide⟩

example : toWire path 1 ∉ morseYes := by
  rw [toWire_iff]
  unfold covers
  decide

/-- The two source instances are decided by the emitted wires. -/
example : source 2 ∈ VertexCover ∧ source 1 ∉ VertexCover := by
  rw [reduceVC_iff, reduceVC_iff, reduceVC_source 2 (by decide), reduceVC_source 1 (by decide),
    toWire_iff, toWire_iff]
  exact ⟨⟨_, path_cover, by decide⟩, by unfold covers; decide⟩

/-- The map emitting these wires runs in polynomial time and its output length is polynomially
bounded, both in the encoded source length. -/
example :
    ComputableInPolyTime reduceVC encVertexCoverInstance encMorse ∧
      ∃ P : Polynomial ℕ, ∀ x : VertexCoverInstance,
        (encMorse (reduceVC x)).length ≤ P.eval (encVertexCoverInstance x).length :=
  ⟨reduceVC_poly, reduceVC_length_le⟩

/-- Hardness passes from the wire threshold to every language it reduces to. -/
example {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (h : PolyTimeReducible encMorse enc morseYes L) : NPHard enc L :=
  morse_hard.trans h

end TDA.Persistence.Morse.Optimal.HardnessClientExamples
