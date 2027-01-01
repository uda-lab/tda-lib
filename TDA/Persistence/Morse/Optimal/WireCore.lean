import TDA.Persistence.Morse.Optimal.Checker
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

open TDA.Persistence.Reduction.FiniteInput

namespace TDA.Persistence.Morse.Optimal

/-- A wire lists finite faces by natural-number labels, followed by a pair-count threshold. -/
abbrev MorseWire := List (List ℕ) × ℕ

/-- Decode strictly increasing nonempty faces of size at most three as constant-grade input. -/
def decodeFaces (faces : List (List ℕ)) : Option Input :=
  if ∀ face ∈ faces, face.SortedLT then
    if ∀ face ∈ faces, 1 ≤ face.length ∧ face.length ≤ 3 then
      let xs : Input := faces.map fun face => (face.toFinset, (0 : ℤ))
      if Valid xs then some xs else none
    else none
  else none

/-- Serialize the constant-grade rooted input in cardinality order, with the full threshold. -/
def toWire (G : Graph) (k : ℕ) : MorseWire :=
  ((input G).map fun p => p.1.sort, capacity G - k)

/-- Wires accepted by a finite-input matching with at least the wire's pair threshold. -/
def morseYes : Set MorseWire := {w | ∃ xs,
  decodeFaces w.1 = some xs ∧
    ∃ ps : TDA.Persistence.Morse.MatchingInput.Pairs xs, w.2 ≤ ps.length ∧
      ∃ rank : Fin xs.length → ℕ,
        TDA.Persistence.Morse.MatchingInput.check xs ps rank = true}

/-- Decoding the sorted faces of a graph wire recovers the ordered constant-grade input
`input G`. -/
theorem decodeFaces_toWire (G : Graph) (k : ℕ) :
    decodeFaces (toWire G k).1 = some (input G) := by
  have hSorted : ∀ face ∈ (toWire G k).1, face.SortedLT := by
    intro face hface
    rcases List.mem_map.mp hface with ⟨p, _, rfl⟩
    exact Finset.sortedLT_sort p.1
  have hSize : ∀ face ∈ (toWire G k).1,
      1 ≤ face.length ∧ face.length ≤ 3 := by
    intro face hface
    rcases List.mem_map.mp hface with ⟨p, hp, rfl⟩
    rcases List.mem_iff_get.mp hp with ⟨i, rfl⟩
    simpa using input_face_card_bounds G i
  have hdecoded :
      ((toWire G k).1.map fun face => (face.toFinset, (0 : ℤ))) = input G := by
    simp [toWire, input, List.map_map, Finset.sort_toFinset]
  have hvalid : Valid ((toWire G k).1.map fun face => (face.toFinset, (0 : ℤ))) := by
    rw [hdecoded]
    exact input_valid G
  unfold decodeFaces
  rw [ite_eq_left hSorted, ite_eq_left hSize, ite_eq_left hvalid]
  simp [hdecoded]

/-- The listed faces are the sorted faces of the finite input `input G`, in its original order. -/
theorem toWire_faces (G : Graph) (k : ℕ) :
    (toWire G k).1 = (input G).map (fun p => p.1.sort) := rfl

/-- The wire threshold is the full natural subtraction, including for `k > capacity G`. -/
theorem toWire_threshold (G : Graph) (k : ℕ) :
    (toWire G k).2 = capacity G - k := rfl

/-- The graph wire is accepted exactly when the graph has a vertex cover of size at most `k`. -/
theorem toWire_iff (G : Graph) (k : ℕ) :
    toWire G k ∈ morseYes ↔
      ∃ S : Finset (Fin G.n), covers G S ∧ S.card ≤ k := by
  change (∃ xs, decodeFaces (toWire G k).1 = some xs ∧
    ∃ ps : TDA.Persistence.Morse.MatchingInput.Pairs xs, (toWire G k).2 ≤ ps.length ∧
      ∃ rank : Fin xs.length → ℕ,
        TDA.Persistence.Morse.MatchingInput.check xs ps rank = true) ↔ _
  rw [decodeFaces_toWire]
  constructor
  · rintro ⟨xs, hxs, ps, hthreshold, rank, hcheck⟩
    have hinput : input G = xs := Option.some.inj hxs
    subst xs
    change capacity G - k ≤ ps.length at hthreshold
    exact (cover_iff_reaches G k).mpr
      ((reaches_iff_checked G (capacity G - k)).mpr ⟨ps, hthreshold, rank, hcheck⟩)
  · intro hcover
    rcases (reaches_iff_checked G (capacity G - k)).mp
        ((cover_iff_reaches G k).mp hcover) with ⟨ps, hthreshold, rank, hcheck⟩
    exact ⟨input G, rfl, ps, hthreshold, rank, hcheck⟩

end TDA.Persistence.Morse.Optimal
