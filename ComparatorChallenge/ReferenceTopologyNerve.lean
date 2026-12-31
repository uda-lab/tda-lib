import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import ComparatorChallenge.ReferenceTopologyIndexedCover

set_option autoImplicit false

universe u v

namespace TDA.Topology

open Finset Set

variable {X : Type u} {I : Type v}

def nerve (U : CoverFamily X I) : PreAbstractSimplicialComplex I where
  faces := {s | s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ U i}
  isRelLowerSet_faces := by
    intro s hs
    constructor
    · exact hs.1
    · intro t hts ht
      obtain ⟨x, hx⟩ := hs.2
      exact ⟨ht, x, fun i hi => hx i (hts hi)⟩

theorem mem_nerve_iff (U : CoverFamily X I) (s : Finset I) :
    s ∈ nerve U ↔ s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ U i := Iff.rfl

theorem nerve_mono {U V : CoverFamily X I} (hUV : ∀ i, U i ⊆ V i) :
    nerve U ≤ nerve V := by
  intro s hs
  obtain ⟨hsn, x, hx⟩ := (mem_nerve_iff U s).1 hs
  exact (mem_nerve_iff V s).2 ⟨hsn, x, fun i hi => hUV i (hx i hi)⟩

end TDA.Topology
