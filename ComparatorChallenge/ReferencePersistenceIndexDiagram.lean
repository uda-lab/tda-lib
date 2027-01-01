import ComparatorChallenge.ReferencePersistenceDiagram
import ComparatorChallenge.ReferencePersistenceFiniteBarcode

universe u
namespace TDA.Persistence

variable {α : Type u} [LinearOrder α] {N : ℕ}

def indexPoint (v : Fin N → α) (I : FiniteInterval N) : α × WithTop α :=
  (v ⟨I.birth, lt_of_lt_of_le I.birth_lt_death I.death_le_size⟩,
   if hd : I.death < N then
     (v ⟨I.death, hd⟩ : WithTop α)
   else
     (⊤ : WithTop α))

theorem indexPoint_positive (v : Fin N → α) (hv : StrictMono v)
    (I : FiniteInterval N) :
    ((indexPoint v I).1 : WithTop α) < (indexPoint v I).2 := by
  dsimp [indexPoint]
  split_ifs with hd
  · exact WithTop.coe_lt_coe.mpr (hv (show
      (⟨I.birth, lt_of_lt_of_le I.birth_lt_death I.death_le_size⟩ : Fin N) <
        ⟨I.death, hd⟩ from I.birth_lt_death))
  · exact WithTop.coe_lt_top _

def ofIndexBars (v : Fin N → α) (hv : StrictMono v)
    (B : Multiset (FiniteInterval N)) : Diagram α where
  points := B.map (indexPoint v)
  offDiagonal := by
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨I, _, rfl⟩
    exact ne_of_lt (indexPoint_positive v hv I)

end TDA.Persistence
