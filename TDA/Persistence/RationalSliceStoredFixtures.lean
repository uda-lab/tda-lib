import TDA.Persistence.RationalSliceStoredKernel

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.Stored

def empty : Presentation := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

def shared : Input :=
  (⟨1, 2, fun _ _ => 0, fun i c =>
    if i = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 1),
    fun _ _ => 1⟩, empty)

def boundary : Input :=
  (⟨1, 1, fun _ _ => 0, fun _ c => if c = 0 then 0 else 2, fun _ _ => 1⟩, empty)

def swapped : Input :=
  (⟨1, 1, fun _ _ => 0, fun _ c => if c = 0 then 2 else 0, fun _ _ => 1⟩, empty)

def twoGenerator : Input :=
  (⟨2, 1, fun _ _ => 0, fun _ _ => 1, fun _ j => if j = 0 then 1 else 0⟩,
    ⟨1, 0, fun _ c => if c = 0 then 0 else 0, Fin.elim0, Fin.elim0⟩)

end TDA.Persistence.RationalSliceMatching.Stored
