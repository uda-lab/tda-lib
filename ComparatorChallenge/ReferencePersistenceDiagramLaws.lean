import ComparatorChallenge.ReferencePersistenceDiagram
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Image

universe u
namespace TDA.Persistence

def finitePart {α : Type u} [LinearOrder α]
    (s : Multiset (α × WithTop α)) : Multiset (α × α) :=
  s.filterMap fun p => match p.2 with
    | none => none
    | some d => some (p.1, d)

def essentialPart {α : Type u} [LinearOrder α]
    (s : Multiset (α × WithTop α)) : Multiset α :=
  s.filterMap fun p => match p.2 with
    | none => some p.1
    | some _ => none

end TDA.Persistence
