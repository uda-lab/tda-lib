import ComparatorChallenge.ReferencePersistenceBasic

universe u v w x

namespace TDA.Persistence

open CategoryTheory

variable {R : Type u} [Ring R] {P : Type v} [Preorder P]

def reindex {Q : Type x} [Preorder Q] (u : Q →o P) (M : PModule.{u,v,w} R P) :
    PModule.{u,x,w} R Q :=
  u.toFunctor ⋙ M

def reindexNatTrans {Q : Type x} [Preorder Q] (u : Q →o P)
    {M N : PModule.{u,v,w} R P} (α : M ⟶ N) : reindex u M ⟶ reindex u N :=
  Functor.whiskerLeft u.toFunctor α

end TDA.Persistence
