import ComparatorChallenge.ReferenceSimplicialBridge
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false

universe u v

open scoped BigOperators

namespace TDA.Simplicial

variable {V : Type u}

section OrderedBoundary

variable [LinearOrder V] (K : PreAbstractSimplicialComplex V)

def deletedFace (n : ℕ) (s : Face K (n + 1)) (i : Fin (n + 2)) : Face K n := by
  have hv : s.1.orderEmbOfFin s.2.2 i ∈ s.1 :=
    Finset.orderEmbOfFin_mem s.1 s.2.2 i
  have hcard : (s.1.erase (s.1.orderEmbOfFin s.2.2 i)).card = n + 1 := by
    rw [Finset.card_erase_of_mem hv, s.2.2]
    omega
  have hnonempty : (s.1.erase (s.1.orderEmbOfFin s.2.2 i)).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; omega)
  have hmem : s.1.erase (s.1.orderEmbOfFin s.2.2 i) ∈ K :=
    (K.isRelLowerSet_faces s.2.1).2 (Finset.erase_subset _ _) hnonempty
  exact ⟨s.1.erase (s.1.orderEmbOfFin s.2.2 i), hmem, hcard⟩

theorem enumerationAfterDeletion (n : ℕ) (s : Face K (n + 1)) (i : Fin (n + 2))
    (hc : (s.1.erase (s.1.orderEmbOfFin s.2.2 i)).card = n + 1)
    (j : Fin (n + 1)) :
    (s.1.erase (s.1.orderEmbOfFin s.2.2 i)).orderEmbOfFin hc j =
      s.1.orderEmbOfFin s.2.2 (i.succAbove j) := by
  let t := s.1.erase (s.1.orderEmbOfFin s.2.2 i)
  have hmem : ∀ j : Fin (n + 1),
      s.1.orderEmbOfFin s.2.2 (i.succAbove j) ∈ t := by
    intro j
    refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem s.1 s.2.2 (i.succAbove j)⟩
    intro heq
    apply Fin.succAbove_ne i j
    exact (s.1.orderEmbOfFin s.2.2).injective heq
  have hmono : StrictMono (fun j : Fin (n + 1) =>
      s.1.orderEmbOfFin s.2.2 (i.succAbove j)) :=
    (s.1.orderEmbOfFin s.2.2).strictMono.comp (Fin.strictMono_succAbove i)
  have hunique : (fun j : Fin (n + 1) =>
      s.1.orderEmbOfFin s.2.2 (i.succAbove j)) = t.orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc hmem hmono
  simpa only [t] using (congrFun hunique j).symm

variable (R : Type v) [Ring R]

noncomputable def boundary (n : ℕ) :
    Chain K R (n + 1) →ₗ[R] Chain K R n :=
  Finsupp.linearCombination R (fun s : Face K (n + 1) =>
    ∑ i : Fin (n + 2),
      Finsupp.single (deletedFace K n s i) ((-1 : R) ^ (i : ℕ)))

theorem boundary_single (n : ℕ) (s : Face K (n + 1)) (a : R) :
    boundary K R n (Finsupp.single s a) =
      a • (∑ i : Fin (n + 2),
        Finsupp.single (deletedFace K n s i) ((-1 : R) ^ (i : ℕ))) := by
  simp [boundary]

end OrderedBoundary

end TDA.Simplicial
