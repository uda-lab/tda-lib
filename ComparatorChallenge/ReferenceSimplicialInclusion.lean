import ComparatorChallenge.ReferenceSimplicialChainComplex

set_option autoImplicit false

universe u v

namespace TDA.Simplicial

open CategoryTheory Module

variable {V : Type u} [LinearOrder V]
variable {K L : PreAbstractSimplicialComplex V}

theorem faceIncl_deletedFace (h : K ≤ L) (n : ℕ)
    (s : Face K (n + 1)) (i : Fin (n + 2)) :
    faceIncl h n (deletedFace K n s i) =
      deletedFace L n (faceIncl h (n + 1) s) i := by
  apply Subtype.ext
  rfl

variable (R : Type v) [Ring R]

omit [LinearOrder V] in
theorem chainIncl_single (h : K ≤ L) (n : ℕ)
    (s : Face K n) (a : R) :
    chainIncl R h n (Finsupp.single s a) =
      Finsupp.single (faceIncl h n s) a := by
  simp [chainIncl]

theorem boundary_chainIncl (h : K ≤ L) (n : ℕ) :
    (boundary L R n).comp (chainIncl R h (n + 1)) =
      (chainIncl R h n).comp (boundary K R n) := by
  apply Finsupp.lhom_ext
  intro s a
  change boundary L R n
      (chainIncl R h (n + 1) (Finsupp.single s a)) =
    chainIncl R h n (boundary K R n (Finsupp.single s a))
  rw [chainIncl_single, boundary_single, boundary_single, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [chainIncl_single, faceIncl_deletedFace]

noncomputable def simplicialChainIncl (h : K ≤ L) :
    simplicialChainComplex K R ⟶ simplicialChainComplex L R :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (chainIncl R h n)) (by
    intro n
    apply ModuleCat.hom_ext
    simp only [simplicialChainComplex_d]
    exact boundary_chainIncl R h n)

end TDA.Simplicial
