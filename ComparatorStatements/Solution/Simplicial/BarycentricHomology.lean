import TDA.Simplicial.BarycentricHomology

universe u v

namespace ComparatorStatement.TDA.Simplicial

open _root_.TDA.Simplicial
open CategoryTheory Module
open scoped BigOperators

variable {V : Type u} [LinearOrder V] [Fintype V]
variable {K L : PreAbstractSimplicialComplex V}
variable [LinearOrder (Finset V)]
variable (R : Type v) [Ring R]

theorem barycentricHomologyIso_naturality [Nonempty V] (h : K ≤ L) (n : ℕ) :
    simplicialHomologyIncl R
        (TDA.Filtration.SubdivisionRips.subdivision_mono h
          (show (0 : ℝ) ≤ 0 by rfl)) n ≫ (barycentricHomologyIso R L n).hom =
      (barycentricHomologyIso R K n).hom ≫ simplicialHomologyIncl R h n := by
  exact _root_.TDA.Simplicial.barycentricHomologyIso_naturality R h n

end ComparatorStatement.TDA.Simplicial
