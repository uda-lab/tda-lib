import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Singular homology of contractible and empty spaces

Let `C` be a preadditive category with homology and coproducts, `R` an object of `C`, and write
`Hₙ(Y; R)` for `((singularHomologyFunctor C n).obj R).obj Y`, the singular homology of a space `Y`
with coefficients in `R`.

* A homotopy equivalence `e : X ≃ₕ Y` induces an isomorphism `Hₙ(X; R) ≅ Hₙ(Y; R)` in every
  degree (`isIso_singularHomologyFunctor_map_of_homotopyEquiv`,
  `singularHomologyIsoOfHomotopyEquiv`); over a ring `k`, the two homology modules have the same
  rank (`finrank_singularHomology_eq_of_homotopyEquiv`).
* For path-connected `Y`, mathlib gives an isomorphism via the augmentation `H₀(Y; R) ⟶ R`.
  For a division ring `k` in the universe of `Y`, `H₀(Y; k)` has dimension `1`
  (`finrank_singularHomology_zero_of_pathConnectedSpace`).
* For contractible `Y`, `Hₙ(Y; R) = 0` when `n ≠ 0`
  (`isZero_singularHomology_of_contractibleSpace`). Over a division ring `k` in the universe of
  `Y`, `H₀(Y; k)` has dimension `1` (`finrank_singularHomology_zero_of_contractibleSpace`), and
  every `Hₙ(Y; k)` is finite-dimensional
  (`finiteDimensional_singularHomology_of_contractibleSpace`).
* The empty space has `Hₙ(Y; R) = 0` in every degree (`isZero_singularHomology_of_isEmpty`).
-/

namespace TDA.Topology

open CategoryTheory Limits AlgebraicTopology

universe w v u

section General

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- A homotopy equivalence induces an isomorphism on singular homology in every degree, for
coefficients in any object `R` of a preadditive category with homology and coproducts. -/
theorem isIso_singularHomologyFunctor_map_of_homotopyEquiv (n : ℕ) {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    IsIso (((singularHomologyFunctor C n).obj R).map (TopCat.ofHom e.toFun)) := by
  let H := (singularHomologyFunctor C n).obj R
  let i : TopCat.of.{w} X ⟶ TopCat.of.{w} Y := TopCat.ofHom e.toFun
  let r : TopCat.of.{w} Y ⟶ TopCat.of.{w} X := TopCat.ofHom e.invFun
  have hleft : H.map (i ≫ r) = H.map (𝟙 _) := by
    obtain ⟨h⟩ := e.left_inv
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h R n
  have hright : H.map (r ≫ i) = H.map (𝟙 _) := by
    obtain ⟨h⟩ := e.right_inv
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h R n
  refine ⟨⟨H.map r, ?_, ?_⟩⟩
  · rw [← H.map_comp, hleft, H.map_id]
  · rw [← H.map_comp, hright, H.map_id]

/-- The isomorphism `Hₙ(X; R) ≅ Hₙ(Y; R)` induced by a homotopy equivalence `e : X ≃ₕ Y`. -/
noncomputable def singularHomologyIsoOfHomotopyEquiv (n : ℕ) {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    ((singularHomologyFunctor C n).obj R).obj (TopCat.of X) ≅
      ((singularHomologyFunctor C n).obj R).obj (TopCat.of Y) :=
  have := isIso_singularHomologyFunctor_map_of_homotopyEquiv R n e
  asIso (((singularHomologyFunctor C n).obj R).map (TopCat.ofHom e.toFun))

@[simp]
theorem singularHomologyIsoOfHomotopyEquiv_hom (n : ℕ) {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    (singularHomologyIsoOfHomotopyEquiv R n e).hom =
      ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom e.toFun) :=
  rfl

/-- A contractible space has no singular homology in degrees `n ≠ 0`. -/
theorem isZero_singularHomology_of_contractibleSpace (Y : TopCat.{w}) [ContractibleSpace Y]
    {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor C n).obj R).obj Y) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv Y PUnit.{w + 1}
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R
    (TopCat.of PUnit.{w + 1}) hn).of_iso (singularHomologyIsoOfHomotopyEquiv R n e)

/-- The empty space has no singular homology in any degree. -/
theorem isZero_singularHomology_of_isEmpty (Y : TopCat.{w}) [IsEmpty Y] (n : ℕ) :
    IsZero (((singularHomologyFunctor C n).obj R).obj Y) := by
  have : TotallyDisconnectedSpace Y := ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  rcases eq_or_ne n 0 with rfl | hn
  · refine IsZero.of_iso ?_ (singularHomologyFunctorZeroOfTotallyDisconnectedSpace C R Y)
    exact (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun y => isEmptyElim y)
  · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R Y hn

end General

section Module

variable {k : Type u} [Ring k] (M : ModuleCat.{u} k)

/-- Homotopy equivalent spaces have singular homology modules of the same rank in every
degree. -/
theorem finrank_singularHomology_eq_of_homotopyEquiv (n : ℕ) {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of X)) =
      Module.finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of Y)) :=
  (singularHomologyIsoOfHomotopyEquiv M n e).toLinearEquiv.finrank_eq

end Module

/-- Over a division ring `k`, the singular homology of a path-connected space with coefficients
in `k` has dimension `1` in degree `0`. -/
theorem finrank_singularHomology_zero_of_pathConnectedSpace (k : Type u) [DivisionRing k]
    (Y : TopCat.{u}) [PathConnectedSpace Y] :
    Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)).obj Y) = 1 :=
  (asIso (Y.singularHomology₀ε (ModuleCat.of k k))).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self k)

/-- Over a division ring `k`, the singular homology of a contractible space with coefficients
in `k` has dimension `1` in degree `0`. -/
theorem finrank_singularHomology_zero_of_contractibleSpace (k : Type u) [DivisionRing k]
    (Y : TopCat.{u}) [ContractibleSpace Y] :
    Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)).obj Y) = 1 :=
  finrank_singularHomology_zero_of_pathConnectedSpace k Y

/-- Over a division ring `k`, the singular homology of a contractible space with coefficients in
`k` is finite-dimensional in every degree. -/
theorem finiteDimensional_singularHomology_of_contractibleSpace (k : Type u) [DivisionRing k]
    (Y : TopCat.{u}) [ContractibleSpace Y] (n : ℕ) :
    FiniteDimensional k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj Y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Module.finite_of_finrank_eq_succ (finrank_singularHomology_zero_of_contractibleSpace k Y)
  · have := (ModuleCat.isZero_iff_subsingleton).1
      (isZero_singularHomology_of_contractibleSpace (ModuleCat.of k k) Y hn)
    infer_instance

end TDA.Topology
