import TDA.Persistence.UniverseDescentInterleaving
import TDA.Persistence.UniverseDescentBarcode
import TDA.Persistence.ConstructibleIsometry

/-!
# Algebraic stability across carrier universes

For finite-constructible, pointwise finite-dimensional real modules `M` and `N` over a field
`k : Type u` with carriers in any universe, the module diagrams of the descents
`PModule.descend M` and `PModule.descend N` satisfy the algebraic stability bound for every
interleaving of `M` and `N` (`bottleneck_le_of_interleaving_descend`), and their bottleneck
distance is the real interleaving distance of `M` and `N` (`bottleneck_eq_distance_descend`).
For a module already in the field's universe the descent has the module diagram of the module
itself (`moduleDiagram_descend`).
-/

set_option autoImplicit false

universe u w

namespace TDA.Persistence.FiniteConstructible

open CategoryTheory
open scoped NNReal ENNReal

variable {k : Type u} [Field k]

/-- For a module with carriers in the field's universe, the descent has the module diagram of
the module, on every grid. -/
theorem moduleDiagram_descend {n : ℕ} (c : Fin n ↪o ℝ) (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] (hfd : ∀ i, FiniteDimensional k (M.obj (c i))) :
    moduleDiagram c (PModule.descend M) (fun _ => inferInstance) = moduleDiagram c M hfd := by
  let : ∀ i, FiniteDimensional k ((reindex c.toOrderHom M).obj i) := hfd
  let : ∀ i, FiniteDimensional k ((reindex c.toOrderHom (PModule.descend M)).obj i) :=
    fun i => PModule.finiteDimensional_descend_obj M (c i)
  have h : rankBarcode (reindex c.toOrderHom (PModule.descend M)) =
      rankBarcode (reindex c.toOrderHom M) := by
    apply (rankBarcode_eq_iff _ _).mpr
    intro i j hij
    exact PModule.finrank_range_structureMapLinear_descend M (c.monotone hij)
  unfold moduleDiagram
  rw [h]

variable {n m : ℕ} {c : Fin n ↪o ℝ} {d : Fin m ↪o ℝ} {M N : PModule.{u,0,w} k ℝ}
variable [∀ t, FiniteDimensional k (M.obj t)] [∀ t, FiniteDimensional k (N.obj t)]

/-- **Algebraic stability across carrier universes.** Every interleaving of two
finite-constructible, pointwise finite-dimensional modules with carriers in any universe bounds
the bottleneck distance of the module diagrams of their descents. -/
theorem bottleneck_le_of_interleaving_descend (hM : IsConstructible c M)
    (hN : IsConstructible d N) {ε : ℝ≥0} (i : RealInterleaving ε M N) :
    bottleneck (moduleDiagram c (PModule.descend M) (fun _ => inferInstance))
      (moduleDiagram d (PModule.descend N) (fun _ => inferInstance)) ≤ (ε : ℝ≥0∞) :=
  bottleneck_le_of_interleaving hM.descend hN.descend _ _ i.descend

/-- **Isometry across carrier universes.** For two finite-constructible, pointwise
finite-dimensional modules with carriers in any universe, the bottleneck distance of the module
diagrams of their descents is the real interleaving distance of the modules. -/
theorem bottleneck_eq_distance_descend (hM : IsConstructible c M) (hN : IsConstructible d N) :
    bottleneck (moduleDiagram c (PModule.descend M) (fun _ => inferInstance))
      (moduleDiagram d (PModule.descend N) (fun _ => inferInstance)) =
      realInterleavingDistance M N := by
  rw [← realInterleavingDistance_descend]
  exact bottleneck_eq_distance hM.descend hN.descend _ _

end TDA.Persistence.FiniteConstructible
