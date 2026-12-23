import TDA.Persistence.LogScaleDiagram
import TDA.Persistence.SimplicialOrderFree

set_option autoImplicit false

/-!
# The log-scale diagram without a vertex order

`logDgm k f n` is the module diagram of the log-scale module of `f`, the ordered simplicial
homology of the sublevels at `exp t`.  Isomorphic modules on one grid have equal module diagrams
(`moduleDiagram_eq_of_iso`), so the log-scale diagrams for two linear orders on the vertices
agree (`logDgm_congr_linearOrder`).

`logDgmOrderFree k f n` is the log-scale diagram for the vertex order chosen classically (the
well-ordering `WellOrderingRel`).  It takes no order instance and equals `logDgm` for every
supplied order (`logDgmOrderFree_eq`).
-/

namespace TDA.Persistence

open CategoryTheory TDA.Simplicial TDA.Filtration
open TDA.Persistence.FiniteConstructible

universe u

/-- Isomorphic real persistence modules have equal module diagrams on every grid. -/
theorem moduleDiagram_eq_of_iso {k : Type u} [Field k] {m : ℕ} (c : Fin m ↪o ℝ)
    {M N : PModule.{u, 0, u} k ℝ} (e : M ≅ N) (hM : ∀ i, FiniteDimensional k (M.obj (c i)))
    (hN : ∀ i, FiniteDimensional k (N.obj (c i))) :
    moduleDiagram c M hM = moduleDiagram c N hN := by
  unfold moduleDiagram
  congr 1
  exact @rankBarcode_eq_of_iso _ _ _ _ _ hM hN (Functor.isoWhiskerLeft _ e)

section LogScale

variable {V : Type u} {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]

/-- The log-scale diagram does not depend on the linear order of the vertices. -/
theorem logDgm_congr_linearOrder (o₁ o₂ : LinearOrder V) (k : Type u) [Field k]
    (f : FilterFunction K ℝ) (n : ℕ) :
    (letI := o₁; logDgm k f n) = (letI := o₂; logDgm k f n) := by
  let := o₁
  exact moduleDiagram_eq_of_iso (logGrid f)
    (simplicialHomologyPModuleIso_of_linearOrder k o₁ o₂
      (Filtration.reindex expHom f.sublevelFiltration) n) _ _

/-- The log-scale diagram with the vertex order chosen classically (the well-ordering
`WellOrderingRel`).  It takes no order instance; by `logDgmOrderFree_eq` it equals `logDgm` for
every supplied order. -/
noncomputable def logDgmOrderFree (k : Type u) [Field k] (f : FilterFunction K ℝ) (n : ℕ) :
    Diagram ℝ :=
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  logDgm k f n

/-- The order-free log-scale diagram equals the log-scale diagram of every supplied linear order
on the vertices. -/
theorem logDgmOrderFree_eq [o : LinearOrder V] (k : Type u) [Field k] (f : FilterFunction K ℝ)
    (n : ℕ) : logDgmOrderFree k f n = logDgm k f n :=
  logDgm_congr_linearOrder (IsWellOrder.linearOrder WellOrderingRel) o k f n

end LogScale

end TDA.Persistence
