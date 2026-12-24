import TDA.Persistence.LogScaleDiagram
import TDA.Persistence.SimplicialOrderFree
import TDA.Persistence.UniverseDescentStability

set_option autoImplicit false

/-!
# The log-scale diagram without a vertex order

`logDgm k f n` is the module diagram of the log-scale module of `f`, the ordered simplicial
homology of the sublevels at `exp t`.  Isomorphic modules on one grid have equal module diagrams
(`moduleDiagram_eq_of_iso`), so the log-scale diagrams for two linear orders on the vertices
agree (`logDgm_congr_linearOrder`).

`logDgmOrderFree k f n` is the module diagram of the descent (`PModule.descend`) of the
log-scale module for the vertex order chosen classically (the well-ordering `WellOrderingRel`).
It takes no order instance, the field may lie in any universe, and for a field in the universe
of the vertices it equals `logDgm` for every supplied order (`logDgmOrderFree_eq`).
-/

namespace TDA.Persistence

open CategoryTheory TDA.Simplicial TDA.Filtration
open TDA.Persistence.FiniteConstructible

universe u v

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

/-- Over a field in any universe, every fiber of the log-scale module of a filter on a finite
complex is finite-dimensional. -/
theorem finiteDimensional_logModule_obj [LinearOrder V] (k : Type v) [Field k] (n : ℕ)
    (f : FilterFunction K ℝ) (t : ℝ) : FiniteDimensional k ((logModule k f n).obj t) := by
  change FiniteDimensional k (simplicialHomology (f.sublevel (Real.exp t)) k n)
  let _ : Finite (Face K n) := faceFiniteOfTotalFinite K n
  let _ : Finite (Face (f.sublevel (Real.exp t)) n) :=
    Finite.of_injective (faceIncl (f.sublevel_le _) n) (by
      intro a b hab
      exact Subtype.ext (congrArg (fun s : Face K n => s.1) hab))
  infer_instance

/-- The log-scale diagram without a vertex order, over a field `k` in any universe: the module
diagram, on the positive-log grid, of the descent (`PModule.descend`) of the log-scale module for
the vertex order chosen classically (the well-ordering `WellOrderingRel`).  It takes no order
instance; for a field in the universe of the vertices it equals `logDgm` for every supplied order
(`logDgmOrderFree_eq`). -/
noncomputable def logDgmOrderFree (k : Type v) [Field k] (f : FilterFunction K ℝ) (n : ℕ) :
    Diagram ℝ :=
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  letI : ∀ t, FiniteDimensional k ((logModule k f n).obj t) :=
    finiteDimensional_logModule_obj k n f
  moduleDiagram (logGrid f) (PModule.descend (logModule k f n)) (fun _ => inferInstance)

private theorem logDgmOrderFree_eq_wellOrder (k : Type u) [Field k] (f : FilterFunction K ℝ)
    (n : ℕ) :
    logDgmOrderFree k f n =
      (letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel; logDgm k f n) := by
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let : ∀ t, FiniteDimensional k ((logModule k f n).obj t) :=
    finiteDimensional_logModule_obj k n f
  exact moduleDiagram_descend (logGrid f) (logModule k f n) _

/-- For a field in the universe of the vertices, the order-free log-scale diagram equals the
log-scale diagram of every supplied linear order on the vertices. -/
theorem logDgmOrderFree_eq [o : LinearOrder V] (k : Type u) [Field k] (f : FilterFunction K ℝ)
    (n : ℕ) : logDgmOrderFree k f n = logDgm k f n :=
  (logDgmOrderFree_eq_wellOrder k f n).trans
    (logDgm_congr_linearOrder (IsWellOrder.linearOrder WellOrderingRel) o k f n)

end LogScale

end TDA.Persistence
