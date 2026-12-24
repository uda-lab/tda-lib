import TDA.Reeb.Complexity.SubdivisionLayers
import TDA.Reeb.GeometricSmoothInterleaving

/-!
# Subdivision of rational Reeb layers

Two separately graded inputs admit a common presentation on their sorted union.
Refining copies the original vertex or arc block at each level and the original arc block
across each gap. The resulting data agree with the height fibers of the geometric refinement.
-/

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

variable {n m k : ℕ}

open Subdivision

section Comparison

variable {g : Grid n} {t : Grid m} (h : Extends g t) (L : Layers n)

private noncomputable def vertexEquiv (j : Fin (m + 1))
    (v : VertexBlock g (t.q j)) :
    Fin (v.width L) ≃ (RGraph.refineData h.real L.data).V j :=
  match v with
  | .old i hi => (RGraph.refineVEquivOld h.real L.data j i hi).symm
  | .inside e he => (RGraph.refineVEquiv h.real L.data j e he).symm
  | .outside hj =>
    letI := RGraph.isEmpty_refine_V h.real L.data j hj
    Equiv.equivOfIsEmpty (Fin 0) _

private noncomputable def arcEquiv (j : Fin m) (a : ArcBlock g t j) :
    Fin (a.width L) ≃ (RGraph.refineData h.real L.data).E j :=
  match a with
  | .inside e he => (RGraph.refineEEquiv h.real L.data j e he).symm
  | .outside hj =>
    letI := RGraph.isEmpty_refine_E h.real L.data j hj
    Equiv.equivOfIsEmpty (Fin 0) _

private theorem left_comm (j : Fin m) (v : VertexBlock g (t.q j.castSucc))
    (a : ArcBlock g t j) (z : Fin (a.width L)) :
    (RGraph.refineData h.real L.data).left j (arcEquiv h L j a z) =
      vertexEquiv h L j.castSucc v (leftToken h L j v a z) := by
  cases a with
  | outside _ => exact z.elim0
  | inside e he =>
    let E := RGraph.refineEEquiv h.real L.data j e he
    let y := E.symm z
    have hy : E y = z := E.apply_symm_apply z
    cases v with
    | old i hi =>
      have hindex := RGraph.old_level_castSucc h.real j e he i hi
      subst i
      apply (RGraph.refineVEquivOld h.real L.data j.castSucc e.castSucc hi).injective
      change RGraph.refineVEquivOld h.real L.data j.castSucc e.castSucc hi
          ((RGraph.refineData h.real L.data).left j y) =
        RGraph.refineVEquivOld h.real L.data j.castSucc e.castSucc hi
          ((RGraph.refineVEquivOld h.real L.data j.castSucc e.castSucc hi).symm (L.left e z))
      exact (RGraph.refine_left_old h.real L.data j e he hi y).trans
        ((congrArg (L.left e) hy).trans
          ((RGraph.refineVEquivOld h.real L.data j.castSucc e.castSucc hi).apply_symm_apply _).symm)
    | inside f hf =>
      have hf' := RGraph.basePt_mem_K_of_castSucc h.real j f hf
      have hindex := g.real.eq_of_mem_K_of_mem_Icc hf' (Set.Ioo_subset_Icc_self he)
      subst f
      apply (RGraph.refineVEquiv h.real L.data j.castSucc e hf).injective
      change RGraph.refineVEquiv h.real L.data j.castSucc e hf
          ((RGraph.refineData h.real L.data).left j y) =
        RGraph.refineVEquiv h.real L.data j.castSucc e hf
          ((RGraph.refineVEquiv h.real L.data j.castSucc e hf).symm z)
      exact (RGraph.refine_left_eq h.real L.data j e hf y).trans
        (hy.trans ((RGraph.refineVEquiv h.real L.data j.castSucc e hf).apply_symm_apply z).symm)
    | outside hx => exact (leftToken h L j (.outside hx) (.inside e he) z).elim0

private theorem right_comm (j : Fin m) (v : VertexBlock g (t.q j.succ))
    (a : ArcBlock g t j) (z : Fin (a.width L)) :
    (RGraph.refineData h.real L.data).right j (arcEquiv h L j a z) =
      vertexEquiv h L j.succ v (rightToken h L j v a z) := by
  cases a with
  | outside _ => exact z.elim0
  | inside e he =>
    let E := RGraph.refineEEquiv h.real L.data j e he
    let y := E.symm z
    have hy : E y = z := E.apply_symm_apply z
    cases v with
    | old i hi =>
      have hindex := RGraph.old_level_succ h.real j e he i hi
      subst i
      apply (RGraph.refineVEquivOld h.real L.data j.succ e.succ hi).injective
      change RGraph.refineVEquivOld h.real L.data j.succ e.succ hi
          ((RGraph.refineData h.real L.data).right j y) =
        RGraph.refineVEquivOld h.real L.data j.succ e.succ hi
          ((RGraph.refineVEquivOld h.real L.data j.succ e.succ hi).symm (L.right e z))
      exact (RGraph.refine_right_old h.real L.data j e he hi y).trans
        ((congrArg (L.right e) hy).trans
          ((RGraph.refineVEquivOld h.real L.data j.succ e.succ hi).apply_symm_apply _).symm)
    | inside f hf =>
      have hf' := RGraph.basePt_mem_K_of_succ h.real j f hf
      have hindex := g.real.eq_of_mem_K_of_mem_Icc hf' (Set.Ioo_subset_Icc_self he)
      subst f
      apply (RGraph.refineVEquiv h.real L.data j.succ e hf).injective
      change RGraph.refineVEquiv h.real L.data j.succ e hf
          ((RGraph.refineData h.real L.data).right j y) =
        RGraph.refineVEquiv h.real L.data j.succ e hf
          ((RGraph.refineVEquiv h.real L.data j.succ e hf).symm z)
      exact (RGraph.refine_right_eq h.real L.data j e hf y).trans
        (hy.trans ((RGraph.refineVEquiv h.real L.data j.succ e hf).apply_symm_apply z).symm)
    | outside hx => exact (rightToken h L j (.outside hx) (.inside e he) z).elim0

/-- The computed layer data are isomorphic to the finite data of geometric refinement. -/
noncomputable def splitDataIso :
    (splitLayers g t h L).data ≅ RGraph.refineData h.real L.data := by
  let f : (splitLayers g t h L).data.Hom (RGraph.refineData h.real L.data) :=
    { v := fun j => vertexEquiv h L j (vertexBlock g (t.q j))
      e := fun j => arcEquiv h L j (arcBlock g t h j)
      left_comm := fun j => left_comm h L j (vertexBlock g (t.q j.castSucc)) (arcBlock g t h j)
      right_comm := fun j => right_comm h L j (vertexBlock g (t.q j.succ)) (arcBlock g t h j) }
  have hv (j) : Function.Bijective (f.v j) := (vertexEquiv h L j _).bijective
  have he (j) : Function.Bijective (f.e j) := (arcEquiv h L j _).bijective
  exact
    { hom := f
      inv := f.inv hv he
      hom_inv_id := f.comp_inv hv he
      inv_hom_id := f.inv_comp hv he }

/-- Subdivision preserves the realization up to isomorphism in the real slice. -/
noncomputable def splitIso :
    RGraph.toOver t.real (splitLayers g t h L).data ≅ RGraph.toOver g.real L.data :=
  ((RGraph.realizationFunctor t.real).mapIso (splitDataIso h L)).trans
    (RGraph.refineIso h.real L.data)

end Comparison

section Transport

variable {g : Grid n} {t : Grid m} {u : Grid k}

/-- Isomorphism of subdivisions over a common grid is equivalent to slice isomorphism of the
original realizations. -/
theorem splitIsoYes_iff (hg : Extends g u) (ht : Extends t u) (L : Layers n) (M : Layers m) :
    IsoYes u (splitLayers g u hg L) (splitLayers t u ht M) ↔
      Nonempty (RGraph.toOver g.real L.data ≅ RGraph.toOver t.real M.data) := by
  constructor
  · rintro ⟨i⟩
    exact ⟨(splitIso hg L).symm.trans (i.trans (splitIso ht M))⟩
  · rintro ⟨i⟩
    exact ⟨(splitIso hg L).trans (i.trans (splitIso ht M).symm)⟩

/-- An interleaving of subdivisions over a common grid is equivalent to an interleaving of
the original component cosheaves at the same radius. -/
theorem splitReebAt_iff (hg : Extends g u) (ht : Extends t u) (L : Layers n) (M : Layers m)
    (ε : ℝ≥0) :
    ReebAt u (splitLayers g u hg L) (splitLayers t u ht M) ε ↔
      Nonempty (Interleaving ε (L.data.toCosheaf g.real) (M.data.toCosheaf t.real)) := by
  let iL := intervalComponentsOver.mapIso (splitIso hg L)
  let iM := intervalComponentsOver.mapIso (splitIso ht M)
  constructor
  · rintro ⟨j⟩
    exact ⟨(j.isoLeft iL).isoRight iM⟩
  · rintro ⟨j⟩
    exact ⟨(j.isoLeft iL.symm).isoRight iM.symm⟩

end Transport

end TDA.Reeb.Complexity
