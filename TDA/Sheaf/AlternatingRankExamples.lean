import TDA.Sheaf.AlternatingRank
import TDA.Sheaf.RealStratification
import TDA.Sheaf.AlternatingDecomposition

/-!
# Small limit-to-colimit ranks checked by kernel reduction
-/

set_option autoImplicit false

namespace TDA.Sheaf.AlternatingDiagram.PathData.Examples

open CategoryTheory TDA.Persistence

private def constantLine {n : ℕ} (o : Fin n → Bool) : PathData o where
  dim _ := 1
  mat _ := 1

example : (constantLine (fun _ : Fin 1 => true)).rank 0 1 (by decide) = 1 := by
  decide +kernel

example : (constantLine (fun _ : Fin 1 => false)).rank 0 1 (by decide) = 1 := by
  decide +kernel

private def spanLine := constantLine (RealStratification.orient 1)

example : spanLine.rank 0 2 (by decide) = 1 := by decide +kernel

example : spanLine.rankAt ⟨1, 3, by decide, by decide⟩ 2 (by decide) = 1 := by
  decide +kernel

private def zeroTarget : PathData (fun _ : Fin 1 => true) where
  dim i := if i = 0 then 1 else 0
  mat _ := 0

example : zeroTarget.rank 0 1 (by decide) = 0 := by decide +kernel

example : zeroTarget.rank 1 1 (by decide) = 0 := by decide +kernel

private def projection : PathData (fun _ : Fin 1 => true) where
  dim _ := 2
  mat _ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private theorem singleton_rank : projection.rank 1 1 (by decide) = 2 := by decide +kernel

example : projection.rank 1 1 (by decide) = (barcode projection.model).countP
    (fun J => J.alive 1) := by
  rw [singleton_rank, ← finrank_obj_eq_countP_barcode]
  change 2 = Module.finrank (ZMod 2) (Fin 2 → ZMod 2)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem projection_rank : projection.rank 0 1 (by decide) = 1 := by decide +kernel

private theorem comparison_rank (v : Point (n := 1) 0 1) :
    Module.finrank (ZMod 2) (LinearMap.range
      ((projection.cone 0 1).π.app (node _ v) ≫
        (projection.cocone 0 1).ι.app (node _ v)).hom) = 1 := by
  rw [projection.rank_correct 0 1 (by decide) (projection.isLimit 0 1)
    (projection.isColimit 0 1) v, projection_rank]

private def lastVertex : Point (n := 1) 0 1 := ⟨1, by decide⟩

private noncomputable def comparison :=
  ((projection.cone 0 1).π.app (node _ lastVertex) ≫
    (projection.cocone 0 1).ι.app (node _ lastVertex)).hom

private def lost : LinearMap.ker (projection.delta 0 1) :=
  ⟨fun v k => if v.val = 0 ∧ k.val = 1 then 1 else 0, by
    rw [LinearMap.mem_ker]
    decide +kernel⟩

example : comparison ≠ 0 ∧ ¬ Function.Injective comparison := by
  constructor
  · intro h
    have hr : Module.finrank (ZMod 2) (LinearMap.range comparison) = 1 :=
      comparison_rank lastVertex
    erw [h, LinearMap.range_zero, finrank_bot] at hr
    exact Nat.zero_ne_one hr
  · intro inj
    have hz : comparison lost = comparison 0 := by
      rw [map_zero]
      have hs : projection.select lastVertex lost.val = 0 := by decide +kernel
      let q := (LinearMap.range (projection.beta 0 1)).mkQ
      exact (congrArg q hs).trans (map_zero q)
    have h : lost = 0 := inj hz
    have h1 := congrArg (fun x : LinearMap.ker (projection.delta 0 1) =>
      x.val ⟨0, by decide⟩ ⟨1, by decide⟩) h
    exact one_ne_zero (α := ZMod 2) h1

end TDA.Sheaf.AlternatingDiagram.PathData.Examples
