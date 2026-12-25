import TDA.Reeb.Complexity.MergeParts

open TDA.Reeb OpenInterval

namespace TDA.Reeb.Complexity.Examples

private def grid02 : Grid 1 where
  q i := (2 * i.val : ℚ)
  increasing a b hab := by
    have h : (a.val : ℚ) < b.val := Nat.cast_lt.mpr hab
    nlinarith

private def pair21 : Merge 1 where
  size i := 2 - i.val
  step e _ := ⟨0, by
    have := e.isLt
    show 0 < 2 - (e.val + 1)
    omega⟩
  root := rfl

/-- The open gap between the two grid heights meets the closed grid span. -/
private theorem gap02_live : Live grid02 (ioo 0 2) := by
  refine ⟨1, ?_, ?_, ?_⟩
  · simp [mem_ioo]
  · simp [grid02, Grid.real]
  · simp [grid02, Grid.real]

/-- A window strictly above the terminal grid height has no merge components. -/
private theorem above_grid02_empty :
    IsEmpty ((pair21.layers.data.toCosheaf grid02.real).obj (ioo 2 3)) := by
  apply dead_empty grid02 pair21
  rintro ⟨x, hx, -, htop⟩
  have hxlow : 2 < x := (mem_ioo.mp hx).1
  have htop' : x ≤ 2 := by simpa [grid02, Grid.real] using htop
  linarith

/-- On the two-level grid, the lower ray at `2` is equivalent to the strict tree fibre. -/
private noncomputable def gap02_ray :
    (pair21.layers.data.toCosheaf grid02.real).obj (iio 2) ≃
      (tree grid02 pair21 .strict).obj 2 :=
  ray grid02 pair21 2

private theorem upper_ioi_one : (ioi 1).upper = ⊤ := by
  rw [OpenInterval.upper, sSup_eq_top]
  intro b hb
  obtain ⟨x, hbx, -⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  let y : ℝ := max x 1 + 1
  have hxy : x < y := by dsimp [y]; linarith [le_max_left x 1]
  have hy : 1 < y := by dsimp [y]; linarith [le_max_right x 1]
  refine ⟨(y : EReal), ⟨y, mem_ioi.mpr hy, rfl⟩, ?_⟩
  exact hbx.trans (EReal.coe_lt_coe_iff.mpr hxy)

/-- The unbounded live upper ray has one component. -/
private theorem upper_tail_unique :
    Nonempty (Unique ((pair21.layers.data.toCosheaf grid02.real).obj (ioi 1))) := by
  apply live_top_unique grid02 pair21
  · exact ⟨2, mem_ioi.mpr (by norm_num), by simp [grid02, Grid.real],
      by simp [grid02, Grid.real]⟩
  · exact upper_ioi_one

end TDA.Reeb.Complexity.Examples
