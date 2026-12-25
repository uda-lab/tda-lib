import TDA.Reeb.Complexity.MergeParts

open TDA.Reeb OpenInterval CategoryTheory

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

private def born01 : Merge 1 where
  size i := i.val
  step e x := by
    have he := e.isLt
    have hx : x.val < e.val := x.isLt
    omega
  root := rfl

private theorem ioo_upper {a b : ℝ} (h : a < b) : (ioo a b).upper = (b : EReal) := by
  rw [OpenInterval.upper, coe_ioo, EReal.image_coe_Ioo]
  exact csSup_Ioo (EReal.coe_lt_coe_iff.2 h)

private theorem upper_gap02 : (ioo 0 2).upper = ((2 : ℝ) : EReal) :=
  ioo_upper (by norm_num)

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

private theorem stage02_gap : stage grid02 .strict 2 = (0 : Fin 2).succ := by
  have hf : (Finset.univ.filter fun j : Fin 2 => (grid02.q j : ℝ) < 2) = {0} := by
    ext j
    fin_cases j <;> norm_num [grid02]
  apply Fin.ext
  rw [stage_strict_val, hf, Finset.card_singleton]
  rfl

private theorem stage02_after : stage grid02 .strict 3 = (Fin.last 1).succ := by
  have hf : (Finset.univ.filter fun j : Fin 2 => (grid02.q j : ℝ) < 3) = Finset.univ := by
    ext j
    fin_cases j <;> norm_num [grid02]
  apply Fin.ext
  rw [stage_strict_val, hf, Finset.card_fin]
  rfl

/-- On the two-level grid, the lower ray at `2` is equivalent to the strict tree fibre. -/
private noncomputable def gap02_ray :
    (pair21.layers.data.toCosheaf grid02.real).obj (iio 2) ≃
      (tree grid02 pair21 .strict).obj 2 :=
  ray grid02 pair21 2

private noncomputable def gap02_labels :
    (pair21.layers.data.toCosheaf grid02.real).obj (iio 2) ≃ Fin 2 :=
  gap02_ray.trans (finCongr (congrArg (width pair21) stage02_gap))

private theorem gap02_inclusion :
    Function.Bijective ((pair21.layers.data.toCosheaf grid02.real).map
      (homOfLE (le_iio_of_upper_eq upper_gap02))) :=
  live_ray_bijective grid02 pair21 gap02_live upper_gap02 (le_iio_of_upper_eq upper_gap02)

private noncomputable def gap02_two :
    (pair21.layers.data.toCosheaf grid02.real).obj (ioo 0 2) ≃ Fin 2 :=
  (Equiv.ofBijective _ gap02_inclusion).trans gap02_labels

private noncomputable def after02_ray :
    (pair21.layers.data.toCosheaf grid02.real).obj (iio 3) ≃ Fin 1 :=
  (ray grid02 pair21 3).trans
    (finCongr ((congrArg (width pair21) stage02_after).trans pair21.root))

private theorem above_grid02_comparison :
    IsEmpty ((pair21.layers.data.toCosheaf grid02.real).obj (ioo 2 3)) ∧
      Nonempty ((pair21.layers.data.toCosheaf grid02.real).obj (iio 3) ≃ Fin 1) :=
  ⟨above_grid02_empty, ⟨after02_ray⟩⟩

private theorem merged_window_inclusion :
    Function.Bijective ((pair21.layers.data.toCosheaf grid02.real).map
      (homOfLE (le_iio_of_upper_eq (ioo_upper (show (1 : ℝ) < 3 by norm_num))))) := by
  have hu := ioo_upper (show (1 : ℝ) < 3 by norm_num)
  refine live_ray_bijective grid02 pair21 ?_ hu (le_iio_of_upper_eq hu)
  exact ⟨2, by norm_num [mem_ioo], by simp [grid02, Grid.real], by simp [grid02, Grid.real]⟩

private noncomputable def merged_window_one :
    (pair21.layers.data.toCosheaf grid02.real).obj (ioo 1 3) ≃ Fin 1 :=
  (Equiv.ofBijective _ merged_window_inclusion).trans after02_ray

private theorem incoming_arcs_merge (z : Fin 2) :
    after02_ray ((pair21.layers.data.toCosheaf grid02.real).map
      (homOfLE (show iio 2 ≤ iio 3 from fun _ hx =>
        mem_iio.2 ((mem_iio.1 hx).trans_le (by norm_num)))) (gap02_labels.symm z)) = 0 := by
  let h : (2 : ℝ) ≤ 3 := by norm_num
  let castRoot : (tree grid02 pair21 .strict).obj 3 → Fin 1 :=
    Fin.cast ((congrArg (width pair21) stage02_after).trans pair21.root)
  calc
    _ = castRoot ((tree grid02 pair21 .strict).map (homOfLE h)
          (ray grid02 pair21 2 (gap02_labels.symm z))) :=
      congrArg castRoot (ray_natural grid02 pair21 h (gap02_labels.symm z))
    _ = 0 := Subsingleton.elim _ _

private theorem born01_live_empty :
    Live grid02 (ioo 0 2) ∧
      IsEmpty ((born01.layers.data.toCosheaf grid02.real).obj (ioo 0 2)) := by
  refine ⟨gap02_live, ⟨fun x => ?_⟩⟩
  let incl := Equiv.ofBijective _ (live_ray_bijective grid02 born01 gap02_live
    upper_gap02 (le_iio_of_upper_eq upper_gap02))
  have hw : width born01 (stage grid02 .strict 2) = 0 :=
    (congrArg (width born01) stage02_gap).trans (by rfl)
  exact Fin.elim0 (Fin.cast hw (ray grid02 born01 2 (incl x)))

private theorem upper_ioi_one : (ioi 1).upper = ⊤ := by
  rw [OpenInterval.upper, coe_ioi, EReal.image_coe_Ioi]
  exact csSup_Ioo (EReal.coe_lt_top 1)

/-- The unbounded live upper ray has one component. -/
private theorem upper_tail_unique :
    Nonempty (Unique ((pair21.layers.data.toCosheaf grid02.real).obj (ioi 1))) := by
  apply live_top_unique grid02 pair21
  · exact ⟨2, mem_ioi.mpr (by norm_num), by simp [grid02, Grid.real],
      by simp [grid02, Grid.real]⟩
  · exact upper_ioi_one

private def grid0 : Grid 0 where
  q _ := 0
  increasing i j h := by
    have hij : i.val < j.val := h
    have hj := j.isLt
    omega

private def point1 : Merge 0 where
  size _ := 1
  step e := Fin.elim0 e
  root := rfl

private theorem point1_bottom_empty :
    IsEmpty ((point1.layers.data.toCosheaf grid0.real).obj ⊥) :=
  dead_empty grid0 point1 (by rintro ⟨x, hx, _, _⟩; exact hx)

private theorem stage0_at_zero : stage grid0 .strict 0 = 0 := by
  have hf : (Finset.univ.filter fun j : Fin 1 => (grid0.q j : ℝ) < 0) = ∅ := by
    ext j
    simp [grid0]
  apply Fin.ext
  rw [stage_strict_val, hf]
  rfl

private theorem stage0_after : stage grid0 .strict 1 = (0 : Fin 1).succ := by
  have hf : (Finset.univ.filter fun j : Fin 1 => (grid0.q j : ℝ) < 1) = Finset.univ := by
    ext j
    simp [grid0]
  apply Fin.ext
  rw [stage_strict_val, hf, Finset.card_fin]
  rfl

private theorem point1_at_zero_empty :
    IsEmpty ((point1.layers.data.toCosheaf grid0.real).obj (iio 0)) :=
  ⟨fun x => Fin.elim0 (Fin.cast (congrArg (width point1) stage0_at_zero) (ray grid0 point1 0 x))⟩

private noncomputable def point1_after_one :
    (point1.layers.data.toCosheaf grid0.real).obj (iio 1) ≃ Fin 1 :=
  (ray grid0 point1 1).trans (finCongr (congrArg (width point1) stage0_after))

end TDA.Reeb.Complexity.Examples
