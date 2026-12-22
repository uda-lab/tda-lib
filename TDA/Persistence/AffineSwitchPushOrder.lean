import TDA.Persistence.AffineSwitchArrangement

set_option autoImplicit false

namespace TDA.Persistence.AffineSwitch

/-- The sign-cell cuts fix the order, including ties, of every two push heights. -/
theorem SameCell.sign_push_sub_eq {S : Finset (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : SameCell S p q) (u v : S) :
    SignType.sign (push u p - push v p) = SignType.sign (push u q - push v q) := by
  let i : SwitchIndex S :=
    ⟨u, v, u, u, active u p, active v p, active u p, active u p,
      false, false, false⟩
  have he := (sameCell_iff S p q).mp h i.form (switchForm_mem i)
  have hu : (branch u (active u p)).eval q = push u q := by
    rw [h.active_eq u.property]
    exact branch_active u q
  have hv : (branch v (active v p)).eval q = push v q := by
    rw [h.active_eq v.property]
    exact branch_active v q
  simpa [i, SwitchIndex.form, eval_switchForm, branch_active, hu, hv,
    denominator] using he

end TDA.Persistence.AffineSwitch
