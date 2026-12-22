import TDA.Persistence.AffineSwitchArrangement

set_option autoImplicit false

namespace TDA.Persistence.AffineSwitch

private def SwitchIndex.cast {S S' : Finset (ℝ × ℝ)} (h : S ⊆ S')
    (i : SwitchIndex S) : SwitchIndex S' :=
  ⟨⟨i.u, h i.u.property⟩, ⟨i.v, h i.v.property⟩,
    ⟨i.w, h i.w.property⟩, ⟨i.x, h i.x.property⟩,
    i.bu, i.bv, i.bw, i.bx, i.δ, i.η, i.plus⟩

private theorem SwitchIndex.form_cast {S S' : Finset (ℝ × ℝ)}
    (h : S ⊆ S') (i : SwitchIndex S) : (i.cast h).form = i.form := rfl

private theorem cuts_subset {S S' : Finset (ℝ × ℝ)} (h : S ⊆ S') :
    cuts S ⊆ cuts S' := by
  classical
  intro f hf
  change f ∈ insert slopeCut
    (S.image pushCut ∪ Finset.univ.image (SwitchIndex.form (S := S))) at hf
  change f ∈ insert slopeCut
    (S'.image pushCut ∪ Finset.univ.image (SwitchIndex.form (S := S')))
  rcases Finset.mem_insert.mp hf with hslope | hf
  · exact Finset.mem_insert.mpr (Or.inl hslope)
  · apply Finset.mem_insert.mpr
    right
    rcases Finset.mem_union.mp hf with hpush | hform
    · rcases Finset.mem_image.mp hpush with ⟨s, hs, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, h hs, rfl⟩)
    · rcases Finset.mem_image.mp hform with ⟨i, -, hform⟩
      rw [← hform, ← SwitchIndex.form_cast h i]
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i.cast h, Finset.mem_univ _, rfl⟩)

/-- Enlarging the grade set only adds cuts, so one sign cell of the larger arrangement
is contained in a sign cell of every smaller arrangement. -/
theorem SameCell.mono_of_subset {S S' : Finset (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hSS' : S ⊆ S') (hcell : SameCell S' p q) : SameCell S p q := by
  apply (sameCell_iff S p q).2
  intro f hf
  exact (sameCell_iff S' p q).1 hcell f (cuts_subset hSS' hf)

end TDA.Persistence.AffineSwitch
