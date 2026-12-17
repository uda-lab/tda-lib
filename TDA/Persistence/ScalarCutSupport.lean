import TDA.Persistence.CutSubspaces
import TDA.Persistence.DecoratedCutEndpoints
import TDA.Persistence.PersistenceMeasureExtendedDiagram

/-!
# Real bounds for decorated cut supports

The support between finite decorated cuts lies between their numeric endpoints, with
every point strictly between the endpoints in the support. For an infinite death cut,
the analogous bounds use only the finite birth endpoint.
-/

namespace TDA.Persistence

open Set RectangleMeasure

/-- The support between two finite cuts is contained in the closed interval of their
numeric endpoints. -/
theorem support_subset_Icc_cutEndpoint_of_mem_cutCell {b d : Cut ℝ}
    (hb : ∃ a c, b ∈ cutCell a c) (hd : ∃ a c, d ∈ cutCell a c) :
    Cut.support b d ⊆ Icc (cutEndpoint b) (cutEndpoint d) := by
  rintro x ⟨hbx, hxd⟩
  constructor
  · obtain ⟨a, c, hc⟩ := hb
    have hbound : BddAbove b.lower :=
      ⟨c, fun y hy => (b.lower_lt_upper hy hc.2).le⟩
    exact csSup_le ⟨a, hc.1⟩ (fun y hy => (b.lower_lt_upper hy hbx).le)
  · obtain ⟨a, c, hc⟩ := hd
    have hbound : BddAbove d.lower :=
      ⟨c, fun y hy => (d.lower_lt_upper hy hc.2).le⟩
    exact le_csSup hbound hxd

/-- Every real point strictly between the numeric endpoints of two finite cuts belongs
to their support. -/
theorem Ioo_cutEndpoint_subset_support_of_mem_cutCell {b d : Cut ℝ}
    (hb : ∃ a c, b ∈ cutCell a c) (hd : ∃ a c, d ∈ cutCell a c) :
    Ioo (cutEndpoint b) (cutEndpoint d) ⊆ Cut.support b d := by
  intro x hx
  constructor
  · obtain ⟨a, c, hc⟩ := hb
    have hbound : BddAbove b.lower :=
      ⟨c, fun y hy => (b.lower_lt_upper hy hc.2).le⟩
    rcases b.mem_lower_or_upper x with hxl | hxu
    · exact False.elim ((not_lt_of_ge (le_csSup hbound hxl)) hx.1)
    · exact hxu
  · obtain ⟨a, c, hc⟩ := hd
    have hbound : BddAbove d.lower :=
      ⟨c, fun y hy => (d.lower_lt_upper hy hc.2).le⟩
    rcases d.mem_lower_or_upper x with hxl | hxu
    · exact hxl
    · have hxd : cutEndpoint d ≤ x :=
        csSup_le ⟨a, hc.1⟩ (fun y hy => (d.lower_lt_upper hy hxu).le)
      exact False.elim ((not_lt_of_ge hxd) hx.2)

/-- The support ending at the infinite cut lies in the closed ray from its finite
birth endpoint. -/
theorem support_subset_Ici_cutEndpoint_of_mem_cutCell {b : Cut ℝ}
    (hb : ∃ a c, b ∈ cutCell a c) :
    Cut.support b infinityCut ⊆ Ici (cutEndpoint b) := by
  rintro x ⟨hbx, _⟩
  obtain ⟨a, c, hc⟩ := hb
  have hbound : BddAbove b.lower :=
    ⟨c, fun y hy => (b.lower_lt_upper hy hc.2).le⟩
  exact csSup_le ⟨a, hc.1⟩ (fun y hy => (b.lower_lt_upper hy hbx).le)

/-- Every real point strictly after a finite birth endpoint belongs to the support
ending at the infinite cut. -/
theorem Ioi_cutEndpoint_subset_support_of_mem_cutCell {b : Cut ℝ}
    (hb : ∃ a c, b ∈ cutCell a c) :
    Ioi (cutEndpoint b) ⊆ Cut.support b infinityCut := by
  intro x hx
  constructor
  · obtain ⟨a, c, hc⟩ := hb
    have hbound : BddAbove b.lower :=
      ⟨c, fun y hy => (b.lower_lt_upper hy hc.2).le⟩
    rcases b.mem_lower_or_upper x with hxl | hxu
    · exact False.elim ((not_lt_of_ge (le_csSup hbound hxl)) hx)
    · exact hxu
  · simp

end TDA.Persistence
