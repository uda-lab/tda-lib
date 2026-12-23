import TDA.Persistence.RationalSliceStoredCuts
import TDA.Persistence.RationalSliceCandidateGeometry

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput Stored

/-- Convert a stored cut to the rational affine form with the same coefficients. -/
def Stored.Cut.toForm (f : Cut) : RationalAffineForm := ⟨f.pCoeff, f.qCoeff, f.const⟩

private theorem toForm_injective : Function.Injective Cut.toForm := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  simp only [Cut.toForm, RationalAffineForm.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

private theorem mem_flags (b : Bool) : b ∈ flags := by cases b <;> simp [flags]

private theorem mem_differences (s : List (ℚ × ℚ)) (a : Cut) :
    a ∈ differences (branches s.dedup) ↔
      ∃ u ∈ s, ∃ v ∈ s, ∃ bu bv d, part (branch u bu) (branch v bv) d = a := by
  rw [differences, (distinctForms_spec _).2]
  simp only [branches, List.mem_dedup, List.mem_flatMap, List.mem_map, mem_flags, true_and]
  constructor
  · rintro ⟨_, ⟨u, hu, bu, rfl⟩, _, ⟨v, hv, bv, rfl⟩, d, rfl⟩
    exact ⟨u, hu, v, hv, bu, bv, d, rfl⟩
  · rintro ⟨u, hu, v, hv, bu, bv, d, rfl⟩
    exact ⟨_, ⟨u, hu, bu, rfl⟩, _, ⟨v, hv, bv, rfl⟩, d, rfl⟩

private theorem mem_cuts (s : List Point) (f : RationalAffineForm) :
    f ∈ (cuts (differences (branches s.dedup))).map Cut.toForm ↔ f ∈ rationalSwitchForms s := by
  rw [mem_rationalSwitchForms_iff]
  simp only [cuts, List.mem_flatMap, List.mem_map, mem_differences]
  constructor
  · rintro ⟨_, ⟨a, ⟨u, hu, v, hv, bu, bv, d, rfl⟩,
      b, ⟨w, hw, x, hx, bw, bx, e, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, _, ⟨u, hu, v, hv, bu, bv, d, rfl⟩, ⟨w, hw, x, hx, bw, bx, e, rfl⟩, ?_⟩
    cases bu <;> cases bv <;> cases bw <;> cases bx <;> rfl
  · rintro ⟨_, _, ⟨u, hu, v, hv, bu, bv, d, rfl⟩,
      ⟨w, hw, x, hx, bw, bx, e, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨u, hu, v, hv, bu, bv, d, rfl⟩, _, ⟨w, hw, x, hx, bw, bx, e, rfl⟩, rfl⟩, ?_⟩
    cases bu <;> cases bv <;> cases bw <;> cases bx <;> rfl

/-- Rational candidate forms built from distinct grades, branches and scaled differences. -/
def candidateFormsStored (I : RawInput) : List RationalAffineForm :=
  (formsAt (rationalShearBound I) (rawGradePoints I).dedup).map Cut.toForm

/-- For raw input `I`, the stored candidate forms are a permutation of `candidateForms I`. -/
theorem candidateFormsStored_perm (I : RawInput) :
    (candidateFormsStored I).Perm (candidateForms I) := by
  apply (List.perm_ext_iff_of_nodup
    ((distinctForms_spec _).1.map toForm_injective) (candidateForms_nodup I)).mpr
  intro f
  rw [mem_candidateForms_iff]
  have hm (l : List Cut) : f ∈ (distinctForms l).map Cut.toForm ↔ f ∈ l.map Cut.toForm := by
    simp only [List.mem_map, (distinctForms_spec l).2]
  rw [hm, List.map_append, List.map_append, List.mem_append, List.mem_append, mem_cuts]
  simp only [List.map_cons, List.map_nil, List.map_map, List.mem_map, List.mem_dedup,
    Function.comp_apply, Cut.toForm, or_assoc]

end TDA.Persistence.RationalSliceMatching
