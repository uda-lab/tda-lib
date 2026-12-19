import TDA.Persistence.RationalSliceCandidateGeometry
import TDA.Persistence.StoredRationalList

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput StoredRational

private abbrev Form := RationalAffineForm

private def storeForm : Form → Form
  | ⟨p, q, c⟩ => withRat p fun a => withRat q fun b => withRat c fun d => ⟨a, b, d⟩

private def formKey : Form → ℕ
  | ⟨p, q, c⟩ => Nat.pair (key p) (Nat.pair (key q) (key c))

private theorem formKey_injective : Function.Injective formKey := by
  rintro ⟨p, q, c⟩ ⟨a, b, d⟩ h
  simp only [formKey, Nat.pair_eq_pair, key_injective.eq_iff] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Store the distinct rational coefficient triples of a list of cuts. -/
def distinctForms (xs : List RationalAffineForm) : List RationalAffineForm :=
  distinct formKey (xs.map storeForm)

theorem distinctForms_spec (xs : List RationalAffineForm) :
    (distinctForms xs).Nodup ∧ ∀ f, f ∈ distinctForms xs ↔ f ∈ xs := by
  have h : storeForm = id := by
    funext f
    cases f
    simp only [storeForm, withRat_eq, id_eq]
  simpa only [distinctForms, h, List.map_id] using distinct_spec formKey formKey_injective xs

private def flags := [false, true]

private theorem mem_flags (b : Bool) : b ∈ flags := by cases b <;> simp [flags]

private def branch (p : ℚ × ℚ) (b : Bool) : Form :=
  if b then ⟨p.1, 0, 0⟩ else ⟨0, -1, p.2⟩

private def part (a b : Form) (flag : Bool) : Form :=
  let d : ℚ := if flag then 2 else 1
  ⟨d * (a.pCoeff - b.pCoeff), d * (a.qCoeff - b.qCoeff), d * (a.const - b.const)⟩

private def branches (s : List (ℚ × ℚ)) : List Form :=
  (s.flatMap fun p => flags.map (branch p)).dedup

private def differences (l : List Form) : List Form :=
  distinctForms (l.flatMap fun a => l.flatMap fun b => flags.map (part a b))

private theorem mem_differences (s : List (ℚ × ℚ)) (a : Form) :
    a ∈ differences (branches s.dedup) ↔
      ∃ u ∈ s, ∃ v ∈ s, ∃ bu bv d, part (branch u bu) (branch v bv) d = a := by
  rw [differences, (distinctForms_spec _).2]
  simp only [branches, List.mem_dedup, List.mem_flatMap, List.mem_map, mem_flags, true_and]
  constructor
  · rintro ⟨_, ⟨u, hu, bu, rfl⟩, _, ⟨v, hv, bv, rfl⟩, d, rfl⟩
    exact ⟨u, hu, v, hv, bu, bv, d, rfl⟩
  · rintro ⟨u, hu, v, hv, bu, bv, d, rfl⟩
    exact ⟨_, ⟨u, hu, bu, rfl⟩, _, ⟨v, hv, bv, rfl⟩, d, rfl⟩

private def sumCut : Form → Form → Form
  | ⟨a, b, c⟩, ⟨d, e, f⟩ => ⟨a + d - (c + f), b + e, c + f⟩

private def cuts (l : List Form) : List Form :=
  l.flatMap fun a => l.map (sumCut a)

private theorem mem_cuts (s : List (ℚ × ℚ)) (f : Form) :
    f ∈ cuts (differences (branches s.dedup)) ↔ f ∈ rationalSwitchForms s := by
  rw [mem_rationalSwitchForms_iff]
  simp only [cuts, List.mem_flatMap, List.mem_map, mem_differences]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ha, hb, by cases a; cases b; rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, ha, b, hb, by cases a; cases b; rfl⟩

private def formsAt (bound : ℚ) (s : List (ℚ × ℚ)) : List Form :=
  let extra : List Form := [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
    ⟨0, 1, bound⟩, ⟨0, -1, bound⟩]
  distinctForms (extra ++ (s.map fun p => ⟨p.1 - -p.2, 1, -p.2⟩) ++
    cuts (differences (branches s)))

/-- Rational candidate forms built from distinct grades, branches and scaled differences. -/
def candidateFormsStored (I : RawInput) : List RationalAffineForm :=
  formsAt (rationalShearBound I) (rawGradePoints I).dedup

theorem candidateFormsStored_perm (I : RawInput) :
    (candidateFormsStored I).Perm (candidateForms I) := by
  apply (List.perm_ext_iff_of_nodup (distinctForms_spec _).1 (candidateForms_nodup I)).mpr
  intro f
  rw [(distinctForms_spec _).2, mem_candidateForms_iff]
  simp only [List.mem_append, List.mem_map, List.mem_dedup, mem_cuts, or_assoc]

end TDA.Persistence.RationalSliceMatching
