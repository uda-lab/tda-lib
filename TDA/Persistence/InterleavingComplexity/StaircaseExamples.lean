import TDA.Persistence.InterleavingComplexity.Staircase
import TDA.Persistence.InterleavingComplexity.MapLift

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput
open scoped Matrix

private def grade (a b : ℝ) : Grade := ![a, b]

private def twoBirths : Family 1 2 := fun _ t =>
  if t = 0 then ![0, 1] else ![1, 0]

private def repeatedBirth : Family 1 2 := fun _ _ => ![0, 0]

private def twoSummands : Family 2 1 := fun _ _ => ![0, 0]

private def slotUnit {n s : ℕ} (L : Family n s) (i : Fin n) (t : Fin s) :
    G (presentation L) → F := Pi.single (idx i t) 1

private theorem slotUnit_live {n s : ℕ} (L : Family n s) (i : Fin n) (t : Fin s)
    (p : Grade) (hbirth : realBirth L i t ≤ p) :
    live (gen (presentation L)) p (slotUnit L i t) := by
  change live (gen (presentation L)) p (Pi.single (idx i t) 1)
  exact (live_single (b := gen (presentation L)) (idx i t)).mono
    (by simpa only [gen_presentation_idx] using hbirth)

private def origin : Grade := grade 0 0
private def firstBirth : Grade := grade 0 1
private def secondBirth : Grade := grade 1 0
private def joinBirth : Grade := grade 1 1

private theorem first_birth_le :
    realBirth twoBirths (0 : Fin 1) (0 : Fin 2) ≤ firstBirth := by
  intro c
  fin_cases c <;> norm_num [realBirth, twoBirths, firstBirth, grade]

private theorem second_birth_le :
    realBirth twoBirths (0 : Fin 1) (1 : Fin 2) ≤ secondBirth := by
  intro c
  fin_cases c <;> norm_num [realBirth, twoBirths, secondBirth, grade]

private theorem first_birth_at_join :
    realBirth twoBirths (0 : Fin 1) (0 : Fin 2) ≤ joinBirth := by
  intro c
  fin_cases c <;> norm_num [realBirth, twoBirths, joinBirth, grade]

private theorem second_birth_at_join :
    realBirth twoBirths (0 : Fin 1) (1 : Fin 2) ≤ joinBirth := by
  intro c
  fin_cases c <;> norm_num [realBirth, twoBirths, joinBirth, grade]

/-- At the lower corner neither staircase generator has been born. -/
private theorem twoBirths_live_at_origin_eq_zero
    (v : G (presentation twoBirths) → F)
    (hv : live (gen (presentation twoBirths)) origin v) : v = 0 := by
  have hfirst : v (idx (0 : Fin 1) (0 : Fin 2)) = 0 := by
    by_contra hzero
    have hle := hv _ hzero
    have hc := hle (1 : Fin 2)
    norm_num [gen_presentation_idx, realBirth, twoBirths, origin, grade] at hc
  have hsecond : v (idx (0 : Fin 1) (1 : Fin 2)) = 0 := by
    by_contra hzero
    have hle := hv _ hzero
    have hc := hle (0 : Fin 2)
    norm_num [gen_presentation_idx, realBirth, twoBirths, origin, grade] at hc
  have hidx0 : idx (0 : Fin 1) (0 : Fin 2) = 0 := by
    apply Fin.ext
    simp [idx_value]
  have hidx1 : idx (0 : Fin 1) (1 : Fin 2) = 1 := by
    apply Fin.ext
    simp [idx_value]
  have hfirst0 : v (0 : Fin 2) = 0 := by simpa [hidx0] using hfirst
  have hsecond1 : v (1 : Fin 2) = 0 := by simpa [hidx1] using hsecond
  have hslot0 : sumSlots twoBirths (0 : Fin 1) (0 : Fin 2) = 1 := by
    rw [← hidx0]
    simp
  have hslot1 : sumSlots twoBirths (0 : Fin 1) (1 : Fin 2) = 1 := by
    rw [← hidx1]
    simp
  have hsum : sumSlots twoBirths *ᵥ v = 0 := by
    ext i
    fin_cases i
    change (∑ j : Fin 2, sumSlots twoBirths (0 : Fin 1) j * v j) = 0
    rw [Fin.sum_univ_succ]
    simp [hslot0, hslot1, hfirst0, hsecond1]
  obtain ⟨w, hw, hD⟩ :=
    (live_kernel twoBirths origin v hv).mp hsum
  have hw0 : w = 0 := by
    funext r
    by_cases hzero : w r = 0
    · exact hzero
    · have hle := hw r hzero
      fin_cases r
      · change rel (presentation twoBirths) (0 : Fin 4) ≤ origin at hle
        have hr : (0 : Fin 4) = ridx (n := 1) (s := 2) 0 0 0 := by
          apply Fin.ext
          simp [ridx_value]
        rw [hr, rel_presentation_ridx] at hle
        have hc := hle (1 : Fin 2)
        norm_num [realBirth, twoBirths, origin, grade] at hc
      · change rel (presentation twoBirths) (1 : Fin 4) ≤ origin at hle
        have hr : (1 : Fin 4) = ridx (n := 1) (s := 2) 0 0 1 := by
          apply Fin.ext
          simp [ridx_value]
        rw [hr, rel_presentation_ridx] at hle
        have hc := hle (1 : Fin 2)
        norm_num [realBirth, twoBirths, origin, grade] at hc
      · change rel (presentation twoBirths) (2 : Fin 4) ≤ origin at hle
        have hr : (2 : Fin 4) = ridx (n := 1) (s := 2) 0 1 0 := by
          apply Fin.ext
          simp [ridx_value]
        rw [hr, rel_presentation_ridx] at hle
        have hc := hle (1 : Fin 2)
        norm_num [realBirth, twoBirths, origin, grade] at hc
      · change rel (presentation twoBirths) (3 : Fin 4) ≤ origin at hle
        have hr : (3 : Fin 4) = ridx (n := 1) (s := 2) 0 1 1 := by
          apply Fin.ext
          simp [ridx_value]
        rw [hr, rel_presentation_ridx] at hle
        have hc := hle (0 : Fin 2)
        norm_num [realBirth, twoBirths, origin, grade] at hc
  rw [hw0] at hD
  simpa using hD.symm

example (v : G (presentation twoBirths) → F)
    (hv : live (gen (presentation twoBirths)) origin v) :
    cls (presentation twoBirths) origin v hv = 0 := by
  have hv0 := twoBirths_live_at_origin_eq_zero v hv
  subst v
  apply (cls_zero_iff (X := presentation twoBirths) (p := origin) (v := 0) hv).2
  refine ⟨fun _ => 0, ?_, by exact Matrix.mulVec_zero _⟩
  intro r hr
  exact (hr rfl).elim

private theorem first_unit_live :
    live (gen (presentation twoBirths)) firstBirth
      (slotUnit twoBirths (0 : Fin 1) (0 : Fin 2)) :=
  slotUnit_live twoBirths 0 0 firstBirth first_birth_le

private theorem second_unit_live :
    live (gen (presentation twoBirths)) secondBirth
      (slotUnit twoBirths (0 : Fin 1) (1 : Fin 2)) :=
  slotUnit_live twoBirths 0 1 secondBirth second_birth_le

private theorem first_unit_live_at_join :
    live (gen (presentation twoBirths)) joinBirth
      (slotUnit twoBirths (0 : Fin 1) (0 : Fin 2)) :=
  slotUnit_live twoBirths 0 0 joinBirth first_birth_at_join

private theorem second_unit_live_at_join :
    live (gen (presentation twoBirths)) joinBirth
      (slotUnit twoBirths (0 : Fin 1) (1 : Fin 2)) :=
  slotUnit_live twoBirths 0 1 joinBirth second_birth_at_join

/-- The four relation rows at births `(0,1)` and `(1,0)` are `00, 11, 11, 00` in row-major order. -/
example :
    D (presentation twoBirths) (idx (0 : Fin 1) 0) (ridx (0 : Fin 1) 0 0) = 0 ∧
    D (presentation twoBirths) (idx (0 : Fin 1) 1) (ridx (0 : Fin 1) 0 0) = 0 ∧
    D (presentation twoBirths) (idx (0 : Fin 1) 0) (ridx (0 : Fin 1) 0 1) = 1 ∧
    D (presentation twoBirths) (idx (0 : Fin 1) 1) (ridx (0 : Fin 1) 0 1) = 1 ∧
    D (presentation twoBirths) (idx (0 : Fin 1) 0) (ridx (0 : Fin 1) 1 0) = 1 ∧
    D (presentation twoBirths) (idx (0 : Fin 1) 1) (ridx (0 : Fin 1) 1 0) = 1 ∧
    D (presentation twoBirths) (idx (0 : Fin 1) 0) (ridx (0 : Fin 1) 1 1) = 0 ∧
    D (presentation twoBirths) (idx (0 : Fin 1) 1) (ridx (0 : Fin 1) 1 1) = 0 := by
  simp [D_presentation_apply, CharTwo.add_self_eq_zero]

/-- Each unit survives at its own birth because its slot sum is nonzero. -/
example : cls (presentation twoBirths) firstBirth
    (slotUnit twoBirths (0 : Fin 1) (0 : Fin 2)) first_unit_live ≠ 0 := by
  intro hzero
  have hboundary :=
    (cls_zero_iff (X := presentation twoBirths) (p := firstBirth)
      (slotUnit twoBirths 0 0) first_unit_live).mp hzero
  have hsum :=
    (live_kernel twoBirths firstBirth (slotUnit twoBirths 0 0) first_unit_live).mpr hboundary
  have hne : sumSlots twoBirths *ᵥ slotUnit twoBirths 0 0 ≠ 0 := by decide +kernel
  exact hne hsum

example : cls (presentation twoBirths) secondBirth
    (slotUnit twoBirths (0 : Fin 1) (1 : Fin 2)) second_unit_live ≠ 0 := by
  intro hzero
  have hboundary :=
    (cls_zero_iff (X := presentation twoBirths) (p := secondBirth)
      (slotUnit twoBirths 0 1) second_unit_live).mp hzero
  have hsum :=
    (live_kernel twoBirths secondBirth (slotUnit twoBirths 0 1) second_unit_live).mpr hboundary
  have hne : sumSlots twoBirths *ᵥ slotUnit twoBirths 0 1 ≠ 0 := by decide +kernel
  exact hne hsum

/-- The two born classes become equal at the coordinatewise join. -/
example :
    cls (presentation twoBirths) joinBirth
      (slotUnit twoBirths (0 : Fin 1) (0 : Fin 2)) first_unit_live_at_join =
    cls (presentation twoBirths) joinBirth
      (slotUnit twoBirths (0 : Fin 1) (1 : Fin 2)) second_unit_live_at_join := by
  apply (cls_eq_iff_sumSlots_eq twoBirths joinBirth _ _
    first_unit_live_at_join second_unit_live_at_join).2
  decide +kernel

/-- Equal grades in one staircase retain distinct slot indices but their classes agree. -/
example :
    cls (presentation repeatedBirth) origin
      (slotUnit repeatedBirth (0 : Fin 1) (0 : Fin 2))
      (slotUnit_live repeatedBirth 0 0 origin (by
        intro c
        fin_cases c <;> norm_num [realBirth, repeatedBirth, origin, grade])) =
    cls (presentation repeatedBirth) origin
      (slotUnit repeatedBirth (0 : Fin 1) (1 : Fin 2))
      (slotUnit_live repeatedBirth 0 1 origin (by
        intro c
        fin_cases c <;> norm_num [realBirth, repeatedBirth, origin, grade])) := by
  apply (cls_eq_iff_sumSlots_eq repeatedBirth origin _ _ _ _).2
  decide +kernel

example : D (presentation repeatedBirth)
    (idx (0 : Fin 1) (0 : Fin 2)) (ridx (0 : Fin 1) 0 1) = 1 := by
  simp [D_presentation_apply]

/-- Relations never join generators from different staircase summands. -/
example (i j : Fin 2) (hij : i ≠ j) :
    D (presentation twoSummands) (idx j (0 : Fin 1)) (ridx i 0 0) = 0 := by
  simp [D_presentation_apply, hij]

/-- An off-diagonal relation has no coefficient in another summand at `s = 2`. -/
example (L : Family 2 2) :
    D (presentation L) (idx (1 : Fin 2) (0 : Fin 2))
      (ridx (0 : Fin 2) (0 : Fin 2) (1 : Fin 2)) = 0 := by
  simp [D_presentation_apply]

example :
    cls (presentation twoSummands) origin
      (slotUnit twoSummands (0 : Fin 2) (0 : Fin 1))
      (slotUnit_live twoSummands 0 0 origin (by
        intro c
        fin_cases c <;> norm_num [realBirth, twoSummands, origin, grade])) ≠
    cls (presentation twoSummands) origin
      (slotUnit twoSummands (1 : Fin 2) (0 : Fin 1))
      (slotUnit_live twoSummands 1 0 origin (by
        intro c
        fin_cases c <;> norm_num [realBirth, twoSummands, origin, grade])) := by
  intro heq
  have hslots := (cls_eq_iff_sumSlots_eq twoSummands origin _ _ _ _).mp heq
  have hne :
      sumSlots twoSummands *ᵥ slotUnit twoSummands 0 0 ≠
        sumSlots twoSummands *ᵥ slotUnit twoSummands 1 0 := by decide +kernel
  exact hne hslots

/-- Every entry of a diagonal relation row is zero, including its off-diagonal generator columns. -/
example (L : Family 2 2) (i : Fin 2) (t : Fin 2) :
    ∀ j : Fin 2, ∀ v : Fin 2,
      D (presentation L) (idx j v) (ridx i t t) = 0 := by
  intro j v
  simp [D_presentation_apply, CharTwo.add_self_eq_zero]

private def noSummands : Family 0 2 := fun i => i.elim0
private def noSlots : Family 1 0 := fun _ t => t.elim0

example (p : Grade) (v : G (presentation noSummands) → F)
    (hv : live (gen (presentation noSummands)) p v) :
    sumSlots noSummands *ᵥ v = 0 ↔
      ∃ w : R (presentation noSummands) → F,
        live (rel (presentation noSummands)) p w ∧ D (presentation noSummands) *ᵥ w = v :=
  live_kernel noSummands p v hv

example (p : Grade) (v : G (presentation noSlots) → F)
    (hv : live (gen (presentation noSlots)) p v) :
    sumSlots noSlots *ᵥ v = 0 ↔
      ∃ w : R (presentation noSlots) → F,
        live (rel (presentation noSlots)) p w ∧ D (presentation noSlots) *ᵥ w = v :=
  live_kernel noSlots p v hv

example : (presentation noSummands).raw.generatorCount = 0 := rfl
example : (presentation noSummands).raw.relationCount = 0 := rfl
example : (presentation noSlots).raw.generatorCount = 0 := rfl
example : (presentation noSlots).raw.relationCount = 0 := rfl

/-- Row-major positions use zero-based slots; the final `(1,1)` generator is index `3`. -/
example : (idx (1 : Fin 2) (1 : Fin 2)).val = 3 := by
  norm_num [idx_value]

/-- The final `(1,1,1)` relation in the 2 by 2 family is index `7`. -/
example : (ridx (1 : Fin 2) (1 : Fin 2) (1 : Fin 2)).val = 7 := by
  norm_num [ridx_value]

end TDA.Persistence.InterleavingComplexity.Examples
