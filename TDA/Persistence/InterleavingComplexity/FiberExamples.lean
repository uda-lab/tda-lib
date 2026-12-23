import TDA.Persistence.InterleavingComplexity.Fiber
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Fixtures for supported columns and fiber classes

Two generators born at `(0,0)` carry the rows `(1,1)`, `(1,1)` and `(0,0)`, born at `(1,0)`,
`(1,0)` and `(0,0)`. The two singleton classes differ before the first nonzero row is born,
both at `(0,0)` and at the incomparable grade `(0,1)`, and agree at `(1,0)`. The duplicate pair
of rows cancels, the zero row has zero image, the fiber at `(-1,0)` is zero, and so is every
fiber of the presentation without generators or relations.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput GradedFree
open scoped Matrix

/-- Two generators at `(0,0)`; rows `(1,1)`, `(1,1)` born at `(1,0)` and `(0,0)` born at
`(0,0)`. -/
abbrev fiberFixture : ValidatedPresentation where
  raw := {
    generatorCount := 2
    relationCount := 3
    generatorGrade := fun _ _ => 0
    relationGrade := fun i c => if i.val = 2 then 0 else if c.val = 0 then 1 else 0
    coefficients := fun i _ => if i.val = 2 then 0 else 1 }
  support := by
    intro i j _ c
    change (0 : ℚ) ≤ (if i.val = 2 then 0 else if c.val = 0 then 1 else 0)
    split_ifs <;> norm_num

/-- The grade `(a,b)`. -/
def pt (a b : ℝ) : Grade := ![a, b]

/-- The singleton column of a generator. -/
def e (j : Fin 2) : Fin 2 → F := Pi.single j 1

theorem e_live (j : Fin 2) {p : Grade} (hp : 0 ≤ p) : live (gen fiberFixture) p (e j) :=
  fun _ _ c => by
    change ((0 : ℚ) : ℝ) ≤ p c
    simpa using hp c

theorem pt_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ pt a b := by
  intro c
  fin_cases c
  · exact ha
  · exact hb

theorem rel_fiberFixture (i : Fin 3) (c : Fin 2) :
    rel fiberFixture i c = if i.val = 2 then 0 else if c.val = 0 then 1 else 0 := by
  show (((if i.val = 2 then 0 else if c.val = 0 then 1 else 0 : ℚ)) : ℝ) = _
  split_ifs <;> simp

/-- Rows `0` and `1` are born at `(1,0)` and row `2` at `(0,0)`. -/
theorem rel_fiberFixture_eq (i : Fin 3) :
    rel fiberFixture i = if i.val = 2 then pt 0 0 else pt 1 0 := by
  funext c
  rw [rel_fiberFixture i c]
  by_cases hi : i.val = 2 <;> fin_cases c <;> simp [hi, pt]

/-- The image of a relation column, as the sum over the three rows. -/
theorem fiberFixture_mulVec (w : Fin 3 → F) (j : Fin 2) :
    (D fiberFixture *ᵥ w) j = w 0 + w 1 := by
  change ∑ i : Fin 3, (if i.val = 2 then (0 : F) else 1) * w i = w 0 + w 1
  rw [Fin.sum_univ_three]
  simp

/-- Before the nonzero rows are born, the two singleton classes differ at every grade `p`
with `0 ≤ p` that does not dominate `(1,0)`. -/
theorem singleton_classes_ne {p : Grade} (hp : 0 ≤ p) (hrow : ¬ pt 1 0 ≤ p) :
    cls fiberFixture p (e 0) (e_live 0 hp) ≠ cls fiberFixture p (e 1) (e_live 1 hp) := by
  rw [Ne, cls_eq_iff]
  rintro ⟨w, hw, h⟩
  have hw0 : ∀ i : Fin 3, i.val ≠ 2 → w i = 0 := by
    intro i hi
    by_contra hne
    have hle : rel fiberFixture i ≤ p := hw i hne
    rw [rel_fiberFixture_eq i] at hle
    simp only [hi, ↓reduceIte] at hle
    exact hrow hle
  have h0 : (D fiberFixture *ᵥ w) (0 : Fin 2) = (e 0 + e 1) 0 := congrFun h 0
  rw [fiberFixture_mulVec, hw0 0 (by decide), hw0 1 (by decide)] at h0
  simp [e] at h0

/-- The singleton classes differ at `(0,0)`. -/
theorem singleton_classes_ne_origin :
    cls fiberFixture (pt 0 0) (e 0) (e_live 0 (pt_nonneg le_rfl le_rfl)) ≠
      cls fiberFixture (pt 0 0) (e 1) (e_live 1 (pt_nonneg le_rfl le_rfl)) :=
  singleton_classes_ne (pt_nonneg le_rfl le_rfl) fun h => by
    have h0 := h 0
    norm_num [pt] at h0

/-- The singleton classes differ at the grade `(0,1)`, incomparable with the birth `(1,0)` of the
nonzero rows. -/
theorem singleton_classes_ne_incomparable :
    cls fiberFixture (pt 0 1) (e 0) (e_live 0 (pt_nonneg le_rfl zero_le_one)) ≠
      cls fiberFixture (pt 0 1) (e 1) (e_live 1 (pt_nonneg le_rfl zero_le_one)) :=
  singleton_classes_ne (pt_nonneg le_rfl zero_le_one) fun h => by
    have h0 := h 0
    norm_num [pt] at h0

/-- The first row alone. -/
def row0 : Fin 3 → F := Pi.single 0 1

/-- Every row is born at or before `(1,0)`. -/
theorem rel_fiberFixture_le (i : Fin 3) : rel fiberFixture i ≤ pt 1 0 := by
  rw [rel_fiberFixture_eq i]
  split_ifs
  · intro c
    fin_cases c <;> simp [pt]
  · exact le_rfl

theorem row0_live : live (rel fiberFixture) (pt 1 0) row0 :=
  fun i _ => rel_fiberFixture_le i

/-- At the birth `(1,0)` of the first row, the singleton classes agree. -/
theorem singleton_classes_eq_at_birth :
    cls fiberFixture (pt 1 0) (e 0) (e_live 0 (pt_nonneg zero_le_one le_rfl)) =
      cls fiberFixture (pt 1 0) (e 1) (e_live 1 (pt_nonneg zero_le_one le_rfl)) := by
  rw [cls_eq_iff]
  refine ⟨row0, row0_live, ?_⟩
  funext j
  rw [fiberFixture_mulVec]
  fin_cases j <;> simp [e, row0]

/-- The column of the duplicate pair of rows. -/
def dup : Fin 3 → F := Pi.single 0 1 + Pi.single 1 1

theorem dup_live : live (rel fiberFixture) (pt 1 0) dup :=
  fun i _ => rel_fiberFixture_le i

/-- The duplicate pair of rows cancels: its relation image is zero. -/
theorem duplicate_rows_cancel :
    ((P fiberFixture).relationMap.app (pt 1 0)).hom (packRel fiberFixture (pt 1 0) dup dup_live)
      = 0 := by
  have hD : D fiberFixture *ᵥ dup = 0 := by
    funext j
    rw [fiberFixture_mulVec]
    simp [dup]
    decide
  rw [relationMap_packRel]
  apply Subtype.ext
  ext j
  refine (pack_apply _ _ j).trans ?_
  rw [hD]
  rfl

/-- The column of the zero row. -/
def zeroRow : Fin 3 → F := Pi.single 2 1

theorem zeroRow_live : live (rel fiberFixture) (pt 0 0) zeroRow := by
  intro i hi
  rw [rel_fiberFixture_eq i]
  split_ifs with h2
  · exact le_rfl
  · exfalso
    apply hi
    have hne : i ≠ 2 := fun h => h2 (by simp [h])
    simp [zeroRow, hne]

/-- The zero row has zero relation image at its birth. -/
theorem zero_row_image :
    ((P fiberFixture).relationMap.app (pt 0 0)).hom
      (packRel fiberFixture (pt 0 0) zeroRow zeroRow_live) = 0 := by
  have hD : D fiberFixture *ᵥ zeroRow = 0 := by
    funext j
    rw [fiberFixture_mulVec]
    simp [zeroRow]
  rw [relationMap_packRel]
  apply Subtype.ext
  ext j
  refine (pack_apply _ _ j).trans ?_
  rw [hD]
  rfl

/-- At `(-1,0)` no generator is born, so every live column is zero and the fiber is zero. -/
theorem empty_fiber (y : fiberFixture.presentedModule.obj (pt (-1) 0)) : y = 0 := by
  obtain ⟨v, hv, rfl⟩ := cls_surjective y
  have hv0 : v = 0 := by
    funext j
    by_contra hne
    have h := hv j hne 0
    change ((0 : ℚ) : ℝ) ≤ -1 at h
    norm_num at h
  subst hv0
  exact (cls_zero_iff 0 hv).mpr ⟨0, fun _ h => (h rfl).elim, by simp⟩

/-- At `(-1,0)` no generator and no relation is born: both free fibers are zero. -/
theorem empty_free_fibers :
    (∀ x : (GradedFree.module (R := F) (P fiberFixture).generators).obj (pt (-1) 0), x = 0) ∧
      ∀ y : (GradedFree.module (R := F) (P fiberFixture).relations).obj (pt (-1) 0), y = 0 := by
  constructor
  · intro x
    have hcol : (fun j : G fiberFixture => x.val j) = 0 := by
      funext j
      show x.val j = 0
      by_contra hne
      have h := live_val x j hne 0
      change ((0 : ℚ) : ℝ) ≤ -1 at h
      norm_num at h
    apply Subtype.ext
    ext j
    exact congrFun hcol j
  · intro y
    have hcol : (fun i : R fiberFixture => y.val i) = 0 := by
      funext i
      show y.val i = 0
      by_contra hne
      have h : rel fiberFixture i ≤ pt (-1) 0 := live_val_rel y i hne
      rw [rel_fiberFixture_eq i] at h
      have h0 := h 0
      split_ifs at h0 <;> norm_num [pt] at h0
    apply Subtype.ext
    ext i
    exact congrFun hcol i

/-- No generators and no relations. -/
abbrev emptyInput : ValidatedPresentation where
  raw := {
    generatorCount := 0
    relationCount := 0
    generatorGrade := fun i => i.elim0
    relationGrade := fun i => i.elim0
    coefficients := 0 }
  support := fun i => i.elim0

/-- Every fiber of the `0 × 0` input is zero. -/
theorem emptyInput_fiber (p : Grade) (y : emptyInput.presentedModule.obj p) : y = 0 := by
  obtain ⟨v, hv, rfl⟩ := cls_surjective y
  have hv0 : v = 0 := funext fun j => j.elim0
  subst hv0
  exact (cls_zero_iff 0 hv).mpr ⟨0, fun i => i.elim0, by simp⟩

end TDA.Persistence.InterleavingComplexity.Examples
