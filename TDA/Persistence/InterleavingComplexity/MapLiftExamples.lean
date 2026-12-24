import TDA.Persistence.InterleavingComplexity.MapLift
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Fixtures for supported lifts of shifted morphisms

At shift `1`, a source generator at `(0,0)` with the relation `[1]` at `(1,1)` maps by `A = [1]`
to a target generator at `(1,1)`: the square fails when the target relation is born at `(3,3)`
and holds with `U = [1]` when it is born at `(2,2)`. At shift `0`, the identity matrices
represent the canonical identification. Two different unit columns represent the same nonzero
morphism into a target whose two repeated rows identify its generators, and descent works for
the presentations without generators or relations.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

/-- One generator at `(0,0)` and one relation `[1]` born at `(1,1)`. -/
abbrev liftSource : ValidatedPresentation where
  raw := {
    generatorCount := 1
    relationCount := 1
    generatorGrade := fun _ _ => 0
    relationGrade := fun _ _ => 1
    coefficients := 1 }
  support := fun _ _ _ _ => zero_le_one

/-- One generator at `(1,1)` and one relation `[1]` born at `(b,b)`, for `1 ≤ b`. -/
abbrev liftTarget (b : ℚ) (hb : 1 ≤ b := by norm_num) : ValidatedPresentation where
  raw := {
    generatorCount := 1
    relationCount := 1
    generatorGrade := fun _ _ => 1
    relationGrade := fun _ _ => b
    coefficients := 1 }
  support := fun _ _ _ _ => hb

theorem liftSource_D : D liftSource = 1 := by
  ext i j
  fin_cases i; fin_cases j
  rfl

theorem liftTarget_D (b : ℚ) (hb : 1 ≤ b) : D (liftTarget b hb) = 1 := by
  ext i j
  fin_cases i; fin_cases j
  rfl

/-- The target relation born at `(3,3)` is too late: no supported `U` solves the square for
`A = [1]` at shift `1`, although the target generator is available. -/
theorem lift_late_relation_rejected : ¬ Respects 1 liftSource (liftTarget 3) 1 := by
  rintro ⟨-, U, hU, hAU⟩
  rw [liftSource_D, liftTarget_D, Matrix.mul_one, Matrix.one_mul] at hAU
  have hU00 : U 0 0 ≠ 0 := by
    rw [← hAU]
    decide
  have h := hU 0 0 hU00 0
  change ((3 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) + ((1 : ℝ≥0) : ℝ) at h
  norm_num at h

/-- With the target relation born at `(2,2)`, `A = [1]` and `U = [1]` respect the shift `1`. -/
theorem lift_timely_relation_accepted : Respects 1 liftSource (liftTarget 2) 1 := by
  refine ⟨fun i j _ c => ?_, 1, fun i j _ c => ?_, ?_⟩
  · change ((1 : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) + ((1 : ℝ≥0) : ℝ)
    norm_num
  · change ((2 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) + ((1 : ℝ≥0) : ℝ)
    norm_num
  · rw [liftSource_D, liftTarget_D]

/-- The timely target receives a morphism represented by `A = [1]`. -/
theorem lift_timely_descends :
    ∃ f : MapAt 1 liftSource (liftTarget 2), Represents 1 liftSource (liftTarget 2) 1 f :=
  descend_map lift_timely_relation_accepted

/-- At shift `0`, `A = 1` and `U = 1` respect the shift and represent
`(zeroIso liftSource.presentedModule).inv`. -/
theorem identity_at_zero :
    Respects 0 liftSource liftSource 1 ∧
      Represents 0 liftSource liftSource 1 (zeroIso liftSource.presentedModule).inv := by
  refine ⟨⟨fun i j _ c => ?_, 1, fun i j _ c => ?_, by rw [Matrix.one_mul, Matrix.mul_one]⟩,
    represents_zeroIso_inv liftSource⟩
  · change ((0 : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) + ((0 : ℝ≥0) : ℝ)
    norm_num
  · change ((1 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) + ((0 : ℝ≥0) : ℝ)
    norm_num

/-- One generator at `(0,0)` and no relations. -/
abbrev freePoint : ValidatedPresentation where
  raw := {
    generatorCount := 1
    relationCount := 0
    generatorGrade := fun _ _ => 0
    relationGrade := fun i => i.elim0
    coefficients := 0 }
  support := fun i => i.elim0

/-- Two generators at `(0,0)` and two repeated rows `(1,1)` born at `(0,0)`. -/
abbrev glued : ValidatedPresentation where
  raw := {
    generatorCount := 2
    relationCount := 2
    generatorGrade := fun _ _ => 0
    relationGrade := fun _ _ => 0
    coefficients := fun _ _ => 1 }
  support := fun _ _ _ _ => le_rfl

theorem glued_mulVec (w : Fin 2 → F) (j : Fin 2) : (D glued *ᵥ w) j = w 0 + w 1 := by
  change ∑ i : Fin 2, (1 : F) * w i = w 0 + w 1
  rw [Fin.sum_univ_two]
  simp

/-- The first unit column. -/
def unitFirst : Matrix (Fin 2) (Fin 1) F := !![1; 0]

/-- The second unit column. -/
def unitSecond : Matrix (Fin 2) (Fin 1) F := !![0; 1]

theorem unitFirst_respects : Respects 0 freePoint glued unitFirst := by
  refine ⟨fun i j _ c => ?_, 0, fun _ j => j.elim0, ?_⟩
  · change ((0 : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) + ((0 : ℝ≥0) : ℝ)
    norm_num
  · ext i j
    exact j.elim0

/-- The two unit columns represent the same nonzero morphism at shift `0`: on a column `v`
their images differ by `(v 0, v 0)`, the image under `D glued` of the live relation column
`(v 0, 0)`. The lifting matrix is not unique. -/
theorem unit_columns_same_map :
    ∃ f : MapAt 0 freePoint glued,
      Represents 0 freePoint glued unitFirst f ∧ Represents 0 freePoint glued unitSecond f ∧
        f ≠ 0 := by
  obtain ⟨f, hf⟩ := descend_map unitFirst_respects
  refine ⟨f, hf, ?_, ?_⟩
  · intro p v hv
    obtain ⟨hw, hfv⟩ := hf p v hv
    have hw' : live (gen glued) (translation 0 p) (unitSecond *ᵥ v) := by
      intro i _ c
      change ((0 : ℚ) : ℝ) ≤ translation 0 p c
      by_cases hv0 : v 0 = 0
      · exfalso
        apply ‹(unitSecond *ᵥ v) i ≠ 0›
        fin_cases i <;> simp [unitSecond, Matrix.mulVec, dotProduct, hv0]
      · have h := hv 0 hv0 c
        change ((0 : ℚ) : ℝ) ≤ p c at h
        simpa using h
    refine ⟨hw', hfv.trans ((cls_eq_iff _ _ hw hw').mpr ⟨Pi.single 0 (v 0), ?_, ?_⟩)⟩
    · intro i hi c
      change ((0 : ℚ) : ℝ) ≤ translation 0 p c
      have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hi
        fin_cases i <;> simp [h0]
      have h := hv 0 hv0 c
      change ((0 : ℚ) : ℝ) ≤ p c at h
      simpa using h
    · funext j
      rw [glued_mulVec]
      fin_cases j <;> simp [unitFirst, unitSecond, dotProduct]
  · intro hf0
    have hp : live (gen freePoint) 0 (Pi.single 0 1) := fun _ _ c => by
      change ((0 : ℚ) : ℝ) ≤ 0
      simp
    obtain ⟨hw, hfv⟩ := hf 0 (Pi.single 0 1) hp
    rw [hf0] at hfv
    obtain ⟨w, -, hDw⟩ := (cls_zero_iff _ hw).mp hfv.symm
    have h0 := congrFun hDw 0
    have h1 := congrFun hDw 1
    rw [glued_mulVec] at h0 h1
    rw [h0] at h1
    simp [unitFirst, Matrix.mulVec, dotProduct] at h1

/-- No generators and no relations. -/
abbrev emptyPres : ValidatedPresentation where
  raw := {
    generatorCount := 0
    relationCount := 0
    generatorGrade := fun i => i.elim0
    relationGrade := fun i => i.elim0
    coefficients := 0 }
  support := fun i => i.elim0

/-- Descent between the presentations without generators or relations, at every shift. -/
theorem empty_descends (ε : ℝ≥0) :
    ∃ f : MapAt ε emptyPres emptyPres, Represents ε emptyPres emptyPres 0 f :=
  descend_map ⟨fun i => i.elim0, 0, fun i => i.elim0, Matrix.ext fun i => i.elim0⟩

end TDA.Persistence.InterleavingComplexity.Examples
