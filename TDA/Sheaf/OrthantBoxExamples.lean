import TDA.Sheaf.OrthantBoxArrows
import TDA.Sheaf.OrthantBoxFibre

/-! # The diagonal births at the threshold and on a boundary face -/

noncomputable section

open CategoryTheory Limits TopCat
open TDA.Persistence TDA.Sheaf.OrthantBirthFixture TDA.Sheaf.NormedBand
open scoped NNReal

namespace TDA.Sheaf.OrthantBoxExamples

variable (k : Type) [Field k]

/-- The diagonal births admit coordinate witnesses at radius one. -/
example : Nonempty (CoordinateInterleaving 1 (HookInfinity.module (R := k) (0 : Plane))
    (HookInfinity.module (R := k) 1)) :=
  (zero_one_coordinateWitness_iff k 1).mpr le_rfl

/-- The same modules admit no coordinate witness at a smaller radius. -/
example {r : ℝ≥0} (h : r < 1) :
    ¬ Nonempty (CoordinateInterleaving r (HookInfinity.module (R := k) (0 : Plane))
      (HookInfinity.module (R := k) 1)) :=
  fun w => h.not_ge ((zero_one_coordinateWitness_iff k r).mp w)

/-- The origin birth vanishes along its vertical face, although the point is in the closure. -/
example : IsZero ((openBirth k 0).presheaf.stalk ![0, 1]) ∧
    ![0, 1] ∈ closure (strictOpen 0 : Set Plane) := by
  refine ⟨isZero_openBirth_stalk k _ _ (fun h => lt_irrefl (0 : ℝ) (h 0)), ?_⟩
  rw [closure_strictOpen]
  intro i
  fin_cases i <;> norm_num

attribute [local instance] HasDerivedCategory.standard

/-- At the endpoint the lower-corner construction supplies both Euclidean arrows. -/
example : ((T k Plane 1).obj (derivedOpenBirth k 0) ⟶ derivedOpenBirth k 1) ×
    ((T k Plane 1).obj (derivedOpenBirth k 1) ⟶ derivedOpenBirth k 0) :=
  boxGeneratorPair k 1 (by simp)

/-- The radius-one box over the upper birth meets the omitted set at its lower corner. -/
example : IsIso (derivedUnit k (toPt (TopCat.of (omitted 1 0 1)))) := by
  apply isIso_derivedUnit_omitted
  apply (omitted_nonempty_iff ..).mpr
  intro h
  have h₀ : (0 : ℝ) < 1 - 1 := h 0
  linarith

end TDA.Sheaf.OrthantBoxExamples
