import TDA.Persistence.RationalSliceHeightPoints
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence

private def heightFixturePresentation : Stored.Presentation where
  g := 1
  r := 0
  gen := fun _ c => if c = 0 then 1 else 0
  rel := fun i _ => Fin.elim0 i
  coeff := fun i _ => Fin.elim0 i

private def heightFixtureOther : Stored.Presentation where
  g := 1
  r := 0
  gen := fun _ c => if c = 1 then 1 else 0
  rel := fun i _ => Fin.elim0 i
  coeff := fun i _ => Fin.elim0 i

private def heightFixtureInput : Stored.Input :=
  (heightFixturePresentation, heightFixtureOther)

private theorem heightFixtureGrades :
    Stored.grades heightFixtureInput.1 ++ Stored.grades heightFixtureInput.2 =
      [(1, 0), (0, 1)] := by
  change Stored.grades heightFixturePresentation ++ Stored.grades heightFixtureOther = _
  simp [Stored.grades, heightFixturePresentation, heightFixtureOther, List.finRange]

private theorem heightFixtureHalf_height_le :
    rationalHeight ((1 : ℚ) / 2) ≤ 2 := by
  calc
    rationalHeight ((1 : ℚ) / 2) ≤ rationalHeight (1 : ℚ) * rationalHeight (2 : ℚ) :=
      rationalHeight_div_le _ _
    _ = 2 := by rw [rationalHeight_one]; change 1 * max 2 1 = 2; norm_num

private theorem heightFixtureGradeBound : storedGradeHeightBound heightFixtureInput 5 := by
  intro a ha
  rw [heightFixtureGrades] at ha
  rcases List.mem_cons.mp ha with ha | ha
  · subst a
    norm_num [rationalHeight]
  · rcases List.mem_cons.mp ha with ha | ha
    · subst a
      norm_num [rationalHeight]
    · simp at ha

private def heightFixtureCut : Stored.Cut := ⟨1, 0, -(1 / 2 : ℚ)⟩

private def heightFixtureBound : ℚ := 2

private def heightFixtureSecondCut : Stored.Cut := ⟨0, 1, heightFixtureBound⟩

private theorem heightFixtureRadiusLeft : Stored.radius heightFixturePresentation = 1 := by
  decide

private theorem heightFixtureRadiusRight : Stored.radius heightFixtureOther = 1 := by
  decide

private theorem heightFixtureBound_eq :
    1 + max (Stored.radius heightFixtureInput.1) (Stored.radius heightFixtureInput.2) =
      heightFixtureBound := by
  change 1 + max (Stored.radius heightFixturePresentation) (Stored.radius heightFixtureOther) = 2
  rw [heightFixtureRadiusLeft, heightFixtureRadiusRight]
  norm_num [heightFixtureBound]

private theorem heightFixtureCut_mem :
    heightFixtureCut ∈ Stored.formsAt
      (1 + max (Stored.radius heightFixtureInput.1) (Stored.radius heightFixtureInput.2))
      (Stored.grades heightFixtureInput.1 ++ Stored.grades heightFixtureInput.2).dedup := by
  rw [heightFixtureGrades]
  change heightFixtureCut ∈ Stored.distinctForms _
  apply ((Stored.distinctForms_spec _).2 heightFixtureCut).mpr
  simp [heightFixtureCut]

private theorem heightFixtureSecondCut_mem :
    heightFixtureSecondCut ∈ Stored.formsAt
      (1 + max (Stored.radius heightFixtureInput.1) (Stored.radius heightFixtureInput.2))
      (Stored.grades heightFixtureInput.1 ++ Stored.grades heightFixtureInput.2).dedup := by
  rw [heightFixtureGrades]
  change (⟨0, 1, heightFixtureBound⟩ : Stored.Cut) ∈ Stored.formsAt
    (1 + max (Stored.radius heightFixtureInput.1) (Stored.radius heightFixtureInput.2)) _
  rw [heightFixtureBound_eq]
  change (⟨0, 1, heightFixtureBound⟩ : Stored.Cut) ∈ Stored.distinctForms _
  apply ((Stored.distinctForms_spec _).2 _).mpr
  simp [heightFixtureBound]

private theorem heightFixtureCut_height38 : rationalCutHeightBound heightFixtureCut 5 38 := by
  have h := storedNormalizeCutDedup_height_le heightFixtureInput 5 (by omega)
    heightFixtureGradeBound heightFixtureCut heightFixtureCut_mem
  simpa [heightFixtureCut, Stored.normalizeCut, Stored.factor] using h

private theorem heightFixtureSecondCut_height38 :
    rationalCutHeightBound heightFixtureSecondCut 5 38 := by
  have h := storedNormalizeCutDedup_height_le heightFixtureInput 5 (by omega)
    heightFixtureGradeBound heightFixtureSecondCut heightFixtureSecondCut_mem
  simpa [heightFixtureSecondCut, heightFixtureBound, Stored.normalizeCut, Stored.factor] using h

example : rationalCutHeightBound heightFixtureCut 5 19 :=
  storedFormsAtDedup_height_le heightFixtureInput 5 (by omega) heightFixtureGradeBound
    heightFixtureCut heightFixtureCut_mem

example : rationalCutHeightBound (Stored.normalizeCut heightFixtureCut) 5 38 :=
  storedNormalizeCutDedup_height_le heightFixtureInput 5 (by omega) heightFixtureGradeBound
    heightFixtureCut heightFixtureCut_mem

example : rationalHeight heightFixtureCut.pCoeff = 1 := by
  norm_num [heightFixtureCut, rationalHeight]

private theorem heightFixtureMeet_eq :
    Stored.meet heightFixtureBound heightFixtureCut heightFixtureSecondCut =
      some ((1 : ℚ) / 2, -heightFixtureBound) := by
  norm_num [Stored.meet, StoredRational.withRat_eq, heightFixtureCut,
    heightFixtureSecondCut, heightFixtureBound]

private theorem heightFixturePoint_height :
    rationalPointHeightBound ((1 : ℚ) / 2, -heightFixtureBound) 5 306 := by
  apply storedMeet_height_le 5 (by omega) heightFixtureBound
    heightFixtureCut heightFixtureSecondCut heightFixtureCut_height38
    heightFixtureSecondCut_height38
  · exact heightFixtureMeet_eq

example : rationalPointHeightBound ((1 : ℚ) / 2, -heightFixtureBound) 5 306 :=
  heightFixturePoint_height

example : rationalHeight ((1 : ℚ) / 2) ≤ 2 := heightFixtureHalf_height_le

example : rationalHeight heightFixtureBound = 2 := by
  change max 2 1 = 2
  norm_num

end TDA.Persistence.RationalSliceMatching
