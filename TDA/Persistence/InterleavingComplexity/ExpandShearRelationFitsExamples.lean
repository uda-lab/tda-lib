import TDA.Persistence.InterleavingComplexity.ExpandShearDataExamples

set_option autoImplicit false
set_option linter.defProp false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

private theorem shearExampleRelationIndex (r : R (presentation shearExampleFamily)) :
    r = ridx (shearExampleRelationSummand r) (shearExampleRelationFirstSlot r)
      (shearExampleRelationSecondSlot r) := by
  apply Fin.ext
  simp only [ridx_value, shearExampleRelationSummand, shearExampleRelationFirstSlot,
    shearExampleRelationSecondSlot]
  omega

private theorem shearExampleSlotBirthEq (i j : Fin 2) (t : Fin 3) :
    realBirth shearExampleFamily i (shearExampleSlot t) =
      realBirth shearExampleFamily j t := by
  funext d
  fin_cases t <;> fin_cases d <;>
    norm_num [shearExampleSlot, shearExampleFamily, shearExampleBirthP,
      shearExampleBirthQ, realBirth]

private theorem shearExampleRelationGradeExpansion (r : R (presentation shearExampleFamily)) :
    rel (presentation shearExampleFamily) r =
      fun d => max
        (realBirth shearExampleFamily (shearExampleRelationSummand r)
          (shearExampleRelationFirstSlot r) d)
        (realBirth shearExampleFamily (shearExampleRelationSummand r)
          (shearExampleRelationSecondSlot r) d) := by
  calc
    rel (presentation shearExampleFamily) r =
        rel (presentation shearExampleFamily)
          (ridx (shearExampleRelationSummand r) (shearExampleRelationFirstSlot r)
            (shearExampleRelationSecondSlot r)) :=
      congrArg (rel (presentation shearExampleFamily)) (shearExampleRelationIndex r)
    _ = _ := by simp only [rel_presentation_ridx]

def shearExampleRelationLiftFits :
    fits 0 (rel (presentation shearExampleFamily)) (rel (presentation shearExampleFamily))
      shearExampleRelationLift := by
  intro y x hyx d
  have hfirst : shearExampleRelationFirstSlot y =
      shearExampleSlot (shearExampleRelationFirstSlot x) := by
    by_contra hne
    apply hyx
    simp [shearExampleRelationLift, hne]
  have hsecond : shearExampleRelationSecondSlot y =
      shearExampleSlot (shearExampleRelationSecondSlot x) := by
    by_contra hne
    apply hyx
    simp [shearExampleRelationLift, hne]
  have hgrade : rel (presentation shearExampleFamily) y =
      rel (presentation shearExampleFamily) x := by
    funext c
    calc
      rel (presentation shearExampleFamily) y c =
          max (realBirth shearExampleFamily (shearExampleRelationSummand y)
            (shearExampleRelationFirstSlot y) c)
            (realBirth shearExampleFamily (shearExampleRelationSummand y)
              (shearExampleRelationSecondSlot y) c) :=
        congrFun (shearExampleRelationGradeExpansion y) c
      _ = max (realBirth shearExampleFamily (shearExampleRelationSummand x)
            (shearExampleRelationFirstSlot x) c)
            (realBirth shearExampleFamily (shearExampleRelationSummand x)
              (shearExampleRelationSecondSlot x) c) := by
        rw [hfirst, hsecond]
        exact congrArg₂ max
          (congrFun (shearExampleSlotBirthEq (shearExampleRelationSummand y)
            (shearExampleRelationSummand x) (shearExampleRelationFirstSlot x)) c)
          (congrFun (shearExampleSlotBirthEq (shearExampleRelationSummand y)
            (shearExampleRelationSummand x) (shearExampleRelationSecondSlot x)) c)
      _ = rel (presentation shearExampleFamily) x c :=
        (congrFun (shearExampleRelationGradeExpansion x) c).symm
  simpa [CoordinateShift.translation] using (congrFun hgrade d).le

end TDA.Persistence.InterleavingComplexity.Examples
