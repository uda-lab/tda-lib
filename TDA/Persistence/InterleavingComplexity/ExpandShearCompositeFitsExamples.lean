import TDA.Persistence.InterleavingComplexity.ExpandShearDataExamples

set_option autoImplicit false
set_option linter.defProp false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

private theorem shearExampleGeneratorIndex (x : G (presentation shearExampleFamily)) :
    x = idx (shearExampleGeneratorSummand x) (shearExampleGeneratorSlot x) := by
  apply Fin.ext
  simp only [idx_value, shearExampleGeneratorSummand, shearExampleGeneratorSlot]
  omega

private theorem shearExampleRelationIndex (r : R (presentation shearExampleFamily)) :
    r = ridx (shearExampleRelationSummand r) (shearExampleRelationFirstSlot r)
      (shearExampleRelationSecondSlot r) := by
  apply Fin.ext
  simp only [ridx_value, shearExampleRelationSummand, shearExampleRelationFirstSlot,
    shearExampleRelationSecondSlot]
  omega

private theorem shearExampleGeneratorGradeExpansion (x : G (presentation shearExampleFamily)) :
    gen (presentation shearExampleFamily) x =
      realBirth shearExampleFamily (shearExampleGeneratorSummand x)
        (shearExampleGeneratorSlot x) := by
  calc
    gen (presentation shearExampleFamily) x =
        gen (presentation shearExampleFamily)
          (idx (shearExampleGeneratorSummand x) (shearExampleGeneratorSlot x)) :=
      congrArg (gen (presentation shearExampleFamily)) (shearExampleGeneratorIndex x)
    _ = realBirth shearExampleFamily (shearExampleGeneratorSummand x)
        (shearExampleGeneratorSlot x) := by simp only [gen_presentation_idx]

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

def shearExampleCompositeWitnessFits :
    fits (0 + 0) (gen (presentation shearExampleFamily)) (rel (presentation shearExampleFamily))
      shearExampleCompositeWitness := by
  intro r x hrx d
  have hcondition : shearExampleRelationSummand r = shearExampleGeneratorSummand x ∧
      shearExampleRelationFirstSlot r = 0 ∧ shearExampleRelationSecondSlot r = 2 ∧
        shearExampleGeneratorSlot x = 2 := by
    by_contra hne
    apply hrx
    simp [shearExampleCompositeWitness, hne]
  rcases hcondition with ⟨_, hfirst, hsecond, hslot⟩
  have hgrade : rel (presentation shearExampleFamily) r =
      gen (presentation shearExampleFamily) x := by
    funext c
    calc
      rel (presentation shearExampleFamily) r c =
          max (realBirth shearExampleFamily (shearExampleRelationSummand r)
            (shearExampleRelationFirstSlot r) c)
            (realBirth shearExampleFamily (shearExampleRelationSummand r)
              (shearExampleRelationSecondSlot r) c) :=
        congrFun (shearExampleRelationGradeExpansion r) c
      _ = realBirth shearExampleFamily (shearExampleGeneratorSummand x)
          (shearExampleGeneratorSlot x) c := by
        rw [hfirst, hsecond, hslot]
        simp [shearExampleFamily, shearExampleBirthP, realBirth]
      _ = gen (presentation shearExampleFamily) x c :=
        (congrFun (shearExampleGeneratorGradeExpansion x) c).symm
  simpa [CoordinateShift.translation] using (congrFun hgrade d).le

end TDA.Persistence.InterleavingComplexity.Examples
