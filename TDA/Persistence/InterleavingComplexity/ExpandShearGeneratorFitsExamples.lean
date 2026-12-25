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

private theorem shearExampleSlotBirthEq (i j : Fin 2) (t : Fin 3) :
    realBirth shearExampleFamily i (shearExampleSlot t) =
      realBirth shearExampleFamily j t := by
  funext d
  fin_cases t <;> fin_cases d <;>
    norm_num [shearExampleSlot, shearExampleFamily, shearExampleBirthP,
      shearExampleBirthQ, realBirth]

def shearExampleGeneratorLiftFits :
    fits 0 (gen (presentation shearExampleFamily)) (gen (presentation shearExampleFamily))
      shearExampleGeneratorLift := by
  intro y x hyx d
  have hslot : shearExampleGeneratorSlot y = shearExampleSlot (shearExampleGeneratorSlot x) := by
    by_contra hne
    apply hyx
    simp [shearExampleGeneratorLift, hne]
  have hgen (z : G (presentation shearExampleFamily)) :
      gen (presentation shearExampleFamily) z =
        realBirth shearExampleFamily (shearExampleGeneratorSummand z)
          (shearExampleGeneratorSlot z) := by
    calc
      gen (presentation shearExampleFamily) z =
          gen (presentation shearExampleFamily)
            (idx (shearExampleGeneratorSummand z) (shearExampleGeneratorSlot z)) :=
        congrArg (gen (presentation shearExampleFamily)) (shearExampleGeneratorIndex z)
      _ = realBirth shearExampleFamily (shearExampleGeneratorSummand z)
          (shearExampleGeneratorSlot z) := by simp only [gen_presentation_idx]
  have hgrade : gen (presentation shearExampleFamily) y =
      gen (presentation shearExampleFamily) x := by
    funext c
    calc
      gen (presentation shearExampleFamily) y c =
          realBirth shearExampleFamily (shearExampleGeneratorSummand y)
            (shearExampleGeneratorSlot y) c := congrFun (hgen y) c
      _ = realBirth shearExampleFamily (shearExampleGeneratorSummand x)
          (shearExampleGeneratorSlot x) c := by
            rw [hslot]
            exact congrFun (shearExampleSlotBirthEq (shearExampleGeneratorSummand y)
              (shearExampleGeneratorSummand x) (shearExampleGeneratorSlot x)) c
      _ = gen (presentation shearExampleFamily) x c := (congrFun (hgen x) c).symm
  simpa [CoordinateShift.translation] using (congrFun hgrade d).le

end TDA.Persistence.InterleavingComplexity.Examples
