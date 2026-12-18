import TDA.Persistence.CompactSliceChartF2Data
import TDA.Persistence.MatrixPresentationEssentialCountRelationMap
import TDA.Persistence.MatrixPresentationEssentialCountFiber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open CategoryTheory

/-- The central F₂ regrading has a one-dimensional fiber at the generator grade. -/
theorem f2SharedRelation_centerFiberFinrank :
    Module.finrank (ZMod 2)
      (f2CenterPresentation.toPresentation.presented.obj 0) = 1 := by
  let X := f2CenterPresentation
  classical
  let eR : Fin 2 ≃ X.relations.Carrier := Equiv.refl _
  letI : Fintype X.relations.Carrier := Fintype.ofEquiv (Fin 2) eR
  have hg : ∀ j : Fin 1, X.generatorGrade j ≤ 0 := by
    intro j
    fin_cases j
    change compactSliceHeight (fun _ : Fin 2 => (0 : ℝ)) (1 / 2) 0 ≤ 0
    norm_num [compactSliceHeight]
  let e := MatrixPresentation.Internal.generatorFiberEquiv X 0 hg
  letI : FiniteDimensional (ZMod 2)
      ((GradedFree.module (R := ZMod 2) X.generators).obj 0) :=
    e.symm.finiteDimensional
  have hgen : Module.finrank (ZMod 2)
      ((GradedFree.module (R := ZMod 2) X.generators).obj 0) = 1 := by
    rw [e.finrank_eq]
    simp
  have hgrades : ∀ i : X.relations.Carrier,
      X.relations.grade i = (1 / 2 : ℝ) := by
    intro i
    fin_cases i
    · change compactSliceHeight (f2SharedRelationPresentation.relationGrade 0)
        (1 / 2) 0 = (1 / 2 : ℝ)
      norm_num [compactSliceHeight, f2SharedRelationPresentation]
    · change compactSliceHeight (f2SharedRelationPresentation.relationGrade 1)
        (1 / 2) 0 = (1 / 2 : ℝ)
      norm_num [compactSliceHeight, f2SharedRelationPresentation]
  have hset : {i : X.relations.Carrier | X.relations.grade i ≤ 0} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    rw [hgrades i]
    norm_num
  have hrel : Subsingleton ((GradedFree.module (R := ZMod 2) X.relations).obj 0) := by
    change Subsingleton (GradedFree.fiber (R := ZMod 2) X.relations 0)
    unfold GradedFree.fiber
    rw [hset, Finsupp.supported_empty]
    infer_instance
  have hmap : MatrixPresentation.Internal.relationMapAt X 0 = 0 := by
    ext x
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    simp
  have hrange : LinearMap.range (MatrixPresentation.Internal.relationMapAt X 0) = ⊥ := by
    rw [hmap, LinearMap.range_zero]
  have hquot : Module.finrank (ZMod 2)
      (((GradedFree.module (R := ZMod 2) X.generators).obj 0) ⧸
        LinearMap.range (MatrixPresentation.Internal.relationMapAt X 0)) = 1 := by
    rw [hrange]
    have h := Submodule.finrank_quotient_add_finrank
      (⊥ : Submodule (ZMod 2) ((GradedFree.module (R := ZMod 2) X.generators).obj 0))
    simpa [hgen] using h
  calc
    Module.finrank (ZMod 2) (X.toPresentation.presented.obj 0) =
        Module.finrank (ZMod 2)
          (((GradedFree.module (R := ZMod 2) X.generators).obj 0) ⧸
            LinearMap.range (MatrixPresentation.Internal.relationMapAt X 0)) :=
      (X.toPresentation.fiberIsoRangeQuotient 0).toLinearEquiv.finrank_eq
    _ = 1 := hquot

end TDA.Persistence
