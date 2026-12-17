import TDA.Persistence.MatrixPresentationBarcode
import TDA.Persistence.HookProjective
import TDA.Persistence.IntervalCompatibility
import TDA.Persistence.RealBarcodeRankUniqueness
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationIntervalExamples

open CategoryTheory CategoryTheory.Limits
open scoped Classical

/-- A one-generator, one-relation matrix presenting the interval from zero to one. -/
abbrev oneBarMatrix : MatrixPresentation ℚ ℝ 1 1 where
  generatorGrade _ := 0
  relationGrade _ := 1
  coefficients _ _ := 1
  support _ _ _ := by norm_num

private noncomputable abbrev D : GradedFree.Presentation (R := ℚ) (P := ℝ) where
  generators := oneBarMatrix.generators
  relations := oneBarMatrix.relations
  relationMap := GradedFree.lift (R := ℚ) oneBarMatrix.relations
    (GradedFree.module oneBarMatrix.generators) oneBarMatrix.relationVector

private theorem D_eq_matrix_toPresentation : D = oneBarMatrix.toPresentation := rfl
private noncomputable abbrev H : PModule ℚ ℝ := Hook.module (k := ℚ) 0 1
private noncomputable abbrev Q : PModule ℚ ℝ := D.presented

private theorem birth_le_death : (0 : ℝ) ≤ 1 := by norm_num

private theorem finOne_eq_zero (i : Fin 1) : i = 0 :=
  Fin.ext (by have := i.isLt; omega)

private abbrev generatorZero : Fin 1 := 0
private abbrev relationZero : Fin 1 := 0

private theorem generatorIndex_eq_zero (i : D.generators.Carrier) : i = generatorZero := by
  change (i : Fin 1) = (0 : Fin 1)
  exact finOne_eq_zero i

private theorem relationIndex_eq_zero (i : D.relations.Carrier) : i = relationZero := by
  change (i : Fin 1) = (0 : Fin 1)
  exact finOne_eq_zero i

private theorem generatorGradeZero :
    oneBarMatrix.generators.grade generatorZero = (0 : ℝ) := by
  rfl

private theorem D_generatorGradeZero :
    D.generators.grade generatorZero = (0 : ℝ) := by
  rfl

private theorem D_relationGradeOne :
    D.relations.grade relationZero = (1 : ℝ) := by
  rfl

private theorem generator_le_relation :
    D.generators.grade generatorZero ≤ D.relations.grade relationZero := by
  rw [D_generatorGradeZero, D_relationGradeOne]
  exact birth_le_death

private theorem relationGradeOne :
    oneBarMatrix.relations.grade relationZero = (1 : ℝ) := by
  rfl

private theorem relation_birth_eq_generator_transition :
    D.relationMap.app (D.relations.grade relationZero)
        (GradedFree.birth D.relations relationZero) =
      structureMapLinear (GradedFree.module D.generators) generator_le_relation
        (GradedFree.birth D.generators generatorZero) := by
  change (GradedFree.lift (R := ℚ) D.relations (GradedFree.module D.generators)
    oneBarMatrix.relationVector).app (D.relations.grade relationZero)
      (GradedFree.birth D.relations relationZero) = _
  have hlift := GradedFree.lift_birth (R := ℚ) D.relations
    (GradedFree.module D.generators) oneBarMatrix.relationVector relationZero
  rw [hlift]
  apply Subtype.ext
  apply Finsupp.ext
  intro j
  have hj : j = (0 : Fin 1) := finOne_eq_zero j
  subst j
  simp only [MatrixPresentation.relationVector_apply]
  simp [GradedFree.structureMap_apply, GradedFree.birth, GradedFree.generator,
    oneBarMatrix, generatorZero]
  change (1 : ℚ) = Finsupp.single generatorZero (1 : ℚ) 0
  rw [Finsupp.single_apply]
  simp [generatorZero]

private theorem oneBarGenerator_dies :
    structureMapLinear Q birth_le_death
      (D.cover.app 0 (GradedFree.birth D.generators generatorZero)) = 0 := by
  have hrel :
      (D.cover.app (D.relations.grade relationZero)).hom
        ((D.relationMap.app (D.relations.grade relationZero)).hom
          (GradedFree.birth D.relations relationZero)) = 0 := by
    have h := congrArg
      (fun α => (α.app (D.relations.grade relationZero)).hom
        (GradedFree.birth D.relations relationZero))
      D.relations_vanish
    change (D.cover.app (D.relations.grade relationZero)).hom
      ((D.relationMap.app (D.relations.grade relationZero)).hom
        (GradedFree.birth D.relations relationZero)) = 0 at h
    exact h
  have hnat := congrArg (fun f => f (GradedFree.birth D.generators generatorZero))
    (D.cover.naturality (homOfLE generator_le_relation))
  change (D.cover.app (D.relations.grade relationZero)).hom
      (structureMapLinear (GradedFree.module D.generators) generator_le_relation
        (GradedFree.birth D.generators generatorZero)) =
    structureMapLinear Q generator_le_relation
      (D.cover.app (D.generators.grade generatorZero)
        (GradedFree.birth D.generators generatorZero)) at hnat
  rw [← relation_birth_eq_generator_transition, hrel] at hnat
  cases D_generatorGradeZero
  cases D_relationGradeOne
  exact hnat.symm

private theorem hookTransition_zero :
    structureMapLinear H birth_le_death = 0 := by
  apply (SupportInterval.structureMap_eq_zero_iff
    (Hook.support (0 : ℝ) 1) (Hook.support_ordConnected (0 : ℝ) 1)
    birth_le_death).2
  rintro ⟨_, hdeath⟩
  simp [Hook.support] at hdeath

private theorem hookTransition_zero_at_grades :
    structureMapLinear H generator_le_relation = 0 := by
  have hproof : generator_le_relation = birth_le_death := Subsingleton.elim _ _
  rw [hproof]
  exact hookTransition_zero

private noncomputable def hookBirth : H.obj 0 :=
  SupportInterval.one (Hook.support (0 : ℝ) 1)
    (Hook.birth_mem (show (0 : ℝ) < 1 by norm_num))

private noncomputable def generatorToHook :
    GradedFree.module D.generators ⟶ H :=
  GradedFree.lift (R := ℚ) D.generators H (fun _ => hookBirth)

private theorem generatorToHook_killsRelations : D.relationMap ≫ generatorToHook = 0 := by
  have hkill' : D.relationMap ≫ generatorToHook =
      GradedFree.lift (R := ℚ) D.relations H (fun _ => 0) := by
    apply GradedFree.lift_unique (R := ℚ) D.relations H (fun _ => 0)
    intro i
    have hi : i = relationZero := relationIndex_eq_zero i
    subst i
    have hnat := congrArg
      (fun q => q (GradedFree.birth D.generators generatorZero))
      (generatorToHook.naturality (homOfLE generator_le_relation))
    change (generatorToHook.app (D.relations.grade relationZero)).hom
        (structureMapLinear (GradedFree.module D.generators) generator_le_relation
          (GradedFree.birth D.generators generatorZero)) =
      structureMapLinear H generator_le_relation
        ((generatorToHook.app (D.generators.grade generatorZero)).hom
          (GradedFree.birth D.generators generatorZero)) at hnat
    change (generatorToHook.app (D.relations.grade relationZero)).hom
        ((D.relationMap.app (D.relations.grade relationZero)).hom
          (GradedFree.birth D.relations relationZero)) = 0
    rw [relation_birth_eq_generator_transition, hnat, hookTransition_zero_at_grades]
    simp
  have hzero : GradedFree.lift (R := ℚ) D.relations H (fun _ => 0) = 0 := by
    symm
    apply GradedFree.lift_unique (R := ℚ) D.relations H (fun _ => 0)
    intro i
    simp only [NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact hkill'.trans hzero

private noncomputable def presentationToHook : Q ⟶ H :=
  D.desc generatorToHook generatorToHook_killsRelations

private noncomputable def hookToPresentation : H ⟶ Q :=
  Hook.fromGenerator (show (0 : ℝ) < 1 by norm_num) Q
    (D.cover.app 0 (GradedFree.birth D.generators generatorZero)) oneBarGenerator_dies

private theorem presentationToHook_birth :
    (presentationToHook.app 0).hom
      (D.cover.app 0 (GradedFree.birth D.generators generatorZero)) =
      SupportInterval.one (Hook.support (0 : ℝ) 1)
        (Hook.birth_mem (show (0 : ℝ) < 1 by norm_num)) := by
  have h := D.cover_desc generatorToHook generatorToHook_killsRelations
  have heval := congrArg (fun α => (α.app (D.generators.grade generatorZero)).hom
      (GradedFree.birth D.generators generatorZero)) h
  have heval' :
      (presentationToHook.app (D.generators.grade generatorZero)).hom
        ((D.cover.app (D.generators.grade generatorZero)).hom
          (GradedFree.birth D.generators generatorZero)) =
      (generatorToHook.app (D.generators.grade generatorZero)).hom
        (GradedFree.birth D.generators generatorZero) := by
    simpa only [presentationToHook, NatTrans.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply] using heval
  have hgen : (generatorToHook.app (D.generators.grade generatorZero)).hom
      (GradedFree.birth D.generators generatorZero) = hookBirth := by
    change (GradedFree.lift (R := ℚ) D.generators H (fun _ => hookBirth)).app
        (D.generators.grade generatorZero) (GradedFree.birth D.generators generatorZero) = _
    simpa [D_generatorGradeZero] using
      (GradedFree.lift_birth (R := ℚ) D.generators H (fun _ => hookBirth) generatorZero)
  cases D_generatorGradeZero
  cases generatorGradeZero
  exact heval'.trans hgen

private theorem hookToPresentation_birth :
    (hookToPresentation.app 0).hom
      (SupportInterval.one (Hook.support (0 : ℝ) 1)
        (Hook.birth_mem (show (0 : ℝ) < 1 by norm_num))) =
      D.cover.app 0 (GradedFree.birth D.generators generatorZero) := by
  simpa [hookToPresentation] using
    (Hook.fromGenerator_birth (k := ℚ) (show (0 : ℝ) < 1 by norm_num) Q
      (D.cover.app 0 (GradedFree.birth D.generators generatorZero))
      oneBarGenerator_dies)

private noncomputable def presentationHookIso : Q ≅ H where
  hom := presentationToHook
  inv := hookToPresentation
  hom_inv_id := by
    letI : Epi D.cover := by
      change Epi (cokernel.π D.relationMap)
      infer_instance
    apply (cancel_epi D.cover).mp
    calc
      (D.cover ≫ presentationToHook) ≫ hookToPresentation =
          D.cover ≫ (presentationToHook ≫ hookToPresentation) :=
        Category.assoc _ _ _
      _ = D.cover := by
        let s : ∀ j : D.generators.Carrier, Q.obj (D.generators.grade j) := fun j =>
          D.cover.app (D.generators.grade j) (GradedFree.birth D.generators j)
        have hcover : D.cover = GradedFree.lift (R := ℚ) D.generators Q s := by
          exact GradedFree.lift_unique (R := ℚ) D.generators Q s D.cover
            (fun _ => rfl)
        have hcomp : D.cover ≫ (presentationToHook ≫ hookToPresentation) =
            GradedFree.lift (R := ℚ) D.generators Q s := by
          apply GradedFree.lift_unique (R := ℚ) D.generators Q s
          intro j
          have hj : j = generatorZero := generatorIndex_eq_zero j
          subst j
          change (hookToPresentation.app 0).hom
              ((presentationToHook.app 0).hom
                (D.cover.app 0 (GradedFree.birth D.generators generatorZero))) =
            D.cover.app 0 (GradedFree.birth D.generators generatorZero)
          rw [presentationToHook_birth, hookToPresentation_birth]
        exact hcomp.trans hcover.symm
      _ = D.cover ≫ 𝟙 Q := (Category.comp_id _).symm
  inv_hom_id := by
    apply Hook.hom_ext (k := ℚ) (show (0 : ℝ) < 1 by norm_num)
    change (presentationToHook.app 0).hom
        ((hookToPresentation.app 0).hom
          (SupportInterval.one (Hook.support (0 : ℝ) 1)
            (Hook.birth_mem (show (0 : ℝ) < 1 by norm_num)))) = _
    rw [hookToPresentation_birth]
    exact presentationToHook_birth

private noncomputable def hookIntervalIso : H ≅
    RealBarcode.intervalModule (k := ℚ) (0, (1 : WithTop ℝ)) := by
  let S := IntervalCompatibility.support (0, (1 : WithTop ℝ))
  have hs : Hook.support (0 : ℝ) 1 = S := by
    ext t
    simp [Hook.support, S, IntervalCompatibility.support, RealBarcode.alive, not_le]
  have heq : H = SupportInterval.module (k := ℚ) S
      (IntervalCompatibility.support_ordConnected (0, (1 : WithTop ℝ))) := by
    simp [H, Hook.module, hs]
  exact eqToIso heq ≪≫ IntervalCompatibility.intervalIso (k := ℚ)
    (0, (1 : WithTop ℝ))

private noncomputable def presentationIntervalIso : Q ≅
    RealBarcode.intervalModule (k := ℚ) (0, (1 : WithTop ℝ)) :=
  presentationHookIso ≪≫ hookIntervalIso

/-- The diagram with one finite interval from zero to one. -/
def finiteIntervalDiagram : Diagram ℝ where
  points := {(0, (1 : WithTop ℝ))}
  offDiagonal := by simp

private theorem finiteIntervalDiagram_positive : finiteIntervalDiagram.IsPositive := by
  intro p hp
  simp only [finiteIntervalDiagram, Multiset.mem_singleton] at hp
  rw [hp]
  norm_num

private noncomputable def intervalRealizationIso :
    RealBarcode.intervalModule (k := ℚ) (0, (1 : WithTop ℝ)) ≅
      RealBarcode.realize (k := ℚ) finiteIntervalDiagram := by
  have hlist : finiteIntervalDiagram.points.toList =
      [(0, (1 : WithTop ℝ))] := by simp [finiteIntervalDiagram]
  rw [RealBarcode.realize, hlist]
  refine NatIso.ofComponents (fun t => ?_) ?_
  · let e : RealBarcode.fiber (k := ℚ) (0, (1 : WithTop ℝ)) t ≃ₗ[ℚ]
        (∀ i : Fin 1, RealBarcode.fiber (k := ℚ)
          (([(0, (1 : WithTop ℝ))] : List (ℝ × WithTop ℝ)).get i) t) := {
      toFun := fun x i => by
        have hi : i = (0 : Fin 1) := finOne_eq_zero i
        subst i
        simpa using x
      invFun := fun f => by simpa using f (0 : Fin 1)
      left_inv := by intro x; simp
      right_inv := by
        intro f
        funext i
        have hi : i = (0 : Fin 1) := finOne_eq_zero i
        subst i
        simp
      map_add' := by
        intro x y
        funext i
        have hi : i = (0 : Fin 1) := finOne_eq_zero i
        subst i
        rfl
      map_smul' := by
        intro c x
        funext i
        have hi : i = (0 : Fin 1) := finOne_eq_zero i
        subst i
        rfl
    }
    exact e.toModuleIso
  · intro s t f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    have hi : i = (0 : Fin 1) := finOne_eq_zero i
    subst i
    rfl

/-- The actual ordinary barcode of `oneBarMatrix` is the singleton interval diagram. -/
theorem actual_interval_matrix_barcode :
    oneBarMatrix.ordinaryBarcode = finiteIntervalDiagram := by
  apply RealBarcode.realization_unique (k := ℚ)
    (oneBarMatrix.ordinaryBarcode) finiteIntervalDiagram
  · exact finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
      oneBarMatrix.toPresentation.presented oneBarMatrix.finitelyPresented_fromReal
  · exact finiteIntervalDiagram_positive
  · exact oneBarMatrix.ordinaryBarcode_realizationIso
  · simpa only [← D_eq_matrix_toPresentation] using
      presentationIntervalIso ≪≫ intervalRealizationIso

end TDA.Persistence.MatrixPresentationIntervalExamples
