import TDA.Persistence.RationalPresentationInput
import TDA.Persistence.GradedFreeRename
import TDA.Persistence.AffineSliceMatching

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Occurrence reindexing for rational matrix presentations

Permuting relation rows and generator columns transports the corresponding graded free
modules and their relation map. The induced cokernel isomorphism preserves every slice.
-/

universe u v w

namespace TDA.Persistence

open CategoryTheory CategoryTheory.Limits

namespace RationalPresentationInput

/-- Reindex all row and column occurrences of a validated raw presentation. -/
def ValidatedPresentation.permuteRowsColumns (X : RationalPresentationInput.ValidatedPresentation)
    (ρ : Equiv.Perm (Fin X.raw.relationCount))
    (γ : Equiv.Perm (Fin X.raw.generatorCount)) :
    RationalPresentationInput.ValidatedPresentation where
  raw := {
    generatorCount := X.raw.generatorCount
    relationCount := X.raw.relationCount
    generatorGrade := fun j c => X.raw.generatorGrade (γ j) c
    relationGrade := fun i c => X.raw.relationGrade (ρ i) c
    coefficients := fun i j => X.raw.coefficients (ρ i) (γ j)
  }
  support := by
    intro i j hij c
    exact X.support (ρ i) (γ j) hij c

private noncomputable def generatorsIso (X : ValidatedPresentation)
    (γ : Equiv.Perm (Fin X.raw.generatorCount)) :
    GradedFree.module (R := ZMod 2)
        (X.permuteRowsColumns (Equiv.refl _) γ).toMatrixPresentation.generators ≅
      GradedFree.module (R := ZMod 2) X.toMatrixPresentation.generators :=
  GradedFree.renameModuleIso X.toMatrixPresentation.generators γ

private noncomputable def relationsIso (X : ValidatedPresentation)
    (ρ : Equiv.Perm (Fin X.raw.relationCount)) :
    GradedFree.module (R := ZMod 2)
        (X.permuteRowsColumns ρ (Equiv.refl _)).toMatrixPresentation.relations ≅
      GradedFree.module (R := ZMod 2) X.toMatrixPresentation.relations :=
  GradedFree.renameModuleIso X.toMatrixPresentation.relations ρ

private theorem relationMap_square (X : ValidatedPresentation)
    (ρ : Equiv.Perm (Fin X.raw.relationCount))
    (γ : Equiv.Perm (Fin X.raw.generatorCount)) :
    (X.permuteRowsColumns ρ γ).toMatrixPresentation.toPresentation.relationMap ≫
        (generatorsIso X γ).hom =
      (relationsIso X ρ).hom ≫ X.toMatrixPresentation.toPresentation.relationMap := by
  classical
  let X' := X.permuteRowsColumns ρ γ
  let G := X.toMatrixPresentation.generators
  let R := X.toMatrixPresentation.relations
  let G' := X'.toMatrixPresentation.generators
  let R' := X'.toMatrixPresentation.relations
  let D := X.toMatrixPresentation.toPresentation
  let D' := X'.toMatrixPresentation.toPresentation
  let eG := generatorsIso X γ
  let eR := relationsIso X ρ
  let γG : Fin X.raw.generatorCount ≃ G.Carrier := by
    simpa [G, MatrixPresentation.generators] using γ
  let s : ∀ i : R'.Carrier, (GradedFree.module (R := ZMod 2) G).obj (R'.grade i) :=
    fun i => eG.hom.app (R'.grade i)
      (D'.relationMap.app (R'.grade i) (GradedFree.birth R' i))
  have hleft : D'.relationMap ≫ eG.hom =
      GradedFree.lift (R := ZMod 2) R' (GradedFree.module (R := ZMod 2) G) s := by
    apply GradedFree.lift_unique (R := ZMod 2) R'
    intro i
    rfl
  have hrow (i : Fin X.raw.relationCount) :
      eG.hom.app (X'.toMatrixPresentation.relationGrade i)
        (X'.toMatrixPresentation.relationVector i) =
        X.toMatrixPresentation.relationVector (ρ i) := by
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    change Fin X.raw.generatorCount at j
    change ((GradedFree.renameModuleIso (R := ZMod 2)
        X.toMatrixPresentation.generators γG).hom.app
        (X'.toMatrixPresentation.relationGrade i)
        (X'.toMatrixPresentation.relationVector i)).val j =
      (X.toMatrixPresentation.relationVector (ρ i)).val j
    rw [GradedFree.renameModuleIso_apply_val]
    change X'.toMatrixPresentation.coefficients i (γG.symm j) =
      X.toMatrixPresentation.coefficients (ρ i) j
    simp only [X', ValidatedPresentation.permuteRowsColumns,
      ValidatedPresentation.toMatrixPresentation]
    exact congrArg (fun col => X.raw.coefficients (ρ i) col)
      (γ.apply_symm_apply j)
  have hright : eR.hom ≫ D.relationMap =
      GradedFree.lift (R := ZMod 2) R' (GradedFree.module (R := ZMod 2) G) s := by
    apply GradedFree.lift_unique (R := ZMod 2) R'
    intro i
    change Fin X.raw.relationCount at i
    have hbirth : eR.hom.app (R'.grade i) (GradedFree.birth R' i) =
        GradedFree.birth R (ρ i) := by
      change (GradedFree.renameModuleIso (R := ZMod 2)
          X.toMatrixPresentation.relations ρ).hom.app
          (X.toMatrixPresentation.relations.grade (ρ i))
          (GradedFree.birth
            (GradedFree.GradedGenerators.rename X.toMatrixPresentation.relations ρ) i) =
        GradedFree.birth X.toMatrixPresentation.relations (ρ i)
      exact GradedFree.renameModuleIso_birth (R := ZMod 2)
        X.toMatrixPresentation.relations ρ i
    change X.toMatrixPresentation.toPresentation.relationMap.app
        (X.toMatrixPresentation.relationGrade (ρ i))
      (eR.hom.app (R'.grade i) (GradedFree.birth R' i)) =
        eG.hom.app (R'.grade i)
          (X'.toMatrixPresentation.toPresentation.relationMap.app
            (X'.toMatrixPresentation.relationGrade i)
            (GradedFree.birth X'.toMatrixPresentation.relations i))
    rw [hbirth]
    rw [MatrixPresentation.toPresentation_relation_at_birth,
      MatrixPresentation.toPresentation_relation_at_birth]
    exact (hrow i).symm
  change D'.relationMap ≫ eG.hom = eR.hom ≫ D.relationMap
  rw [hleft, hright]

private def sliceRestrictionFunctor (L : PositiveAffineLine 2) :
    PModule.{0,0,0} (ZMod 2) (Fin 2 → ℝ) ⥤ PModule.{0,0,0} (ZMod 2) ℝ :=
  (Functor.whiskeringLeft ℝ (Fin 2 → ℝ) (ModuleCat.{0} (ZMod 2))).obj
    L.orderHom.toFunctor

/-- Permuting relation rows and generator columns preserves the presented coordinate module. -/
noncomputable def ValidatedPresentation.permuteRowsColumns_presentedIso
    (X : ValidatedPresentation) (ρ : Equiv.Perm (Fin X.raw.relationCount))
    (γ : Equiv.Perm (Fin X.raw.generatorCount)) :
    (X.permuteRowsColumns ρ γ).presentedModule ≅ X.presentedModule := by
  let X' := X.permuteRowsColumns ρ γ
  exact cokernel.mapIso X'.toMatrixPresentation.toPresentation.relationMap
    X.toMatrixPresentation.toPresentation.relationMap
    (relationsIso X ρ) (generatorsIso X γ) (relationMap_square X ρ γ)

/-- Every ordinary barcode on a positive affine slice is unchanged by row and column order. -/
theorem ValidatedPresentation.permuteRowsColumns_ordinarySliceBarcode
    (X : ValidatedPresentation) (ρ : Equiv.Perm (Fin X.raw.relationCount))
    (γ : Equiv.Perm (Fin X.raw.generatorCount)) (L : PositiveAffineLine 2) :
    L.ordinarySliceBarcode (X.permuteRowsColumns ρ γ).presentedModule
        (X.permuteRowsColumns ρ γ).presentedModule_finitelyPresented =
      L.ordinarySliceBarcode X.presentedModule X.presentedModule_finitelyPresented := by
  let X' := X.permuteRowsColumns ρ γ
  let e := X.permuteRowsColumns_presentedIso ρ γ
  let eSlice := (sliceRestrictionFunctor L).mapIso e
  let B := L.ordinarySliceBarcode X.presentedModule X.presentedModule_finitelyPresented
  have hB : B.IsPositive := L.ordinarySliceBarcode_isPositive X.presentedModule
    X.presentedModule_finitelyPresented
  have eRealize : reindex L.orderHom X'.presentedModule ≅
      RealBarcode.realize (k := ZMod 2) B :=
    eSlice ≪≫ L.ordinarySliceBarcode_realizationIso
      X.presentedModule X.presentedModule_finitelyPresented
  exact L.ordinarySliceBarcode_eq_of_realizationIso X'.presentedModule
    X'.presentedModule_finitelyPresented B hB eRealize

/-- The matching distance is unchanged by independently permuting both raw presentations. -/
theorem sliceMatchingDistance_permuteRowsColumns
    (X Y : ValidatedPresentation)
    (ρX : Equiv.Perm (Fin X.raw.relationCount))
    (γX : Equiv.Perm (Fin X.raw.generatorCount))
    (ρY : Equiv.Perm (Fin Y.raw.relationCount))
    (γY : Equiv.Perm (Fin Y.raw.generatorCount)) :
    sliceMatchingDistance X.presentedModule Y.presentedModule
        X.presentedModule_finitelyPresented Y.presentedModule_finitelyPresented =
      sliceMatchingDistance (X.permuteRowsColumns ρX γX).presentedModule
        (Y.permuteRowsColumns ρY γY).presentedModule
        (X.permuteRowsColumns ρX γX).presentedModule_finitelyPresented
        (Y.permuteRowsColumns ρY γY).presentedModule_finitelyPresented := by
  exact sliceMatchingDistance_congr
    X.presentedModule Y.presentedModule
    (X.permuteRowsColumns ρX γX).presentedModule
    (Y.permuteRowsColumns ρY γY).presentedModule
    X.presentedModule_finitelyPresented Y.presentedModule_finitelyPresented
    (X.permuteRowsColumns ρX γX).presentedModule_finitelyPresented
    (Y.permuteRowsColumns ρY γY).presentedModule_finitelyPresented
    (X.permuteRowsColumns_presentedIso ρX γX).symm
    (Y.permuteRowsColumns_presentedIso ρY γY).symm

end RationalPresentationInput

end TDA.Persistence
