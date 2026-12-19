import TDA.Persistence.RationalPresentationInput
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

namespace GradedFree

variable {R : Type u} [Ring R] {P : Type v} [Preorder P]

/-- Rename each generator occurrence through an equivalence. -/
def GradedGenerators.rename (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) : GradedGenerators.{v,w} P where
  Carrier := β
  grade := W.grade ∘ e

private def availableEquiv (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) (a : P) :
    {g : β // (W.rename e).grade g ≤ a} ≃ {g : W.Carrier // W.grade g ≤ a} where
  toFun g := ⟨e g.1, by simpa [GradedGenerators.rename] using g.2⟩
  invFun g := ⟨e.symm g.1, by simpa [GradedGenerators.rename] using g.2⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv g := by apply Subtype.ext; simp

private noncomputable def renameFiberEquiv (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) (a : P) :
    fiber (R := R) (W.rename e) a ≃ₗ[R] fiber (R := R) W a :=
  ((fiberEquiv (R := R) (W.rename e) a) ≪≫ₗ
    Finsupp.domLCongr (availableEquiv W e a)) ≪≫ₗ
    (fiberEquiv (R := R) W a).symm

@[simp] private theorem renameFiberEquiv_val (W : GradedGenerators.{v,w} P)
    {β : Type w} (e : β ≃ W.Carrier) (a : P)
    (x : fiber (R := R) (W.rename e) a) (j : W.Carrier) :
    (renameFiberEquiv (R := R) W e a x).val j = x.val (e.symm j) := by
  classical
  let A := {g : W.Carrier // W.grade g ≤ a}
  let B := {g : (W.rename e).Carrier // (W.rename e).grade g ≤ a}
  let E : B ≃ A := availableEquiv W e a
  change ((Finsupp.supportedEquivFinsupp (R := R) {g | W.grade g ≤ a}).symm
      (Finsupp.equivMapDomain E
        (Finsupp.subtypeDomain
          (fun g : (W.rename e).Carrier => (W.rename e).grade g ≤ a) x.val))).val j =
    x.val (e.symm j)
  by_cases hj : W.grade j ≤ a
  · simp [availableEquiv, GradedGenerators.rename, B, E,
      Finsupp.extendDomain, Finsupp.equivMapDomain_apply,
      Finsupp.subtypeDomain_apply, hj]
  · have hnot : ¬ (W.rename e).grade (e.symm j) ≤ a := by
      simpa [GradedGenerators.rename] using hj
    have hx : x.val (e.symm j) = 0 := by
      exact (Finsupp.mem_supported' R x.val).mp x.property (e.symm j) hnot
    simpa [Finsupp.extendDomain, availableEquiv, GradedGenerators.rename,
      Finsupp.equivMapDomain_apply, Finsupp.subtypeDomain_apply, hj] using hx.symm

@[simp] private theorem renameFiberEquiv_symm_val (W : GradedGenerators.{v,w} P)
    {β : Type w} (e : β ≃ W.Carrier) (a : P)
    (x : fiber (R := R) W a) (j : (W.rename e).Carrier) :
    ((renameFiberEquiv (R := R) W e a).symm x).val j = x.val (e j) := by
  have h := renameFiberEquiv_val (R := R) W e a
    ((renameFiberEquiv (R := R) W e a).symm x) (e j)
  simpa using h.symm

/-- The free persistence modules of a family and its renaming are naturally isomorphic. -/
noncomputable def renameModuleIso (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) :
    module (R := R) (W.rename e) ≅ module (R := R) W where
  hom := {
    app a := ModuleCat.ofHom (renameFiberEquiv (R := R) W e a).toLinearMap
    naturality := by
      intro a b f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      change (renameFiberEquiv (R := R) W e b
          (structureMapLinear (module (R := R) (W.rename e)) (leOfHom f) x)).val j =
        (structureMapLinear (module (R := R) W) (leOfHom f)
          ((renameFiberEquiv (R := R) W e a) x)).val j
      simp [renameFiberEquiv_val, structureMapLinear, structureMap, module]
  }
  inv := {
    app a := ModuleCat.ofHom (renameFiberEquiv (R := R) W e a).symm.toLinearMap
    naturality := by
      intro a b f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      change ((renameFiberEquiv (R := R) W e b).symm
          (structureMapLinear (module (R := R) W) (leOfHom f) x)).val j =
        (structureMapLinear (module (R := R) (W.rename e)) (leOfHom f)
          ((renameFiberEquiv (R := R) W e a).symm x)).val j
      simp [renameFiberEquiv_symm_val, structureMapLinear, structureMap, module]
  }
  hom_inv_id := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (renameFiberEquiv (R := R) W e a).symm_apply_apply x
  inv_hom_id := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (renameFiberEquiv (R := R) W e a).apply_symm_apply x

/-- Renaming sends a birth generator to the same original occurrence. -/
theorem renameModuleIso_birth (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) (g : (W.rename e).Carrier) :
    (renameModuleIso (R := R) W e).hom.app (W.grade (e g))
      (birth (R := R) (W.rename e) g) =
        birth (R := R) W (e g) := by
  classical
  apply Subtype.ext
  apply Finsupp.ext
  intro j
  change (renameFiberEquiv (R := R) W e (W.grade (e g))
      (birth (R := R) (W.rename e) g)).val j =
    (birth (R := R) W (e g)).val j
  rw [renameFiberEquiv_val]
  unfold GradedFree.birth GradedFree.generator
  change (Finsupp.single g (1 : R)) (e.symm j) =
    (Finsupp.single (e g) (1 : R)) j
  rw [Finsupp.single_apply, Finsupp.single_apply]
  have hindices : g = e.symm j ↔ e g = j := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      exact e.injective (by simpa using h)
  rw [hindices]

end GradedFree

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
    change (GradedFree.renameFiberEquiv (R := ZMod 2)
        X.toMatrixPresentation.generators γG (X'.toMatrixPresentation.relationGrade i)
        (X'.toMatrixPresentation.relationVector i)).val j =
      (X.toMatrixPresentation.relationVector (ρ i)).val j
    rw [GradedFree.renameFiberEquiv_val]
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
