import TDA.Persistence.MatrixPresentationBarcode
import TDA.Persistence.FinitePresentationReindex
import TDA.Persistence.AffineSliceMatching

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Regrading matrix presentations and affine slices

For a Galois connection, the matrix presentation regraded by its left adjoint
has the same relation map as the existing reindexed presentation. This identifies
their actual presented modules and ordinary slice barcodes.
-/

universe u v x

namespace TDA.Persistence

open CategoryTheory CategoryTheory.Limits

variable {k : Type u} [Field k] {P : Type v} [Preorder P]
    {Q : Type x} [Preorder Q] {g r : ℕ}

namespace MatrixPresentation

/-- The coefficient matrix makes the regraded relation map commute with the
free-module reindexing isomorphisms. -/
theorem toPresentation_regrade_relationMap_square
    (X : MatrixPresentation k P g r) (l : P → Q) (f : Q →o P)
    (h : GaloisConnection l f) :
    (X.regrade l h.monotone_l).toPresentation.relationMap ≫
        (GradedFree.reindexIso f l h X.generators).hom =
      (GradedFree.reindexIso f l h X.relations).hom ≫
        reindexNatTrans f X.toPresentation.relationMap := by
  classical
  let X' := X.regrade l h.monotone_l
  let D := X.toPresentation
  let D' := X'.toPresentation
  let eG := GradedFree.reindexIso (R := k) f l h X.generators
  let eR := GradedFree.reindexIso (R := k) f l h X.relations
  let T := reindex f (GradedFree.module (R := k) X.generators)
  let s : ∀ i : Fin r, T.obj (X'.relationGrade i) := fun i =>
    eG.hom.app (X'.relationGrade i)
      (D'.relationMap.app (X'.relationGrade i)
        (GradedFree.birth X'.relations i))
  have hleft : D'.relationMap ≫ eG.hom =
      GradedFree.lift (R := k) X'.relations T s := by
    apply GradedFree.lift_unique (R := k) X'.relations T s
    intro i
    rfl
  have hright : eR.hom ≫ reindexNatTrans f D.relationMap =
      GradedFree.lift (R := k) X'.relations T s := by
    apply GradedFree.lift_unique (R := k) X'.relations T s
    intro i
    let p := X.relationGrade i
    let q := l p
    have hpq : p ≤ f q := (h p q).mp le_rfl
    have hb : eR.hom.app q (GradedFree.birth X'.relations i) =
        GradedFree.generator X.relations i hpq := by
      change (GradedFree.reindexIso (R := k) f l h X.relations).hom.app
          (l (X.relationGrade i))
          (GradedFree.birth (X.relations.regrade l) i) = _
      exact GradedFree.reindexIso_generator (R := k) f l h X.relations
        (l (X.relationGrade i)) i le_rfl
    change (reindexNatTrans f D.relationMap).app q
        (eR.hom.app q (GradedFree.birth X'.relations i)) = s i
    rw [hb]
    have hnat := D.relationMap.naturality (homOfLE hpq)
    have hnat' := congrArg
      (fun m : (GradedFree.module (R := k) X.relations).obj p ⟶
          (GradedFree.module (R := k) X.generators).obj (f q) =>
        m (GradedFree.birth X.relations i)) hnat
    change D.relationMap.app (f q)
        ((GradedFree.module (R := k) X.relations).map (homOfLE hpq)
          (GradedFree.birth X.relations i)) =
      (GradedFree.module (R := k) X.generators).map (homOfLE hpq)
        (D.relationMap.app p (GradedFree.birth X.relations i)) at hnat'
    have hsource :
        (GradedFree.module (R := k) X.relations).map (homOfLE hpq)
            (GradedFree.birth X.relations i) =
          GradedFree.generator X.relations i hpq := by
      change structureMapLinear (GradedFree.module (R := k) X.relations)
        hpq (GradedFree.birth X.relations i) = _
      exact (GradedFree.generator_eq_structureMap (R := k) X.relations i hpq).symm
    rw [hsource] at hnat'
    change D.relationMap.app (f q)
        (GradedFree.generator X.relations i hpq) = s i
    rw [hnat']
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    dsimp only [s]
    change
      (structureMapLinear (GradedFree.module X.generators) hpq
          (D.relationMap.app p (GradedFree.birth X.relations i))).val j =
        (((GradedFree.reindexIso (R := k) f l h X.generators).hom.app q)
          (D'.relationMap.app q (GradedFree.birth X'.relations i))).val j
    rw [GradedFree.structureMap_apply, GradedFree.reindexIso_hom_val]
    have hrow₁ : D.relationMap.app p (GradedFree.birth X.relations i) =
        X.relationVector i := by
      exact GradedFree.Presentation.ofRelations_at_birth (R := k) X.generators
        X.relations (MatrixPresentation.relationVector X) i
    have hrow₂ : D'.relationMap.app q (GradedFree.birth X'.relations i) =
        X'.relationVector i := by
      exact GradedFree.Presentation.ofRelations_at_birth (R := k) X'.generators
        X'.relations (MatrixPresentation.relationVector X') i
    have hcoeff : (X.relationVector i).val j = (X'.relationVector i).val j := by
      simp [X', MatrixPresentation.relationVector_apply]
    exact (congrArg (fun z => z.val j) hrow₁).trans
      (hcoeff.trans (congrArg (fun z => z.val j) hrow₂).symm)
  simpa [D, D', X', MatrixPresentation.toPresentation] using
    hleft.trans hright.symm

/-- The presented module of a matrix regraded along a Galois left adjoint is
isomorphic to the restriction of the original presented module. -/
noncomputable def presented_regrade_iso (X : MatrixPresentation k P g r)
    (l : P → Q) (f : Q →o P) (h : GaloisConnection l f) :
    (X.regrade l h.monotone_l).toPresentation.presented ≅
      reindex f X.toPresentation.presented := by
  let X' := X.regrade l h.monotone_l
  let D := X.toPresentation
  let D' := X'.toPresentation
  let eG := GradedFree.reindexIso (R := k) f l h X.generators
  have hmatrix := toPresentation_regrade_relationMap_square X l f h
  have hpresentation := X.toPresentation.reindex_relationMap_square f l h
  simp only [MatrixPresentation.toPresentation_generators,
    MatrixPresentation.toPresentation_relations] at hpresentation
  have hmaps : D'.relationMap ≫ eG.hom =
      (D.reindex f l h).relationMap ≫ eG.hom := by
    calc
      _ = (GradedFree.reindexIso (R := k) f l h X.relations).hom ≫
          reindexNatTrans f D.relationMap := by
            simpa [D, D', X', eG, MatrixPresentation.toPresentation,
              MatrixPresentation.toPresentation_generators,
              MatrixPresentation.toPresentation_relations] using hmatrix
      _ = _ := by
        simpa [D, eG, MatrixPresentation.toPresentation] using hpresentation.symm
  have hrelationMap : D'.relationMap = (D.reindex f l h).relationMap :=
    (cancel_mono eG.hom).mp hmaps
  change cokernel D'.relationMap ≅ reindex f D.presented
  rw [hrelationMap]
  exact D.presentedReindexIso f l h

end MatrixPresentation

namespace PositiveAffineLine

variable {n : ℕ} [NeZero n]

/-- The entrance-time map as an order homomorphism. -/
noncomputable def entranceOrderHom (L : PositiveAffineLine n) : (Fin n → ℝ) →o ℝ where
  toFun := L.entrance
  monotone' := L.entrance_monotone

/-- The actual ordinary barcode of a matrix presentation restricted along the line
is the barcode of the same matrix regraded by entrance time. -/
theorem ordinarySliceBarcode_eq_matrixRegradeBarcode
    (L : PositiveAffineLine 2) (X : MatrixPresentation k (Fin 2 → ℝ) g r) :
    L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented =
      (X.regrade L.entranceOrderHom L.entranceOrderHom.monotone).ordinaryBarcode := by
  let X' := X.regrade L.entranceOrderHom L.entranceOrderHom.monotone
  apply L.ordinarySliceBarcode_eq_of_realizationIso
    X.toPresentation.presented X.finitelyPresented X'.ordinaryBarcode
    (finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
      X'.toPresentation.presented X'.finitelyPresented_fromReal)
  exact (MatrixPresentation.presented_regrade_iso X L.entranceOrderHom L.orderHom
    L.galoisConnection).symm ≪≫ X'.ordinaryBarcode_realizationIso

end PositiveAffineLine

end TDA.Persistence
