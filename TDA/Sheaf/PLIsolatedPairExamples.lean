import TDA.Sheaf.PLProjectedImage
import TDA.Simplicial.SimplexAttachmentClientExamples

/-!
# Projected images of two isolated vertices

Shared fixture for the projection examples. The two vertex faces of two isolated vertices
form a closed cover with empty intersection, so the projected image splits as the sum of the
derived direct images of the two closed pieces.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory Set
open TDA.Simplicial TDA.Topology TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.PLIsolatedPairExamples

attribute [local instance] HasDerivedCategory.standard

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Two isolated vertices. -/
abbrev isolated : PreAbstractSimplicialComplex (Fin 2) :=
  SimplexAttachmentClientExamples.twoPoints.toPre

/-- The derived direct image of the constant sheaf on a closed piece is the derived direct image
of the constant sheaf along the restricted map. -/
def closedPieceImage {X : TopCat.{0}} (f : X ⟶ realLine) {A : Set X} (hA : IsClosed A) :
    (pushforwardPlus ℚ f).obj
      ((Plus.singleFunctor _ 0).obj (closedPieceConstant ℚ A (pointCoefficients ℚ))) ≅
      (pushforwardPlus ℚ (subspaceInclusion A ≫ f)).obj (constantCoefficients ℚ _) := by
  let i := subspaceInclusion A
  let P := TopologicalSheaf.pushforward (ModuleCat ℚ) i
  let H := Plus.singleFunctor _ 0 ⋙ pushforwardPlus ℚ f
  exact H.mapIso (P.mapIso (constShPullbackIso ℚ i (pointCoefficients ℚ))).symm ≪≫
    directImageRestrictionIso ℚ f hA

private def pairToFin : WalkingPair ≃ Fin 2 where
  toFun
    | WalkingPair.left => 0
    | WalkingPair.right => 1
  invFun i := if i = 0 then WalkingPair.left else WalkingPair.right
  left_inv j := by cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Given the derived direct image of each vertex piece along the projected height, the
projected image of the two isolated vertices is their sum. -/
def isolatedImage (p : Fin 2 → Plane) (u : UnitDir)
    (J : Fin 2 → Plus (TopologicalSheaf (ModuleCat.{0} ℚ) realLine))
    (piece : ∀ i : Fin 2,
      (pushforwardPlus ℚ (subspaceInclusion (X := TopCat.of (Realization isolated))
        (closedFace isolated {i}) ≫ realizationHeight isolated (heights p u))).obj
          (constantCoefficients ℚ _) ≅ J i) :
    projectedPlus ℚ isolated p u ≅ ⨁ J := by
  let A := closedFace isolated {0}
  let B := closedFace isolated {1}
  have cover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    have hx := x.property
    change x.val.weights.support ∈ SimplexAttachmentClientExamples.twoPoints.faces at hx
    simp only [SimplexAttachmentClientExamples.twoPoints, Finset.mem_insert,
      Finset.mem_singleton] at hx
    exact hx.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)
  have disjoint : IsEmpty (↥(A ∩ B)) := by
    rw [← closedFace_inter]
    refine ⟨fun x => x.val.val.support_weights_nonempty.ne_empty ?_⟩
    exact Finset.subset_empty.mp (x.property.trans (by decide))
  let X := TopCat.of (Realization isolated)
  let N := pointCoefficients ℚ
  let S := closedCoverConstantSequence ℚ (X := X) A B N
  have hA : IsClosed A := isClosed_closedFace _ _
  have hB : IsClosed B := isClosed_closedFace _ _
  have zero : IsZero S.X₃ := by
    change IsZero (closedPieceConstant ℚ (X := X) (A ∩ B) N)
    let incl := subspaceInclusion (X := X) (A ∩ B)
    exact (TopologicalSheaf.pushforward (ModuleCat ℚ) incl).map_isZero
      ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 fun x => isEmptyElim x)
  letI : IsIso S.f :=
    (closedCoverConstantSequence_shortExact ℚ (X := X) hA hB cover N).isIso_f_iff.2 zero
  let f := realizationHeight isolated (heights p u)
  let H := Plus.singleFunctor _ 0 ⋙ pushforwardPlus ℚ f
  have : PreservesFiniteProducts H := Functor.preservesFiniteProductsOfAdditive H
  have : PreservesBinaryBiproducts H :=
    preservesBinaryBiproducts_of_preservesBinaryProducts H
  let piece' (i : Fin 2) :
      H.obj (closedPieceConstant ℚ (X := X) (closedFace isolated {i}) N) ≅ J i :=
    closedPieceImage f (isClosed_closedFace isolated {i}) ≪≫ piece i
  let ePair : (⨁ pairFunction (J 0) (J 1)) ≅ J 0 ⊞ J 1 :=
    biprod.uniqueUpToIso _ _
      ((biproduct.bicone _).toBinaryBiconeIsBilimit.symm (biproduct.isBilimit _))
  let eIndex : (⨁ pairFunction (J 0) (J 1)) ≅ ⨁ J :=
    biproduct.whiskerEquiv pairToFin (fun j => eqToIso (by cases j <;> rfl))
  let split : H.obj S.X₁ ≅ ⨁ J :=
    H.mapIso (asIso S.f) ≪≫ H.mapBiprod _ _ ≪≫
      biprod.mapIso (piece' 0) (piece' 1) ≪≫ ePair.symm ≪≫ eIndex
  exact projectedIso ℚ isolated p u ≪≫ split

end TDA.Sheaf.PLIsolatedPairExamples
