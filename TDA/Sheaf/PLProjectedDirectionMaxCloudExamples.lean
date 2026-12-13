import TDA.Sheaf.PLProjectedDirectionMax
import TDA.Sheaf.RationalPointProjectionExamples
import TDA.Simplicial.SimplexAttachmentClientExamples

/-! # Finite-direction bounds for complementary diagonals of the unit square -/

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory Set
open TDA.Simplicial TDA.Topology TDA.Sheaf.BandConvolution
open TDA.Sheaf.RationalPointProjection
open TDA.Filtration.RationalAlpha (castPoint)
open scoped BigOperators Classical ENNReal InnerProductSpace

namespace TDA.Sheaf.PLProjectedDirectionMaxCloudExamples

attribute [local instance] HasDerivedCategory.standard

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private abbrev isolated : PreAbstractSimplicialComplex (Fin 2) :=
  SimplexAttachmentClientExamples.twoPoints.toPre

private def closedPieceImage {X : TopCat.{0}} (f : X ⟶ realLine) {A : Set X}
    (hA : IsClosed A) :
    (pushforwardPlus ℚ f).obj
      ((Plus.singleFunctor _ 0).obj (closedPieceConstant ℚ A (pointCoefficients ℚ))) ≅
      (pushforwardPlus ℚ (subspaceInclusion A ≫ f)).obj (constantCoefficients ℚ _) := by
  let i := subspaceInclusion A
  let P := TopCat.Sheaf.pushforward (ModuleCat ℚ) i
  let H := Plus.singleFunctor _ 0 ⋙ pushforwardPlus ℚ f
  exact H.mapIso (P.mapIso (constShPullbackIso ℚ i (pointCoefficients ℚ))).symm ≪≫
    directImageRestrictionIso ℚ f hA

private theorem singletonHeightRange (i : Fin 2) (h : Fin 2 → ℝ)
    (hi : {i} ∈ isolated) :
    range (closedFaceHeight isolated {i} h) = {h i} := by
  obtain ⟨v, hv, w, hw, hr⟩ := range_closedFaceHeight_eq_Icc_vertexHeights hi h
  have hv' : v = i := Finset.mem_singleton.mp hv
  have hw' : w = i := Finset.mem_singleton.mp hw
  subst v
  subst w
  simpa [Icc_self] using hr

private def pairToFin : WalkingPair ≃ Fin 2 where
  toFun
    | WalkingPair.left => 0
    | WalkingPair.right => 1
  invFun i := if i = 0 then WalkingPair.left else WalkingPair.right
  left_inv j := by cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def isolatedImage (p : Fin 2 → Plane) (u : UnitDir) :
    projectedPlus ℚ isolated p u ≅
      ⨁ fun i : Fin 2 => skyscraper ℚ (heights p u i) := by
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
    exact (TopCat.Sheaf.pushforward (ModuleCat ℚ) incl).map_isZero
      ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 fun x => isEmptyElim x)
  letI : IsIso S.f :=
    (closedCoverConstantSequence_shortExact ℚ (X := X) hA hB cover N).isIso_f_iff.2 zero
  let f := realizationHeight isolated (heights p u)
  let H := Plus.singleFunctor _ 0 ⋙ pushforwardPlus ℚ f
  have : PreservesFiniteProducts H := Functor.preservesFiniteProductsOfAdditive H
  have : PreservesBinaryBiproducts H :=
    preservesBinaryBiproducts_of_preservesBinaryProducts H
  let J : Fin 2 → _ := fun i => skyscraper ℚ (heights p u i)
  have piece (i : Fin 2) :
      H.obj (closedPieceConstant ℚ (X := X) (closedFace isolated {i}) N) ≅ J i := by
    have face : {i} ∈ isolated := by fin_cases i <;> decide
    exact closedPieceImage f (isClosed_closedFace isolated {i}) ≪≫
      directImageConstantClosedFaceSkyscraperIso ℚ face (heights p u)
        (singletonHeightRange i (heights p u) face)
  let ePair : (⨁ pairFunction (J 0) (J 1)) ≅ J 0 ⊞ J 1 :=
    biprod.uniqueUpToIso _ _
      ((biproduct.bicone _).toBinaryBiconeIsBilimit.symm (biproduct.isBilimit _))
  let eIndex : (⨁ pairFunction (J 0) (J 1)) ≅ ⨁ J :=
    biproduct.whiskerEquiv pairToFin (fun j => eqToIso (by cases j <;> rfl))
  let split : H.obj S.X₁ ≅ ⨁ J :=
    H.mapIso (asIso S.f) ≪≫ H.mapBiprod _ _ ≪≫
      biprod.mapIso (piece 0) (piece 1) ≪≫ ePair.symm ≪≫ eIndex
  exact projectedIso ℚ isolated p u ≪≫ split

private def diagonalPoints : Fin 2 → Pt := ![(0, 0), (1, 1)]
private def offDiagonalPoints : Fin 2 → Pt := ![(0, 1), (1, 0)]

private theorem diagonalPoints_enum :
    (List.ofFn diagonalPoints : Multiset Pt) = diagonalCloud := by
  simp [diagonalPoints, diagonalCloud]
  exact List.Perm.refl _

private theorem offDiagonalPoints_enum :
    (List.ofFn offDiagonalPoints : Multiset Pt) = offDiagonalCloud := by
  simp [offDiagonalPoints, offDiagonalCloud]
  exact List.Perm.refl _

private def diagonalPlacement : Fin 2 → Plane := fun i => castPoint (diagonalPoints i)
private def offDiagonalPlacement : Fin 2 → Plane := fun i => castPoint (offDiagonalPoints i)

private def cloudDirection (v : Pt) (hv : v ≠ 0) : UnitDir :=
  ⟨unitDirection v, unitDirection_norm hv⟩

private def horizontal : UnitDir := cloudDirection (1, 0) (by decide)
private def vertical : UnitDir := cloudDirection (0, 1) (by decide)
private def diagonal : UnitDir := cloudDirection (1, 1) (by decide)

private def axes : Finset UnitDir := {horizontal, vertical}

private theorem axes_nonempty : axes.Nonempty := by
  refine ⟨horizontal, ?_⟩
  simp [axes]

private abbrev cloudMatching (v : Pt) : ℝ≥0∞ :=
  matchingDistance
    (fun i : Fin diagonalCloud.card => skyscraper ℚ (unitHeight v diagonalCloud i))
    (fun j : Fin offDiagonalCloud.card => skyscraper ℚ (unitHeight v offDiagonalCloud j))

private def isolatedCloudImage (v : Pt) (hv : v ≠ 0) (A : PointCloud)
    (points : Fin 2 → Pt) (hpoints : (List.ofFn points : Multiset Pt) = A) :
    projectedPlus ℚ isolated (fun i => castPoint (points i)) (cloudDirection v hv) ≅
      ⨁ fun i : Fin A.card => skyscraper ℚ (unitHeight v A i) := by
  classical
  letI : BEq ℝ := ⟨fun x y => decide (x = y)⟩
  letI : LawfulBEq ℝ := inferInstance
  let p : Fin 2 → Plane := fun i => castPoint (points i)
  let u := cloudDirection v hv
  have hheight : heights p u = fun i => ⟪unitDirection v, castPoint (points i)⟫_ℝ := by
    funext i
    exact innerSL_apply_apply _ _ _
  let xs : List ℝ := List.ofFn (heights p u)
  let ys : List ℝ := List.ofFn (unitHeight v A)
  have hvalues : (xs : Multiset ℝ) = (ys : Multiset ℝ) := by
    calc
      (xs : Multiset ℝ) =
          (List.ofFn points).map (fun x => ⟪unitDirection v, castPoint x⟫_ℝ) := by
        simp only [xs, hheight, List.ofFn_comp', List.map_map, Function.comp_def]
      _ = A.map (fun x => ⟪unitDirection v, castPoint x⟫_ℝ) :=
        congrArg (Multiset.map (fun x => ⟪unitDirection v, castPoint x⟫_ℝ)) hpoints
      _ = (ys : Multiset ℝ) := (multiset_ofFn_unitHeight v A).symm
  let hperm : xs.Perm ys := Multiset.coe_eq_coe.mp hvalues
  have hxLen : xs.length = 2 := by simp [xs]
  have hyLen : ys.length = A.card := by simp [ys]
  let e₁ : Fin 2 ≃ Fin xs.length := (Fin.castOrderIso hxLen.symm).toEquiv
  let e₂ : Fin ys.length ≃ Fin A.card := (Fin.castOrderIso hyLen).toEquiv
  letI : BEq ℝ := ⟨fun x y => decide (x = y)⟩
  letI : LawfulBEq ℝ := inferInstance
  let index : Fin xs.length ≃ Fin ys.length :=
    { toFun := hperm.idxBij
      invFun := hperm.symm.idxBij
      left_inv := hperm.idxBij_symm_leftInverse_idxBij
      right_inv := hperm.idxBij_symm_rightInverse_idxBij }
  let e := e₁.trans (index.trans e₂)
  have hvalue (i : Fin 2) : heights p u i = unitHeight v A (e i) := by
    have hi := hperm.getElem_idxBij_eq_getElem (e₁ i)
    change (List.ofFn (unitHeight v A))[(hperm.idxBij (e₁ i) : ℕ)] =
      (List.ofFn (heights p u))[(e₁ i : ℕ)] at hi
    rw [List.getElem_ofFn, List.getElem_ofFn] at hi
    exact hi.symm
  let ew (i : Fin 2) :
      skyscraper ℚ (unitHeight v A (e i)) ≅ skyscraper ℚ (heights p u i) :=
    eqToIso (congrArg (skyscraper ℚ) (hvalue i).symm)
  exact isolatedImage p u ≪≫ biproduct.whiskerEquiv e ew

private theorem projectedCloudMatching_eq (v : Pt) (hv : v ≠ 0) :
    projectedMatching ℚ isolated diagonalPlacement isolated offDiagonalPlacement
        (cloudDirection v hv) = cloudMatching v := by
  rw [← projectedIsometry ℚ isolated diagonalPlacement isolated offDiagonalPlacement
    (cloudDirection v hv)]
  exact (distance_congr
    (isolatedCloudImage v hv diagonalCloud diagonalPoints diagonalPoints_enum)
    (isolatedCloudImage v hv offDiagonalCloud offDiagonalPoints offDiagonalPoints_enum)).trans
      (distance_skyscraper_biproduct ℚ (unitHeight v diagonalCloud) (unitHeight v offDiagonalCloud))

private theorem cloudMatching_of_squaredDistance (v : Pt) (hv : v ≠ 0) (c : ℚ)
    (hfixture : squaredDistance v diagonalCloud offDiagonalCloud = .finite c) :
    cloudMatching v = ENNReal.ofReal (Real.sqrt (c : ℝ)) := by
  have hcard : diagonalCloud.card = offDiagonalCloud.card := rfl
  have hsq : (c : ℝ) = (cloudMatching v).toReal ^ 2 :=
    (squaredDistance_finite_iff ℚ v diagonalCloud offDiagonalCloud hv hcard c).1 hfixture
  have htop : cloudMatching v ≠ ⊤ :=
    (matchingDistance_unitHeight ℚ v diagonalCloud offDiagonalCloud hv hcard).trans_ne
      ENNReal.ofReal_ne_top
  rw [hsq, Real.sqrt_sq ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]

private theorem axesSup :
    axes.sup' axes_nonempty
      (projectedMatching ℚ isolated diagonalPlacement isolated offDiagonalPlacement) = 0 := by
  apply Finset.sup'_eq_of_forall
  intro u hu
  simp only [axes, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with hu | hu
  · subst u
    rw [show horizontal = cloudDirection (1, 0) (by decide) from rfl,
      projectedCloudMatching_eq]
    rw [cloudMatching_of_squaredDistance (1, 0) (by decide) 0 fixture_horizontal,
      Rat.cast_zero, Real.sqrt_zero, ENNReal.ofReal_zero]
  · subst u
    rw [show vertical = cloudDirection (0, 1) (by decide) from rfl,
      projectedCloudMatching_eq]
    rw [cloudMatching_of_squaredDistance (0, 1) (by decide) 0 fixture_vertical,
      Rat.cast_zero, Real.sqrt_zero, ENNReal.ofReal_zero]

example :
    directionMax ℚ isolated diagonalPlacement isolated offDiagonalPlacement axes
      axes_nonempty = 0 := by
  change axes.sup' axes_nonempty
    (projectedMatching ℚ isolated diagonalPlacement isolated offDiagonalPlacement) = 0
  exact axesSup

example :
    directionMax ℚ isolated diagonalPlacement isolated offDiagonalPlacement
      (insert diagonal axes) (Finset.insert_nonempty _ _) =
        ENNReal.ofReal ((Real.sqrt 2)⁻¹) := by
  change (insert diagonal axes).sup' (Finset.insert_nonempty _ _)
    (projectedMatching ℚ isolated diagonalPlacement isolated offDiagonalPlacement) = _
  rw [Finset.sup'_insert axes_nonempty]
  rw [show diagonal = cloudDirection (1, 1) (by decide) from rfl, projectedCloudMatching_eq]
  rw [cloudMatching_of_squaredDistance (1, 1) (by decide) (1 / 2) fixture_diagonal, axesSup,
    max_eq_left zero_le]
  congr 1
  norm_num [one_div, Real.sqrt_inv]

example (U : Finset UnitDir) (u : UnitDir) (hu : u ∈ U) :
    directionMax ℚ isolated diagonalPlacement isolated offDiagonalPlacement (insert u U)
        (Finset.insert_nonempty _ _) =
      directionMax ℚ isolated diagonalPlacement isolated offDiagonalPlacement U ⟨u, hu⟩ := by
  simp only [Finset.insert_eq_of_mem hu]

example (U : Finset UnitDir) (hU : U.Nonempty) :
    directionMax ℚ isolated diagonalPlacement isolated diagonalPlacement U hU = 0 := by
  apply nonpos_iff_eq_zero.mp
  refine Finset.sup'_le hU _ fun u _ => ?_
  rw [← projectedIsometryB, distanceB_self]

end TDA.Sheaf.PLProjectedDirectionMaxCloudExamples
