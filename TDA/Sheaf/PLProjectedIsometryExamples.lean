import TDA.Sheaf.PLProjectedIsometry
import TDA.Sheaf.SingularCochainHeight
import Mathlib.LinearAlgebra.Dual.Lemmas
import TDA.Sheaf.ClientExamples
import TDA.Sheaf.TriangleBarcodeExamples
import TDA.Topology.RealizationEulerPoincareExamples
import TDA.Simplicial.SimplexAttachmentClientExamples

/-! # Distances of projected finite PL maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory Set TDA.Persistence
open AlgebraicTopology Opposite TopologicalSpace Topology
open TDA.Simplicial TDA.Topology TDA.Topology.DualCochains
open TDA.Sheaf.AlternatingDiagram
open TDA.Sheaf.BandConvolution TDA.Sheaf.RealStratification TDA.Sheaf.RealConstructible
open TDA.Sheaf.ClientExamples (q2 q2_strictMono Jc intervalSet_q2_Jc)
open scoped BigOperators ENNReal ZeroObject

namespace TDA.Sheaf.PLProjectedIsometryExamples

attribute [local instance] HasDerivedCategory.standard

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private abbrev full (n : ℕ) : PreAbstractSimplicialComplex (Fin n) := ⊤
private abbrev point := full 1
private abbrev edge := full 2
private abbrev isolated := SimplexAttachmentClientExamples.twoPoints.toPre

private def origin {n : ℕ} (_ : Fin n) : Plane := !₂[0, 0]
private def rising {n : ℕ} (i : Fin n) : Plane := !₂[0, (i.val : ℝ)]
private def vertical : UnitDir := ⟨EuclideanSpace.single 1 1, by simp⟩

private theorem heights_origin {n : ℕ} : heights (@origin n) vertical = fun _ => 0 := by
  funext i
  simp [heights, vertical, origin, EuclideanSpace.inner_single_left]

private theorem heights_rising {n : ℕ} :
    heights (@rising n) vertical = fun i => (i.val : ℝ) := by
  funext i
  simp [heights, vertical, rising, EuclideanSpace.inner_single_left]

private theorem heights_edge : heights (@rising 2) vertical = q2 := by
  rw [heights_rising]
  funext i
  fin_cases i <;> norm_num [q2]

private def oneCut (a : ℝ) : Fin 1 → ℝ := fun _ => a
private theorem oneCut_strictMono (a : ℝ) : StrictMono (oneCut a) := Subsingleton.strictMono _
private def pointBar : FiniteInterval 3 := ⟨1, 2, by decide, by decide⟩

private theorem pointBar_support (a : ℝ) : intervalSet (oneCut a) pointBar = Icc a a := by
  rw [intervalSet_eq_singleton (oneCut_strictMono a) (i := 0) rfl rfl, Icc_self]
  rfl

private def fullFaceImage (n : ℕ) (p : Fin n → Plane) (h : Fin n → ℝ)
    (e : heights p vertical = h) :
    projectedPlus ℚ (full n) p vertical ≅
      (pushforwardPlus ℚ (closedFaceHeight (full n) Finset.univ h)).obj
        (constantCoefficients ℚ _) := by
  refine projectedIso ℚ (full n) p vertical ≪≫ ?_
  rw [e]
  let X := TopCat.of (Realization (full n))
  have cover : closedFace (full n) Finset.univ = univ :=
    eq_univ_of_forall fun _ => Finset.subset_univ _
  let j : TopCat.of (closedFace (full n) Finset.univ) ≅ X :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr cover).trans (Homeomorph.Set.univ X))
  exact (directImageConstantCompIso ℚ j.hom (realizationHeight (full n) h)).symm

private theorem range_closedFaceHeight_const {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {A : Finset (Fin n)} (hA : A ∈ K) (a : ℝ) :
    range (closedFaceHeight K A (fun _ => a)) = Icc a a := by
  obtain ⟨_, _, _, _, hr⟩ := range_closedFaceHeight_eq_Icc_vertexHeights hA (fun _ => a)
  exact hr

private def fullOriginImage (n : ℕ) [NeZero n] :
    projectedPlus ℚ (full n) origin vertical ≅
      (GradedInterval.mk pointBar 0).obj ℚ (oneCut_strictMono 0) := by
  have face : Finset.univ ∈ full n := Finset.univ_nonempty
  exact fullFaceImage n origin (fun _ => 0) heights_origin ≪≫
    (nonempty_closedFaceIntervalIso ℚ face _ (oneCut_strictMono 0) pointBar
      ((pointBar_support 0).trans (range_closedFaceHeight_const face 0).symm)).some

private theorem edge_range :
    range (closedFaceHeight edge Finset.univ q2) = Icc 0 1 := by
  have face : Finset.univ ∈ edge := Finset.univ_nonempty
  obtain ⟨v, _, w, _, e⟩ := range_closedFaceHeight_eq_Icc_vertexHeights face q2
  have ha := height_mem_range_closedFaceHeight face q2 (Finset.mem_univ (0 : Fin 2))
  have hb := height_mem_range_closedFaceHeight face q2 (Finset.mem_univ (1 : Fin 2))
  rw [e] at ha hb ⊢
  exact subset_antisymm (Icc_subset_Icc (q2_strictMono.monotone (Fin.zero_le v))
    (q2_strictMono.monotone (Fin.le_last w))) (Icc_subset_Icc ha.1 hb.2)

private def edgeImage :
    projectedPlus ℚ edge rising vertical ≅ (GradedInterval.mk Jc 0).obj ℚ q2_strictMono :=
  fullFaceImage 2 rising q2 heights_edge ≪≫
    (nonempty_closedFaceIntervalIso ℚ (show Finset.univ ∈ edge from Finset.univ_nonempty)
      q2 q2_strictMono Jc (intervalSet_q2_Jc.trans edge_range.symm)).some

example : (vertexHeights (heights (@origin 1) vertical)).card = 1 := by
  rw [heights_origin, vertexHeights, Finset.image_const Finset.univ_nonempty]
  simp

example : (vertexHeights (heights (@rising 2) vertical)).card = 2 := by
  rw [heights_edge, vertexHeights, Finset.card_image_of_injective _ q2_strictMono.injective]
  simp

/-- A point at `(0,0)` and the full edge with vertices `(0,0)`, `(0,1)`
have vertical projected matching distance one. -/
theorem point_verticalEdge :
    projectedMatching ℚ point origin edge rising vertical = 1 := by
  rw [← projectedIsometry, distance_congr (fullOriginImage 1) edgeImage,
    distance_interval_Icc_Icc ℚ (oneCut_strictMono 0) q2_strictMono pointBar Jc 0
      (pointBar_support 0) intervalSet_q2_Jc]
  norm_num

example :
    Nonempty (projectedPlus ℚ edge origin vertical ≅
      (GradedInterval.mk pointBar 0).obj ℚ (oneCut_strictMono 0)) :=
  ⟨fullOriginImage 2⟩

private def closedPieceImage {X : TopCat.{0}}
    (f : X ⟶ realLine) {A : Set X} (hA : IsClosed A) :
    (pushforwardPlus ℚ f).obj
      ((Plus.singleFunctor _ 0).obj (closedPieceConstant ℚ A (pointCoefficients ℚ))) ≅
      (pushforwardPlus ℚ (subspaceInclusion A ≫ f)).obj (constantCoefficients ℚ _) := by
  let i := subspaceInclusion A
  let P := TopCat.Sheaf.pushforward (ModuleCat ℚ) i
  have : PreservesFiniteColimits P := preservesFiniteColimits_pushforward_of_isClosedEmbedding ℚ
    (show IsClosedEmbedding i from hA.isClosedEmbedding_subtypeVal)
  exact (pushforwardPlus ℚ f).mapIso (rightDerivedFunctorPlusSingleIso P 0 _).symm ≪≫
    (pushforwardPlusCompIso ℚ i f).symm.app (constantCoefficients ℚ _)

private def isolatedImage :
    projectedPlus ℚ isolated origin vertical ≅
      ⨁ fun _ : WalkingPair => (GradedInterval.mk pointBar 0).obj ℚ (oneCut_strictMono 0) := by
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
  letI : IsIso S.f := (closedCoverConstantSequence_shortExact ℚ
    (X := X) hA hB cover N).isIso_f_iff.2 zero
  let f := realizationHeight isolated (fun _ => 0)
  let H := Plus.singleFunctor _ 0 ⋙ pushforwardPlus ℚ f
  have : PreservesFiniteProducts H := Functor.preservesFiniteProductsOfAdditive H
  have : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBinaryProducts H
  let J := (GradedInterval.mk pointBar 0).obj ℚ (oneCut_strictMono 0)
  have piece (i : Fin 2) :
      H.obj (closedPieceConstant ℚ (X := X)
        (closedFace isolated {i}) N) ≅ J := by
    have face : {i} ∈ isolated := by
      fin_cases i <;> decide
    exact closedPieceImage f (isClosed_closedFace isolated {i}) ≪≫
      (nonempty_closedFaceIntervalIso ℚ face _ (oneCut_strictMono 0) pointBar
        ((pointBar_support 0).trans (range_closedFaceHeight_const face 0).symm)).some
  let e : (⨁ pairFunction J J) ≅ J ⊞ J :=
    biprod.uniqueUpToIso _ _
      ((biproduct.bicone _).toBinaryBiconeIsBilimit.symm (biproduct.isBilimit _))
  let split : H.obj S.X₁ ≅ ⨁ fun _ : WalkingPair => J :=
    H.mapIso (asIso S.f) ≪≫ H.mapBiprod _ _ ≪≫ biprod.mapIso (piece 0) (piece 1) ≪≫
      e.symm ≪≫ biproduct.mapIso (fun i => by cases i <;> exact Iso.refl J)
  refine projectedIso ℚ isolated origin vertical ≪≫ ?_
  rw [heights_origin]
  exact split

/-- Two isolated copies of the origin have infinite projected matching distance from one copy. -/
theorem isolatedPoints_point :
    projectedMatching ℚ isolated origin point origin vertical = ⊤ := by
  rw [← projectedIsometry]
  let J := (GradedInterval.mk pointBar 0).obj ℚ (oneCut_strictMono 0)
  rw [distance_eq_matchingDistance_of_iso (pi := fun _ : WalkingPair => oneCut 0)
    (qj := fun _ : Unit => oneCut 0) (X := fun _ => ⟨pointBar, 0⟩)
    (Y := fun _ => ⟨pointBar, 0⟩) (fun _ => oneCut_strictMono 0) (fun _ => oneCut_strictMono 0)
    isolatedImage (fullOriginImage 1 ≪≫ (biproductUniqueIso (fun _ : Unit => J)).symm)]
  apply top_unique
  refine le_iInf fun M => ?_
  have unmatched : ∃ i, M.finite i = none := by
    cases hl : M.finite WalkingPair.left with
    | none => exact ⟨_, hl⟩
    | some l =>
      cases hr : M.finite WalkingPair.right with
      | none => exact ⟨_, hr⟩
      | some r =>
        have eq : l = r := Subsingleton.elim _ _
        exact (WalkingPair.noConfusion (M.finite_injective _ _ _ hl (eq.symm ▸ hr)))
  obtain ⟨i, hi⟩ := unmatched
  have deleted : distance J 0 = ⊤ :=
    distance_interval_Icc_zero ℚ (oneCut_strictMono 0) ⟨pointBar, 0⟩ (pointBar_support 0)
  rw [← deleted]
  exact ((M.cost_le_iff (X := fun _ => J) (Y := fun _ => J)).1 le_rfl).2.1 i hi

private def levelOne {n : ℕ} (_ : Fin n) : Plane := !₂[0, 1]

private theorem heights_levelOne {n : ℕ} :
    heights (@levelOne n) vertical = fun _ => 1 := by
  funext i
  simp [heights, vertical, levelOne, EuclideanSpace.inner_single_left]

private abbrev constantB {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :=
  boundedDirectImageRealizationHeight ℚ K (fun _ => 1)

private theorem constantConstructible {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    HasConstructibleCohomology ℚ (oneCut 1) (constantB K).obj :=
  hasConstructibleCohomology_realizationHeight ℚ K _ _ fun _ => apply_mem_breakpoints _ 0

private abbrev singularAt (d : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) d).obj (ModuleCat.of ℚ ℚ)

private theorem constantHeight_one {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (x : Realization K) : realizationHeight K (fun _ => 1) x = 1 := by
  change ∑ v, x.val.weights v • (1 : ℝ) = 1
  simp only [smul_eq_mul, mul_one]
  rw [← Finsupp.sum_fintype x.val.weights (fun _ r => r) (by simp)]
  exact x.val.total

private theorem constantStarRank {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (d : ℕ) (i : Fin 3) :
    Module.finrank ℚ
      (((sections ℚ (oneCut 1)).obj
        ((DerivedCategory.homologyFunctor _ (d : ℤ)).obj (constantB K).obj)).obj
          (vtx (orient 1) i)) =
      if i = 1 then Module.finrank ℚ ((singularAt d).obj (TopCat.of (Realization K))) else 0 := by
  let S := breakpoints (oneCut 1)
  let f := realizationHeight K (fun _ => 1)
  let P := (pushforwardPlus ℚ f).obj (constantCoefficients ℚ _)
  let U := star (oneCut 1) i
  have hU : IsBasicOpen S U := isBasicOpen_star (oneCut_strictMono 1) i
  have hr {A B : BasicCat S} (g : A ⟶ B) (he : (A.1 : Set ℝ) ∩ S = (B.1 : Set ℝ) ∩ S) :
      IsIso ((Plus.homologyFunctor (ModuleCat ℚ) (d : ℤ)).map
        ((derivedSectionsRestr ℚ g.hom.le).app P)) := by
    have := isIso_realizationHeight_basicWindow_restrict ℚ g.hom.le K (fun _ => 1)
      (fun _ => apply_mem_breakpoints (oneCut 1) 0) A.2 B.2 he
    infer_instance
  obtain ⟨e⟩ := nonempty_basicWindowCohomologyIso ℚ S P (d : ℤ) @hr
  let W := (Opens.map f).obj U
  let E := (e.app (op (⟨U, hU⟩ : BasicCat S))).symm ≪≫
    SingularCochains.heightSectionsDualIso ℚ K (fun _ => 1) U d
  refine E.toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank ℚ ((moduleDual ℚ).obj (op ((singularAt d).obj (TopCat.of W)))) = _
  have hit : (1 : ℝ) ∈ U ↔ i = 1 := by
    rw [show (1 : ℝ) = oneCut 1 0 from rfl, apply_mem_star_iff (oneCut_strictMono 1) 0]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  split_ifs with hi
  · have full : (W : Set (Realization K)) = univ := by
      apply eq_univ_of_forall
      intro x
      change f x ∈ U
      rw [constantHeight_one]
      exact hit.mpr hi
    let j : TopCat.of W ≅ TopCat.of (Realization K) := TopCat.isoOfHomeo
      ((Homeomorph.setCongr full).trans (Homeomorph.Set.univ (Realization K)))
    rw [((moduleDual ℚ).mapIso ((singularAt d).mapIso j).op.symm).toLinearEquiv.finrank_eq]
    exact Subspace.dual_finrank_eq
  · have : IsEmpty W := ⟨fun x => hi (hit.mp (by
      have hx : f x.val ∈ U := x.property
      rwa [constantHeight_one] at hx))⟩
    have hz := isZero_singularHomology_of_isEmpty (ModuleCat.of ℚ ℚ) (TopCat.of W) d
    have := (ModuleCat.isZero_iff_subsingleton).1 hz
    rw [show Module.finrank ℚ ((moduleDual ℚ).obj (op ((singularAt d).obj (TopCat.of W)))) =
      Module.finrank ℚ ((singularAt d).obj (TopCat.of W)) from Subspace.dual_finrank_eq]
    exact Module.finrank_zero_of_subsingleton

private theorem constantBarcode {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (d : ℕ) :
    gradedBarcode ℚ (oneCut_strictMono 1) (constantB K).obj (constantConstructible K) d =
      Multiset.replicate (Module.finrank ℚ ((singularAt d).obj (TopCat.of (Realization K))))
        pointBar := by
  let B := gradedBarcode ℚ (oneCut_strictMono 1) (constantB K).obj (constantConstructible K) d
  let M := (sections ℚ (oneCut 1)).obj
    ((DerivedCategory.homologyFunctor _ (d : ℤ)).obj (constantB K).obj)
  have := finiteDimensional_sections ℚ (oneCut_strictMono 1) (constantConstructible K (d : ℤ))
  have count (i : Fin 3) : B.countP (fun J => J.alive i) =
      if i = 1 then Module.finrank ℚ ((singularAt d).obj (TopCat.of (Realization K))) else 0 := by
    calc
      _ = Module.finrank ℚ (M.obj (vtx (orient 1) i)) :=
        (finrank_obj_eq_countP_barcode M i).symm
      _ = _ := constantStarRank K d i
  have all (J : FiniteInterval 3) (hj : J ∈ B) : J = pointBar := by
    have hz := (Multiset.countP_eq_zero.mp (count 0 |>.trans (ite_eq_right (by decide)))) J hj
    have ht := (Multiset.countP_eq_zero.mp (count 2 |>.trans (ite_eq_right (by decide)))) J hj
    obtain ⟨b, e, hbe, he⟩ := J
    change ¬(b ≤ 0 ∧ 0 < e) at hz
    change ¬(b ≤ 2 ∧ 2 < e) at ht
    have hb : b = 1 := by omega
    have hd : e = 2 := by omega
    subst b
    subst e
    rfl
  have card : B.card = Module.finrank ℚ ((singularAt d).obj (TopCat.of (Realization K))) := by
    have allAlive : ∀ J ∈ B, J.alive (1 : Fin 3) := by
      intro J hJ
      rw [all J hJ]
      decide
    exact (Multiset.countP_eq_card.mpr allAlive).symm.trans
      ((count 1).trans (ite_eq_left rfl))
  exact (Multiset.eq_replicate_card.mpr all).trans (congrArg (Multiset.replicate · pointBar) card)

open TriangleBarcodeExamples (height height_strictMono directImage constructible closedBar openBar
  intervalSet_closedBar intervalSet_openBar)

private abbrev boundary := VertexCoverExamples.triangleBoundary

private theorem joinedInBoundaryStar {v : Fin 3}
    {x y : Realization boundary}
    (hx : x ∈ Realization.coordinateStar boundary v)
    (hy : y ∈ Realization.coordinateStar boundary v) :
    Joined x y := by
  have : ContractibleSpace (Realization.coordinateStar boundary v) :=
    Realization.contractibleSpace_coordinateStar (K := boundary) (v := v) (by
      rw [VertexCoverExamples.mem_triangleBoundary]
      simp)
  exact (PathConnectedSpace.joined
    (⟨x, hx⟩ : Realization.coordinateStar boundary v)
    (⟨y, hy⟩ : Realization.coordinateStar boundary v)).map
      continuous_subtype_val

private theorem boundaryPathConnected :
    PathConnectedSpace (Realization boundary) := by
  classical
  refine ⟨?_, ?_⟩
  · have h0 : ({(0 : Fin 3)} : Finset (Fin 3)) ∈ boundary := by
      rw [VertexCoverExamples.mem_triangleBoundary]
      decide
    exact ⟨(Realization.faceBarycenter h0).val⟩
  · intro x y
    obtain ⟨a, ha⟩ := x.val.support_weights_nonempty
    obtain ⟨b, hb⟩ := y.val.support_weights_nonempty
    have hxa : x ∈ Realization.coordinateStar boundary a :=
      (Realization.mem_coordinateStar_iff x a).2 ha
    have hyb : y ∈ Realization.coordinateStar boundary b :=
      (Realization.mem_coordinateStar_iff y b).2 hb
    have hab : ({a, b} : Finset (Fin 3)) ∈ boundary := by
      rw [VertexCoverExamples.mem_triangleBoundary]
      refine ⟨by simp, ?_⟩
      intro hab
      have hcard : (Finset.univ : Finset (Fin 3)).card ≤ 2 := by
        rw [← hab]
        exact Finset.card_le_two
      norm_num at hcard
    let z : Realization boundary := (Realization.faceBarycenter hab).val
    have hza : z ∈ Realization.coordinateStar boundary a := by
      exact (mem_interMember_iff
        (Realization.coordinateStar boundary)).mp
        (Realization.faceBarycenter hab).property a (by simp)
    have hzb : z ∈ Realization.coordinateStar boundary b := by
      exact (mem_interMember_iff
        (Realization.coordinateStar boundary)).mp
        (Realization.faceBarycenter hab).property b (by simp)
    exact (joinedInBoundaryStar hxa hza).trans
      (joinedInBoundaryStar hyb hzb).symm

private theorem boundaryRank (d : ℕ) :
    Module.finrank ℚ ((singularAt d).obj (TopCat.of (Realization boundary))) =
      if d = 0 ∨ d = 1 then 1 else 0 := by
  have : PathConnectedSpace (Realization boundary) := boundaryPathConnected
  have h0 : Module.finrank ℚ ((singularAt 0).obj (TopCat.of (Realization boundary))) = 1 :=
    finrank_singularHomology_zero_of_pathConnectedSpace ℚ (TopCat.of (Realization boundary))
  rcases d with _ | d
  · simpa using h0
  rcases d with _ | d
  · have e := RealizationEulerPoincareExamples.sum_finrank_singularHomology_triangleBoundary ℚ
    rw [Finset.sum_range_succ, Finset.sum_range_one] at e
    change (-1 : ℤ) ^ 0 * (Module.finrank ℚ
      ((singularAt 0).obj (TopCat.of (Realization boundary))) : ℤ) +
      (-1 : ℤ) ^ 1 * (Module.finrank ℚ
        ((singularAt 1).obj (TopCat.of (Realization boundary))) : ℤ) = 0 at e
    rw [h0] at e
    norm_num only [pow_zero, one_mul, Nat.cast_one, pow_one, neg_one_mul] at e
    have rank : (Module.finrank ℚ ((singularAt 1).obj (TopCat.of (Realization boundary))) : ℤ)
        = 1 := by linarith only [e]
    change Module.finrank ℚ ((singularAt 1).obj (TopCat.of (Realization boundary))) = 1
    exact_mod_cast rank
  · have hfaces : ∀ s : Finset (Fin 3), s ≠ Finset.univ → s.card ≤ 2 := by decide
    have hz := isZero_singularHomology_realization (ModuleCat.of ℚ ℚ) boundary 1
      (fun s hs => hfaces s (VertexCoverExamples.mem_triangleBoundary.mp hs).2) (d + 2) (by omega)
    have := (ModuleCat.isZero_iff_subsingleton).1 hz
    simpa using (Module.finrank_zero_of_subsingleton :
      Module.finrank ℚ ((singularAt (d + 2)).obj (TopCat.of (Realization boundary))) = 0)

private theorem pointRankZero :
    Module.finrank ℚ ((singularAt 0).obj (TopCat.of (Realization point))) = 1 := by
  have : PathConnectedSpace (Realization point) :=
    ⟨⟨SubdivisionRealization.vertexPoint point 0 (Finset.singleton_nonempty _)⟩,
      fun x y => by rw [Subsingleton.elim x y]⟩
  exact finrank_singularHomology_zero_of_pathConnectedSpace ℚ (TopCat.of (Realization point))

private theorem triangle_eq : RealizationExamples.triangleBoundary = boundary := by
  apply PreAbstractSimplicialComplex.ext
  ext s
  change s ∈ RealizationExamples.triangleBoundary ↔ s ∈ boundary
  rw [VertexCoverExamples.mem_triangleBoundary]
  have hn := NerveExamples.pairwiseFamily_has_no_triangle
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  constructor
  · intro h
    exact ⟨(RealizationExamples.triangleBoundary.isRelLowerSet_faces h).1,
      fun hs => hn (hu ▸ (hs ▸ h))⟩
  · rintro ⟨hne, hproper⟩
    have edges := NerveExamples.pairwiseFamily_has_all_edges
    have hs : s ⊆ {0, 1} ∨ s ⊆ {0, 2} ∨ s ⊆ {1, 2} := by
      revert s
      decide
    rcases hs with h | h | h
    · exact mem_nerve_of_nonempty_subset _ edges.1 h hne
    · exact mem_nerve_of_nonempty_subset _ edges.2.1 h hne
    · exact mem_nerve_of_nonempty_subset _ edges.2.2 h hne

private theorem heights_triangle : heights (@rising 3) vertical = height 0 := by
  rw [heights_rising]
  exact funext fun i => (add_zero (i.val : ℝ)).symm

private theorem lastDegree_boundary : lastDegree boundary = 5 := by
  have hs : boundary.faces.toFinite.toFinset =
      Finset.univ.filter (fun s : Finset (Fin 3) => s.Nonempty ∧ s ≠ Finset.univ) := by
    ext s
    rw [boundary.faces.toFinite.mem_toFinset]
    simp [VertexCoverExamples.triangleBoundary]
  rw [lastDegree, hs]
  decide

private theorem lastDegree_point : lastDegree point = 0 := by
  have hs : point.faces.toFinite.toFinset = {Finset.univ} := by
    ext s
    rw [point.faces.toFinite.mem_toFinset]
    change s.Nonempty ↔ s ∈ ({Finset.univ} : Finset (Finset (Fin 1)))
    revert s
    decide
  rw [lastDegree, hs]
  decide

private theorem heightBounds {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (h : Fin n → ℝ) :
    (boundedDirectImageRealizationHeight ℚ K h).obj.IsGE 0 ∧
    (boundedDirectImageRealizationHeight ℚ K h).obj.IsLE (lastDegree K) := by
  have amp := isGE_isLE_directImage_realizationHeight ℚ K h K.faces.toFinite.toFinset
    (fun _ hA => K.faces.toFinite.mem_toFinset.mp hA)
    (fun x => ⟨x.val.weights.support, K.faces.toFinite.mem_toFinset.mpr x.property,
      Finset.Subset.rfl⟩)
  exact ⟨(Plus.isGE_ι_obj_iff _ _).2 amp.1, (Plus.isLE_ι_obj_iff _ _).2 amp.2⟩

private theorem constantDegree {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (d : ℤ) (hd : 0 ≤ d) :
    gradedBarcode ℚ (oneCut_strictMono 1) (constantB K).obj (constantConstructible K) d =
      Multiset.replicate
        (Module.finrank ℚ ((singularAt d.toNat).obj (TopCat.of (Realization K)))) pointBar := by
  simpa only [Int.toNat_of_nonneg hd] using constantBarcode K d.toNat

private theorem closedPointDegreeCost :
    distance ((GradedInterval.mk pointBar 0).obj ℚ (oneCut_strictMono 1))
      ((GradedInterval.mk pointBar 1).obj ℚ (oneCut_strictMono 1)) = ⊤ := by
  let E : IntervalEndpoints := .icc 1 1 le_rfl
  rw [IntervalEndpoints.distance_eq_totalPairCost ℚ _ _ _ _ E E
    (pointBar_support 1) (pointBar_support 1)]
  rfl

private theorem openPointSameDegreeCost :
    distance ((GradedInterval.mk openBar 0).obj ℚ (height_strictMono 0))
      ((GradedInterval.mk pointBar 0).obj ℚ (oneCut_strictMono 1)) = ⊤ := by
  let E : IntervalEndpoints := .ioo 0 2 (by norm_num)
  let F : IntervalEndpoints := .icc 1 1 le_rfl
  have support : intervalSet (height 0) openBar = E.support := by
    change intervalSet (height 0) openBar = Ioo 0 2
    simpa using intervalSet_openBar 0
  rw [IntervalEndpoints.distance_eq_totalPairCost ℚ _ _ _ _ E F support (pointBar_support 1)]
  rfl

private theorem constantBoundaryBarcode (d : ℤ) (hd : 0 ≤ d) :
    gradedBarcode ℚ (oneCut_strictMono 1) (constantB boundary).obj
      (constantConstructible boundary) d =
        if d = 0 ∨ d = 1 then {pointBar} else 0 := by
  rw [constantDegree boundary d hd, boundaryRank]
  have equiv : d.toNat = 0 ∨ d.toNat = 1 ↔ d = 0 ∨ d = 1 := by omega
  rw [show (if d.toNat = 0 ∨ d.toNat = 1 then 1 else 0) =
    (if d = 0 ∨ d = 1 then 1 else 0) by simp only [equiv]]
  split_ifs <;> simp

private abbrev occurrenceFamily {m : ℕ} {s : Fin m → ℝ} (hs : StrictMono s)
    (S : Finset ℤ) (B : ℤ → Multiset (FiniteInterval (2 * m + 1))) :=
  fun i => (gradedBarcodeOccurrence S B i).obj ℚ hs

private theorem openPointNextDegreeCost :
    distance ((GradedInterval.mk openBar 0).obj ℚ (height_strictMono 0))
      ((GradedInterval.mk pointBar 1).obj ℚ (oneCut_strictMono 1)) = 1 := by
  have e := distance_interval_Ioo_Icc_succ ℚ (height_strictMono 0) (oneCut_strictMono 1)
    openBar pointBar 0 (intervalSet_openBar 0) (pointBar_support 1)
  norm_num at e ⊢
  exact e

private theorem openBarDeletionCost :
    distance ((GradedInterval.mk openBar 0).obj ℚ (height_strictMono 0)) 0 = ⊤ :=
  distance_interval_Ioo_zero ℚ (height_strictMono 0) ⟨openBar, 0⟩ (intervalSet_openBar 0)

private theorem degreeOnePointDeletionCost :
    distance ((GradedInterval.mk pointBar 1).obj ℚ (oneCut_strictMono 1)) 0 = ⊤ :=
  distance_interval_Icc_zero ℚ (oneCut_strictMono 1) ⟨pointBar, 1⟩ (pointBar_support 1)

private theorem one_le_matching_of_openBar
    (S : Finset ℤ) (hz : 0 ∈ S)
    (B : ℤ → Multiset (FiniteInterval 7)) (C : ℤ → Multiset (FiniteInterval 3))
    (hB : openBar ∈ B 0)
    (hC : ∀ d, d ∈ S → C d = if d = 0 ∨ d = 1 then {pointBar} else 0)
    (upper : matchingDistance (occurrenceFamily (height_strictMono 0) S B)
      (occurrenceFamily (oneCut_strictMono 1) S C) ≤ 1) :
    1 ≤ matchingDistance (occurrenceFamily (height_strictMono 0) S B)
      (occurrenceFamily (oneCut_strictMono 1) S C) := by
  let left := occurrenceFamily (height_strictMono 0) S B
  let right := occurrenceFamily (oneCut_strictMono 1) S C
  obtain ⟨M, hm⟩ := exists_matching_cost_eq left right
  have finite := (hm.trans_le upper).trans_lt ENNReal.one_lt_top
  obtain ⟨v, hv⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hB)
  let i : Σ d : S, Fin (B d).toList.length := ⟨⟨0, hz⟩, v⟩
  have hi : gradedBarcodeOccurrence (m := 3) S B i = ⟨openBar, 0⟩ := by
    change (⟨(B 0).toList.get v, 0⟩ : GradedInterval 3) = _
    exact congrArg (fun J => GradedInterval.mk J 0) hv
  have eL : left i = (GradedInterval.mk openBar 0).obj ℚ (height_strictMono 0) :=
    congrArg (GradedInterval.obj ℚ (height_strictMono 0)) hi
  have hdel : distance (left i) 0 = ⊤ :=
    (congrArg (fun X => distance (k := ℚ) X 0) eL).trans openBarDeletionCost
  obtain ⟨j, hj⟩ := M.exists_partner_of_cost_lt_top (X := left) (Y := right) i hdel finite
  have memJ : (gradedBarcodeOccurrence (m := 1) S C j).interval ∈ C j.1 :=
    Multiset.mem_toList.mp (List.get_mem _ j.2)
  rw [hC j.1 j.1.property] at memJ
  split_ifs at memJ with hd
  · have hbar := Multiset.mem_singleton.mp memJ
    have paid := ((M.cost_le_iff (X := left) (Y := right)).mp le_rfl).1 i j hj
    have eR (d : ℤ) (h : (j.1 : ℤ) = d) :
        right j = (GradedInterval.mk pointBar d).obj ℚ (oneCut_strictMono 1) :=
      congrArg (GradedInterval.obj ℚ (oneCut_strictMono 1))
        (congrArg₂ (GradedInterval.mk (m := 1)) hbar h)
    have pairCost (d : ℤ) (h : (j.1 : ℤ) = d) :=
      congrArg₂ (distance (k := ℚ)) eL (eR d h)
    rcases hd with hd | hd
    · have cost := (pairCost 0 hd).trans openPointSameDegreeCost
      exact (finite.not_ge (cost.symm.trans_le paid)).elim
    · have cost := (pairCost 1 hd).trans openPointNextDegreeCost
      exact (cost.symm.trans_le paid).trans_eq hm
  · exact (Multiset.notMem_zero _ memJ).elim

private theorem varyingConstantHeightDistance :
    distanceB (directImage ℚ 0) (constantB boundary) = 1 := by
  have eq : boundedDirectImageRealizationHeight ℚ boundary (height 0) = directImage ℚ 0 :=
    congrArg (fun K => boundedDirectImageRealizationHeight ℚ K (height 0)) triangle_eq.symm
  have upper : distanceB (directImage ℚ 0) (constantB boundary) ≤ 1 := by
    rw [← eq]
    apply (distanceB_boundedDirectImageRealizationHeight_le ℚ boundary _ _).trans
    apply iSup_le
    intro x
    have h := dist_realizationHeight_le_of_vertex_bound boundary (height 0) (fun _ => 1)
      (a := 1) (fun v => by fin_cases v <;> norm_num [height, Real.dist_eq]) x
    simpa only [edist_dist, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
  have cl := (heightBounds boundary (fun _ => 1)).1
  have ch := (heightBounds boundary (fun _ => 1)).2
  have lo : (directImage ℚ 0).obj.IsGE 0 := by
    rw [← eq]
    exact (heightBounds boundary (height 0)).1
  have hi : (directImage ℚ 0).obj.IsLE (lastDegree boundary) := by
    rw [← eq]
    exact (heightBounds boundary (height 0)).2
  rw [distanceB_eq_gradedBarcodeMatchingDistance (height_strictMono 0) (oneCut_strictMono 1)
    (directImage ℚ 0) (constantB boundary) 0 (lastDegree boundary) 0 (lastDegree boundary)
    (constructible ℚ 0) (constantConstructible boundary)] at upper ⊢
  refine le_antisymm upper (one_le_matching_of_openBar _ ?_ _ _ ?_ ?_ upper)
  · simp [lastDegree_boundary]
  · rw [TriangleBarcodeExamples.gradedBarcode_zero]
    simp
  · intro d hd
    exact constantBoundaryBarcode d (Finset.mem_Icc.mp hd).1

/-- The varying triangle boundary pairs its degree-zero open bar with the
degree-one point of the constant triangle boundary at cost one. -/
theorem triangleBoundary_varying_constant :
    projectedMatching ℚ boundary rising boundary levelOne vertical = 1 := by
  rw [← projectedIsometryB, distanceB_congr
    (projectedIsoB ℚ boundary rising vertical) (projectedIsoB ℚ boundary levelOne vertical)]
  change distanceB (boundedDirectImageRealizationHeight ℚ boundary (heights rising vertical))
    (boundedDirectImageRealizationHeight ℚ boundary (heights levelOne vertical)) = 1
  rw [heights_triangle, heights_levelOne]
  have eq : boundedDirectImageRealizationHeight ℚ boundary (height 0) = directImage ℚ 0 :=
    congrArg (fun K => boundedDirectImageRealizationHeight ℚ K (height 0)) triangle_eq.symm
  rw [eq]
  exact varyingConstantHeightDistance

private theorem matching_top_of_degreeOne
    (T : Finset ℤ) (hz : 1 ∈ T)
    (B C : ℤ → Multiset (FiniteInterval 3)) (hB : B 0 = {pointBar}) (hC : pointBar ∈ C 1) :
    matchingDistance (occurrenceFamily (oneCut_strictMono 1) (Finset.Icc 0 0) B)
      (occurrenceFamily (oneCut_strictMono 1) T C) = ⊤ := by
  let S := Finset.Icc (0 : ℤ) 0
  let left := occurrenceFamily (oneCut_strictMono 1) S B
  let right := occurrenceFamily (oneCut_strictMono 1) T C
  change matchingDistance left right = ⊤
  obtain ⟨M, hm⟩ := exists_matching_cost_eq left right
  by_contra h
  have finite : M.cost left right < ⊤ := hm.trans_lt (lt_top_iff_ne_top.mpr h)
  obtain ⟨v, hv⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hC)
  let j : Σ d : T, Fin (C d).toList.length := ⟨⟨1, hz⟩, v⟩
  have hj : gradedBarcodeOccurrence (m := 1) T C j = ⟨pointBar, 1⟩ := by
    change (⟨(C 1).toList.get v, 1⟩ : GradedInterval 1) = _
    exact congrArg (fun J => GradedInterval.mk J 1) hv
  have eR : right j = (GradedInterval.mk pointBar 1).obj ℚ (oneCut_strictMono 1) :=
    congrArg (GradedInterval.obj ℚ (oneCut_strictMono 1)) hj
  have hdel : distance (right j) 0 = ⊤ :=
    (congrArg (fun X => distance (k := ℚ) X 0) eR).trans degreeOnePointDeletionCost
  obtain ⟨i, hi⟩ := M.exists_source_of_cost_lt_top (X := left) (Y := right) j hdel finite
  have iDeg : (i.1 : ℤ) = 0 := by
    have hz := i.1.property
    simpa [S] using hz
  have hbar : (gradedBarcodeOccurrence (m := 1) S B i).interval = pointBar := by
    have memI : (gradedBarcodeOccurrence (m := 1) S B i).interval ∈ B (i.1 : ℤ) :=
      Multiset.mem_toList.mp (List.get_mem _ i.2)
    rw [iDeg, hB] at memI
    exact Multiset.mem_singleton.mp memI
  have paid := ((M.cost_le_iff (X := left) (Y := right)).mp le_rfl).1 i j hi
  have eL : left i = (GradedInterval.mk pointBar 0).obj ℚ (oneCut_strictMono 1) :=
    congrArg (GradedInterval.obj ℚ (oneCut_strictMono 1))
      (congrArg₂ (GradedInterval.mk (m := 1)) hbar iDeg)
  have cost := (congrArg₂ (distance (k := ℚ)) eL eR).trans closedPointDegreeCost
  exact finite.not_ge (cost.symm.trans_le paid)

private theorem pointDegreeZeroBarcode :
    gradedBarcode ℚ (oneCut_strictMono 1) (constantB point).obj
      (constantConstructible point) 0 = {pointBar} := by
  rw [constantDegree point 0 le_rfl, show (0 : ℤ).toNat = 0 from rfl, pointRankZero]
  rfl

private theorem constantPointCircleDistance :
    distanceB (constantB point) (constantB boundary) = ⊤ := by
  have pl := (heightBounds point (fun _ => 1)).1
  have ph := (heightBounds point (fun _ => 1)).2
  have cl := (heightBounds boundary (fun _ => 1)).1
  have ch := (heightBounds boundary (fun _ => 1)).2
  rw [distanceB_eq_gradedBarcodeMatchingDistance (oneCut_strictMono 1) (oneCut_strictMono 1)
    (constantB point) (constantB boundary) 0 (lastDegree point) 0 (lastDegree boundary)
    (constantConstructible point) (constantConstructible boundary), lastDegree_point]
  refine matching_top_of_degreeOne _ ?_ _ _ pointDegreeZeroBarcode ?_
  · norm_num [lastDegree_boundary]
  · rw [constantBoundaryBarcode 1 (by decide)]
    simp

private def constantProjectedIso {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    projectedB ℚ K levelOne vertical ≅ constantB K := by
  refine projectedIsoB ℚ K levelOne vertical ≪≫ eqToIso ?_
  change boundedDirectImageRealizationHeight ℚ K (heights levelOne vertical) = _
  rw [heights_levelOne]

/-- The point and the constant PL circle at height one have isomorphic
degree-zero cohomology sheaves and infinite projected matching distance. -/
theorem point_constantTriangleBoundary :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj
      (projectedB ℚ point levelOne vertical).obj ≅
      (DerivedCategory.homologyFunctor _ 0).obj
      (projectedB ℚ boundary levelOne vertical).obj) ∧
      projectedMatching ℚ point levelOne boundary levelOne vertical = ⊤ := by
  constructor
  · let H := DerivedCategory.homologyFunctor (realLine.Sheaf (ModuleCat ℚ)) 0
    let e {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :=
      (boundedToPlus _ ⋙ Plus.ι ⋙ H).mapIso (constantProjectedIso K)
    obtain ⟨ep⟩ := nonempty_homology_iso_barcodeSheaf ℚ (oneCut_strictMono 1)
      (constantB point).obj (constantConstructible point) 0
    obtain ⟨ec⟩ := nonempty_homology_iso_barcodeSheaf ℚ (oneCut_strictMono 1)
      (constantB boundary).obj (constantConstructible boundary) 0
    have same :=
      pointDegreeZeroBarcode.trans (by simpa using (constantBoundaryBarcode 0 le_rfl).symm)
    let eBars := eqToIso (congrArg (barcodeSheaf ℚ (oneCut_strictMono 1)) same)
    exact ⟨e point ≪≫ ep ≪≫ eBars ≪≫ ec.symm ≪≫ (e boundary).symm⟩
  · rw [← projectedIsometryB, distanceB_congr (constantProjectedIso point)
      (constantProjectedIso boundary)]
    exact constantPointCircleDistance

end TDA.Sheaf.PLProjectedIsometryExamples
