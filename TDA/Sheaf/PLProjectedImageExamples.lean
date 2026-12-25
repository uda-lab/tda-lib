import TDA.Sheaf.PLProjectedImage
import TDA.Sheaf.ClientExamples

/-!
# Projections of the origin and the full edge from `(0,0)` to `(0,1)`

The edge projects to a single skyscraper horizontally and a single closed bar
in degree zero vertically.
-/

noncomputable section

open CategoryTheory DerivedCategory Set TDA.Topology TDA.Simplicial
open TDA.Sheaf.BandConvolution TDA.Sheaf.RealStratification TDA.Sheaf.RealConstructible
open TDA.Sheaf.AlternatingDiagram TDA.Sheaf.ClientExamples

namespace TDA.Sheaf.PLProjectedImageExamples

attribute [local instance] HasDerivedCategory.standard

private abbrev full (n : ℕ) : PreAbstractSimplicialComplex (Fin n) := ⊤

private def placement (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) := !₂[0, (i.val : ℝ)]

private def axis (i : Fin 2) : UnitDir := ⟨EuclideanSpace.single i 1, by simp⟩

private theorem horizontal (n : ℕ) : heights (placement n) (axis 0) = fun _ => 0 := by
  funext i
  simp [heights, axis, placement, EuclideanSpace.inner_single_left]

private theorem vertical : heights (placement 2) (axis 1) = q2 := by
  funext i
  fin_cases i <;> norm_num [heights, axis, placement, EuclideanSpace.inner_single_left, q2]

private def projectedFace (n : ℕ) (u : UnitDir) (h : Fin n → ℝ)
    (e : heights (placement n) u = h) :
    projectedPlus ℚ (full n) (placement n) u ≅
      (pushforwardPlus ℚ (closedFaceHeight (full n) Finset.univ h)).obj
        (constantCoefficients ℚ _) := by
  refine (boundedToPlus _).mapIso (projectedIsoB ℚ (full n) (placement n) u) ≪≫
    boundedDirectImageRealizationHeightIso ℚ (full n) (heights (placement n) u) ≪≫ ?_
  rw [e]
  let X := TopCat.of (Realization (full n))
  have cover : closedFace (full n) Finset.univ = univ :=
    eq_univ_of_forall fun _ => Finset.subset_univ _
  let j : TopCat.of (closedFace (full n) Finset.univ) ≅ X :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr cover).trans (Homeomorph.Set.univ X))
  exact (directImageConstantCompIso ℚ j.hom (realizationHeight (full n) h)).symm

private theorem horizontalImage (n : ℕ) [NeZero n] :
    breakpoints (sortedBreakpoints (vertexHeights (heights (placement n) (axis 0)))) = {0} ∧
      Nonempty (projectedPlus ℚ (full n) (placement n) (axis 0) ≅ skyscraper ℚ 0) := by
  constructor
  · rw [breakpoints_sortedBreakpoints, horizontal, vertexHeights]
    exact Finset.image_const Finset.univ_nonempty 0
  · have face : Finset.univ ∈ full n := Finset.univ_nonempty
    refine ⟨projectedFace n (axis 0) _ (horizontal n) ≪≫
      directImageConstantClosedFaceSkyscraperIso ℚ face _ ?_⟩
    obtain ⟨_, _, _, _, hr⟩ :=
      range_closedFaceHeight_eq_Icc_vertexHeights face (fun _ => 0)
    exact hr.trans (Icc_self 0)

example : breakpoints (sortedBreakpoints (vertexHeights (heights (placement 1) (axis 0)))) =
    {0} ∧ Nonempty (projectedPlus ℚ (full 1) (placement 1) (axis 0) ≅ skyscraper ℚ 0) :=
  horizontalImage 1

example : breakpoints (sortedBreakpoints (vertexHeights (heights (placement 2) (axis 0)))) =
    {0} ∧ Nonempty (projectedPlus ℚ (full 2) (placement 2) (axis 0) ≅ skyscraper ℚ 0) :=
  horizontalImage 2

private abbrev imageB (n : ℕ) := projectedB ℚ (full n) (placement n) (axis 1)

private theorem edgeConstructible : HasConstructibleCohomology ℚ q2 (imageB 2).obj := by
  apply (projectedConstructible ℚ (full 2) (placement 2) (axis 1)).mono
  rw [breakpoints_sortedBreakpoints, vertical]
  exact Finset.Subset.rfl

example (d : ℤ) : gradedBarcode ℚ q2_strictMono (imageB 2).obj edgeConstructible d =
    if d = 0 then {Jc} else 0 := by
  have face : Finset.univ ∈ full 2 := Finset.univ_nonempty
  have hr : intervalSet q2 Jc = range (closedFaceHeight (full 2) Finset.univ q2) := by
    rw [intervalSet_q2_Jc]
    obtain ⟨v, _, w, _, e⟩ := range_closedFaceHeight_eq_Icc_vertexHeights face q2
    have ha := height_mem_range_closedFaceHeight face q2 (Finset.mem_univ (0 : Fin 2))
    have hb := height_mem_range_closedFaceHeight face q2 (Finset.mem_univ (1 : Fin 2))
    rw [e] at ha hb ⊢
    exact subset_antisymm (Icc_subset_Icc ha.1 hb.2)
      (Icc_subset_Icc (q2_strictMono.monotone (Fin.zero_le v))
        (q2_strictMono.monotone (Fin.le_last w)))
  obtain ⟨e⟩ := nonempty_closedFaceIntervalIso ℚ face q2 q2_strictMono Jc hr
  let i : (imageB 2).obj ≅ (DerivedCategory.singleFunctor _ 0).obj
      ((extension ℚ q2_strictMono).obj (interval (orient 2) Jc)) :=
    Plus.ι.mapIso (projectedFace 2 (axis 1) q2 vertical ≪≫ e) ≪≫
      (Plus.singleFunctorιIso (TopologicalSheaf (ModuleCat ℚ) realLine) 0).app
        ((extension ℚ q2_strictMono).obj (interval (orient 2) Jc))
  rw [gradedBarcode_eq_of_iso ℚ q2_strictMono i _
    (hasConstructibleCohomology_singleFunctor ℚ q2_strictMono isConstructible_Jc 0) d,
    gradedBarcode_singleFunctor ℚ q2_strictMono isConstructible_Jc]
  exact congrArg (fun b => if d = 0 then b else 0) barcode_sections_extension_Jc

example (u : UnitDir) : (projectedPlus ℚ (full 0) (placement 0) u).IsLE (-1) := by
  have empty : (full 0).faces.toFinite.toFinset = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨i, _⟩ := ((full 0).isRelLowerSet_faces
      ((full 0).faces.toFinite.mem_toFinset.mp hs)).1
    exact i.elim0
  simpa only [lastDegree, empty, Finset.card_empty, Nat.cast_zero, zero_sub] using
    (projectedAmplitude ℚ (full 0) (placement 0) u).2

example :
    let hp (n : ℕ) := strictMono_sortedBreakpoints (vertexHeights (heights (placement n) (axis 1)))
    let B (n : ℕ) := gradedBarcode ℚ (hp n) (imageB n).obj
      (projectedConstructible ℚ (full n) (placement n) (axis 1))
    let degrees (n : ℕ) := Finset.Icc 0 (lastDegree (full n))
    distanceB (imageB 1) (imageB 2) = matchingDistance
      (fun i => (gradedBarcodeOccurrence (degrees 1) (B 1) i).obj ℚ (hp 1))
      (fun j => (gradedBarcodeOccurrence (degrees 2) (B 2) j).obj ℚ (hp 2)) := by
  dsimp only
  have amp (n : ℕ) := projectedAmplitude ℚ (full n) (placement n) (axis 1)
  have lo (n : ℕ) : (imageB n).obj.IsGE 0 := (Plus.isGE_ι_obj_iff _ _).2 (amp n).1
  have hi (n : ℕ) : (imageB n).obj.IsLE (lastDegree (full n)) :=
    (Plus.isLE_ι_obj_iff _ _).2 (amp n).2
  exact distanceB_eq_gradedBarcodeMatchingDistance _ _ _ _ _ _ _ _ _ _

end TDA.Sheaf.PLProjectedImageExamples
