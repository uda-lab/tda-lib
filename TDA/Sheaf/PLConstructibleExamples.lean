import TDA.Sheaf.PLConstructible
import TDA.Sheaf.ClientExamples
import TDA.Topology.RealizationExamples

/-!
# Basic-window constructibility for finite PL heights

The segment has one closed bar in degree zero. The triangle boundary is constructible
at its three vertex heights. A single vertex gives the skyscraper at its height.
-/

noncomputable section

open CategoryTheory DerivedCategory Set TDA.Sheaf TDA.Topology TDA.Simplicial
open TDA.Sheaf.BandConvolution TDA.Sheaf.RealStratification TDA.Sheaf.RealConstructible
open TDA.Sheaf.AlternatingDiagram TDA.Sheaf.ClientExamples

namespace TDA.Sheaf.PLConstructibleExamples

attribute [local instance] HasDerivedCategory.standard

private abbrev full (n : ℕ) : PreAbstractSimplicialComplex (Fin n) := ⊤

private def fullFaceIso (n : ℕ) (h : Fin n → ℝ) :
    (pushforwardPlus ℚ (realizationHeight (full n) h)).obj (constantCoefficients ℚ _) ≅
      (pushforwardPlus ℚ (closedFaceHeight (full n) Finset.univ h)).obj
        (constantCoefficients ℚ _) := by
  let X := TopCat.of (Realization (full n))
  have eqn : closedFace (full n) Finset.univ = univ :=
    eq_univ_of_forall fun _ => Finset.subset_univ _
  let j : X ≅ TopCat.of (closedFace (full n) Finset.univ) :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr eqn).trans (Homeomorph.Set.univ X)).symm
  have w : realizationHeight (full n) h = j.hom ≫ closedFaceHeight (full n) Finset.univ h :=
    TopCat.ext fun _ => rfl
  exact (congrIsoOfEq (pushforwardPlus ℚ) w).app _ ≪≫ directImageConstantCompIso ℚ j.hom _

private theorem segmentRange :
    range (closedFaceHeight (full 2) Finset.univ q2) = Icc 0 1 := by
  have hA : Finset.univ ∈ full 2 := Finset.univ_nonempty
  obtain ⟨v, _, w, _, e⟩ := range_closedFaceHeight_eq_Icc_vertexHeights hA q2
  have h₀ := height_mem_range_closedFaceHeight hA q2 (Finset.mem_univ (0 : Fin 2))
  have h₁ := height_mem_range_closedFaceHeight hA q2 (Finset.mem_univ (1 : Fin 2))
  rw [e] at h₀ h₁ ⊢
  refine subset_antisymm (Icc_subset_Icc ?_ ?_) (Icc_subset_Icc h₀.1 h₁.2)
  · fin_cases v <;> norm_num [q2]
  · fin_cases w <;> norm_num [q2]

private abbrev segment := boundedDirectImageRealizationHeight ℚ (full 2) q2

example : (boundedToPlus _).obj segment ≅
    (Plus.singleFunctor _ 0).obj (closedPieceConstant ℚ (X := realLine) (Icc 0 1)
      (pointCoefficients ℚ)) := by
  let H := range (closedFaceHeight (full 2) Finset.univ q2)
  have hI : Icc (sInf H) (sSup H) = Icc 0 1 := by
    rw [show H = Icc 0 1 from segmentRange, csInf_Icc zero_le_one, csSup_Icc zero_le_one]
  exact boundedDirectImageRealizationHeightIso ℚ _ _ ≪≫ fullFaceIso 2 q2 ≪≫
    directImageConstantClosedFaceIso ℚ (K := full 2) Finset.univ_nonempty q2 ≪≫
    eqToIso (congrArg (fun C => (Plus.singleFunctor _ 0).obj
      (closedPieceConstant ℚ (X := realLine) C (pointCoefficients ℚ))) hI)

example (n : ℤ) : gradedBarcode ℚ q2_strictMono segment.obj
    (hasConstructibleCohomology_realizationHeight ℚ (full 2) q2 q2 (apply_mem_breakpoints q2)) n =
      if n = 0 then {Jc} else 0 := by
  obtain ⟨e⟩ := nonempty_closedFaceIntervalIso ℚ (K := full 2) Finset.univ_nonempty q2
    q2_strictMono Jc (intervalSet_q2_Jc.trans segmentRange.symm)
  let d : segment.obj ≅ (DerivedCategory.singleFunctor _ 0).obj
      ((extension ℚ q2_strictMono).obj (interval (orient 2) Jc)) :=
    Plus.ι.mapIso (boundedDirectImageRealizationHeightIso ℚ (full 2) q2 ≪≫ fullFaceIso 2 q2 ≪≫ e) ≪≫
      (Plus.singleFunctorιIso (TopologicalSheaf (ModuleCat ℚ) realLine) 0).app
        ((extension ℚ q2_strictMono).obj (interval (orient 2) Jc))
  rw [gradedBarcode_eq_of_iso ℚ q2_strictMono d _
    (hasConstructibleCohomology_singleFunctor ℚ q2_strictMono isConstructible_Jc 0) n,
    gradedBarcode_singleFunctor ℚ q2_strictMono isConstructible_Jc]
  exact congrArg (fun b => if n = 0 then b else 0) barcode_sections_extension_Jc

private def triangleHeight (v : Fin 3) : ℝ := v.val

example : vertexHeights triangleHeight = {0, 1, 2} := by
  classical
  change Finset.univ.image triangleHeight = _
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp [triangleHeight]

example : HasConstructibleCohomology ℚ triangleHeight
    (boundedDirectImageRealizationHeight ℚ RealizationExamples.triangleBoundary
      triangleHeight).obj :=
  hasConstructibleCohomology_realizationHeight ℚ _ triangleHeight triangleHeight
    (apply_mem_breakpoints triangleHeight)

example : (boundedToPlus _).obj
    (boundedDirectImageRealizationHeight ℚ (full 1) (fun _ => 0)) ≅ skyscraper ℚ 0 := by
  let h : Fin 1 → ℝ := fun _ => 0
  have face : Finset.univ ∈ full 1 := Finset.univ_nonempty
  have hr : range (closedFaceHeight (full 1) Finset.univ h) = {0} := by
    obtain ⟨_, _, _, _, hr⟩ := range_closedFaceHeight_eq_Icc_vertexHeights face h
    exact hr.trans (Icc_self 0)
  exact boundedDirectImageRealizationHeightIso ℚ _ h ≪≫ fullFaceIso 1 h ≪≫
    directImageConstantClosedFaceSkyscraperIso ℚ face h hr

example : HasConstructibleCohomology ℚ (sortedBreakpoints {0})
    (boundedDirectImageRealizationHeight ℚ (full 1) (fun _ => 0)).obj := by
  apply hasConstructibleCohomology_realizationHeight
  intro v
  rw [breakpoints_sortedBreakpoints]
  exact Finset.mem_singleton_self _

example (h : Fin 0 → ℝ) : HasConstructibleCohomology ℚ (sortedBreakpoints ∅)
    (boundedDirectImageRealizationHeight ℚ (full 0) h).obj :=
  hasConstructibleCohomology_realizationHeight ℚ _ h _ fun v => v.elim0

end TDA.Sheaf.PLConstructibleExamples
