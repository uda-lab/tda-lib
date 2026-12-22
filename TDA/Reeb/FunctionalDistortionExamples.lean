import TDA.Reeb.FunctionalDistortionInterleaving
import TDA.Reeb.RGraphTranslation
import TDA.Reeb.RGraphCosheafEquivalenceExamples
import TDA.Reeb.GeometricInterleavingExamples

/-!
# Functional-distortion graph fixtures

The graph fixtures apply the public witness and distance theorems to a translated edge,
isomorphic subdivisions, and the empty graph.
-/

open CategoryTheory
open scoped NNReal ENNReal

universe u

namespace TDA.Reeb
namespace FunctionalDistortionExamples

open RGraph
open TDA.Reeb.Examples.RGraphCosheafEquivalence
open TDA.Reeb.Examples.GeometricInterleaving (edgeTop)
open TDA.Reeb.Examples.ConstructibleCylinder (S0)

private theorem second_eq_of_mem_homeomorph_correspondence {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (φ : C(X, Y)) (ψ : C(Y, X)) (hφ : ∀ x, φ x = e x)
    (hψ : ∀ y, ψ y = e.symm y) (p : X × Y)
    (hp : p ∈ functionalDistortionCorrespondence φ ψ) : p.2 = e p.1 := by
  change p ∈ Set.range (fun x : X => (x, φ x)) ∪
    Set.range (fun y : Y => (ψ y, y)) at hp
  rcases hp with ⟨x, hx⟩ | ⟨y, hy⟩
  · calc
      p.2 = φ x := (congrArg Prod.snd hx).symm
      _ = e x := hφ x
      _ = e p.1 := congrArg e (congrArg Prod.fst hx)
  · calc
      p.2 = y := (congrArg Prod.snd hy).symm
      _ = e (e.symm y) := (e.apply_symm_apply y).symm
      _ = e (ψ y) := congrArg e (hψ y).symm
      _ = e p.1 := congrArg e (congrArg Prod.fst hy)

private def singleGraph_translation_witness (c : ℝ) :
    FunctionalDistortionWitness (overBaseMap singleGraph.obj)
      (overBaseMap ((translateRGraph c).obj singleGraph).obj) ‖c‖₊ := by
  have hleft : ((translateRGraph c).obj singleGraph).obj.left = singleGraph.obj.left := rfl
  cases hleft
  let e : ↑singleGraph.obj.left ≃ₜ ↑((translateRGraph c).obj singleGraph).obj.left :=
    Homeomorph.refl _
  let φ : C(↑singleGraph.obj.left, ↑((translateRGraph c).obj singleGraph).obj.left) :=
    ⟨e, e.continuous⟩
  let ψ : C(↑((translateRGraph c).obj singleGraph).obj.left, ↑singleGraph.obj.left) :=
    ⟨e.symm, e.symm.continuous⟩
  let f := overBaseMap singleGraph.obj
  let g := overBaseMap ((translateRGraph c).obj singleGraph).obj
  have hnorm : (‖c‖₊ : ℝ) = |c| := by simp [Real.norm_eq_abs]
  have he : ∀ x, g (e x) = (f + ContinuousMap.const (↑singleGraph.obj.left) c) x := by
    intro x
    change overBaseMap ((translateOver c).obj singleGraph.obj) (e x) =
      (overBaseMap singleGraph.obj +
        ContinuousMap.const (↑singleGraph.obj.left) c) x
    rw [overBaseMap_translateOver]
    change overBaseMap singleGraph.obj x + c = _
    rfl
  have hdist (x x' : ↑singleGraph.obj.left) :
      heightPathDistance f x x' = heightPathDistance g (e x) (e x') := by
    calc
      heightPathDistance f x x' =
        heightPathDistance (f + ContinuousMap.const (↑singleGraph.obj.left) c) x x' :=
        (heightPathDistance_add_const f c x x').symm
      _ = heightPathDistance g (e x) (e x') :=
        heightPathDistance_eq_of_heightPreservingHomeomorph _ _ e he x x'
  refine {
    φ := φ
    ψ := ψ
    hφ := ?_
    hψ := ?_
    distortion := ?_
  }
  · intro x
    change |g (e x) - f x| ≤ (‖c‖₊ : ℝ)
    rw [he x]
    change |f x + c - f x| ≤ (‖c‖₊ : ℝ)
    rw [show f x + c - f x = c by ring, hnorm]
  · intro x
    change |f (e.symm x) - g x| ≤ (‖c‖₊ : ℝ)
    have h := he (e.symm x)
    rw [e.apply_symm_apply] at h
    rw [h]
    change |f (e.symm x) - (f (e.symm x) + c)| ≤ (‖c‖₊ : ℝ)
    rw [show f (e.symm x) - (f (e.symm x) + c) = -c by ring, abs_neg, hnorm]
  · unfold functionalDistortionConditions
    refine ⟨?_, ?_⟩
    · intro p q hp hq
      have hpEq := second_eq_of_mem_homeomorph_correspondence e φ ψ (fun _ => rfl)
        (fun _ => rfl) p hp
      have hqEq := second_eq_of_mem_homeomorph_correspondence e φ ψ (fun _ => rfl)
        (fun _ => rfl) q hq
      rw [hpEq, hqEq, hdist]
      change heightPathDistance g (e p.1) (e q.1) ≤
        heightPathDistance g (e p.1) (e q.1) +
          ((‖c‖₊ + ‖c‖₊ : ℝ≥0) : ℝ≥0∞)
      exact le_add_of_nonneg_right bot_le
    · intro p q hp hq
      have hpEq := second_eq_of_mem_homeomorph_correspondence e φ ψ (fun _ => rfl)
        (fun _ => rfl) p hp
      have hqEq := second_eq_of_mem_homeomorph_correspondence e φ ψ (fun _ => rfl)
        (fun _ => rfl) q hq
      rw [hpEq, hqEq, hdist]
      change heightPathDistance g (e p.1) (e q.1) ≤
        heightPathDistance g (e p.1) (e q.1) +
          ((‖c‖₊ + ‖c‖₊ : ℝ≥0) : ℝ≥0∞)
      exact le_add_of_nonneg_right bot_le

theorem dFD_singleGraph_translate_le_abs (c : ℝ) :
    RGraph.dFD singleGraph ((RGraph.translateRGraph c).obj singleGraph) ≤ ENNReal.ofReal |c| := by
  calc
    RGraph.dFD singleGraph ((RGraph.translateRGraph c).obj singleGraph) ≤
        (‖c‖₊ : ℝ≥0∞) := RGraph.dFD_le_of_witness (singleGraph_translation_witness c)
    _ = ENNReal.ofReal |c| := Real.enorm_eq_ofReal_abs c

theorem dFD_singleGraph_translate_ge_abs (c : ℝ) :
    ENNReal.ofReal |c| ≤ RGraph.dFD singleGraph ((RGraph.translateRGraph c).obj singleGraph) := by
  have hmain := RGraph.geometricInterleavingDistance_le_dFD singleGraph
    ((RGraph.translateRGraph c).obj singleGraph)
  have hgeo := RGraph.geometricInterleavingDistance_translateRGraph_self singleGraph
    ⟨edgeTop⟩ c
  rw [hgeo] at hmain
  exact hmain

theorem dFD_singleGraph_translate_eq_abs (c : ℝ) :
    RGraph.dFD singleGraph ((RGraph.translateRGraph c).obj singleGraph) = ENNReal.ofReal |c| :=
  le_antisymm (dFD_singleGraph_translate_le_abs c) (dFD_singleGraph_translate_ge_abs c)

theorem dFD_singleHalf_singleGraph_eq_zero :
    RGraph.dFD singleHalfGraph singleGraph = 0 :=
  RGraph.dFD_eq_zero_of_iso subdivisionIso

private theorem emptyGraph_isEmpty : IsEmpty emptyGraph.obj.left := by
  change IsEmpty ((CylinderPresentation.ofFiniteData
    (TDA.Reeb.Examples.Cylinder.emptyData 0)).Realization S0)
  exact RGraph.Examples.emptyData_realization_isEmpty 0 S0

theorem dFD_emptyGraph_self : RGraph.dFD emptyGraph emptyGraph = 0 :=
  RGraph.dFD_eq_zero_of_isEmpty emptyGraph_isEmpty emptyGraph_isEmpty

theorem dFD_emptyGraph_singleGraph : RGraph.dFD emptyGraph singleGraph = ⊤ := by
  apply RGraph.dFD_eq_top_of_empty_nonempty
  · change IsEmpty ((CylinderPresentation.ofFiniteData
      (TDA.Reeb.Examples.Cylinder.emptyData 0)).Realization S0)
    exact RGraph.Examples.emptyData_realization_isEmpty 0 S0
  · exact ⟨edgeTop⟩

theorem dFD_singleGraph_emptyGraph : RGraph.dFD singleGraph emptyGraph = ⊤ := by
  apply RGraph.dFD_eq_top_of_nonempty_empty
  · exact ⟨edgeTop⟩
  · change IsEmpty ((CylinderPresentation.ofFiniteData
      (TDA.Reeb.Examples.Cylinder.emptyData 0)).Realization S0)
    exact RGraph.Examples.emptyData_realization_isEmpty 0 S0

end FunctionalDistortionExamples
end TDA.Reeb
