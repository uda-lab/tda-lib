import TDA.Reeb.FunctionalDistortionComparison
import TDA.Reeb.FunctionalDistortionExamples
import TDA.Reeb.GraphPLHeight
import Mathlib.Combinatorics.SimpleGraph.Star

open scoped NNReal ENNReal

namespace TDA.Reeb.FunctionalDistortionComparisonExamples

open RGraph
open TDA.Reeb.Examples.RGraphCosheafEquivalence
open TDA.Reeb.Examples.ConstructibleCylinder (S0)
open TDA.Reeb.Examples.GeometricInterleaving (edgeTop)
open TDA.Reeb.GraphRealization

noncomputable section

abbrev branchStar : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0

private def branchSwapEquiv : Fin 4 ≃ Fin 4 := Equiv.swap 1 2

private def branchSwap : branchStar →g branchStar where
  toFun := branchSwapEquiv
  map_rel' := by
    intro v w h
    rw [SimpleGraph.starGraph_adj] at h ⊢
    refine ⟨?_, ?_⟩
    · intro heq
      exact h.1 (branchSwapEquiv.injective heq)
    · rcases h.2 with hv | hw
      · left
        rw [hv]
        exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      · right
        rw [hw]
        exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

private def branchHeights (v : Fin 4) : ℝ := if v = 0 then 0 else 1

private theorem branchHeights_mem (v : Fin 4) : branchHeights v ∈ Set.Icc 0 1 := by
  by_cases hv : v = 0 <;> simp [branchHeights, hv]

private theorem branchSwap_zero : branchSwapEquiv 0 = 0 := by
  exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

private theorem branchHeights_swap (v : Fin 4) :
    branchHeights (branchSwapEquiv v) = branchHeights v := by
  by_cases hv : v = 0
  · subst v
    simp [branchHeights, branchSwap_zero]
  · have hne : branchSwapEquiv v ≠ 0 := by
      intro heq
      apply hv
      apply branchSwapEquiv.injective
      rw [branchSwap_zero]
      exact heq
    simp [branchHeights, hv, hne]

private theorem branchSwap_plHeight :
    (GraphPL.plHeight branchStar branchHeights).comp
        (realizationMap branchSwap) = GraphPL.plHeight branchStar branchHeights := by
  apply GraphPL.plHeight_unique
  · intro v
    simp [ContinuousMap.comp_apply, realizationMap_vertex, GraphPL.plHeight_vertex,
      branchSwap, branchHeights_swap]
  · intro d t
    simp [ContinuousMap.comp_apply, realizationMap_edgePoint, GraphPL.plHeight_edgePoint,
      GraphPL.dartHeight, branchSwap, SimpleGraph.Hom.mapDart, branchHeights_swap]

private theorem branchHeight_mem (x : Realization branchStar) :
    GraphPL.plHeight branchStar branchHeights x ∈ Set.Icc 0 1 := by
  induction x using GraphRealization.ind branchStar with
  | vertex v =>
      simpa only [GraphPL.plHeight_vertex] using branchHeights_mem v
  | edgePoint d t =>
      simp only [GraphPL.plHeight_edgePoint, GraphPL.dartHeight]
      have hfst := branchHeights_mem d.fst
      have hsnd := branchHeights_mem d.snd
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hfst.1,
          mul_nonneg ht0 hsnd.1]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hfst.2),
          mul_nonneg ht0 (sub_nonneg.mpr hsnd.2)]

private theorem branchStar_pathConnected : PathConnectedSpace (Realization branchStar) :=
  (GraphRealization.connected_iff_pathConnectedSpace branchStar).1
    (SimpleGraph.connected_starGraph 0)

private def branchPhi : C(Realization branchStar, Realization branchStar) :=
  realizationMap branchSwap

private def branchHeightMapPair : HeightMapPair
    (GraphPL.plHeight branchStar branchHeights)
    (GraphPL.plHeight branchStar branchHeights) 1 := by
  letI : PathConnectedSpace (Realization branchStar) := branchStar_pathConnected
  refine {
    φ := branchPhi
    ψ := ContinuousMap.id _
    hφ := ?_
    hψ := ?_
    hψφ := ?_
    hφψ := ?_
  }
  · intro x
    have h := congrArg (fun f : C(Realization branchStar, ℝ) => f x) branchSwap_plHeight
    change |GraphPL.plHeight branchStar branchHeights (branchPhi x) -
      GraphPL.plHeight branchStar branchHeights x| ≤ (1 : ℝ)
    rw [show GraphPL.plHeight branchStar branchHeights (branchPhi x) =
      GraphPL.plHeight branchStar branchHeights x by
        simpa [branchPhi, ContinuousMap.comp_apply] using h]
    norm_num
  · intro y
    change |GraphPL.plHeight branchStar branchHeights y -
      GraphPL.plHeight branchStar branchHeights y| ≤ (1 : ℝ)
    norm_num
  · intro x
    let γ := PathConnectedSpace.somePath x (branchPhi x)
    refine ⟨γ, ?_⟩
    intro t
    rcases branchHeight_mem (γ t) with ⟨htlo, hthi⟩
    rcases branchHeight_mem x with ⟨hxlo, hxhi⟩
    have hbound :
        |GraphPL.plHeight branchStar branchHeights (γ t) -
          GraphPL.plHeight branchStar branchHeights x| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith
    norm_num
    exact hbound
  · intro y
    let γ := PathConnectedSpace.somePath y (branchPhi y)
    refine ⟨γ, ?_⟩
    intro t
    rcases branchHeight_mem (γ t) with ⟨htlo, hthi⟩
    rcases branchHeight_mem y with ⟨hylo, hyhi⟩
    have hbound :
        |GraphPL.plHeight branchStar branchHeights (γ t) -
          GraphPL.plHeight branchStar branchHeights y| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith
    norm_num
    exact hbound

private def branchWitness :=
  FunctionalDistortionWitness.ofHeightMapPair branchHeightMapPair

private def mixedBranchP : Realization branchStar × Realization branchStar :=
  (vertex branchStar 1, vertex branchStar 2)

private def mixedBranchQ : Realization branchStar × Realization branchStar :=
  (vertex branchStar 2, vertex branchStar 2)

private theorem mixedBranchP_not_swapped :
    mixedBranchP.1 ≠ branchWitness.ψ mixedBranchP.2 := by
  change vertex branchStar 1 ≠ vertex branchStar 2
  intro h
  exact (by decide : (1 : Fin 4) ≠ 2) ((vertex_injective branchStar) h)

private theorem mixedBranchQ_not_forward :
    mixedBranchQ.2 ≠ branchWitness.φ mixedBranchQ.1 := by
  change vertex branchStar 2 ≠ realizationMap branchSwap (vertex branchStar 2)
  rw [realizationMap_vertex]
  intro h
  exact (by decide : (2 : Fin 4) ≠ 1) ((vertex_injective branchStar) h)

private theorem mixedBranchP_mem :
    mixedBranchP ∈ functionalDistortionCorrespondence branchWitness.φ branchWitness.ψ := by
  change mixedBranchP ∈ Set.range (fun x => (x, branchWitness.φ x)) ∪
    Set.range (fun y => (branchWitness.ψ y, y))
  left
  refine ⟨vertex branchStar 1, ?_⟩
  simp [mixedBranchP, branchWitness, branchHeightMapPair,
    FunctionalDistortionWitness.ofHeightMapPair, branchPhi,
    realizationMap_vertex, branchSwap, branchSwapEquiv]

private theorem mixedBranchQ_mem :
    mixedBranchQ ∈ functionalDistortionCorrespondence branchWitness.φ branchWitness.ψ := by
  change mixedBranchQ ∈ Set.range (fun x => (x, branchWitness.φ x)) ∪
    Set.range (fun y => (branchWitness.ψ y, y))
  right
  refine ⟨vertex branchStar 2, ?_⟩
  simp [mixedBranchQ, branchWitness, branchHeightMapPair,
    FunctionalDistortionWitness.ofHeightMapPair]

/-- A mixed graph/swapped-graph pair on a branching realization uses the public map-pair theorem. -/
example :
    mixedBranchP.1 ≠ branchWitness.ψ mixedBranchP.2 ∧
      mixedBranchQ.2 ≠ branchWitness.φ mixedBranchQ.1 ∧
      heightPathDistance (GraphPL.plHeight branchStar branchHeights)
        mixedBranchP.1 mixedBranchQ.1 ≤
      heightPathDistance (GraphPL.plHeight branchStar branchHeights)
          mixedBranchP.2 mixedBranchQ.2 + 6 ∧
    heightPathDistance (GraphPL.plHeight branchStar branchHeights)
        mixedBranchP.2 mixedBranchQ.2 ≤
      heightPathDistance (GraphPL.plHeight branchStar branchHeights)
          mixedBranchP.1 mixedBranchQ.1 + 6 := by
  constructor
  · exact mixedBranchP_not_swapped
  constructor
  · exact mixedBranchQ_not_forward
  have h := branchWitness.distortion
  rw [functionalDistortionConditions] at h
  constructor
  · have h' := h.1 mixedBranchP mixedBranchQ mixedBranchP_mem mixedBranchQ_mem
    norm_num at h'
    exact h'
  · have h' := h.2 mixedBranchP mixedBranchQ mixedBranchP_mem mixedBranchQ_mem
    norm_num at h'
    exact h'

private def signedBranchHeights (v : Fin 4) : ℝ :=
  if v = 0 then 0 else if v = 2 then -1 else 1

private theorem branchHeights_eq_abs (v : Fin 4) :
    branchHeights v = |signedBranchHeights v| := by
  fin_cases v <;> norm_num [branchHeights, signedBranchHeights]

private theorem branchStar_dart_center (d : branchStar.Dart) : d.fst = 0 ∨ d.snd = 0 := by
  have h := d.adj
  rw [SimpleGraph.starGraph_adj] at h
  exact h.2

/-- The branch height is the absolute value of a signed height that is negative on leaf `2`. -/
private theorem branchHeight_eq_abs (x : Realization branchStar) :
    GraphPL.plHeight branchStar branchHeights x =
      |GraphPL.plHeight branchStar signedBranchHeights x| := by
  have hb : branchHeights 0 = 0 := by simp [branchHeights]
  have hs : signedBranchHeights 0 = 0 := by simp [signedBranchHeights]
  induction x using GraphRealization.ind branchStar with
  | vertex v =>
      simpa only [GraphPL.plHeight_vertex] using branchHeights_eq_abs v
  | edgePoint d t =>
      simp only [GraphPL.plHeight_edgePoint, GraphPL.dartHeight]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      rcases branchStar_dart_center d with h | h
      · rw [h, hb, hs, branchHeights_eq_abs d.snd]
        simp [abs_mul, abs_of_nonneg ht0]
      · rw [h, hb, hs, branchHeights_eq_abs d.fst]
        simp [abs_mul, abs_of_nonneg ht1]

/-- Every path between the leaves `1` and `2` meets the centre, so its height oscillation is at
least one. -/
private theorem leafPath_oscillation_ge
    (γ : Path (vertex branchStar 1) (vertex branchStar 2)) :
    1 ≤ heightPathOscillation (GraphPL.plHeight branchStar branchHeights) γ := by
  have hcont : Continuous fun t : unitInterval =>
      GraphPL.plHeight branchStar signedBranchHeights (γ t) :=
    (GraphPL.plHeight branchStar signedBranchHeights).continuous.comp γ.continuous
  have hzero : (0 : ℝ) ∈ Set.range fun t : unitInterval =>
      GraphPL.plHeight branchStar signedBranchHeights (γ t) := by
    apply intermediate_value_univ (a := 1) (b := 0) hcont
    simp [signedBranchHeights]
  obtain ⟨t, ht⟩ := hzero
  simp only at ht
  have h := heightPathOscillation_abs_sub_le (GraphPL.plHeight branchStar branchHeights) γ t
  rw [branchHeight_eq_abs (γ t), ht] at h
  simpa [branchHeights] using h

/-- The two distinct leaves are at height-path distance exactly one. -/
private theorem leaf_heightPathDistance :
    heightPathDistance (GraphPL.plHeight branchStar branchHeights)
      (vertex branchStar 1) (vertex branchStar 2) = 1 := by
  unfold heightPathDistance
  apply le_antisymm
  · let _ : PathConnectedSpace (Realization branchStar) := branchStar_pathConnected
    let γ := PathConnectedSpace.somePath (vertex branchStar 1) (vertex branchStar 2)
    refine (iInf_le _ γ).trans ?_
    rw [ENNReal.ofReal_le_one]
    unfold heightPathOscillation heightPathRange
    have hne : (Set.range fun t : unitInterval =>
        GraphPL.plHeight branchStar branchHeights (γ t)).Nonempty := ⟨_, 0, rfl⟩
    have hsup : sSup (Set.range fun t : unitInterval =>
        GraphPL.plHeight branchStar branchHeights (γ t)) ≤ 1 :=
      csSup_le hne (by rintro _ ⟨t, rfl⟩; exact (branchHeight_mem _).2)
    have hinf : 0 ≤ sInf (Set.range fun t : unitInterval =>
        GraphPL.plHeight branchStar branchHeights (γ t)) :=
      le_csInf hne (by rintro _ ⟨t, rfl⟩; exact (branchHeight_mem _).1)
    linarith
  · refine le_iInf fun γ => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (leafPath_oscillation_ge γ)

/-- Computed independently of the witness: the mixed pair compares two distinct leaves at
distance one with a self-distance zero, so the distortion inequality fails without added
width. -/
example :
    heightPathDistance (GraphPL.plHeight branchStar branchHeights)
        mixedBranchP.1 mixedBranchQ.1 = 1 ∧
      heightPathDistance (GraphPL.plHeight branchStar branchHeights)
        mixedBranchP.2 mixedBranchQ.2 = 0 ∧
      ¬ heightPathDistance (GraphPL.plHeight branchStar branchHeights)
          mixedBranchP.1 mixedBranchQ.1 ≤
        heightPathDistance (GraphPL.plHeight branchStar branchHeights)
          mixedBranchP.2 mixedBranchQ.2 + 0 := by
  have h₁ : heightPathDistance (GraphPL.plHeight branchStar branchHeights)
      mixedBranchP.1 mixedBranchQ.1 = 1 := leaf_heightPathDistance
  have h₀ : heightPathDistance (GraphPL.plHeight branchStar branchHeights)
      mixedBranchP.2 mixedBranchQ.2 = 0 := heightPathDistance_self _ _
  refine ⟨h₁, h₀, ?_⟩
  rw [h₁, h₀]
  norm_num

private abbrev translatedSingleGraph := (translateRGraph 1).obj singleGraph

/-- The finite comparison reuses #1571's exact translated-height functional-distortion result. -/
example :
    geometricInterleavingDistance singleGraph translatedSingleGraph = 1 ∧
      dFD singleGraph translatedSingleGraph = 1 := by
  constructor
  · simpa [translatedSingleGraph] using
      geometricInterleavingDistance_translateRGraph_self singleGraph ⟨edgeTop⟩ 1
  · simpa [translatedSingleGraph] using
      FunctionalDistortionExamples.dFD_singleGraph_translate_eq_abs 1

example :
    geometricInterleavingDistance singleGraph translatedSingleGraph ≤
        dFD singleGraph translatedSingleGraph ∧
      dFD singleGraph translatedSingleGraph ≤
        3 * geometricInterleavingDistance singleGraph translatedSingleGraph :=
  ⟨geometricInterleavingDistance_le_dFD _ _,
    dFD_le_three_mul_geometricInterleavingDistance _ _⟩

private theorem emptyGraph_isEmpty : IsEmpty emptyGraph.obj.left := by
  change IsEmpty ((CylinderPresentation.ofFiniteData
    (TDA.Reeb.Examples.Cylinder.emptyData 0)).Realization S0)
  exact RGraph.Examples.emptyData_realization_isEmpty 0 S0

example :
    geometricInterleavingDistance emptyGraph emptyGraph = 0 ∧
      dFD emptyGraph emptyGraph = 0 := by
  exact ⟨geometricInterleavingDistance_eq_zero_of_isEmpty emptyGraph_isEmpty emptyGraph_isEmpty,
    FunctionalDistortionExamples.dFD_emptyGraph_self⟩

/-- The empty/nonempty comparison exercises the `⊤` case of both distance infima. -/
example :
    geometricInterleavingDistance emptyGraph singleGraph = ⊤ ∧
      dFD emptyGraph singleGraph = ⊤ := by
  constructor
  · exact geometricInterleavingDistance_eq_top_of_isEmpty_of_nonempty
      emptyGraph_isEmpty ⟨edgeTop⟩
  · exact FunctionalDistortionExamples.dFD_emptyGraph_singleGraph

example :
    geometricInterleavingDistance emptyGraph singleGraph ≤
        dFD emptyGraph singleGraph ∧
      dFD emptyGraph singleGraph ≤
        3 * geometricInterleavingDistance emptyGraph singleGraph := by
  exact ⟨geometricInterleavingDistance_le_dFD _ _,
    dFD_le_three_mul_geometricInterleavingDistance _ _⟩

end

end TDA.Reeb.FunctionalDistortionComparisonExamples
