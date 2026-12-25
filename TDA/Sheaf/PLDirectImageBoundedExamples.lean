import TDA.Sheaf.BandConvolutionWitness
import TDA.Sheaf.PLDirectImageBounded

/-!
# Fixtures for real PL direct images

The segment with endpoint heights zero and one has the degree-zero closed-interval sheaf.
The triangle boundary with vertex heights zero, one and two has amplitude in `[0, 2])
by its three-edge cover. A single vertex of height zero gives the skyscraper at zero.
-/

noncomputable section

open CategoryTheory DerivedCategory Set TDA.Topology TDA.Sheaf TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.PLDirectImageBoundedExamples

attribute [local instance] HasDerivedCategory.standard

private def full (V : Type) : PreAbstractSimplicialComplex V := ⊤

private theorem univ_face (V : Type) [Fintype V] [Nonempty V] :
    Finset.univ ∈ full V := Finset.univ_nonempty

private def vertex {V : Type} [Fintype V] (v : V) : closedFace (full V) Finset.univ :=
  ⟨SubdivisionRealization.vertexPoint (full V) v (Finset.singleton_nonempty _),
    Finset.subset_univ _⟩

private def heights {n : ℕ} (v : Fin n) : ℝ := v.val

private theorem segment_range :
    range (closedFaceHeight (full (Fin 2)) Finset.univ heights) = Icc 0 1 := by
  let f := closedFaceHeight (full (Fin 2)) Finset.univ heights
  have h0 : (0 : ℝ) ∈ range f := ⟨vertex 0, by
    change closedFaceHeight (full (Fin 2)) Finset.univ heights (vertex 0) = 0
    rw [closedFaceHeight_apply, Fin.sum_univ_two]
    norm_num [vertex, SubdivisionRealization.vertexPoint, heights,
      Convexity.StdSimplex.weights_single, Finsupp.single_apply]⟩
  have h1 : (1 : ℝ) ∈ range f := ⟨vertex 1, by
    change closedFaceHeight (full (Fin 2)) Finset.univ heights (vertex 1) = 1
    rw [closedFaceHeight_apply, Fin.sum_univ_two]
    norm_num [vertex, SubdivisionRealization.vertexPoint, heights,
      Convexity.StdSimplex.weights_single, Finsupp.single_apply]⟩
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [closedFaceHeight_apply, Fin.sum_univ_two]
    have hsum := x.val.val.total_fin_two
    have ha := x.val.val.weights_nonneg 0
    have hb := x.val.val.weights_nonneg 1
    simp only [heights, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, smul_eq_mul,
      mul_zero, mul_one, zero_add]
    exact ⟨hb, by linarith⟩
  · have h := range_closedFaceHeight (univ_face (Fin 2)) heights
    change range f = Icc (sInf (range f)) (sSup (range f)) at h
    rw [h] at h0 h1 ⊢
    exact Icc_subset_Icc h0.1 h1.2

example :
    (pushforwardPlus ℚ (closedFaceHeight (full (Fin 2)) Finset.univ heights)).obj
        (constantCoefficients ℚ _) ≅
      (Plus.singleFunctor _ 0).obj
        ((TopologicalSheaf.pushforward (ModuleCat ℚ)
          (subspaceInclusion (X := realLine) (Icc 0 1))).obj
          (constSh ℚ (TopCat.of (Icc (0 : ℝ) 1)) (pointCoefficients ℚ))) := by
  let H := range (closedFaceHeight (full (Fin 2)) Finset.univ heights)
  have hH : H = Icc 0 1 := segment_range
  have hI : Icc (sInf H) (sSup H) = Icc 0 1 := by
    rw [hH, csInf_Icc zero_le_one, csSup_Icc zero_le_one]
  let G (I : Set ℝ) := (Plus.singleFunctor _ 0).obj
    ((TopologicalSheaf.pushforward (ModuleCat ℚ) (subspaceInclusion (X := realLine) I)).obj
      (constSh ℚ (TopCat.of I) (pointCoefficients ℚ)))
  exact directImageConstantClosedFaceIso ℚ (univ_face (Fin 2)) heights ≪≫
    eqToIso (congrArg G hI)

private def triangleBoundary : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := fun _ h =>
    ⟨h.1, fun _ hts ht => ⟨ht, (Finset.card_le_card hts).trans h.2⟩⟩

private def edges : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}

example :
    let P := (pushforwardPlus ℚ (realizationHeight triangleBoundary heights)).obj
      (constantCoefficients ℚ _)
    P.IsGE 0 ∧ P.IsLE 2 := by
  have hf : ∀ A ∈ edges, A.Nonempty ∧ A.card ≤ 2 := by decide
  have hc : ∀ s : Finset (Fin 3), s.Nonempty ∧ s.card ≤ 2 → ∃ A ∈ edges, s ⊆ A :=
    by decide
  exact isGE_isLE_directImage_realizationHeight ℚ triangleBoundary heights edges hf
    (fun x => hc x.val.weights.support x.property)

example :
    (pushforwardPlus ℚ (closedFaceHeight (full (Fin 1)) Finset.univ (fun _ => 0))).obj
        (constantCoefficients ℚ _) ≅ skyscraper ℚ 0 := by
  apply directImageConstantClosedFaceSkyscraperIso ℚ (univ_face (Fin 1))
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    change closedFaceHeight (full (Fin 1)) Finset.univ (fun _ => 0) p = 0
    rw [closedFaceHeight_apply]
    simp
  · intro hx
    obtain rfl := mem_singleton_iff.mp hx
    refine ⟨vertex (0 : Fin 1), ?_⟩
    rw [closedFaceHeight_apply]
    simp

private def stretched (v : Fin 2) : ℝ := 2 * (v.val : ℝ)

/-- Heights `(0,1)` and `(0,2)` on the full edge have band convolution distance at most one. -/
example : convolutionDistanceBounded ℚ
    (boundedDirectImageRealizationHeight ℚ (full (Fin 2)) heights)
    (boundedDirectImageRealizationHeight ℚ (full (Fin 2)) stretched) ≤ ENNReal.ofReal 1 := by
  rw [convolutionDistanceBounded_eq]
  refine (distanceB_boundedDirectImageRealizationHeight_le ℚ (full (Fin 2)) heights
    stretched).trans ?_
  refine iSup_le fun x => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal
    (dist_realizationHeight_le_of_vertex_bound (full (Fin 2)) heights stretched (fun v => by
      fin_cases v <;> norm_num [heights, stretched, Real.dist_eq]) x)

end TDA.Sheaf.PLDirectImageBoundedExamples
