import TDA.Sheaf.PLProjectedDirectionMax
import TDA.Sheaf.RationalPointProjectionSheaf

/-! # Finite-direction bounds for planar point placements -/

noncomputable section

open CategoryTheory DerivedCategory TDA.Simplicial TDA.Topology
open TDA.Filtration.RationalAlpha (castPoint castPoint_apply_zero castPoint_apply_one
  distSq_cast sqDist)
open TDA.Sheaf.BandConvolution TDA.Sheaf.RationalPointProjection
open scoped ENNReal InnerProductSpace NNReal

namespace TDA.Sheaf.PLProjectedDirectionMaxExamples

attribute [local instance] HasDerivedCategory.standard

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private abbrev point : PreAbstractSimplicialComplex (Fin 1) := ⊤
private def origin : Fin 1 → Plane := fun _ => castPoint (0, 0)
private def translated : Fin 1 → Plane := fun _ => castPoint (1, 1)
private def diagonal : UnitDir := ⟨unitDirection (1, 1), unitDirection_norm (by decide)⟩

private def pointVertex : Realization point :=
  SubdivisionRealization.vertexPoint point 0 (Finset.singleton_nonempty _)

private theorem planeMap_point (p : Fin 1 → Plane) (x : Realization point) :
    planeMap point p x = p 0 := by
  have e : x = pointVertex := Subsingleton.elim _ _
  rw [e]
  exact SubdivisionRealization.realize_vertexPoint point p 0 (0 : Fin 1) (Finset.singleton_nonempty _)

/-- The projected image of the single vertex is the skyscraper at its projected height. -/
private def projectedPoint (p : Fin 1 → Plane) (u : UnitDir) :
    projectedPlus ℚ point p u ≅ skyscraper ℚ (axisMap u (p 0)) := by
  letI : Unique (Realization point) := ⟨⟨pointVertex⟩, fun _ => Subsingleton.elim _ _⟩
  let e : TopCat.of (Realization point) ≅ pt :=
    TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique _ _)
  let f := ptOf (X := realLine) (axisMap u (p 0))
  have h : realizationHeight point (heights p u) = e.hom ≫ f := by
    rw [← planeMap_comp]
    exact TopCat.ext fun x => congrArg (axisMap u) (planeMap_point p x)
  refine projectedIso ℚ point p u ≪≫ ?_
  rw [h]
  exact directImageConstantCompIso ℚ e.hom f ≪≫ directImageConstantPointIso ℚ (axisMap u (p 0))

private theorem diagonal_origin : axisMap diagonal (origin 0) = 0 := by
  have h : origin 0 = 0 := by
    ext i
    fin_cases i <;> norm_num [origin, castPoint_apply_zero, castPoint_apply_one]
  change innerSL ℝ diagonal.val (origin 0) = 0
  rw [h, map_zero]

private theorem diagonal_translated : axisMap diagonal (translated 0) = Real.sqrt 2 := by
  change ⟪unitDirection (1, 1), castPoint (1, 1)⟫_ℝ = Real.sqrt 2
  rw [unitDirection, real_inner_smul_left]
  have hnorm : (directionSq (1, 1) : ℝ) = 2 := by norm_num [directionSq]
  have hinner : ⟪castPoint (1, 1), castPoint (1, 1)⟫_ℝ = 2 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [castPoint_apply_zero, castPoint_apply_one]
  rw [hnorm, hinner]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  calc
    (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2) ^ 2 :=
      congrArg _ (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
    _ = Real.sqrt 2 := by field_simp

private theorem translated_displacement : dist (origin 0) (translated 0) = Real.sqrt 2 := by
  have h : dist (origin 0) (translated 0) ^ 2 = 2 := by
    change dist (castPoint (0, 0)) (castPoint (1, 1)) ^ 2 = 2
    rw [distSq_cast]
    norm_num [sqDist]
  simpa only [Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt h

example (U : Finset UnitDir) (hU : diagonal ∈ U) :
    directionMax ℚ point origin point translated U ⟨diagonal, hU⟩ =
        ENNReal.ofReal (Real.sqrt 2) ∧
      NormedBand.convolutionDistance ℚ Plane (planeImage ℚ point origin)
        (planeImage ℚ point translated) = ENNReal.ofReal (Real.sqrt 2) := by
  have hdiag : projectedMatching ℚ point origin point translated diagonal =
      ENNReal.ofReal (Real.sqrt 2) := by
    rw [← projectedIsometry, distance_congr (projectedPoint origin diagonal)
      (projectedPoint translated diagonal), distance_skyscraper, diagonal_origin,
      diagonal_translated, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hlo : ENNReal.ofReal (Real.sqrt 2) ≤
      directionMax ℚ point origin point translated U ⟨diagonal, hU⟩ :=
    hdiag ▸ Finset.le_sup' (projectedMatching ℚ point origin point translated) hU
  have hmid := directionMax_le_convolutionDistance ℚ point origin point translated U ⟨diagonal, hU⟩
  have hhi : NormedBand.convolutionDistance ℚ Plane (planeImage ℚ point origin)
      (planeImage ℚ point translated) ≤ ENNReal.ofReal (Real.sqrt 2) := by
    let r : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩
    change _ ≤ ENNReal.ofReal (r : ℝ)
    rw [ENNReal.ofReal_coe_nnreal]
    apply NormedBand.convolutionDistance_le_of_directImage ℚ Plane (planeMap point origin)
      (planeMap point translated) _ (constantCoefficients ℚ _)
    intro x
    rw [planeMap_point, planeMap_point, translated_displacement]
    exact le_rfl
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

end TDA.Sheaf.PLProjectedDirectionMaxExamples
