import TDA.Sheaf.IntervalHomologyDual
import TDA.Reeb.CircleMayerVietorisExamples
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The rational Mayer–Vietoris pairing on the circle

The indicator of the positive-real component evaluates to one on `[1] − [−1]`.
A degree-one lift in the union evaluates to one against its cohomological boundary.
-/

noncomputable section

open CategoryTheory DerivedCategory TopologicalSpace Metric TDA.Topology TDA.Reeb
open TDA.Reeb.Examples.CircleMayerVietoris TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.SingularCochains.Examples

private theorem basis_circle : Opens.IsBasis {W : Opens Circle | ContractibleSpace W} := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  obtain ⟨t, ht⟩ := Circle.exp_surjective x
  obtain ⟨e, he, hf⟩ := isLocalHomeomorph_circleExp t
  have htU : t ∈ e.source ∩ e ⁻¹' (U : Set Circle) := ⟨he, by
    change e t ∈ U
    rwa [← hf, ht]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage U.isOpen) t htU
  have hsub := hball.trans Set.inter_subset_left
  let W : Opens Circle := ⟨e '' ball t r, e.isOpen_image_of_subset_source isOpen_ball hsub⟩
  refine ⟨W, (e.homeomorphOfImageSubsetSource hsub rfl).contractibleSpace_iff.mp
    (contractibleSpace_ball hr), ?_, ?_⟩
  · exact ⟨t, mem_ball_self hr, hf ▸ ht⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hball hu).2

local notation "X" => TopCat.of Circle
local notation "f" => TopCat.ofHom circleHeight

private theorem opens_circle (W : Opens Circle) : ParacompactSpace W :=
  paracompactSpace_subtype_of_pseudoMetrizable (Y := Circle) W

private theorem lift_overlap :
    ∃ z, intervalMVδ circleHeight circleSquare ℚ 0 z = overlapClassDiff 1 :=
  (ShortComplex.moduleCat_exact_iff _).mp (intervalMV_exact_inter circleHeight circleSquare ℚ 0)
    _ (ConcreteCategory.congr_hom overlapClassDiff_comp_intervalMVInterMap 1)

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} ℚ) (TopCat.of Circle))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} ℚ) realLine)]
    [HasDerivedCategory (ModuleCat.{0} ℚ)]

set_option quotPrecheck false in
local notation "P" => (pushforwardPlus ℚ f).obj (constantCoefficients ℚ X)
/-- Evaluation on intervals for the imaginary-part height of the analytic circle. -/
def circleIntervalDualIso (J : OpenInterval) (n : ℕ) :
    (openCohomology ℚ J.toOpens n).obj P ≅
      (DualCochains.moduleDual ℚ).obj
        (Opposite.op ((intervalSingularHomology ℚ n circleHeight).obj J)) :=
  intervalSectionsDualIso ℚ opens_circle basis_circle f J n

local notation "I" => circleSquare.sw
local notation "N" => circleSquare.ne

/-- The overlap cohomology class corresponding to the positive-real-component indicator. -/
def positiveOverlapClass : (openCohomology ℚ (I).toOpens (0 : ℕ)).obj P :=
  (circleIntervalDualIso I 0).inv.hom positiveComponentFunctional.hom

private theorem positiveOverlapClass_eval :
    (circleIntervalDualIso I 0).hom.hom positiveOverlapClass = positiveComponentFunctional.hom :=
  Iso.inv_hom_id_apply (circleIntervalDualIso I 0) _

private theorem eval_lift (z : (intervalSingularHomology ℚ 1 circleHeight).obj N)
    (hz : intervalMVδ circleHeight circleSquare ℚ 0 z = overlapClassDiff 1) :
    (circleIntervalDualIso I 0).hom.hom positiveOverlapClass
      (intervalMVδ circleHeight circleSquare ℚ 0 z) = 1 := by
  rw [positiveOverlapClass_eval, hz]
  exact ConcreteCategory.congr_hom overlapClassDiff_comp_positiveComponentFunctional 1

/-- The positive-component class and a lift of `[1] − [−1]` pair to one on both sides
of the boundary comparison for the imaginary-part height. -/
theorem circle_boundary_pairing_one :
    ∃ z : (intervalSingularHomology ℚ 1 circleHeight).obj N,
      intervalMVδ circleHeight circleSquare ℚ 0 z = overlapClassDiff 1 ∧
      (circleIntervalDualIso N 1).hom.hom
          ((intervalSectionsMVδ ℚ circleSquare P 0).hom positiveOverlapClass) z = 1 ∧
      (circleIntervalDualIso I 0).hom.hom positiveOverlapClass
          (intervalMVδ circleHeight circleSquare ℚ 0 z) = 1 := by
  obtain ⟨z, hz⟩ := lift_overlap
  have he := eval_lift z hz
  exact ⟨z, hz, (intervalSectionsDualIso_boundary_apply ℚ circleSquare opens_circle basis_circle f
    0 positiveOverlapClass z).trans he, he⟩

-- The transposed boundary takes the functional of the lifted cycle to the functional
-- of its boundary. Both take value one on the positive-component indicator.
example :
    let Φ := intervalHomologyEvaluation ℚ opens_circle basis_circle f
    let δ := intervalSectionsMVδ ℚ circleSquare P 0
    ∃ z : (intervalSingularHomology ℚ 1 circleHeight).obj N,
      intervalMVδ circleHeight circleSquare ℚ 0 z = overlapClassDiff 1 ∧
      (DualCochains.moduleDual ℚ).map δ.op ((Φ 1).app N z) =
        (Φ 0).app I (intervalMVδ circleHeight circleSquare ℚ 0 z) ∧
      let φ : Module.Dual ℚ ((openCohomology ℚ (I).toOpens 0).obj P) :=
        ((Φ 0).app I).hom (intervalMVδ circleHeight circleSquare ℚ 0 z)
      φ positiveOverlapClass = 1 := by
  obtain ⟨z, hz, _, he⟩ := circle_boundary_pairing_one
  have sq := intervalHomologyEvaluation_boundary ℚ opens_circle basis_circle f circleSquare 0
  exact ⟨z, hz, (ConcreteCategory.congr_hom sq z).symm, he⟩

end TDA.Sheaf.SingularCochains.Examples
