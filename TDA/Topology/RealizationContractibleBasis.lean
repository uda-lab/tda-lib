import TDA.Topology.Realization
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Sets.Opens

/-!
# Contractible open neighbourhoods in finite realizations

Within the intersection of the coordinate stars indexed by the support of a point, every
face containing a nearby point contains the original point. Small coordinate balls in this
intersection are star-convex in the weight embedding, so they contract to their centres.
-/

open Set Convexity TopologicalSpace

namespace TDA.Topology

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

namespace Realization

private theorem contractible_preimage_of_convex [Finite V] (x : Realization K)
    (D : Set (V → ℝ)) (hD : Convex ℝ D) (hx : (x.val.weights : V → ℝ) ∈ D)
    (hs : ∀ y : Realization K, (y.val.weights : V → ℝ) ∈ D →
      x.val.weights.support ⊆ y.val.weights.support) :
    ContractibleSpace ((fun y : Realization K => (y.val.weights : V → ℝ)) ⁻¹' D) := by
  classical
  let w := fun y : Realization K => (y.val.weights : V → ℝ)
  apply (isEmbedding_weights.homeomorphImage (w ⁻¹' D)).contractibleSpace_iff.mpr
  have hstar : StarConvex ℝ (w x) (w '' (w ⁻¹' D)) := by
    rintro _ ⟨y, hy, rfl⟩ a b ha hb hab
    let z := convexCombPair a b ha hb hab x.val y.val
    have he : (z.weights : V → ℝ) = a • w x + b • w y := by
      simp [z, w, StdSimplex.weights_convexCombPair]
    have hsub : z.weights.support ⊆ y.val.weights.support := by
      intro v hv
      by_contra h
      have hxv : v ∉ x.val.weights.support := fun h' => h (hs y hy h')
      apply Finsupp.mem_support_iff.mp hv
      simpa [w, Finsupp.notMem_support_iff.mp h, Finsupp.notMem_support_iff.mp hxv]
        using congrFun he v
    let p : Realization K := ⟨z, (K.isRelLowerSet_faces y.property).2 hsub
      z.support_weights_nonempty⟩
    refine ⟨p, ?_, he⟩
    change (z.weights : V → ℝ) ∈ D
    rw [he]
    exact hD hx hy ha hb hab
  exact hstar.contractibleSpace ⟨w x, ⟨x, hx, rfl⟩⟩

/-- On a realization with finitely many labels the contractible opens form a basis. -/
theorem isBasis_contractibleOpens [Finite V] (K : PreAbstractSimplicialComplex V) :
    Opens.IsBasis {U : Opens (Realization K) | ContractibleSpace U} := by
  classical
  let _ := Fintype.ofFinite V
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  let w := fun y : Realization K => (y.val.weights : V → ℝ)
  let S := interMember (coordinateStar K) x.val.weights.support
  have hS : IsOpen S := isOpen_biInter_finset fun v _ => isOpen_coordinateStar v
  have hxS : x ∈ S := (mem_interMember_iff _).2 fun v hv => (mem_coordinateStar_iff x v).2 hv
  obtain ⟨D, hopen, hpre⟩ := isEmbedding_weights.toIsInducing.isOpen_iff.mp (U.isOpen.inter hS)
  have hD : w x ∈ D := show x ∈ w ⁻¹' D from hpre.symm ▸ ⟨hx, hxS⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen _ hD
  let B := Metric.ball (w x) r
  have hB : w ⁻¹' B ⊆ (U : Set (Realization K)) ∩ S := hpre ▸ Set.preimage_mono hball
  refine ⟨⟨w ⁻¹' B, Metric.isOpen_ball.preimage isEmbedding_weights.continuous⟩,
    contractible_preimage_of_convex x B (convex_ball _ _) (Metric.mem_ball_self hr) ?_,
    (show w x ∈ B from Metric.mem_ball_self hr), fun _ h => (hB h).1⟩
  intro y hy v hv
  exact (mem_coordinateStar_iff y v).1 ((mem_interMember_iff _).1 (hB hy).2 v hv)

end Realization

/-- A basis of contractible opens restricts along an open embedding. -/
theorem isBasis_contractibleOpens_of_isOpenEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsOpenEmbedding f)
    (h : Opens.IsBasis {U : Opens Y | ContractibleSpace U}) :
    Opens.IsBasis {U : Opens X | ContractibleSpace U} := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  let W : Opens Y := ⟨f '' U, hf.isOpenMap _ U.isOpen⟩
  obtain ⟨B, hB, hxB, hBW⟩ := Opens.isBasis_iff_nbhd.mp h (U := W) (Set.mem_image_of_mem f hx)
  have hBr : (B : Set Y) ⊆ Set.range f := fun _ hb => (Set.image_subset_range f _) (hBW hb)
  refine ⟨⟨f ⁻¹' B, B.isOpen.preimage hf.continuous⟩,
    (hf.toIsEmbedding.homeomorphOfSubsetRange hBr).contractibleSpace_iff.mpr hB, hxB, ?_⟩
  rintro y hy
  obtain ⟨z, hz, he⟩ := hBW hy
  exact hf.injective he ▸ hz

/-- Each open subspace of a finite realization has a basis of contractible opens. -/
theorem Realization.isBasis_contractibleOpens_of_isOpen [Finite V] {U : Set (Realization K)}
    (hU : IsOpen U) : Opens.IsBasis {B : Opens U | ContractibleSpace B} :=
  isBasis_contractibleOpens_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
    (Realization.isBasis_contractibleOpens K)

end TDA.Topology
