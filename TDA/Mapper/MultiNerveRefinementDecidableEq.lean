import TDA.Mapper.MultiNerveRefinement

/-!
# MultiNerve Mapper refinement maps with caller-supplied decidable equality

The preimage map companion uses the caller's equality for the finite image of labels.
Its classical compatibility is given by the component map of the identity inclusion
between the two target intersections.
-/

namespace TDA.Mapper

open Finset Set
open TDA.Topology

noncomputable section

universe u v w z

variable {X : Type u} {Y : Type v} {I : Type w} {J : Type z}
  [TopologicalSpace X] [TopologicalSpace Y]

private theorem image_eq_of_decidableEq {A B : Type*}
    (d₁ d₂ : DecidableEq B) (f : A → B) (s : Finset A) :
    @Finset.image A B d₁ f s = @Finset.image A B d₂ f s := by
  apply Finset.ext
  intro b
  simp only [Finset.mem_image]

section preimageMapWithDecidableEq

variable (f : C(X, Y)) (U : I → Set Y)
  (s : Finset (ComponentIndex f U))

/-- The map on path components induced by the component-cover inclusion into the selected
target preimage, using the caller's equality on target labels. -/
def interMemberPreimageMapWithDecidableEq [DecidableEq I] :
    ZerothHomotopy (interMember (componentCover f U) s) →
      ZerothHomotopy (f ⁻¹' ⋂ i ∈ s.image Sigma.fst, U i) :=
  componentMap (preimageSetInclusion (ContinuousMap.id X)
    (componentCover_interMember_subset_preimage f U s))

/-- Representative formula for the caller-instance component-cover map. -/
@[simp]
theorem interMemberPreimageMapWithDecidableEq_mk [DecidableEq I]
    (x : interMember (componentCover f U) s) :
    interMemberPreimageMapWithDecidableEq f U s (ZerothHomotopy.mk x) =
      ZerothHomotopy.mk
        (⟨x.1, componentCover_interMember_subset_preimage f U s x.2⟩ :
          f ⁻¹' ⋂ i ∈ s.image Sigma.fst, U i) :=
  rfl

private theorem preimage_intersection_subset_classical [DecidableEq I] :
    f ⁻¹' ⋂ i ∈ s.image Sigma.fst, U i ⊆
      f ⁻¹' ⋂ i ∈
        (letI : DecidableEq I := Classical.decEq I; s.image Sigma.fst), U i := by
  have himage :
      s.image Sigma.fst =
        (letI : DecidableEq I := Classical.decEq I; s.image Sigma.fst) := by
    exact image_eq_of_decidableEq ‹DecidableEq I› (Classical.decEq I) Sigma.fst s
  rw [himage]

/-- The canonical transport from the caller-image preimage intersection to the classical
image intersection, induced by the identity inclusion of the domain. -/
def interMemberPreimageMapClassicalTransport [DecidableEq I] :
    ZerothHomotopy (f ⁻¹' ⋂ i ∈ s.image Sigma.fst, U i) →
      ZerothHomotopy
        (f ⁻¹' ⋂ i ∈
          (letI : DecidableEq I := Classical.decEq I; s.image Sigma.fst), U i) :=
  componentMap (preimageSetInclusion (ContinuousMap.id X)
    (preimage_intersection_subset_classical f U s))

/-- The canonical transport identifies the caller-instance map with the classical map. -/
theorem interMemberPreimageMapWithDecidableEq_classical [DecidableEq I] :
    interMemberPreimageMapClassicalTransport f U s ∘
      interMemberPreimageMapWithDecidableEq f U s = interMemberPreimageMap f U s := by
  funext c
  induction c using ZerothHomotopy.rec with
  | mk x => rfl

/-- The canonical transport agrees with the classical map at representatives. -/
theorem interMemberPreimageMapWithDecidableEq_classical_mk [DecidableEq I]
    (x : interMember (componentCover f U) s) :
    interMemberPreimageMapClassicalTransport f U s
      (interMemberPreimageMapWithDecidableEq f U s (ZerothHomotopy.mk x)) =
        interMemberPreimageMap f U s (ZerothHomotopy.mk x) := by
  have h := congrFun (interMemberPreimageMapWithDecidableEq_classical f U s)
    (ZerothHomotopy.mk x)
  simpa only [Function.comp_apply] using h

/-- The caller-instance preimage map is injective, including when `s` is empty. -/
theorem interMemberPreimageMapWithDecidableEq_injective [DecidableEq I] :
    Function.Injective (interMemberPreimageMapWithDecidableEq f U s) := by
  intro c d hcd
  have htransport := congrArg (interMemberPreimageMapClassicalTransport f U s) hcd
  have hc :
      interMemberPreimageMapClassicalTransport f U s
        (interMemberPreimageMapWithDecidableEq f U s c) = interMemberPreimageMap f U s c :=
    by simpa only [Function.comp_apply] using
      congrFun (interMemberPreimageMapWithDecidableEq_classical f U s) c
  have hd :
      interMemberPreimageMapClassicalTransport f U s
        (interMemberPreimageMapWithDecidableEq f U s d) = interMemberPreimageMap f U s d :=
    by simpa only [Function.comp_apply] using
      congrFun (interMemberPreimageMapWithDecidableEq_classical f U s) d
  have hclassical : interMemberPreimageMap f U s c = interMemberPreimageMap f U s d := by
    calc
      interMemberPreimageMap f U s c =
          interMemberPreimageMapClassicalTransport f U s
            (interMemberPreimageMapWithDecidableEq f U s c) := hc.symm
      _ = interMemberPreimageMapClassicalTransport f U s
            (interMemberPreimageMapWithDecidableEq f U s d) := htransport
      _ = interMemberPreimageMap f U s d := hd
  exact interMemberPreimageMap_injective f U s hclassical

end preimageMapWithDecidableEq

end

end TDA.Mapper
