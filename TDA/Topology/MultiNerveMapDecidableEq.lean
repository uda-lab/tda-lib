import TDA.Topology.MultiNerveMap

/-!
# Multinerve refinement maps with caller-supplied decidable equality

These companions form finite images with the caller's `DecidableEq` instance. Their
component maps are induced by the same intersection inclusions as the classical API, and the cell
map equals `multiNerveMap` (`multiNerveMapWithDecidableEq_eq_multiNerveMap`).
-/

namespace TDA.Topology

open Finset Set

noncomputable section

universe u v w

variable {X : Type u} {I : Type v} {J : Type w}
  [TopologicalSpace X]

private theorem image_eq_of_decidableEq {A B : Type*}
    (d₁ d₂ : DecidableEq B) (f : A → B) (s : Finset A) :
    @Finset.image A B d₁ f s = @Finset.image A B d₂ f s := by
  apply Finset.ext
  intro b
  simp only [Finset.mem_image]

section refinementFaceMapWithDecidableEq

variable {U : CoverFamily X I} {V : CoverFamily X J}

/-- The map on path components induced by the selected-refinement inclusion, using the
caller's decidable equality to form the image index set. -/
def refinementFaceMapWithDecidableEq [DecidableEq J] (R : Refinement U V)
    (σ : Finset I) :
    ZerothHomotopy (interMember U σ) →
      ZerothHomotopy (interMember V (σ.image R.selector)) :=
  componentMap (preimageSetInclusion (ContinuousMap.id X) (interMember_image_subset R σ))

/-- Representative formula for the caller-instance refinement face map. -/
@[simp]
theorem refinementFaceMapWithDecidableEq_mk [DecidableEq J] (R : Refinement U V)
    (σ : Finset I) (x : interMember U σ) :
    refinementFaceMapWithDecidableEq R σ (ZerothHomotopy.mk x) =
      ZerothHomotopy.mk
        (⟨x.1, interMember_image_subset R σ x.2⟩ :
          interMember V (σ.image R.selector)) :=
  rfl

/-- Caller-instance refinement face maps commute with face maps. -/
theorem refinementFaceMapWithDecidableEq_faceMap [DecidableEq J] (R : Refinement U V)
    {σ τ : Finset I} (h : τ ⊆ σ) (c : ZerothHomotopy (interMember U σ)) :
    faceMap V (Finset.image_subset_image h)
        (refinementFaceMapWithDecidableEq R σ c) =
      refinementFaceMapWithDecidableEq R τ (faceMap U h c) := by
  induction c using ZerothHomotopy.rec with
  | mk x => rfl

end refinementFaceMapWithDecidableEq

section multiNerveMapWithDecidableEq

variable {U : CoverFamily X I} {V : CoverFamily X J}

/-- The multinerve cell map of a selected refinement, using the caller's decidable equality
to form each image support. -/
def multiNerveMapWithDecidableEq [DecidableEq J] (R : Refinement U V) :
    MultiNerveCell U → MultiNerveCell V := fun a =>
  MultiNerveCell.mk (a.support.image R.selector) (a.support_nonempty.image R.selector)
    (refinementFaceMapWithDecidableEq R a.support a.component)

/-- The support of the caller-instance image cell is the image of its support. -/
@[simp]
theorem support_multiNerveMapWithDecidableEq [DecidableEq J] (R : Refinement U V)
    (a : MultiNerveCell U) :
    (multiNerveMapWithDecidableEq R a).support = a.support.image R.selector := rfl

/-- Formula for the image of a represented cell under the caller-instance map. -/
theorem multiNerveMapWithDecidableEq_mk [DecidableEq J] (R : Refinement U V)
    (σ : Finset I) (hσ : σ.Nonempty)
    (c : ZerothHomotopy (interMember U σ)) :
    multiNerveMapWithDecidableEq R (MultiNerveCell.mk σ hσ c) =
      MultiNerveCell.mk (σ.image R.selector) (hσ.image R.selector)
        (refinementFaceMapWithDecidableEq R σ c) :=
  rfl

end multiNerveMapWithDecidableEq

section classicalCompatibility

variable {U : CoverFamily X I} {V : CoverFamily X J}

omit [TopologicalSpace X] in
private theorem interMember_image_subset_classical [DecidableEq J]
    (R : Refinement U V) (σ : Finset I) :
    interMember V (σ.image R.selector) ⊆
      interMember V (@Finset.image I J (Classical.decEq J) R.selector σ) := by
  have himage :
      σ.image R.selector = @Finset.image I J (Classical.decEq J) R.selector σ :=
    image_eq_of_decidableEq ‹DecidableEq J› (Classical.decEq J) R.selector σ
  rw [himage]

/-- The canonical transport from the caller-image intersection to the classical-image
intersection, induced by the identity inclusion of the underlying space. -/
def refinementFaceMapClassicalTransport [DecidableEq J] (R : Refinement U V)
    (σ : Finset I) :
    ZerothHomotopy (interMember V (σ.image R.selector)) →
      ZerothHomotopy
        (interMember V (@Finset.image I J (Classical.decEq J) R.selector σ)) :=
  componentMap (preimageSetInclusion (ContinuousMap.id X)
    (interMember_image_subset_classical R σ))

/-- After canonical transport, the caller-instance face map is the classical face map. -/
theorem refinementFaceMapWithDecidableEq_classical [DecidableEq J]
    (R : Refinement U V) (σ : Finset I) :
    refinementFaceMapClassicalTransport R σ ∘
      refinementFaceMapWithDecidableEq R σ = refinementFaceMap R σ := by
  funext c
  induction c using ZerothHomotopy.rec with
  | mk x => rfl

/-- The canonical transport agrees with the classical face map at representatives. -/
theorem refinementFaceMapWithDecidableEq_classical_mk [DecidableEq J]
    (R : Refinement U V) (σ : Finset I) (x : interMember U σ) :
    refinementFaceMapClassicalTransport R σ
      (refinementFaceMapWithDecidableEq R σ (ZerothHomotopy.mk x)) =
        refinementFaceMap R σ (ZerothHomotopy.mk x) := by
  have h := congrFun (refinementFaceMapWithDecidableEq_classical R σ)
    (ZerothHomotopy.mk x)
  simpa only [Function.comp_apply] using h

/-- The caller and classical cell formulas have the same support and components after the
canonical component transport. -/
theorem multiNerveMapWithDecidableEq_mk_classical [DecidableEq J]
    (R : Refinement U V) (σ : Finset I)
    (c : ZerothHomotopy (interMember U σ)) :
    (∀ j, j ∈ σ.image R.selector ↔
        j ∈ @Finset.image I J (Classical.decEq J) R.selector σ) ∧
      refinementFaceMapClassicalTransport R σ
        (refinementFaceMapWithDecidableEq R σ c) =
          refinementFaceMap R σ c := by
  constructor
  · intro j
    simp only [Finset.mem_image]
  · exact congrFun (refinementFaceMapWithDecidableEq_classical R σ) c

/-- The cell map for the caller's decidable equality is `multiNerveMap`, which forms the image
supports classically. The face-order, identity, composition and projection laws of `multiNerveMap`
transfer by rewriting with this equality. -/
theorem multiNerveMapWithDecidableEq_eq_multiNerveMap [DecidableEq J] (R : Refinement U V) :
    multiNerveMapWithDecidableEq R = multiNerveMap R := by
  funext a
  refine MultiNerveCell.ext_of_support_eq (support_multiNerveMap_eq_image R a).symm ?_
  rcases a with ⟨⟨σ, hσ⟩, c⟩
  induction c using ZerothHomotopy.rec with
  | mk x => rfl

end classicalCompatibility

end

end TDA.Topology
