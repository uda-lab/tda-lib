import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Proper addition on a closed support and the coordinate orthant

In the product topology on `Fin n → ℝ`, the projection of the addition fibre over `b`
onto its first coordinate is the clipping `A ∩ Iic b`. For closed `A`, compactness of all
these clippings characterizes properness of addition on `A ×ˢ Ici 0`.
-/

namespace TDA.Sheaf.OrthantClipping

open Set

variable {n : ℕ}

local notation "V" => Fin n → ℝ

/-- Addition on the product of two coordinate subsets with its subspace topology. -/
def addOn (A C : Set V) (z : A ×ˢ C) : V := z.val.1 + z.val.2

/-- Projecting the positive-orthant addition fibre over `b` gives the clipping at `b`. -/
theorem fst_image_addOn_fibre (A : Set V) (b : V) :
    (fun z : A ×ˢ Ici (0 : V) => z.val.1) '' (addOn A (Ici 0) ⁻¹' {b}) = A ∩ Iic b := by
  ext x
  constructor
  · rintro ⟨⟨⟨x, u⟩, hx, hu⟩, h, rfl⟩
    change x + u = b at h
    exact ⟨hx, h ▸ fun i => le_add_of_nonneg_right (hu i)⟩
  · rintro ⟨hx, hxb⟩
    exact ⟨⟨(x, b - x), hx, fun i => sub_nonneg.mpr (hxb i)⟩, by
      change x + (b - x) = b
      abel, rfl⟩

/-- For closed `A`, addition on `A ×ˢ Ici 0` is proper exactly when each lower clipping
`A ∩ Iic b` is compact. -/
theorem isProperMap_addOn_iff {A : Set V} (hA : IsClosed A) :
    IsProperMap (addOn A (Ici 0)) ↔ ∀ b : V, IsCompact (A ∩ Iic b) := by
  constructor
  · intro h b
    rw [← fst_image_addOn_fibre]
    exact (h.isCompact_preimage isCompact_singleton).image
      (continuous_fst.comp continuous_subtype_val)
  · intro h
    refine isProperMap_iff_isCompact_preimage.mpr
      ⟨continuous_add.comp continuous_subtype_val, ?_⟩
    intro K hK
    choose b hb using fun i : Fin n => hK.bddAbove_image (continuous_apply i).continuousOn
    let D : Set (V × V) := (A ×ˢ Ici 0) ∩ (fun z => z.1 + z.2) ⁻¹' K
    have hD : IsClosed D :=
      (hA.prod isClosed_Ici).inter (hK.isClosed.preimage continuous_add)
    have hcompact : IsCompact D := by
      apply (((h b).prod hK).image
        (show Continuous (fun z : V × V => (z.1, z.2 - z.1)) by fun_prop)).of_isClosed_subset hD
      rintro ⟨x, u⟩ ⟨⟨hx, hu⟩, hy⟩
      have hyb : x + u ≤ b := fun i => hb i ⟨x + u, hy, rfl⟩
      refine ⟨(x, x + u), ⟨⟨hx, fun i => (le_add_of_nonneg_right (hu i)).trans (hyb i)⟩,
        hy⟩, ?_⟩
      exact Prod.ext rfl (add_sub_cancel_left x u)
    have heq : addOn A (Ici 0) ⁻¹' K = Subtype.val ⁻¹' D := by
      ext z
      exact ⟨fun hz => ⟨z.property, hz⟩, And.right⟩
    rw [heq]
    exact (hA.prod isClosed_Ici).isClosedEmbedding_subtypeVal.isCompact_preimage hcompact

/-- The clipping of the translated positive orthant at `a` is the compact box `Icc a b`. -/
theorem isProperMap_addOn_Ici (a : V) : IsProperMap (addOn (Ici a) (Ici 0)) :=
  (isProperMap_addOn_iff isClosed_Ici).mpr fun _ => isCompact_Icc

/-- In positive dimension the fibre over the birth contains the diagonal ray
`(a + t • 1, -t • 1)`, so addition with the negative orthant fails to be proper. -/
theorem not_isCompact_addOn_Iic_fibre (hn : 0 < n) (a : V) :
    ¬ IsCompact (addOn (Ici a) (Iic 0) ⁻¹' {a}) := by
  intro h
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨b, hb⟩ := h.bddAbove_image
    (show Continuous (fun z : Ici a ×ˢ Iic (0 : V) => z.val.1 i) by fun_prop).continuousOn
  let t := max 0 (b - a i) + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let z : Ici a ×ˢ Iic (0 : V) :=
    ⟨(fun j => a j + t, fun _ => -t),
      fun j => le_add_of_nonneg_right ht, fun _ => neg_nonpos.mpr ht⟩
  have hz : z ∈ addOn (Ici a) (Iic 0) ⁻¹' {a} := by
    change (fun j => a j + t) + (fun _ => -t) = a
    ext j
    simp
  have hb' : a i + t ≤ b := hb ⟨z, hz, rfl⟩
  dsimp [t] at hb'
  linarith [le_max_right 0 (b - a i)]

/-- The negative-orthant addition map on a translated positive orthant is improper for `0 < n`. -/
theorem not_isProperMap_addOn_Iic (hn : 0 < n) (a : V) :
    ¬ IsProperMap (addOn (Ici a) (Iic 0)) :=
  fun h => not_isCompact_addOn_Iic_fibre hn a (h.isCompact_preimage isCompact_singleton)

end TDA.Sheaf.OrthantClipping
