import TDA.Sheaf.ProperBaseChange

/-! # Proper base change for compact projections and interval fibres -/

noncomputable section

open CategoryTheory Limits Topology

namespace TDA.Sheaf.ProperBaseChangeExamples

attribute [local instance] HasDerivedCategory.standard

/-- For a compact Hausdorff space `K`, projection from `ℝ × K` has invertible derived base
change along every map to the real line. -/
theorem isIso_baseChange_compactProjection (K Y' : TopCat.{0}) [CompactSpace K] [T2Space K]
    (g : Y' ⟶ TopCat.of ℝ) :
    let p : TopCat.of (ℝ × K) ⟶ TopCat.of ℝ := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
    IsIso (baseChange ℚ (IsPullback.of_hasPullback p g).w) := by
  intro p
  exact isIso_baseChange_of_isProperMap ℚ isProperMap_fst_of_compactSpace
    (IsPullback.of_hasPullback p g)

/-- The compact-fibre theorem gives the same canonical point mate for an interval
fibre as the interval-fibration theorem. -/
theorem isIso_baseChange_intervalFibre {X Y : TopCat.{0}} {π : X ⟶ Y}
    (hπ : IntervalFibration π) (y : Y) : IsIso (baseChange ℚ (hπ.e_comp y)) := by
  let K := TopCat.of (Set.Icc (hπ.lo y) (hπ.hi y))
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let r : X ⟶ TopCat.of ℝ := TopCat.ofHom hπ.t
  have hi : IsInducing (hπ.e y ≫ r) := by
    change IsInducing (fun z : K => hπ.t (hπ.e y z))
    have h : (fun z : K => hπ.t (hπ.e y z)) = Subtype.val := funext (hπ.t_e y)
    rw [h]
    exact IsInducing.subtypeVal
  have hR : Set.range (hπ.e y) = π ⁻¹' {y} := Set.ext fun _ => hπ.mem_range
  exact isIso_baseChange_of_compactFibre ℚ hπ.isClosedMap y (hπ.e y) r hi hR (hπ.e_comp y)

end TDA.Sheaf.ProperBaseChangeExamples
