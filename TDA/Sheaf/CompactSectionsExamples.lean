import TDA.Sheaf.CompactSections
import Mathlib.Topology.Maps.Proper.Basic

/-! # Compact-subspace and point base-change fixtures -/

noncomputable section

open CategoryTheory Limits Topology

namespace TDA.Sheaf.CompactSectionsExamples

/-- Sections on the closed unit interval are the colimit of sections on its open
neighbourhoods in the real line. -/
def isColimit_unitInterval (G : TopologicalSheaf (ModuleCat.{0} ℚ) (TopCat.of ℝ)) :
    IsColimit (compactSectionsCocone
      (subspaceInclusion (X := TopCat.of ℝ) (Set.Icc 0 1)) G) :=
  isColimit_compactSubsetSectionsCocone (X := TopCat.of ℝ) (Set.Icc 0 1) isCompact_Icc G

/-- The same comparison applies to the empty subspace of the real line. -/
def isColimit_empty (G : TopologicalSheaf (ModuleCat.{0} ℚ) (TopCat.of ℝ)) :
    IsColimit (compactSectionsCocone (subspaceInclusion (X := TopCat.of ℝ) ∅) G) :=
  isColimit_compactSubsetSectionsCocone ∅ isCompact_empty G

/-- The underived point mate for projection from the product of the real line and the
closed unit interval is invertible at every point of the real line. -/
theorem isIso_baseChangeSheaf_app_projection (x : ℝ)
    (G : TopologicalSheaf (ModuleCat.{0} ℚ) (TopCat.of (ℝ × Set.Icc (0 : ℝ) 1))) :
    let K := TopCat.of (Set.Icc (0 : ℝ) 1)
    let p : TopCat.of (ℝ × K) ⟶ TopCat.of ℝ := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
    let i : K ⟶ TopCat.of (ℝ × K) :=
      TopCat.ofHom ⟨Prod.mk x, continuous_const.prodMk continuous_id⟩
    let w : i ≫ p = toPt K ≫ ptOf (X := TopCat.of ℝ) x := rfl
    IsIso ((baseChangeSheaf ℚ w).app G) := by
  dsimp only
  let K := TopCat.of (Set.Icc (0 : ℝ) 1)
  let X := TopCat.of (ℝ × K)
  let p : X ⟶ TopCat.of ℝ := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let i : K ⟶ X := TopCat.ofHom ⟨Prod.mk x, continuous_const.prodMk continuous_id⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have h : Set.range i = p ⁻¹' {x} := by
    ext ⟨y, z⟩
    change (∃ v : K, (x, v) = (y, z)) ↔ y = x
    constructor
    · rintro ⟨v, hv⟩
      exact (congrArg Prod.fst hv).symm
    · rintro rfl
      exact ⟨z, rfl⟩
  exact isIso_baseChangeSheaf_app_of_compactFibre (f := p) isClosedMap_fst_of_compactSpace x
    i (𝟙 X) (isInducing_prodMkRight x) h rfl G

end TDA.Sheaf.CompactSectionsExamples
