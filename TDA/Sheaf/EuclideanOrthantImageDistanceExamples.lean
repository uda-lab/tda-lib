import TDA.Sheaf.EuclideanOrthantImageDistance
import TDA.Sheaf.EuclideanOrthantImageExamples

/-! # Fixed-radius witness and distance identities on the plane line-module example -/

noncomputable section

open CategoryTheory TopCat DerivedCategory TDA.Sheaf.OrthantSheaf TDA.Persistence Set
open TDA.Sheaf.EuclideanOrthantImage TDA.Sheaf.EuclideanOrthantImageExamples
open TDA.Sheaf.OrthantLocalizationExamples TDA.Sheaf.NormedBand
open scoped NNReal ENNReal ZeroObject

namespace TDA.Sheaf.EuclideanOrthantImageDistanceExamples

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

/-- The plane line module has a proper image presentation, by the identity. -/
private def presentation_lineModule :
    Presentation 2 k (lineModule (k := k)) ((ofModule 2 k).obj (lineModule (k := k))) :=
  ⟨Iso.refl _, by
    apply (OrthantClipping.isProperMap_addOn_iff
      (A := closedSupport 2 k ((ofModule 2 k).obj (lineModule (k := k)))) isClosed_closure).mpr
    intro b
    rw [(closedSupports_lineModule_zero k).1, Set.empty_inter]
    exact isCompact_empty⟩

/-- The zero module has a proper image presentation, by the identity. -/
private def presentation_zero :
    Presentation 2 k 0 ((ofModule 2 k).obj 0) :=
  ⟨Iso.refl _, by
    apply (OrthantClipping.isProperMap_addOn_iff
      (A := closedSupport 2 k ((ofModule 2 k).obj (0 : PModule.{0,0,0} k (Fin 2 → ℝ))))
      isClosed_closure).mpr
    intro b
    rw [(closedSupports_lineModule_zero k).2, Set.empty_inter]
    exact isCompact_empty⟩

/-- At every radius, the band witnesses between the two Euclidean images correspond to
coordinate interleavings of their localized modules. -/
example (r : ℝ≥0) :
    Nonempty (Witness k (Fin 2 → ℝ) r.coe_nonneg
        ((ofModule 2 k).obj (lineModule (k := k))) ((ofModule 2 k).obj 0)) ↔
      Nonempty (CoordinateInterleaving r
        (((orthantBasis 2).B (ModuleCat.{0} k)).obj
          (((orthantBasis 2).Q (ModuleCat.{0} k)).obj (lineModule (k := k))))
        (((orthantBasis 2).B (ModuleCat.{0} k)).obj
          (((orthantBasis 2).Q (ModuleCat.{0} k)).obj (0 : PModule.{0,0,0} k (Fin 2 → ℝ))))) :=
  witness_iff_localized 2 k (presentation_lineModule k) (presentation_zero k) r

/-- The localized modules have a radius-zero coordinate interleaving, from the band witness
`imageWitness_lineModule_zero`, even though `no_zero_coordinateWitness_lineModule` shows the
raw modules have none: the invertible-unit hypothesis of `coordinate_iff_witness_of_unitIso`
cannot be dropped. -/
example :
    Nonempty (CoordinateInterleaving 0
        (((orthantBasis 2).B (ModuleCat.{0} k)).obj
          (((orthantBasis 2).Q (ModuleCat.{0} k)).obj (lineModule (k := k))))
        (((orthantBasis 2).B (ModuleCat.{0} k)).obj
          (((orthantBasis 2).Q (ModuleCat.{0} k)).obj (0 : PModule.{0,0,0} k (Fin 2 → ℝ))))) :=
  (witness_iff_localized 2 k (presentation_lineModule k) (presentation_zero k) 0).mp
    ⟨imageWitness_lineModule_zero k 0⟩

/-- The extended infimum of band radii between the two Euclidean images equals the raw
coordinate interleaving distance between the plane line module and zero. -/
example :
    (⨅ (r : ℝ≥0) (_ : Nonempty (Witness k (Fin 2 → ℝ) r.coe_nonneg
        ((ofModule 2 k).obj (lineModule (k := k))) ((ofModule 2 k).obj 0))), (r : ℝ≥0∞)) =
      coordinateInterleavingDistance (lineModule (k := k))
        (0 : PModule.{0,0,0} k (Fin 2 → ℝ)) :=
  iInf_witness_eq_coordinateInterleavingDistance 2 k (presentation_lineModule k)
    (presentation_zero k)

end TDA.Sheaf.EuclideanOrthantImageDistanceExamples
