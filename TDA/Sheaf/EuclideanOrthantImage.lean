import Mathlib.CategoryTheory.Adjunction.Additive
import TDA.Sheaf.OrthantClipping
import TDA.Sheaf.OrthantLocalization
import TDA.Sheaf.DerivedStalks

/-! # Euclidean inverse images of coordinate modules -/

noncomputable section

open CategoryTheory Limits Set TopCat DerivedCategory
open TDA.Persistence TDA.Sheaf.OrthantSheaf

namespace TDA.Sheaf.EuclideanOrthantImage

variable (n : ℕ)

/-- The identity on points, from the Euclidean topology to the positive-orthant topology. -/
def toOrthant : TopCat.of (Fin n → ℝ) ⟶ orthantSpace n :=
  TopCat.ofHom ⟨WithOrthant.toOrthant, by
    rw [continuous_def]
    intro U hU
    exact ((isOpen_ofOrthant_preimage_iff (WithOrthant.toOrthant ⁻¹' U)).mp hU).2⟩

variable (k : Type) [Ring k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))]

/-- Euclidean inverse image of an orthant sheaf, placed in degree zero. -/
def inverseImage : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace n) ⥤
    Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ))) :=
  TopologicalSheaf.pullback _ (toOrthant n) ⋙ Plus.singleFunctor _ 0

/-- Apply the orthant quotient to a coordinate module and take its Euclidean inverse image. -/
def ofModule : PModule.{0,0,0} k (Fin n → ℝ) ⥤
    Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ))) :=
  TopologicalSheaf.asTarget ((orthantBasis n).Q _) ⋙ inverseImage n k

instance inverseImage_preservesZeroMorphisms : (inverseImage n k).PreservesZeroMorphisms := by
  let adj := TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (toOrthant n)
  letI := adj.rightAdjoint_preservesLimits
  letI : (TopologicalSheaf.pushforward (ModuleCat.{0} k) (toOrthant n)).Additive :=
    Functor.additive_of_preserves_binary_products _
  letI : (TopologicalSheaf.pullback (ModuleCat.{0} k) (toOrthant n)).Additive :=
    adj.left_adjoint_additive
  unfold inverseImage
  infer_instance
instance ofModule_preservesZeroMorphisms : (ofModule n k).PreservesZeroMorphisms := by
  let Q := TopologicalSheaf.asTarget ((orthantBasis n).Q (ModuleCat.{0} k))
  have : PreservesLimits Q := (orthantBasis n).Q_preservesLimits (ModuleCat.{0} k)
  have : Q.Additive := Functor.additive_of_preserves_binary_products Q
  change (Q ⋙ inverseImage n k).PreservesZeroMorphisms
  infer_instance

/-- A Euclidean object in the specified image is concentrated in degree zero. -/
theorem isGE_isLE_of_mem_essImage
    {X : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))}
    (h : (ofModule n k).essImage X) : X.IsGE 0 ∧ X.IsLE 0 := by
  obtain ⟨M, ⟨e⟩⟩ := h
  have : ((ofModule n k).obj M).IsGE 0 := by
    change ((Plus.singleFunctor _ 0).obj _).IsGE 0
    infer_instance
  have : ((ofModule n k).obj M).IsLE 0 := by
    change ((Plus.singleFunctor _ 0).obj _).IsLE 0
    infer_instance
  exact ⟨Plus.TStructure.t.isGE_of_iso e 0, Plus.TStructure.t.isLE_of_iso e 0⟩

/-- Closure of the union of the nonzero stalk loci of the cohomology sheaves. -/
def closedSupport (X : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))) :
    Set (Fin n → ℝ) :=
  closure {x | ∃ j : ℤ, ¬ IsZero (((Plus.homologyFunctor _ j).obj X).presheaf.stalk x)}

/-- A zero derived object has empty closed support. -/
theorem closedSupport_eq_empty_of_isZero
    {X : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))}
    (hX : IsZero X) : closedSupport n k X = ∅ := by
  classical
  unfold closedSupport
  convert closure_empty (X := Fin n → ℝ) using 1
  congr 1
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨j, hj⟩
  let stalk := TopologicalSheaf.forget (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)) ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (X := TopCat.of (Fin n → ℝ)) x
  let sky := skyscraperSheafFunctor (X := TopCat.of (Fin n → ℝ)) (C := ModuleCat.{0} k) x
  let adj := stalkSkyscraperSheafAdjunction (X := TopCat.of (Fin n → ℝ))
    (C := ModuleCat.{0} k) x
  letI : PreservesLimits sky := adj.rightAdjoint_preservesLimits
  letI : sky.Additive := Functor.additive_of_preserves_binary_products sky
  letI : stalk.Additive := adj.left_adjoint_additive
  exact hj (stalk.map_isZero ((Plus.homologyFunctor _ j).map_isZero hX))

/-- Membership in the Euclidean image with proper positive-orthant support. -/
def hasProperImagePresentation
    (X : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))) : Prop :=
  (ofModule n k).essImage X ∧ IsProperMap (OrthantClipping.addOn (closedSupport n k X) (Ici 0))

/-- The support clause in an image presentation is equivalent to compactness of every
coordinatewise lower clipping. -/
theorem hasProperImagePresentation_iff
    (X : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))) :
    hasProperImagePresentation n k X ↔
      (∃ M : PModule.{0,0,0} k (Fin n → ℝ), Nonempty ((ofModule n k).obj M ≅ X)) ∧
      ∀ b : Fin n → ℝ, IsCompact (closedSupport n k X ∩ Iic b) :=
  and_congr_right' (OrthantClipping.isProperMap_addOn_iff isClosed_closure)

/-- A chosen coordinate representative of a Euclidean object with proper closed support. -/
structure Presentation
    (M : PModule.{0,0,0} k (Fin n → ℝ))
    (X : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))) where
  /-- Identification with the inverse image of the orthant quotient in degree zero. -/
  iso : (ofModule n k).obj M ≅ X
  /-- Properness of addition on the support and the closed positive orthant. -/
  proper : IsProperMap (OrthantClipping.addOn (closedSupport n k X) (Ici 0))

/-- The image class consists of the objects admitting a coordinate presentation. -/
theorem hasProperImagePresentation_iff_nonempty
    (X : Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))) :
    hasProperImagePresentation n k X ↔ ∃ M : PModule.{0,0,0} k (Fin n → ℝ),
      Nonempty (Presentation n k M X) := by
  constructor
  · rintro ⟨⟨M, ⟨e⟩⟩, h⟩
    exact ⟨M, ⟨⟨e, h⟩⟩⟩
  · rintro ⟨M, ⟨d⟩⟩
    exact ⟨⟨M, ⟨d.iso⟩⟩, d.proper⟩

end TDA.Sheaf.EuclideanOrthantImage
