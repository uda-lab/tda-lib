import TDA.Sheaf.FiniteClosedCochains

/-!
# Cohomology of windows in a finite closed-face cover

The nerve records the nonempty intersections over the window using a fixed
ordered set of face labels. Evaluation on cycles identifies the restriction
of derived sections with the dual of the induced map on simplicial homology.
-/

noncomputable section

open CategoryTheory DerivedCategory TopologicalSpace Opposite
open TDA.Simplicial TDA.Topology TDA.Topology.DualCochains

namespace TDA.Sheaf.FiniteClosedResolution

open BandConvolution

variable (k : Type) [Field k] {I : Type} [LinearOrder I] (J : Finset I)
  {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V) (τ : I → Finset V)
  (h : V → ℝ) (valid : ∀ i ∈ J, τ i ∈ K)
  (cover : ∀ x : Realization K, ∃ i ∈ J, x ∈ closedFace K (τ i))
  (N : Opens realLine → PreAbstractSimplicialComplex I)
  (memN : ∀ (S : Finset I) (U : Opens realLine), S ∈ N U ↔
    S.Nonempty ∧ S ⊆ J ∧ hit (faces K τ) (realizationHeight K h) S U)
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (ModuleCat.{0} k)]

local notation "F₀" => constSh k (TopCat.of (Realization K)) (pointCoefficients k)
set_option quotPrecheck false in
local notation "P" => (pushforwardPlus k (realizationHeight K h)).obj (constantCoefficients k _)
local notation "hc" => (fun (i : I) (_ : i ∈ J) => isClosed_closedFace K (τ i))

omit [LinearOrder I] [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)] in
include valid memN in
private theorem face_coordinates (U : Opens realLine) (hU : (U : Set ℝ).OrdConnected) :
    coordinates k J (faces K τ) (realizationHeight K h) U (N U) := by
  constructor
  · intro S hs
    exact ⟨((memN S U).mp hs).1, ((memN S U).mp hs).2.1⟩
  · intro S hs
    constructor
    · intro hS
      exact isIso_u_faces k K τ h valid hs.1 hs.2 hU ((memN S U).mp hS).2.2
    · intro hS
      exact isZero_sections_of_miss _ _ F₀ fun hh => hS ((memN S U).mpr ⟨hs.1, hs.2, hh⟩)

/-- For an affine height on a finite complex covered by closed faces, cohomology
over an order-connected open is dual to the homology of the clipped nerve. -/
def cech (U : Opens realLine) (hU : (U : Set ℝ).OrdConnected) (d : ℕ) :
    (Plus.homologyFunctor (ModuleCat.{0} k) (d : ℤ)).obj ((derivedSections k U).obj P) ≅
    (moduleDual k).obj (op (simplicialHomology (N U) k d)) :=
  FiniteClosedResolution.compare J (faces K τ) F₀ hc (realizationHeight K h) cover U
      (adapted_faces k K τ h valid U hU) d ≪≫
    HomologicalComplex.homologyMapIso
      (E k J (faces K τ) (realizationHeight K h) hc U (N U)
        (face_coordinates k J K τ h valid N memN U hU)) d ≪≫
    evaluationIso (simplicialChainComplex (N U) k) d

/-- For nested order-connected opens, the derived restriction corresponds to
precomposition by the homology map of the nerve inclusion. -/
theorem cech_res {W U : Opens realLine} (i : W ≤ U) (j : N W ≤ N U)
    (hU : (U : Set ℝ).OrdConnected) (hW : (W : Set ℝ).OrdConnected) (d : ℕ) :
    (Plus.homologyFunctor (ModuleCat.{0} k) (d : ℤ)).map ((derivedSectionsRestr k i).app P) ≫
      (cech k J K τ h valid cover N memN W hW d).hom =
    (cech k J K τ h valid cover N memN U hU d).hom ≫
      (moduleDual k).map (simplicialHomologyIncl k j d).op := by
  have p := CommSq.mk (compare_res J (faces K τ) F₀ hc (realizationHeight K h) cover i
    (adapted_faces k K τ h valid U hU) (adapted_faces k K τ h valid W hW) d)
  have q := CommSq.mk (E_res k J (faces K τ) (realizationHeight K h) hc i j
    (face_coordinates k J K τ h valid N memN U hU)
    (face_coordinates k J K τ h valid N memN W hW))
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) d
  have e := CommSq.mk (evaluation_naturality (simplicialChainIncl k j) d)
  exact (p.vert_comp ((H.map_commSq q).vert_comp e)).w

end TDA.Sheaf.FiniteClosedResolution
