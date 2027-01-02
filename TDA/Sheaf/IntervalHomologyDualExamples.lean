import TDA.Sheaf.IntervalHomologyDual
import TDA.Reeb.IntervalSingularHomologyStabilityExamples

/-!
# The comparison on a one-vertex complex

The augmentation gives the scalar coordinate of a point class. The corresponding
section of value one evaluates on that class by the same scalar.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits AlgebraicTopology
open TDA.Topology TDA.Reeb TDA.Simplicial TDA.Sheaf.BandConvolution
open scoped NNReal

namespace TDA.Sheaf.SingularCochains.Examples

attribute [local instance] HasDerivedCategory.standard

local notation "K" => (⊤ : PreAbstractSimplicialComplex (Fin 1))
local notation "X" => TopCat.of (Realization K)
local notation "f" a => realizationHeight K (fun _ => a)

private def vertex : Realization K :=
  SubdivisionRealization.vertexPoint K 0 (Finset.singleton_nonempty _)

private theorem height_eq (a : ℝ) (x : Realization K) : (f a) x = a := by
  change SubdivisionRealization.realize (fun _ => a) K 0 x = a
  rw [Subsingleton.elim x vertex]
  exact SubdivisionRealization.realize_vertexPoint K (fun _ => a) 0 (0 : Fin 1) _

variable (k : Type) [Field k] (a : ℝ) (I : OpenInterval)

set_option quotPrecheck false in
local notation "H" n:arg => (intervalSingularHomology k n (f a).hom).obj I
set_option quotPrecheck false in
local notation "P" => (pushforwardPlus k (f a)).obj (constantCoefficients k X)
set_option quotPrecheck false in
local notation "C" n:arg => (intervalSectionDual k P n).obj I
local notation "Φ" n => heightIntervalHomologyIso k K (fun _ => a) n

example : IsProperMap (f a) := (f a).hom.continuous.isProperMap

private def pointAugmentation (ha : a ∈ I) : H 0 ≅ ModuleCat.of k k := by
  let Y := (intervalPreimageTopCat (f a).hom).obj I
  have : Subsingleton Y := inferInstanceAs (Subsingleton {x : Realization K // (f a) x ∈ I})
  have : Nonempty Y := ⟨⟨vertex, (height_eq a vertex).symm ▸ ha⟩⟩
  have : PathConnectedSpace Y := inferInstance
  let e := asIso (TopCat.singularHomology₀ε Y (ModuleCat.of k k))
  exact e

-- On a window containing the height both systems are one-dimensional.
example (ha : a ∈ I) : Nonempty (H 0 ≅ ModuleCat.of k k) ∧ Nonempty (C 0 ≅ ModuleCat.of k k) :=
  ⟨⟨pointAugmentation k a I ha⟩, ⟨((Φ 0).app I).symm ≪≫ pointAugmentation k a I ha⟩⟩

-- The constant functional of value s on the point pairs with t times the vertex as s * t.
example (ha : a ∈ I) (t : k) :
    let e := pointAugmentation k a I ha
    let x : (intervalPreimageTopCat (f a).hom).obj I := ⟨vertex, (height_eq a vertex).symm ▸ ha⟩
    let ξ := (heightIntervalDualIso k K (fun _ => a) I 0).inv e.hom.hom
    let φ : Module.Dual k ((openCohomology k I.toOpens 0).obj P) :=
      ((Φ 0).hom.app I).hom (intervalClass k (f a).hom I x t)
    ∀ s : k, φ (s • ξ) = s * t := by
  dsimp only
  intro s
  rw [heightIntervalHomologyIso_apply, map_smul, Iso.inv_hom_id_apply]
  let Y := (intervalPreimageTopCat (f a).hom).obj I
  let x : Y := ⟨vertex, (height_eq a vertex).symm ▸ ha⟩
  have eqn : singularHomology₀Class Y (ModuleCat.of k k) x ≫
      Y.singularHomology₀ε (ModuleCat.of k k) = 𝟙 (ModuleCat.of k k) := by
    rw [← TopCat.singularHomology₀Iso_sigma_desc_id,
      singularHomology₀Class_comp_singularHomology₀Iso_hom_assoc, Sigma.ι_comp_desc]
  exact congrArg (s * ·) (ConcreteCategory.congr_hom eqn t)

-- Outside the support, both degree-zero modules vanish.
example (ha : a ∉ I) : IsZero (H 0) ∧ IsZero (C 0) := by
  have h := TDA.Reeb.Examples.IntervalSingularHomologyStability.isZero_obj_of_preimage_empty
    k (f a).hom I (fun x => (height_eq a x).symm ▸ ha)
  exact ⟨h, h.of_iso ((Φ 0).app I).symm⟩

-- Every preimage is a subsingleton, so all positive degrees vanish as well.
example (n : ℕ) : IsZero (H (n + 1)) ∧ IsZero (C (n + 1 : ℕ)) := by
  let Y := (intervalPreimageTopCat (f a).hom).obj I
  have : Subsingleton Y := inferInstanceAs (Subsingleton {x : Realization K // (f a) x ∈ I})
  have h := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} k) (n + 1) (ModuleCat.of k k) Y (Nat.succ_ne_zero _)
  exact ⟨h, h.of_iso ((Φ (n + 1)).app I).symm⟩

-- The forward and reverse maps for moving the vertex from a to b use the
-- actual interleaving `intervalSingularHomologyInterleaving` and the derived restrictions in
-- opposite directions.
example (b : ℝ) {ε : ℝ≥0} (hab : |a - b| ≤ ε) (n : ℕ) :
    let h : ∀ x, |(f a) x - (f b) x| ≤ ε := fun x => by rwa [height_eq, height_eq]
    let w := intervalSingularHomologyInterleaving (k := k) (n := n) h
    let J := OpenInterval.thicken ε I
    let Ψ := heightIntervalHomologyIso k K (fun _ => b) n
    (w.φ.app I ≫ Ψ.hom.app J = (Φ n).hom.app I ≫
      (DualCochains.moduleDual k).map (intervalSectionsPerturbation k (f a) (f b) h I n).op) ∧
    (w.ψ.app I ≫ (Φ n).hom.app J = Ψ.hom.app I ≫ (DualCochains.moduleDual k).map
      (intervalSectionsPerturbation k (f b) (f a) (perturbationBound_symm h) I n).op) := by
  let hp := fun W : TopologicalSpace.Opens X =>
    paracompactSpace_subtype_of_pseudoMetrizable (Y := Realization K) W
  let basis := Realization.isBasis_contractibleOpens K
  exact ⟨intervalHomologyEvaluation_perturbation k hp basis _ _ _ I n,
    intervalHomologyEvaluation_perturbation k hp basis _ _ _ I n⟩

end TDA.Sheaf.SingularCochains.Examples
