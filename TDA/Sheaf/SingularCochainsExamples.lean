import TDA.Sheaf.SingularCochainHeight
import TDA.Topology.RealizationContractibleBasis
import TDA.Sheaf.BandDirectImageApplications
import TDA.Reeb.IntervalSingularHomology

/-!
# Singular cochain resolutions on a point and a segment

The segment has endpoint heights zero and one. The open-window example uses the interval
preimage space of the singular homology functor. The derived restriction from the full-height
window to its middle half is dual to inclusion on singular homology.
-/

noncomputable section

open CategoryTheory TopologicalSpace Set TDA.Topology TDA.Reeb
open TDA.Sheaf.SingularCochains TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.SingularCochainsExamples

private theorem basis_point : Opens.IsBasis {U : Opens pt | ContractibleSpace U} := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  exact ⟨U, inferInstanceAs (ContractibleSpace U), hx, le_rfl⟩

example : QuasiIso (augmentedMap ℚ pt) :=
  quasiIso_augmentedMap ℚ pt basis_point

private abbrev segment := (⊤ : PreAbstractSimplicialComplex (Fin 2))

example : QuasiIso (augmentedMap ℚ (TopCat.of (Realization segment))) :=
  quasiIso_augmentedMap ℚ _ (Realization.isBasis_contractibleOpens segment)

private abbrev height := realizationHeight segment (fun v => (v.val : ℝ))

example : QuasiIso (augmentedMap ℚ
    ((intervalPreimageTopCat height.hom).obj (OpenInterval.ioo 0 1))) :=
  quasiIso_augmentedMap ℚ _ (Realization.isBasis_contractibleOpens_of_isOpen
    ((OpenInterval.ioo 0 1).isOpen.preimage height.hom.continuous))

open DerivedCategory TDA.Topology.DualCochains

attribute [local instance] HasDerivedCategory.standard

example (n : ℕ) : Limits.IsZero ((Plus.homologyFunctor (ModuleCat ℚ) (n + 1 : ℕ)).obj
    ((derivedSections ℚ (⊤ : Opens pt)).obj (constantCoefficients ℚ pt))) := by
  let Y := (Opens.toTopCat pt).obj ⊤
  have : TotallyDisconnectedSpace Y :=
    inferInstanceAs (TotallyDisconnectedSpace (Set.univ : Set PUnit.{1}))
  have hz := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℚ) (n + 1) (ModuleCat.of ℚ ℚ) Y (Nat.succ_ne_zero _)
  exact ((moduleDual ℚ).map_isZero hz.op).of_iso
    (derivedSectionsDualIso ℚ (fun U : Opens pt => inferInstanceAs (ParacompactSpace U))
      basis_point ⊤ (n + 1))

private abbrev innerWindow := OpenInterval.ioo (1 / 4) (3 / 4)
private abbrev outerWindow := OpenInterval.ioo 0 1

private def windowInclusion : innerWindow ⟶ outerWindow :=
  homOfLE fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

example (n : ℕ) :
    (Plus.homologyFunctor (ModuleCat ℚ) n).map
        ((derivedSectionsRestr ℚ (OpenInterval.toOpensFunctor.map windowInclusion).le).app
          ((pushforwardPlus ℚ height).obj (constantCoefficients ℚ _))) ≫
        (heightIntervalDualIso ℚ segment (fun v => (v.val : ℝ)) innerWindow n).hom =
      (heightIntervalDualIso ℚ segment (fun v => (v.val : ℝ)) outerWindow n).hom ≫
        (moduleDual ℚ).map ((intervalSingularHomology ℚ n height.hom).map windowInclusion).op :=
  heightIntervalDualIso_restrict ℚ segment (fun v => (v.val : ℝ)) windowInclusion n

end TDA.Sheaf.SingularCochainsExamples
