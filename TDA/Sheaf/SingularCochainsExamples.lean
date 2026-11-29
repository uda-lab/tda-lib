import TDA.Sheaf.SingularCochainResolution
import TDA.Topology.RealizationContractibleBasis
import TDA.Sheaf.BandDirectImageApplications
import TDA.Reeb.IntervalSingularHomology

/-!
# Singular cochain resolutions on a point and a segment

The segment has endpoint heights zero and one. The open-window example uses the interval
preimage space of the singular homology functor, including for the window `(0, 1)`.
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

end TDA.Sheaf.SingularCochainsExamples
