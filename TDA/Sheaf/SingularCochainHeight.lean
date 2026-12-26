import TDA.Sheaf.SingularCochainDerivedSections
import TDA.Topology.RealizationParacompact
import TDA.Reeb.IntervalSingularHomology

/-!
# Derived sections of the direct image of a height function

The derived direct image of the constant sheaf has open-window cohomology dual to the
singular homology of the preimage. Window inclusions act by the transpose of the maps
in the interval singular homology functor.
-/

noncomputable section

open CategoryTheory DerivedCategory AlgebraicTopology Opposite TopologicalSpace
open TDA.Sheaf.BandConvolution TDA.Simplicial TDA.Topology TDA.Topology.DualCochains TDA.Reeb

namespace TDA.Sheaf.SingularCochains

variable (k : Type) [Field k] {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V)
    (a : V → ℝ)

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "X" => TopCat.of (Realization K)
local notation "f" => realizationHeight K a

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]
    [HasDerivedCategory (ModuleCat.{0} k)]

private theorem opens_paracompact (U : Opens X) : ParacompactSpace U :=
  paracompactSpace_subtype_of_pseudoMetrizable (Y := Realization K) U

/-- The cohomology on any real open of the derived direct image under a realization height
is the dual of the singular homology of its preimage. -/
def heightSectionsDualIso (I : Opens realLine) (n : ℕ) :
    (Plus.homologyFunctor Mod n).obj ((derivedSections k I).obj
      ((pushforwardPlus k f).obj (constantCoefficients k X))) ≅
      (moduleDual k).obj (op (((singularHomologyFunctor Mod n).obj (ModuleCat.of k k)).obj
        ((Opens.toTopCat X).obj ((Opens.map f).obj I)))) :=
  (Plus.homologyFunctor Mod n).mapIso ((derivedSectionsPushforwardIso k f I).app _) ≪≫
    derivedSectionsDualIso k (opens_paracompact K) (Realization.isBasis_contractibleOpens K) _ n

/-- Restriction on the derived direct image is dual to the inclusion of open preimages. -/
@[reassoc]
theorem heightSectionsDualIso_restrict {I J : Opens realLine} (h : J ≤ I) (n : ℕ) :
    (Plus.homologyFunctor Mod n).map ((derivedSectionsRestr k h).app
        ((pushforwardPlus k f).obj (constantCoefficients k X))) ≫
        (heightSectionsDualIso k K a J n).hom =
      (heightSectionsDualIso k K a I n).hom ≫ (moduleDual k).map
        (((singularHomologyFunctor Mod n).obj (ModuleCat.of k k)).map
          ((Opens.toTopCat X).map (homOfLE ((Opens.map f).monotone h)))).op := by
  have sq := CommSq.mk (NatTrans.congr_app (derivedSectionsPushforwardIso_restrict k f h)
    (constantCoefficients k X))
  exact (((Plus.homologyFunctor Mod n).map_commSq sq).vert_comp
    (CommSq.mk (derivedSectionsDualIso_restrict k (opens_paracompact K)
      (Realization.isBasis_contractibleOpens K) ((Opens.map f).monotone h) n))).w

/-- On intervals the dual is evaluated on the interval singular homology functor. -/
abbrev heightIntervalDualIso (I : OpenInterval) (n : ℕ) :
    (Plus.homologyFunctor Mod n).obj ((derivedSections k I.toOpens).obj
      ((pushforwardPlus k f).obj (constantCoefficients k X))) ≅
      (moduleDual k).obj (op ((intervalSingularHomology k n (realizationHeight K a).hom).obj I)) :=
  heightSectionsDualIso k K a I.toOpens n

/-- Restriction between intervals transposes the actual morphism of interval singular homology. -/
@[reassoc]
theorem heightIntervalDualIso_restrict {I J : OpenInterval} (i : J ⟶ I) (n : ℕ) :
    (Plus.homologyFunctor Mod n).map
        ((derivedSectionsRestr k (OpenInterval.toOpensFunctor.map i).le).app
          ((pushforwardPlus k f).obj (constantCoefficients k X))) ≫
        (heightIntervalDualIso k K a J n).hom =
      (heightIntervalDualIso k K a I n).hom ≫ (moduleDual k).map
        ((intervalSingularHomology k n (realizationHeight K a).hom).map i).op :=
  heightSectionsDualIso_restrict k K a (OpenInterval.toOpensFunctor.map i).le n

end TDA.Sheaf.SingularCochains
