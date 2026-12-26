import TDA.Sheaf.OpenDerivedSections
import TDA.Sheaf.RealConstructible

/-!
# Reading cohomology sheaves on basic windows

Evaluate a bounded-below injective model on the basis and take its presheaf homology.
If the window cohomology inverts same-stratum inclusions, this presheaf is already
a sheaf on the basis. Exact sheafification then identifies it with the restriction
of the cohomology sheaf.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace
open TDA.Sheaf.RealStratification

namespace TDA.Sheaf.RealConstructible

variable (k : Type) [Ring k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
set_option quotPrecheck false in
local notation "Sh" => TopologicalSheaf (ModuleCat.{0} k) realLine

variable [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]

/-- The presheaf of derived sections on the basic windows of a finite stratification. -/
def basicWindowSections (S : Finset ℝ) (P : Plus Sh) : (BasicCat S)ᵒᵖ ⥤ Plus Mod where
  obj U := (derivedSections k U.unop.1).obj P
  map f := (derivedSectionsRestr k f.unop.hom.le).app P
  map_id U := congr_app (derivedSectionsRestr_id k U.unop.1) P
  map_comp f g := (congr_app (derivedSectionsRestr_comp k f.unop.hom.le g.unop.hom.le) P).symm

private def basicWindowSectionsIso {S : Finset ℝ} {P Q : Plus Sh} (e : P ≅ Q) :
    basicWindowSections k S P ≅ basicWindowSections k S Q :=
  NatIso.ofComponents (fun U => (derivedSections k U.unop.1).mapIso e)
    fun f => ((derivedSectionsRestr k f.unop.hom.le).naturality e.hom).symm

private def restrictBasis (S : Finset ℝ) : Sh ≌ Sheaf (basicTopology S) Mod :=
  (basisEquiv S k).symm

private abbrev onBasis (S : Finset ℝ) : Sh ⥤ (BasicCat S)ᵒᵖ ⥤ Mod :=
  (restrictBasis k S).functor ⋙ sheafToPresheaf (basicTopology S) Mod

private instance onBasis_zero (S : Finset ℝ) : (onBasis k S).PreservesZeroMorphisms where
  map_zero _ _ := rfl

private instance sections_additive (U : Opens realLine) : (openSections k U).Additive :=
  openSections_additive k U

private def basisHomologyIso (S : Finset ℝ) (C : ShortComplex Sh)
    (hc : Presheaf.IsSheaf (basicTopology S) (C.map (onBasis k S)).homology) :
    (C.map (onBasis k S)).homology ≅ (onBasis k S).obj C.homology := by
  let R := (restrictBasis k S).functor
  let B := sheafToPresheaf (basicTopology S) Mod
  let F := presheafToSheaf (basicTopology S) Mod
  have : R.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : B.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint F
  let D := C.map R
  let A := D.map B
  let ε := asIso (sheafificationAdjunction (basicTopology S) Mod).counit
  let e : F.obj A.homology ≅ R.obj C.homology :=
    (A.mapHomologyIso F).symm ≪≫ (ShortComplex.homologyFunctor _).mapIso (D.mapNatIso ε) ≪≫
      C.mapHomologyIso R
  exact isoSheafify _ hc ≪≫ B.mapIso e

private def modelSections (S : Finset ℝ) (L : CochainComplex.Plus Sh) :
    (BasicCat S)ᵒᵖ ⥤ CochainComplex.Plus Mod where
  obj U := (openSections k U.unop.1).mapCochainComplexPlus.obj L
  map f := (openSectionsRestr k f.unop.hom.le).mapCochainComplexPlus.app L
  map_id U := by
    apply (CochainComplex.Plus.ι Mod).map_injective
    ext j : 1
    exact (L.obj.X j).presheaf.map_id _
  map_comp f g := by
    apply (CochainComplex.Plus.ι Mod).map_injective
    ext j : 1
    exact (L.obj.X j).presheaf.map_comp _ _

private def modelSectionsIso (S : Finset ℝ) (L : CochainComplex.Plus Sh)
    [∀ j, Injective (L.obj.X j)] :
    modelSections k S L ⋙ Plus.Q ≅ basicWindowSections k S (Plus.Q.obj L) := by
  refine NatIso.ofComponents (fun U => ?_) (fun f => ?_)
  · have : (openSections k U.unop.1).Additive := openSections_additive k _
    exact @asIso _ _ _ _ _ (isIso_rightDerivedFunctorPlusUnit_app_of_injective
      (openSections k U.unop.1) L)
  · exact (derivedSectionsRestr_fac_app k f.unop.hom.le L).symm

private def modelHomologyIso (S : Finset ℝ) (L : CochainComplex.Plus Sh) (n : ℤ) :
    modelSections k S L ⋙ CochainComplex.Plus.ι Mod ⋙ HomologicalComplex.homologyFunctor _ _ n ≅
      (L.obj.sc n |>.map (onBasis k S)).homology := by
  let C := (L.obj.sc n).map (onBasis k S)
  let ev := evaluation (BasicCat S)ᵒᵖ Mod
  refine NatIso.ofComponents (fun U => C.mapHomologyIso (ev.obj U)) (fun f => ?_)
  let t := ev.map f
  change ShortComplex.homologyMap (C.mapNatTrans t) ≫ (C.mapHomologyIso (ev.obj _)).hom = _
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

private def plusQHomologyIso {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (n : ℤ) :
    Plus.Q ⋙ Plus.homologyFunctor C n ≅
      CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n :=
  Functor.isoWhiskerRight (Plus.QCompιIso C) _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C n)

private def modelWindowIso (S : Finset ℝ) (L : CochainComplex.Plus Sh)
    [∀ j, Injective (L.obj.X j)] (n : ℤ) :
    basicWindowSections k S (Plus.Q.obj L) ⋙ Plus.homologyFunctor Mod n ≅
      ((L.obj.sc n).map (onBasis k S)).homology :=
  Functor.isoWhiskerRight (modelSectionsIso k S L).symm _ ≪≫
    Functor.isoWhiskerLeft (modelSections k S L) (plusQHomologyIso n) ≪≫ modelHomologyIso k S L n

/-- If the degree-`n` window cohomology inverts same-stratum inclusions, it is naturally
isomorphic on the basis to the sections of the degree-`n` cohomology sheaf. -/
theorem nonempty_basicWindowCohomologyIso (S : Finset ℝ) (P : Plus Sh) (n : ℤ)
    (hr : ∀ ⦃U W : BasicCat S⦄ (f : U ⟶ W), (U.1 : Set ℝ) ∩ S = (W.1 : Set ℝ) ∩ S →
      IsIso ((Plus.homologyFunctor Mod n).map ((derivedSectionsRestr k f.hom.le).app P))) :
    Nonempty (basicWindowSections k S P ⋙ Plus.homologyFunctor Mod n ≅
      (basicIncl S).op ⋙ ((Plus.homologyFunctor Sh n).obj P).presheaf) := by
  obtain ⟨a, ha⟩ := P.property
  have : P.IsGE a := (P.isGE_ι_obj_iff a).1 ha
  obtain ⟨L₀, _, ⟨e⟩⟩ := Plus.exists_injective_nonempty_iso P a
  let L := (InjectiveObject.ι Sh).mapCochainComplexPlus.obj L₀
  have (j : ℤ) : Injective (L.obj.X j) := (L₀.obj.X j).property
  let E := Functor.isoWhiskerRight (basicWindowSectionsIso k (S := S) e).symm
    (Plus.homologyFunctor Mod n) ≪≫ modelWindowIso k S L n
  have hc := isSheaf_basic_of_isIso_sameStratum ((L.obj.sc n).map (onBasis k S)).homology
    (fun U W f he => (NatIso.isIso_map_iff E f.op).mp (hr f he))
  let d := (plusQHomologyIso n).symm.app L ≪≫ (Plus.homologyFunctor Sh n).mapIso e
  exact ⟨E ≪≫ basisHomologyIso k S _ hc ≪≫ (onBasis k S).mapIso d⟩

end TDA.Sheaf.RealConstructible
