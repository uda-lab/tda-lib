import TDA.Sheaf.OpenDerivedSections
import TDA.Sheaf.SingularCochainComparison
import TDA.Sheaf.SingularCochainResolution
import TDA.Sheaf.BandDirectImageApplications

/-!
# Derived sections of the constant sheaf

The flasque singular cochain resolution computes the derived sections of the constant sheaf
on a space with paracompact opens and a basis of contractible opens.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits AlgebraicTopology HomologicalComplex Opposite
open TopologicalSpace TDA.Topology.DualCochains TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.SingularCochains

local notation "e" => ComplexShape.embeddingUpNat

section Extension

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ)

/-- Apply an additive functor termwise to a complex in natural degrees. -/
abbrev mapNat := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K

private theorem zero_neg {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℕ)
    (n : ℕ) : IsZero ((K.extend e).X (.negSucc n)) :=
  CochainComplex.isZero_of_isStrictlyGE (K.extend e) 0 _ (by omega)

private def mapExtendTerm : ∀ i : ℤ, F.obj ((K.extend e).X i) ≅ ((mapNat F K).extend e).X i
  | .ofNat n => F.mapIso (K.extendXIso e (i := n) (i' := Int.ofNat n) rfl) ≪≫
      ((mapNat F K).extendXIso e (i := n) (i' := Int.ofNat n) rfl).symm
  | .negSucc n => (F.map_isZero (zero_neg K n)).iso
      (zero_neg (mapNat F K) _)

set_option backward.isDefEq.respectTransparency false in
/-- Applying an additive functor termwise commutes with extension by zero to integer degrees. -/
def mapExtendIso :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend e) ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend e :=
  Hom.isoOfComponents (mapExtendTerm F K) (by
    intro i j _
    change _ ≫ _ = F.map ((K.extend e).d i j) ≫ _
    cases i with
    | negSucc i =>
      exact (F.map_isZero (zero_neg K _)).eq_of_src _ _
    | ofNat i =>
      cases j with
      | negSucc j =>
        exact (zero_neg (mapNat F K) _).eq_of_tgt _ _
      | ofNat j =>
        rw [K.extend_d_eq e (i' := Int.ofNat i) (j' := Int.ofNat j) (i := i) (j := j) rfl rfl,
          (mapNat F K).extend_d_eq e (i := i) (j := j)
            (i' := Int.ofNat i) (j' := Int.ofNat j) rfl rfl]
        simp only [mapExtendTerm, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
          Category.assoc, Iso.inv_hom_id_assoc, Functor.mapHomologicalComplex_obj_d,
          mapNat]
        simp only [← F.map_comp_assoc, Iso.inv_hom_id, Category.comp_id])

variable {F} {G : C ⥤ D} [G.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- The extension comparison intertwines the maps induced by a natural transformation. -/
theorem mapExtendIso_naturality (τ : F ⟶ G) :
    (τ.mapHomologicalComplex _).app (K.extend e) ≫ (mapExtendIso G K).hom =
      (mapExtendIso F K).hom ≫ extendMap ((τ.mapHomologicalComplex _).app K) e := by
  ext i
  cases i with
  | negSucc i =>
    exact (F.map_isZero (zero_neg K _)).eq_of_src _ _
  | ofNat i =>
    change τ.app _ ≫ (mapExtendTerm G K i).hom =
      (mapExtendTerm F K i).hom ≫ (extendMap _ e).f i
    rw [extendMap_f _ e (i' := (i : ℤ)) (i := i) rfl]
    simp only [mapExtendTerm, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, NatTrans.mapHomologicalComplex_app_f]
    rw [← τ.naturality_assoc]

variable (F)

/-- Extend a complex in natural degrees by zero as a bounded below complex. -/
abbrev extendPlus {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℕ) :
    CochainComplex.Plus C := ⟨K.extend e, 0, inferInstance⟩

/-- Cohomology after extension, termwise application and localization agrees in natural
degrees with the cohomology of the termwise image of the original complex. -/
def modelHomologyIso [HasDerivedCategory D] (n : ℕ) :
    (Plus.homologyFunctor D n).obj (Plus.Q.obj (F.mapCochainComplexPlus.obj (extendPlus K))) ≅
      (mapNat F K).homology n :=
  (DerivedCategory.homologyFunctorFactors D n).app _ ≪≫
    homologyMapIso (mapExtendIso F K) _ ≪≫ (mapNat F K).extendHomologyIso e (j := n) rfl

/-- The cohomology comparison commutes with a natural transformation of additive functors. -/
theorem modelHomologyIso_naturality [HasDerivedCategory D] {F : C ⥤ D} [F.Additive]
    (τ : F ⟶ G) (n : ℕ) :
    (Plus.homologyFunctor D n).map (Plus.Q.map (τ.mapCochainComplexPlus.app (extendPlus K))) ≫
        (modelHomologyIso G K n).hom =
      (modelHomologyIso F K n).hom ≫ homologyMap ((τ.mapHomologicalComplex _).app K) n := by
  let r := (τ.mapHomologicalComplex _).app (K.extend e)
  have hn := (DerivedCategory.homologyFunctorFactors D n).hom.naturality r
  let t := (τ.mapHomologicalComplex (ComplexShape.up ℕ)).app K
  have sq₁ := CommSq.mk hn
  have sq₂ := (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)).map_commSq
    (CommSq.mk (mapExtendIso_naturality K τ))
  have sq₃ := CommSq.mk (extendHomologyIso_hom_naturality t e (j := n) (j' := (n : ℤ)) rfl)
  exact (sq₁.vert_comp (sq₂.vert_comp sq₃)).w

end Extension

section

variable (k : Type) [Field k] (X : TopCat.{0})
set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
set_option quotPrecheck false in
local notation "Sh" => TopologicalSheaf (ModuleCat.{0} k) X

/-- The sheaf complex of singular cochains, extended by zero in negative degrees. -/
abbrev resolutionPlus : CochainComplex.Plus Sh :=
  extendPlus (C := Sh) (sheafComplex k X)

/-- The singular cochain resolution is termwise flasque, including its negative degrees. -/
theorem flasque_resolutionPlus [R1Space X] (hp : ∀ U : Opens X, ParacompactSpace U)
    (i : ℤ) : TopCat.Sheaf.IsFlasque ((resolutionPlus k X).obj.X i) := by
  cases i with
  | ofNat n =>
    have := isFlasque_sheafComplex k hp n
    exact isFlasque_of_iso ((sheafComplex k X).extendXIso e (i := n) rfl).symm
  | negSucc n =>
    let K : CochainComplex Sh ℕ := sheafComplex k X
    exact isFlasque_of_isZero (zero_neg K n)

private abbrev augmentationPlus : singlePlus (C := Sh) 0 (scalarSheaf k X) ⟶ resolutionPlus k X :=
  ObjectProperty.homMk ((extendSingleIso e (scalarSheaf k X) 0 0 rfl).inv ≫
    extendMap (augmentedMap k X) e)

section

variable {X}

/-- The natural map on cohomology with source the ordinary singular cochains. -/
def sectionsCohomologyIso (U : Opens X) [R1Space U] [ParacompactSpace U] (n : ℕ) :
    ((presheafComplex k X).asFunctor.obj (op U)).homology n ≅
      ((openSections k U).mapHomologicalComplex _ |>.obj (sheafComplex k X)).homology n :=
  @asIso _ _ _ _ (homologyMap ((sectionsMap k X).app (op U)) n)
    ((quasiIsoAt_iff_isIso_homologyMap _ _).1 ((quasiIso_sectionsMap k U).quasiIsoAt n))

/-- The forward comparison is induced by degreewise sheafification of representatives. -/
theorem sectionsCohomologyIso_hom (U : Opens X) [R1Space U] [ParacompactSpace U] (n : ℕ) :
    (sectionsCohomologyIso k U n).hom = homologyMap ((sectionsMap k X).app (op U)) n := rfl

end

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (ModuleCat.{0} k)]

/-- The augmentation identifies the degree-zero constant sheaf with its localized
singular cochain resolution. -/
def resolutionIso (hB : Opens.IsBasis {U : Opens X | ContractibleSpace U}) :
    constantCoefficients k X ≅ Plus.Q.obj (resolutionPlus k X) := by
  let a := augmentationPlus k X
  let Q := Plus.Q (C := Sh)
  have := quasiIso_augmentedMap k X hB
  have hq : CochainComplex.Plus.quasiIso Sh a := by
    change QuasiIso ((extendSingleIso e (scalarSheaf k X) 0 0 rfl).inv ≫
      extendMap (augmentedMap k X) e)
    infer_instance
  have : IsIso (Q.map a) := Localization.inverts Q (CochainComplex.Plus.quasiIso Sh) a hq
  let c : (constSh k X (pointCoefficients k) : Sh) ≅ (scalarSheaf k X : Sh) :=
    constShIsoConstantSheaf k X _ ≪≫ (constantSheaf _ _).mapIso
      (eqToIso (ite_eq_left (show PUnit.unit ∈ (⊤ : Opens pt) from trivial)))
  exact (Plus.singleFunctor Sh 0).mapIso c ≪≫ singleFunctorIsoQ (C := Sh) 0 _ ≪≫ asIso (Q.map a)

variable {X} [R1Space X] (hp : ∀ U : Opens X, ParacompactSpace U)
    (hB : Opens.IsBasis {U : Opens X | ContractibleSpace U})

/-- Sections of the resolution, taken termwise, compute the derived sections on an open. -/
def flasqueSectionsIso (U : Opens X) :
    Plus.Q.obj ((openSections k U).mapCochainComplexPlus.obj (resolutionPlus k X)) ≅
      (derivedSections k U).obj (constantCoefficients k X) := by
  have := flasque_resolutionPlus k X hp
  have := isIso_derivedSections_comparison_of_isFlasque k U (resolutionPlus k X)
  exact asIso ((openSections k U).rightDerivedFunctorPlusUnit.app (resolutionPlus k X)) ≪≫
    (derivedSections k U).mapIso (resolutionIso k X hB).symm

/-- The forward comparison applies the derived-functor unit and transports along the
inverse of the localized augmentation. -/
theorem flasqueSectionsIso_hom (U : Opens X) :
    (flasqueSectionsIso k hp hB U).hom =
      (openSections k U).rightDerivedFunctorPlusUnit.app (resolutionPlus k X) ≫
        (derivedSections k U).map (resolutionIso k X hB).inv := rfl

/-- The comparison on the resolution sends termwise restriction to derived restriction. -/
@[reassoc]
theorem flasqueSectionsIso_restrict {U V : Opens X} (h : V ≤ U) :
    Plus.Q.map ((openSectionsRestr k h).mapCochainComplexPlus.app (resolutionPlus k X)) ≫
        (flasqueSectionsIso k hp hB V).hom =
      (flasqueSectionsIso k hp hB U).hom ≫
        (derivedSectionsRestr k h).app (constantCoefficients k X) := by
  dsimp only [flasqueSectionsIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← derivedSectionsRestr_fac_app, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((derivedSectionsRestr k h).naturality (resolutionIso k X hB).inv).symm

/-- Derived sections of the constant sheaf compute ordinary singular cohomology. -/
def derivedSectionsCochainIso (U : Opens X) (n : ℕ) :
    (Plus.homologyFunctor Mod n).obj ((derivedSections k U).obj (constantCoefficients k X)) ≅
      ((presheafComplex k X).asFunctor.obj (op U)).homology n :=
  have := hp U
  (Plus.homologyFunctor Mod n).mapIso (flasqueSectionsIso k hp hB U).symm ≪≫
    modelHomologyIso (openSections k U) (sheafComplex k X) n ≪≫
      (sectionsCohomologyIso k U n).symm

/-- The map from singular cohomology to derived sections factors through cohomology of
the sheafified cochains, extension by zero, and the flasque-model comparison. -/
theorem derivedSectionsCochainIso_inv (U : Opens X) (n : ℕ) :
    (derivedSectionsCochainIso k hp hB U n).inv =
      homologyMap ((sectionsMap k X).app (op U)) n ≫
        ((((openSections k U).mapHomologicalComplex _).obj
          (sheafComplex k X)).extendHomologyIso e (j := n) rfl).inv ≫
        homologyMap (mapExtendIso (openSections k U) (sheafComplex k X)).inv (n : ℤ) ≫
        (DerivedCategory.homologyFunctorFactors Mod (n : ℤ)).inv.app _ ≫
        (Plus.homologyFunctor Mod (n : ℤ)).map (flasqueSectionsIso k hp hB U).hom := by
  have := hp U
  simp only [derivedSectionsCochainIso, modelHomologyIso, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, sectionsCohomologyIso_hom, Category.assoc]
  rfl

/-- Derived restriction acts on singular cohomology by pullback of cochains. -/
@[reassoc]
theorem derivedSectionsCochainIso_restrict {U V : Opens X} (h : V ≤ U) (n : ℕ) :
    (Plus.homologyFunctor Mod n).map ((derivedSectionsRestr k h).app (constantCoefficients k X)) ≫
        (derivedSectionsCochainIso k hp hB V n).hom =
      (derivedSectionsCochainIso k hp hB U n).hom ≫
        homologyMap ((presheafComplex k X).asFunctor.map (homOfLE h).op) n := by
  have := hp U
  have := hp V
  have sq₁ := (Plus.homologyFunctor Mod n).map_commSq
    (CommSq.mk (flasqueSectionsIso_restrict k hp hB h)).vert_inv
  let K : CochainComplex Sh ℕ := sheafComplex k X
  have sq₂ := CommSq.mk (modelHomologyIso_naturality K (openSectionsRestr k h) n)
  have sq₃ : CommSq (homologyMap ((presheafComplex k X).asFunctor.map (homOfLE h).op) n)
      (sectionsCohomologyIso k U n).hom (sectionsCohomologyIso k V n).hom
      (homologyMap (((openSectionsRestr k h).mapHomologicalComplex _).app (sheafComplex k X)) n) :=
    (HomologicalComplex.homologyFunctor Mod _ n).map_commSq
      (CommSq.mk ((sectionsMap k X).naturality (homOfLE h).op))
  exact (sq₁.vert_comp (sq₂.vert_comp sq₃.vert_inv)).w

/-- Evaluation on cycles identifies derived constant-sheaf cohomology with the field dual
of the singular homology of the open subspace. -/
def derivedSectionsDualIso (U : Opens X) (n : ℕ) :
    (Plus.homologyFunctor Mod n).obj ((derivedSections k U).obj (constantCoefficients k X)) ≅
      (moduleDual k).obj (op (((singularHomologyFunctor Mod n).obj (ModuleCat.of k k)).obj
        ((Opens.toTopCat X).obj U))) :=
  derivedSectionsCochainIso k hp hB U n ≪≫ evaluationIso _ n

set_option backward.isDefEq.respectTransparency false in
/-- The derived-section pairing is the value of a representing cocycle on a cycle. -/
theorem derivedSectionsDualIso_apply (U : Opens X) (n : ℕ)
    (φ : (dualCochain ((TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex
      (ModuleCat.of k k))).cycles n)
    (z : ((TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex
      (ModuleCat.of k k)).cycles n) :
    (derivedSectionsDualIso k hp hB U n).hom
        ((derivedSectionsCochainIso k hp hB U n).inv ((dualCochain _).homologyπ n φ))
        ((_ : ChainComplex Mod ℕ).homologyπ n z) =
      (dualCochain _).iCycles n φ ((_ : ChainComplex Mod ℕ).iCycles n z) := by
  change evaluation _ n
    ((derivedSectionsCochainIso k hp hB U n).hom
      ((derivedSectionsCochainIso k hp hB U n).inv _)) _ = _
  rw [Iso.inv_hom_id_apply]
  exact evaluation_apply _ _ _ _

/-- Derived restriction corresponds to the transpose of the inclusion on singular homology. -/
@[reassoc]
theorem derivedSectionsDualIso_restrict {U V : Opens X} (h : V ≤ U) (n : ℕ) :
    (Plus.homologyFunctor Mod n).map ((derivedSectionsRestr k h).app (constantCoefficients k X)) ≫
        (derivedSectionsDualIso k hp hB V n).hom =
      (derivedSectionsDualIso k hp hB U n).hom ≫ (moduleDual k).map
        (((singularHomologyFunctor Mod n).obj (ModuleCat.of k k)).map
          ((Opens.toTopCat X).map (homOfLE h))).op := by
  exact ((CommSq.mk (derivedSectionsCochainIso_restrict k hp hB h n)).vert_comp
    (CommSq.mk (evaluation_naturality (SSet.chainComplexMap (TopCat.toSSet.map
      ((Opens.toTopCat X).map (homOfLE h))) (ModuleCat.of k k)) n))).w

end

end TDA.Sheaf.SingularCochains
