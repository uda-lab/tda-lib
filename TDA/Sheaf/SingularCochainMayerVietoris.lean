import TDA.Sheaf.OpenMayerVietoris
import TDA.Sheaf.SingularCochainHeight
import TDA.Reeb.IntervalMayerVietoris

/-!
# Connecting maps on singular cochains
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits HomologicalComplex DerivedCategory Opposite TopologicalSpace
open TDA.Topology TDA.Topology.DualCochains TDA.Reeb AlgebraicTopology

namespace TDA.Sheaf.SingularCochains

section Extension

variable {C : Type*} [Category* C] [Abelian C]
local notation "e" => ComplexShape.embeddingUpNat

private def extendH (i : ℕ) :
    (e).extendFunctor C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) i ⟶
      HomologicalComplex.homologyFunctor C (.up ℕ) i where
  app K := (K.extendHomologyIso e (j := i) rfl).hom
  naturality _ _ f := extendHomologyIso_hom_naturality f e rfl

private def extendCycles (i : ℕ) :
    (e).extendFunctor C ⋙ cyclesFunctor C (.up ℤ) i ⟶ cyclesFunctor C (.up ℕ) i where
  app K := (K.extendCyclesIso e (j := i) rfl).hom
  naturality _ _ f := extendCyclesIso_hom_naturality f e rfl

private def extendOpcycles (i : ℕ) :
    (e).extendFunctor C ⋙ opcyclesFunctor C (.up ℤ) i ⟶ opcyclesFunctor C (.up ℕ) i where
  app K := (K.extendOpcyclesIso e (j := i) rfl).hom
  naturality K L f := by
    apply (cancel_epi ((K.extend e).pOpcycles i)).1
    change (K.extend e).pOpcycles (i : ℤ) ≫ opcyclesMap (extendMap f e) _ ≫ _ = _
    rw [p_opcyclesMap_assoc, pOpcycles_extendOpcyclesIso_hom_assoc,
      pOpcycles_extendOpcyclesIso_hom L e (j := i) (j' := (i : ℤ)) rfl,
      extendMap_f f e (i := i) (i' := (i : ℤ)) rfl]
    simp [Category.assoc]

private theorem extend_opcyclesToCycles (K : CochainComplex C ℕ) (i j : ℕ) :
    (K.extendOpcyclesIso e (j := i) rfl).hom ≫ K.opcyclesToCycles i j =
      (K.extend e).opcyclesToCycles i j ≫ (K.extendCyclesIso e (j := j) rfl).hom := by
  apply (cancel_epi ((K.extend e).pOpcycles i)).1
  apply (cancel_mono (K.iCycles j)).1
  simp only [Category.assoc, extendCyclesIso_hom_iCycles, pOpcycles_extendOpcyclesIso_hom_assoc,
    opcyclesToCycles_iCycles, p_fromOpcycles]
  refine Eq.trans ?_ (pOpcycles_opcyclesToCycles_iCycles_assoc (K.extend e)
    (i : ℤ) (j : ℤ) (K.extendXIso e (i := j) (i' := (j : ℤ)) rfl).hom).symm
  rw [K.extend_d_eq e (i' := (i : ℤ)) (j' := (j : ℤ)) (i := i) (j := j) rfl rfl]
  simp

private theorem extend_boundary {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact)
    (hE : (S.map ((e).extendFunctor C)).ShortExact) (i : ℕ) :
    hE.δ (i : ℤ) ((i : ℤ) + 1) rfl ≫ (S.X₁.extendHomologyIso e (j := i + 1) rfl).hom =
      (S.X₃.extendHomologyIso e (j := i) rfl).hom ≫ hS.δ i (i + 1) rfl := by
  let φ : HomologySequence.snakeInput hE (i : ℤ) ((i : ℤ) + 1) rfl ⟶
      HomologySequence.snakeInput hS i (i + 1) rfl :=
    { f₀ := S.mapNatTrans (extendH i)
      f₁ := S.mapNatTrans (extendOpcycles i)
      f₂ := S.mapNatTrans (extendCycles (i + 1))
      f₃ := S.mapNatTrans (extendH (i + 1))
      comm₀₁ := by
        ext : 1 <;> apply extendHomologyIso_hom_homologyι
      comm₁₂ := by
        ext : 1 <;> apply extend_opcyclesToCycles
      comm₂₃ := by
        ext : 1 <;> exact (homologyπ_extendHomologyIso_hom _ e rfl).symm }
  exact ShortComplex.SnakeInput.naturality_δ φ

end Extension

variable (k : Type) [Field k] {X : TopCat.{0}}
set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
set_option quotPrecheck false in
local notation "Sh" => TopologicalSheaf (ModuleCat.{0} k) X
local notation "E" => ComplexShape.embeddingUpNat

private abbrev extendSections (K : CochainComplex Sh ℕ) (W : Opens X) :=
  mapExtendIso (openSections k W) K

private abbrev sectionRestr {A B : Opens X} (h : B ≤ A) (K : CochainComplex Sh ℕ) :=
  ((openSectionsRestr k h).mapHomologicalComplex (.up ℕ)).app K

private def extendSectionsSequenceIso (U V : Opens X) (K : CochainComplex Sh ℕ) :
    openMVSequence k U V (K.extend E) ≅ (openMVSequence k U V K).map ((E).extendFunctor Mod) := by
  let F := (E).extendFunctor Mod
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let B := F.mapBiprod (((openSections k U).mapHomologicalComplex _).obj K)
    (((openSections k V).mapHomologicalComplex _).obj K)
  refine ShortComplex.isoMk (extendSections k K (U ⊔ V))
    (biprod.mapIso (extendSections k K U) (extendSections k K V) ≪≫ B.symm)
    (extendSections k K (U ⊓ V)) ?_ ?_
  · apply (cancel_mono B.hom).1
    change (_ ≫ F.map (biprod.lift _ _)) ≫ B.hom = (_ ≫ _ ≫ B.inv) ≫ B.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, B, biprod.map_lift_mapBiprod]
    change _ ≫ biprod.lift _ _ = biprod.lift _ _ ≫ biprod.map _ _
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
      exact (mapExtendIso_naturality K (openSectionsRestr k (le_sup_left : U ≤ U ⊔ V))).symm
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
      exact (mapExtendIso_naturality K (openSectionsRestr k (le_sup_right : V ≤ U ⊔ V))).symm
  · change (_ ≫ B.inv) ≫ F.map (biprod.desc _ (-_)) = biprod.desc _ (-_) ≫ _
    rw [Category.assoc, biprod.mapBiprod_inv_map_desc, F.map_neg]
    apply biprod.hom_ext' <;> simp only [biprod.mapIso_hom, biprod.inl_map_assoc,
      biprod.inr_map_assoc, biprod.inl_desc, biprod.inr_desc, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
    · exact (mapExtendIso_naturality K (openSectionsRestr k inf_le_left)).symm
    · exact (mapExtendIso_naturality K (openSectionsRestr k inf_le_right)).symm

private def sectionDegreeIso (W : Opens X) (K : CochainComplex Sh ℕ) (i : ℕ) :
    (((openSections k W).mapHomologicalComplex _).obj (K.extend E)).homology (i : ℤ) ≅
      (((openSections k W).mapHomologicalComplex _).obj K).homology i :=
  homologyMapIso (extendSections k K W) _ ≪≫
    (((openSections k W).mapHomologicalComplex _).obj K).extendHomologyIso E (j := i) rfl

private theorem sections_boundary_extend (U V : Opens X) (K : CochainComplex Sh ℕ)
    [∀ i, TopCat.Sheaf.IsFlasque (K.X i)] [∀ i, TopCat.Sheaf.IsFlasque ((K.extend E).X i)]
    (i : ℕ) :
    (openMVSequence_shortExact k U V (K.extend E)).δ (i : ℤ) ((i : ℤ) + 1) rfl ≫
        (sectionDegreeIso k (U ⊔ V) K (i + 1)).hom =
      (sectionDegreeIso k (U ⊓ V) K i).hom ≫
        (openMVSequence_shortExact k U V K).δ i (i + 1) rfl := by
  let a := extendSectionsSequenceIso k U V K
  have hE := ShortComplex.shortExact_of_iso a (openMVSequence_shortExact k U V (K.extend E))
  have s := CommSq.mk (HomologySequence.δ_naturality a.hom
    (openMVSequence_shortExact k U V (K.extend E)) hE (i : ℤ) ((i : ℤ) + 1) rfl)
  exact (s.vert_comp (CommSq.mk (extend_boundary (openMVSequence_shortExact k U V K) hE i))).w

section SmallChains

local notation "R" => ModuleCat.of k k
set_option quotPrecheck false in
local notation "Cₛ" => (singularChainComplexFunctor Mod).obj R

variable {N : Opens X}

private abbrev part (W : Opens X) (N : Opens X) : Set ((Opens.toTopCat X).obj N) :=
  {x | x.val ∈ W}

private def pieceChains (W : Opens X) (hW : W ≤ N) :
    (Cₛ).obj ((Opens.toTopCat X).obj W) ⟶ (simplicesIn (part W N) : SSet).chainComplex R :=
  (Cₛ).map (TopCat.ofHom ⟨fun x => ⟨⟨x.val, hW x.property⟩, x.property⟩, by fun_prop⟩) ≫
    (singularChainsSubsetIso (part W N) R).hom

private theorem pieceChains_comp_ι (W : Opens X) (hW : W ≤ N) :
    pieceChains k W hW ≫ SSet.chainComplexMap (simplicesIn (part W N)).ι R =
      (Cₛ).map ((Opens.toTopCat X).map (homOfLE hW)) := by
  rw [pieceChains, Category.assoc, singularChainsSubsetIso_hom_comp_chainComplexMap_ι,
    ← Functor.map_comp]
  rfl

private theorem pieceChains_mono {A B : Opens X} (h : A ≤ B) (hB : B ≤ N) :
    pieceChains k A (h.trans hB) ≫
        SSet.chainComplexMap (SSet.Subcomplex.homOfLE (simplicesIn_mono
          (show part A N ⊆ part B N from fun _ hx => h hx))) R =
      (Cₛ).map ((Opens.toTopCat X).map (homOfLE h)) ≫ pieceChains k B hB := by
  apply (cancel_mono (SSet.chainComplexMap (simplicesIn (part B N)).ι R)).1
  rw [Category.assoc, Category.assoc, pieceChains_comp_ι]
  rw [← ((SSet.chainComplexFunctor Mod).obj R).map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact pieceChains_comp_ι k A (h.trans hB)

private def pieceSection (W : Opens X) (hW : W ≤ N) :
    dualCochain ((simplicesIn (part W N) : SSet).chainComplex R) ⟶
      ((openSections k W).mapHomologicalComplex _).obj (sheafComplex k X) :=
  dualCochainMap (pieceChains k W hW) ≫ (sectionsMap k X).app (op W)

private theorem pieceSection_restrict {A B : Opens X} (h : A ≤ B) (hB : B ≤ N) :
    pieceSection k B hB ≫ sectionRestr k h (sheafComplex k X) =
      dualCochainMap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (simplicesIn_mono
        (show part A N ⊆ part B N from fun _ hx => h hx))) R) ≫ pieceSection k A (h.trans hB) := by
  have sq := (sectionsMap k X).naturality (homOfLE h).op
  change dualCochainMap ((Cₛ).map ((Opens.toTopCat X).map (homOfLE h))) ≫ _ =
    (sectionsMap k X).app (op B) ≫ sectionRestr k h (sheafComplex k X) at sq
  rw [pieceSection, pieceSection, Category.assoc, ← sq]
  simp only [← Category.assoc]
  congr 1
  let D := dualCochainFunctor k
  change D.map _ ≫ D.map _ = D.map _ ≫ D.map _
  rw [← D.map_comp, ← D.map_comp]
  exact D.congr_map (congrArg Quiver.Hom.op (pieceChains_mono k h hB)).symm

variable (U V : Opens X) (hU : U ≤ N) (hV : V ≤ N)

private abbrev dualSmall :=
  dualSequence (mvShortComplex (isPushout_smallChains R (part U N) (part V N)))

private abbrev piecesMap :
    (dualSmall k U V (N := N)).X₂ ⟶ (openMVSequence k U V (sheafComplex k X)).X₂ :=
  biprod.lift (dualCochainMap biprod.inl ≫ pieceSection k U hU)
    (dualCochainMap biprod.inr ≫ pieceSection k V hV)

private theorem piecesMap_difference :
    piecesMap k U V hU hV ≫ (openMVSequence k U V (sheafComplex k X)).g =
      (dualSmall k U V (N := N)).g ≫ pieceSection k (U ⊓ V) (inf_le_left.trans hU) := by
  change biprod.lift _ _ ≫ biprod.desc (sectionRestr k (inf_le_left : U ⊓ V ≤ U) _)
      (-sectionRestr k (inf_le_right : U ⊓ V ≤ V) _) = dualCochainMap (biprod.lift _ (-_)) ≫ _
  simp only [biprod.lift_desc, Preadditive.comp_neg, Category.assoc,
    pieceSection_restrict k (inf_le_left : U ⊓ V ≤ U) hU,
    pieceSection_restrict k (inf_le_right : U ⊓ V ≤ V) hV]
  simp only [biprod.lift_eq, dualCochainMap, op_add, op_comp, Functor.map_add,
    Functor.map_comp, op_neg, Functor.map_neg,
    Preadditive.add_comp, Preadditive.neg_comp, Category.assoc]

private def smallToSections [∀ i, TopCat.Sheaf.IsFlasque ((sheafComplex k X).X i)] :
    dualSmall k U V (N := N) ⟶ openMVSequence k U V (sheafComplex k X) := by
  let S := dualSmall k U V (N := N)
  let T := openMVSequence k U V (sheafComplex k X)
  have hs := openMVSequence_shortExact k U V (sheafComplex k X)
  have : Mono T.f := hs.mono_f
  let b := piecesMap k U V hU hV
  have h : (S.f ≫ b) ≫ T.g = 0 := by
    rw [Category.assoc, piecesMap_difference, S.zero_assoc, zero_comp]
  exact ShortComplex.homMk (hs.exact.lift (S.f ≫ b) h) b
    (pieceSection k (U ⊓ V) (inf_le_left.trans hU)) (hs.exact.lift_f _ _)
    (piecesMap_difference k U V hU hV)

private theorem fullToSmall_piece (W : Opens X) (hW : W ≤ N)
    (hw : simplicesIn (part W N) ≤ smallSimplices (part U N) (part V N)) :
    dualCochainMap (smallChainsι (part U N) (part V N) R) ≫
        dualCochainMap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE hw) R) ≫
        pieceSection k W hW =
      (sectionsMap k X).app (op N) ≫ sectionRestr k hW (sheafComplex k X) := by
  have h : pieceChains k W hW ≫ SSet.chainComplexMap (SSet.Subcomplex.homOfLE hw) R ≫
      smallChainsι (part U N) (part V N) R = (Cₛ).map ((Opens.toTopCat X).map (homOfLE hW)) := by
    change _ ≫ ((SSet.chainComplexFunctor Mod).obj R).map _ ≫
      ((SSet.chainComplexFunctor Mod).obj R).map _ = _
    rw [← Functor.map_comp]
    exact pieceChains_comp_ι k W hW
  rw [pieceSection, ← Category.assoc, ← Category.assoc]
  refine Eq.trans ?_ ((sectionsMap k X).naturality (homOfLE hW).op)
  refine congrArg (· ≫ (sectionsMap k X).app (op W)) ?_
  let D := dualCochainFunctor k
  change (D.map _ ≫ D.map _) ≫ D.map _ = D.map _
  rw [← D.map_comp, ← D.map_comp]
  exact D.congr_map (congrArg Quiver.Hom.op h)

private theorem sectionRestr_comp {A B W : Opens X} (h : B ≤ A) (h' : W ≤ B) :
    sectionRestr k h (sheafComplex k X) ≫ sectionRestr k h' (sheafComplex k X) =
      sectionRestr k (h'.trans h) (sheafComplex k X) :=
  let F := (((TopologicalSheaf.forget Mod X).mapHomologicalComplex _).obj (sheafComplex k X)).asFunctor
  (F.map_comp (homOfLE h).op (homOfLE h').op).symm

private theorem dual_comp_assoc {A B C : ChainComplex Mod ℕ} (f : A ⟶ B) (g : B ⟶ C)
    {Z : CochainComplex Mod ℕ} (t : dualCochain A ⟶ Z) :
    dualCochainMap g ≫ dualCochainMap f ≫ t = dualCochainMap (f ≫ g) ≫ t :=
  (reassoc_of% ((dualCochainFunctor k).map_comp g.op f.op)) t |>.symm

private theorem smallToSections_union [∀ i, TopCat.Sheaf.IsFlasque ((sheafComplex k X).X i)] :
    dualCochainMap (smallChainsι (part U N) (part V N) R) ≫ (smallToSections k U V hU hV).τ₁ =
      (sectionsMap k X).app (op N) ≫ sectionRestr k (sup_le hU hV) (sheafComplex k X) := by
  let T := openMVSequence k U V (sheafComplex k X)
  have : Mono T.f := (openMVSequence_shortExact k U V _).mono_f
  apply (cancel_mono T.f).1
  rw [Category.assoc, (smallToSections k U V hU hV).comm₁₂]
  change _ ≫ _ ≫ piecesMap k U V hU hV = (_ ≫ _) ≫ biprod.lift _ _
  apply biprod.hom_ext
  · simp only [Category.assoc, piecesMap, biprod.lift_fst]
    rw [dual_comp_assoc k biprod.inl _ (pieceSection k U hU), biprod.inl_desc]
    change _ = _ ≫ sectionRestr k (sup_le hU hV) _ ≫ sectionRestr k le_sup_left _
    rw [sectionRestr_comp]
    exact fullToSmall_piece k U V U hU _
  · simp only [Category.assoc, piecesMap, biprod.lift_snd]
    rw [dual_comp_assoc k biprod.inr _ (pieceSection k V hV), biprod.inr_desc]
    change _ = _ ≫ sectionRestr k (sup_le hU hV) _ ≫ sectionRestr k le_sup_right _
    rw [sectionRestr_comp]
    exact fullToSmall_piece k U V V hV _

end SmallChains

section DirectImage

open TDA.Sheaf.BandConvolution

variable {Y : TopCat.{0}} [HasDerivedCategory (ModuleCat.{0} k)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
    [R1Space X] (hp : ∀ W : Opens X, ParacompactSpace W)
    (hB : Opens.IsBasis {W : Opens X | ContractibleSpace W}) (f : X ⟶ Y)

private abbrev directModel :=
  (TopologicalSheaf.pushforward Mod f).mapCochainComplexPlus.obj (resolutionPlus k X)

omit [HasDerivedCategory (ModuleCat.{0} k)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)] in
include hp in
private theorem directModel_flasque (i : ℤ) : TopCat.Sheaf.IsFlasque ((directModel k f).obj.X i) :=
  have := flasque_resolutionPlus k X hp i
  TopCat.Sheaf.IsFlasque.pushforward_isFlasque ((resolutionPlus k X).obj.X i) f

private def directModelIso :
    Plus.Q.obj (directModel k f) ≅ (pushforwardPlus k f).obj (constantCoefficients k X) :=
  have := flasque_resolutionPlus k X hp
  have := isIso_rightDerivedFunctorPlusUnit_app_of_isFlasque f (resolutionPlus k X)
  asIso ((TopologicalSheaf.pushforward Mod f).rightDerivedFunctorPlusUnit.app (resolutionPlus k X)) ≪≫
    (pushforwardPlus k f).mapIso (resolutionIso k X hB).symm

private def windowModelIso (W : Opens Y) (i : ℕ) :
    (((openSections k ((Opens.map f).obj W)).mapHomologicalComplex _).obj
      (sheafComplex k X)).homology i ≅
      (openCohomology k W i).obj ((pushforwardPlus k f).obj (constantCoefficients k X)) :=
  have := directModel_flasque k hp f
  (sectionDegreeIso k ((Opens.map f).obj W) (sheafComplex k X) i).symm ≪≫
    asIso (openCohomologyComparison k W (directModel k f) i) ≪≫
      (openCohomology k W i).mapIso (directModelIso k hp hB f)

private theorem windowModelIso_boundary (U V : Opens Y) (i : ℕ) :
    let u := (Opens.map f).obj U
    let v := (Opens.map f).obj V
    have := fun n => isFlasque_sheafComplex k hp n
    (openMVSequence_shortExact k u v (sheafComplex k X)).δ i (i + 1) rfl ≫
        (windowModelIso k hp hB f (U ⊔ V) (i + 1)).hom =
      (windowModelIso k hp hB f (U ⊓ V) i).hom ≫
        openMVδ k U V ((pushforwardPlus k f).obj (constantCoefficients k X)) i := by
  have := fun n => isFlasque_sheafComplex k hp n
  have := flasque_resolutionPlus k X hp
  have := directModel_flasque k hp f
  have s := CommSq.mk (sections_boundary_extend k ((Opens.map f).obj U) ((Opens.map f).obj V)
    (sheafComplex k X) i)
  have t := CommSq.mk (openMVδ_fac k U V (directModel k f) (i : ℤ)).symm
  have w := CommSq.mk (openMVδ_naturality k U V (directModelIso k hp hB f).hom (i : ℤ)).symm
  exact (s.vert_inv.vert_comp (t.vert_comp w)).w

private def windowCochainIso (W : Opens Y) (i : ℕ) :
    (openCohomology k W i).obj ((pushforwardPlus k f).obj (constantCoefficients k X)) ≅
      ((presheafComplex k X).asFunctor.obj (op ((Opens.map f).obj W))).homology i :=
  (Plus.homologyFunctor Mod i).mapIso ((derivedSectionsPushforwardIso k f W).app _) ≪≫
    derivedSectionsCochainIso k hp hB ((Opens.map f).obj W) i

private theorem windowCochainIso_restrict {A B : Opens Y} (h : B ≤ A) (i : ℕ) :
    openCohomologyRestr k h ((pushforwardPlus k f).obj (constantCoefficients k X)) i ≫
        (windowCochainIso k hp hB f B i).hom =
      (windowCochainIso k hp hB f A i).hom ≫ (homologyMap
        ((presheafComplex k X).asFunctor.map (homOfLE ((Opens.map f).monotone h)).op) i) := by
  have s := (Plus.homologyFunctor Mod i).map_commSq (CommSq.mk (NatTrans.congr_app
    (derivedSectionsPushforwardIso_restrict k f h) (constantCoefficients k X)))
  exact (s.vert_comp (CommSq.mk (derivedSectionsCochainIso_restrict k hp hB
    ((Opens.map f).monotone h) i))).w

private theorem windowModelIso_sheafify (W : Opens Y) (i : ℕ) :
    homologyMap ((sectionsMap k X).app (op ((Opens.map f).obj W))) i ≫
      (windowModelIso k hp hB f W i).hom = (windowCochainIso k hp hB f W i).inv := by
  let K := resolutionPlus k X
  let e := derivedSectionsPushforwardIso k f W
  let r := resolutionIso k X hB
  let P := TopologicalSheaf.pushforward Mod f
  let p := P.rightDerivedFunctorPlusUnit.app K
  have h := derivedSectionsPushforwardIso_inv_fac_app k f W K
  have hr := e.inv.naturality r.inv
  simp only [windowModelIso, windowCochainIso, sectionDegreeIso, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, asIso_hom,
    derivedSectionsCochainIso_inv, openCohomologyComparison, Category.assoc]
  congr 1
  congr 1
  congr 1
  congr 1
  change _ ≫ (Plus.homologyFunctor Mod (i : ℤ)).map
    ((derivedSections k W).map (p ≫ _)) = _ ≫ _
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply Functor.congr_map
  rw [flasqueSectionsIso_hom, Category.assoc]
  change _ = (openSections k _).rightDerivedFunctorPlusUnit.app K ≫
    (derivedSections k _).map r.inv ≫ e.inv.app _
  rw [hr, ← Category.assoc, h, Category.assoc, Functor.map_comp]
  rfl

end DirectImage

section Interval

open TDA.Sheaf.BandConvolution

variable (Q : IntervalMVSquare)

private theorem inter_le_corner : Q.left.toOpens ⊓ Q.right.toOpens ≤ Q.sw.toOpens := by
  change (Q.left : Set ℝ) ∩ Q.right ⊆ Q.sw
  rw [Q.inter_eq]

private theorem corner_le_union : Q.ne.toOpens ≤ Q.left.toOpens ⊔ Q.right.toOpens := by
  change (Q.ne : Set ℝ) ⊆ (Q.left : Set ℝ) ∪ Q.right
  rw [Q.union_eq]

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
    [HasDerivedCategory (ModuleCat.{0} k)]

/-- The cohomological boundary for an ordered interval square, expressed at its
southwest and northeast corners. -/
def intervalSectionsMVδ (F : Plus (TopologicalSheaf Mod realLine)) (i : ℤ) :
    (openCohomology k Q.sw.toOpens i).obj F ⟶ (openCohomology k Q.ne.toOpens (i + 1)).obj F :=
  openCohomologyRestr k (inter_le_corner Q) F i ≫ openMVδ k Q.left.toOpens Q.right.toOpens F i ≫
    openCohomologyRestr k (corner_le_union Q) F (i + 1)

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)] [R1Space X]
    (hp : ∀ W : Opens X, ParacompactSpace W)
    (hB : Opens.IsBasis {W : Opens X | ContractibleSpace W})
    (f : X ⟶ realLine)

private abbrev win (I : OpenInterval) := (Opens.map f).obj I.toOpens
local notation "U" => win f Q.left
local notation "V" => win f Q.right
local notation "Ne" => win f Q.ne
set_option quotPrecheck false in
local notation "P" => (pushforwardPlus k f).obj (constantCoefficients k X)
local notation "R" => ModuleCat.of k k

private abbrev chainsSW :
    ((singularChainComplexFunctor Mod).obj R).obj ((intervalPreimageTopCat f.hom).obj Q.sw) ⟶
      (simplicesIn (Q.coverSet f.hom Q.left ∩ Q.coverSet f.hom Q.right) : SSet).chainComplex R :=
  ((singularChainComplexFunctor Mod).obj R).map (Q.swIso f.hom).inv ≫
    (singularChainsSubsetIso _ R).hom

private instance : IsIso (chainsSW k Q f) := by unfold chainsSW; infer_instance

private abbrev left_le := (Opens.map f).monotone (show Q.left.toOpens ≤ Q.ne.toOpens
  from Q.left_le_ne)
private abbrev right_le := (Opens.map f).monotone (show Q.right.toOpens ≤ Q.ne.toOpens
  from Q.right_le_ne)

private def comparison :
    dualSmall k U V (N := Ne) ⟶ openMVSequence k U V (sheafComplex k X) :=
  have := fun i => isFlasque_sheafComplex k hp i
  smallToSections k U V (left_le Q f) (right_le Q f)

omit [HasDerivedCategory (ModuleCat.{0} k)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)] [R1Space X] in
private theorem overlap_chains :
    ((singularChainComplexFunctor Mod).obj R).map ((Opens.toTopCat X).map
      (homOfLE ((Opens.map f).monotone (inter_le_corner Q)))) ≫ chainsSW k Q f =
      pieceChains k (U ⊓ V) (inf_le_left.trans (left_le Q f)) := by
  unfold chainsSW pieceChains
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

private abbrev overlapInclusion := ((singularChainComplexFunctor Mod).obj R).map
  ((Opens.toTopCat X).map (homOfLE ((Opens.map f).monotone (inter_le_corner Q))))

private theorem overlap_fac (i : ℕ) :
    homologyMap (dualCochainMap (chainsSW k Q f)) i ≫
      (windowCochainIso k hp hB f Q.sw.toOpens i).inv ≫
      openCohomologyRestr k (inter_le_corner Q) P i =
    homologyMap (comparison k Q hp f).τ₃ i ≫
      (windowModelIso k hp hB f (Q.left.toOpens ⊓ Q.right.toOpens) i).hom := by
  let I := Q.left.toOpens ⊓ Q.right.toOpens
  let b := chainsSW k Q f
  let t := overlapInclusion k Q f
  let S := (sectionsMap k X).app (op (U ⊓ V))
  let w := windowCochainIso k hp hB f I i
  let m := windowModelIso k hp hB f I i
  have hc : homologyMap (dualCochainMap t) i ≫ w.inv =
      (windowCochainIso k hp hB f Q.sw.toOpens i).inv ≫
        openCohomologyRestr k (inter_le_corner Q) P i :=
    (CommSq.mk (windowCochainIso_restrict k hp hB f (inter_le_corner Q) i)).vert_inv.w
  have hm : homologyMap S i ≫ m.hom = w.inv := windowModelIso_sheafify k hp hB f I i
  have hs : dualCochainMap b ≫ dualCochainMap t ≫ S = (comparison k Q hp f).τ₃ :=
    (dual_comp_assoc k t b S).trans
      (congrArg (fun g => dualCochainMap g ≫ S) (overlap_chains k Q f))
  rw [← hc, ← hm]
  simpa only [homologyMap_comp, Category.assoc] using
    congrArg (fun g => homologyMap g i ≫ m.hom) hs

private abbrev inclusion := smallChainsι (Q.coverSet f.hom Q.left) (Q.coverSet f.hom Q.right) R

private abbrev exactChains := shortExact_smallChains R (Q.coverSet f.hom Q.left)
  (Q.coverSet f.hom Q.right)

private theorem union_fac (i : ℕ) :
    homologyMap (dualCochainMap (inclusion k Q f)) i ≫ homologyMap (comparison k Q hp f).τ₁ i ≫
      (windowModelIso k hp hB f (Q.left.toOpens ⊔ Q.right.toOpens) i).hom ≫
      openCohomologyRestr k (corner_le_union Q) P i =
      (windowCochainIso k hp hB f Q.ne.toOpens i).inv := by
  let h := sup_le (left_le Q f) (right_le Q f)
  let j := (Opens.map f).monotone (corner_le_union Q)
  let A := (presheafComplex k X).asFunctor
  have hc := (CommSq.mk (windowCochainIso_restrict k hp hB f (corner_le_union Q) i)).vert_inv.w
  have := fun n => isFlasque_sheafComplex k hp n
  have hs : dualCochainMap (inclusion k Q f) ≫ (comparison k Q hp f).τ₁ =
      (sectionsMap k X).app (op Ne) ≫ sectionRestr k h (sheafComplex k X) :=
    smallToSections_union k U V (left_le Q f) (right_le Q f)
  have hh : (sectionsMap k X).app (op Ne) ≫ sectionRestr k h (sheafComplex k X) =
      A.map (homOfLE h).op ≫ (sectionsMap k X).app (op (U ⊔ V)) :=
    ((sectionsMap k X).naturality (homOfLE h).op).symm
  have eq : (homOfLE h).op ≫ (homOfLE j).op = 𝟙 _ := Subsingleton.elim _ _
  let J := Q.left.toOpens ⊔ Q.right.toOpens
  have hu : homologyMap ((sectionsMap k X).app (op (U ⊔ V))) i ≫
      (windowModelIso k hp hB f J i).hom = (windowCochainIso k hp hB f J i).inv :=
    windowModelIso_sheafify k hp hB f J i
  rw [← homologyMap_comp_assoc, hs, hh, homologyMap_comp_assoc, reassoc_of% hu, ← hc]
  change homologyMap (A.map _) i ≫ homologyMap (A.map _) i ≫ _ = _
  rw [← homologyMap_comp_assoc, ← A.map_comp, eq, A.map_id, homologyMap_id, Category.id_comp]

omit [HasDerivedCategory (ModuleCat.{0} k)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)] [R1Space X] in
private theorem chain_boundary (i : ℕ) :
    homologyMap (inclusion k Q f) (i + 1) ≫ intervalMVδ f.hom Q k i ≫
        homologyMap (chainsSW k Q f) i = (exactChains k Q f).δ (i + 1) i rfl := by
  let B := (singularHomologyFunctor Mod i).obj R
  change _ ≫ (_ ≫ B.map (Q.swIso f.hom).hom) ≫ homologyMap (_ ≫ _) i = _
  rw [homologyMap_comp, Category.assoc]
  change _ ≫ _ ≫ B.map (Q.swIso f.hom).hom ≫ B.map (Q.swIso f.hom).inv ≫ _ = _
  rw [← B.map_comp_assoc, Iso.hom_inv_id, B.map_id, Category.id_comp, ← Category.assoc,
    homologyMap_smallChainsι_comp_mayerVietorisδ, Category.assoc, ← homologyMap_comp,
    Iso.inv_hom_id, homologyMap_id, Category.comp_id]
  rfl

/-- Evaluation on singular homology computes the cohomology over an interval of the
derived direct image of the constant sheaf. -/
def intervalSectionsDualIso (I : OpenInterval) (i : ℕ) :
    (openCohomology k I.toOpens i).obj P ≅
      (moduleDual k).obj (op ((intervalSingularHomology k i f.hom).obj I)) :=
  windowCochainIso k hp hB f I.toOpens i ≪≫ evaluationIso _ i

/-- Under evaluation, restriction is the transpose of the inclusion of interval preimages. -/
@[reassoc]
theorem intervalSectionsDualIso_restrict {I J : OpenInterval} (j : J ⟶ I) (i : ℕ) :
    openCohomologyRestr k (OpenInterval.toOpensFunctor.map j).le P i ≫
        (intervalSectionsDualIso k hp hB f J i).hom =
      (intervalSectionsDualIso k hp hB f I i).hom ≫
        (moduleDual k).map ((intervalSingularHomology k i f.hom).map j).op := by
  have s := CommSq.mk (windowCochainIso_restrict k hp hB f (OpenInterval.toOpensFunctor.map j).le i)
  exact (s.vert_comp (CommSq.mk (evaluation_naturality (SSet.chainComplexMap
    (TopCat.toSSet.map ((intervalPreimageTopCat f.hom).map j)) R) i))).w

private abbrev unionMap (i : ℕ) :=
  homologyMap (comparison k Q hp f).τ₁ i ≫
    (windowModelIso k hp hB f (Q.left.toOpens ⊔ Q.right.toOpens) i).hom ≫
    openCohomologyRestr k (corner_le_union Q) P i

private abbrev overlapMap (i : ℕ) :=
  homologyMap (dualCochainMap (chainsSW k Q f)) i ≫ (windowCochainIso k hp hB f Q.sw.toOpens i).inv

private theorem eval_unionMap (i : ℕ) :
    unionMap k Q hp hB f i ≫ (intervalSectionsDualIso k hp hB f Q.ne i).hom ≫
      (moduleDual k).map (homologyMap (inclusion k Q f) i).op = evaluation _ i := by
  let a := inclusion k Q f
  let A := homologyMap (dualCochainMap a) i
  have : QuasiIso a := quasiIso_smallChainsι _ _ R (Q.interior_coverSet_union f.hom)
  have := quasiIso_dualCochainMap a
  have : IsIso A := (quasiIsoAt_iff_isIso_homologyMap _ _).1 (inferInstance : QuasiIsoAt _ _)
  apply (cancel_epi A).1
  rw [← Category.assoc, union_fac]
  change _ ≫ (_ ≫ _) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact (evaluation_naturality a i).symm

private theorem eval_overlapMap (i : ℕ) :
    overlapMap k Q hp hB f i ≫ (intervalSectionsDualIso k hp hB f Q.sw i).hom =
      evaluation _ i ≫ (moduleDual k).map (homologyMap (chainsSW k Q f) i).op := by
  change (_ ≫ _) ≫ _ ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact evaluation_naturality (chainsSW k Q f) i

private theorem model_interval_boundary (i : ℕ) :
    overlapMap k Q hp hB f i ≫ intervalSectionsMVδ k Q P i =
      (dualSequence_shortExact (exactChains k Q f)).δ i (i + 1) rfl ≫
        unionMap k Q hp hB f (i + 1) := by
  have := fun n => isFlasque_sheafComplex k hp n
  have h := HomologySequence.δ_naturality (comparison k Q hp f)
    (dualSequence_shortExact (exactChains k Q f))
    (openMVSequence_shortExact k U V (sheafComplex k X)) i (i + 1) rfl
  dsimp only [intervalSectionsMVδ, unionMap, overlapMap]
  simp only [Category.assoc]
  rw [reassoc_of% (overlap_fac k Q hp hB f i), ← reassoc_of% (windowModelIso_boundary
    k hp hB f Q.left.toOpens Q.right.toOpens i), ← reassoc_of% h]
  rfl

/-- The cohomological boundary of the ordered square is the unsigned transpose of its
singular Mayer–Vietoris boundary. -/
@[reassoc]
theorem intervalSectionsDualIso_boundary (i : ℕ) :
    intervalSectionsMVδ k Q P i ≫ (intervalSectionsDualIso k hp hB f Q.ne (i + 1)).hom =
      (intervalSectionsDualIso k hp hB f Q.sw i).hom ≫
        (moduleDual k).map (intervalMVδ f.hom Q k i).op := by
  let D := moduleDual k
  let Z := homologyMap (inclusion k Q f) (i + 1)
  let W := homologyMap (chainsSW k Q f) i
  let c := overlapMap k Q hp hB f i
  let u := unionMap k Q hp hB f (i + 1)
  let δ := intervalSectionsMVδ k Q P i
  let δs := intervalMVδ f.hom Q k i
  let S := exactChains k Q f
  let d := (dualSequence_shortExact S).δ i (i + 1) rfl
  let ds := S.δ (i + 1) i rfl
  let en := (intervalSectionsDualIso k hp hB f Q.ne (i + 1)).hom
  let ei := (intervalSectionsDualIso k hp hB f Q.sw i).hom
  have : IsIso Z := isIso_homologyMap_smallChainsι _ _ R (Q.interior_coverSet_union f.hom) _
  have : IsIso (D.map Z.op) := D.map_isIso Z.op
  have : IsIso (dualCochainMap (chainsSW k Q f)) := (dualCochainFunctor k).map_isIso _
  have : IsIso c := by dsimp only [c, overlapMap]; infer_instance
  have h : c ≫ δ = d ≫ u := model_interval_boundary k Q hp hB f i
  have hi : c ≫ ei = evaluation _ i ≫ D.map W.op := eval_overlapMap k Q hp hB f i
  have hn : u ≫ en ≫ D.map Z.op = evaluation _ (i + 1) := eval_unionMap k Q hp hB f _
  have he : d ≫ evaluation _ (i + 1) = evaluation _ i ≫ D.map ds.op :=
    evaluation_comp_connecting S (dualSequence_shortExact S) i
  have hc : Z ≫ δs ≫ W = ds := chain_boundary k Q f i
  change δ ≫ en = ei ≫ D.map δs.op
  apply (cancel_epi c).1
  apply (cancel_mono (D.map Z.op)).1
  have hm : D.map W.op ≫ D.map δs.op ≫ D.map Z.op = D.map ds.op := by
    rw [← D.map_comp δs.op Z.op, ← D.map_comp W.op, ← op_comp, ← op_comp, Category.assoc, hc]
  calc
    (c ≫ δ ≫ en) ≫ D.map Z.op = (c ≫ δ) ≫ en ≫ D.map Z.op := by simp only [Category.assoc]
    _ = (d ≫ u) ≫ en ≫ D.map Z.op := congrArg (· ≫ en ≫ D.map Z.op) h
    _ = d ≫ evaluation _ (i + 1) := (Category.assoc d u _).trans (congrArg (d ≫ ·) hn)
    _ = evaluation _ i ≫ D.map ds.op := he
    _ = (evaluation _ i ≫ D.map W.op) ≫ D.map δs.op ≫ D.map Z.op :=
      (congrArg (evaluation _ i ≫ ·) hm.symm).trans (Category.assoc _ _ _).symm
    _ = (c ≫ ei) ≫ D.map δs.op ≫ D.map Z.op := congrArg (· ≫ D.map δs.op ≫ D.map Z.op) hi.symm
    _ = (c ≫ ei ≫ D.map δs.op) ≫ D.map Z.op := by simp only [Category.assoc]

/-- Evaluating the cohomological boundary on a homology class gives the overlap class
evaluated on the singular boundary, with coefficient `+1`. -/
theorem intervalSectionsDualIso_boundary_apply (i : ℕ)
    (ξ : (openCohomology k Q.sw.toOpens i).obj P)
    (z : (intervalSingularHomology k (i + 1) f.hom).obj Q.ne) :
    (intervalSectionsDualIso k hp hB f Q.ne (i + 1)).hom (intervalSectionsMVδ k Q P i ξ) z =
      (intervalSectionsDualIso k hp hB f Q.sw i).hom ξ (intervalMVδ f.hom Q k i z) :=
  DFunLike.congr_fun
    (ConcreteCategory.congr_hom (intervalSectionsDualIso_boundary k Q hp hB f i) ξ) z

private theorem openRestr_comp {A B C : Opens realLine} (h : B ≤ A) (j : C ≤ B)
    (F : Plus (TopologicalSheaf Mod realLine)) (i : ℤ) :
    openCohomologyRestr k h F i ≫ openCohomologyRestr k j F i =
      openCohomologyRestr k (j.trans h) F i := by
  let H := Plus.homologyFunctor Mod i
  exact (H.map_comp _ _).symm.trans (H.congr_map
    (NatTrans.congr_app (derivedSectionsRestr_comp k h j) F))

/-- The swapped square has the same southwest and northeast corners, and its
cohomological boundary is the negative of the original boundary. -/
theorem intervalSectionsMVδ_swap (F : Plus (TopologicalSheaf Mod realLine)) (i : ℤ) :
    intervalSectionsMVδ k Q.swap F i = -intervalSectionsMVδ k Q F i := by
  let L := Q.left.toOpens
  let R' := Q.right.toOpens
  have h : openCohomologyRestr k (inter_le_corner Q.swap) F i =
      openCohomologyRestr k (inter_le_corner Q) F i ≫
        openCohomologyRestr k (le_of_eq (inf_comm R' L)) F i :=
    (openRestr_comp k _ _ F i).symm
  unfold intervalSectionsMVδ
  rw [h, Category.assoc, ← Category.assoc (openCohomologyRestr k (le_of_eq (inf_comm R' L)) F i),
    openMVδ_swap, Preadditive.neg_comp, Category.assoc, openRestr_comp, Preadditive.comp_neg]

private abbrev opensLE {I J : OpenInterval} (h : I ≤ J) : I.toOpens ≤ J.toOpens :=
  (OpenInterval.toOpensFunctor.map (homOfLE h)).le

/-- The restriction pair from the northeast corner of an interval square. -/
def intervalSectionsMVPair (F : Plus (TopologicalSheaf Mod realLine)) (i : ℤ) :
    (openCohomology k Q.ne.toOpens i).obj F ⟶
      (openCohomology k Q.left.toOpens i).obj F ⊞ (openCohomology k Q.right.toOpens i).obj F :=
  biprod.lift (openCohomologyRestr k (opensLE Q.left_le_ne) F i)
    (openCohomologyRestr k (opensLE Q.right_le_ne) F i)

/-- The difference of restrictions to the southwest corner of an interval square. -/
def intervalSectionsMVDifference (F : Plus (TopologicalSheaf Mod realLine)) (i : ℤ) :
    (openCohomology k Q.left.toOpens i).obj F ⊞ (openCohomology k Q.right.toOpens i).obj F ⟶
      (openCohomology k Q.sw.toOpens i).obj F :=
  biprod.desc (openCohomologyRestr k (opensLE Q.sw_le_left) F i)
    (-openCohomologyRestr k (opensLE Q.sw_le_right) F i)

/-- Restricting from the northeast corner to the union identifies the restriction pairs. -/
theorem intervalSectionsMVPair_fac (F : Plus (TopologicalSheaf Mod realLine)) (i : ℤ) :
    let r := openCohomologyRestr (X := realLine) k (sup_le
      (OpenInterval.toOpensFunctor.map (homOfLE Q.left_le_ne)).le
      (OpenInterval.toOpensFunctor.map (homOfLE Q.right_le_ne)).le) F i
    let g := openMVPair (X := realLine) k Q.left.toOpens Q.right.toOpens F i
    r ≫ g = intervalSectionsMVPair k Q F i := by
  apply biprod.hom_ext <;>
    simp [intervalSectionsMVPair, openMVPair, openRestr_comp]

/-- Restricting from the intersection to the southwest corner identifies the differences. -/
theorem intervalSectionsMVDifference_fac (F : Plus (TopologicalSheaf Mod realLine)) (i : ℤ) :
    let g := openMVDifference (X := realLine) k Q.left.toOpens Q.right.toOpens F i
    let r := openCohomologyRestr (X := realLine) k (le_inf
      (OpenInterval.toOpensFunctor.map (homOfLE Q.sw_le_left)).le
      (OpenInterval.toOpensFunctor.map (homOfLE Q.sw_le_right)).le) F i
    g ≫ r = intervalSectionsMVDifference k Q F i := by
  apply biprod.hom_ext' <;>
    simp [intervalSectionsMVDifference, openMVDifference, openRestr_comp]

/-- The evaluation pairing on the two pieces identifies their cohomology biproduct
with the dual of their singular homology biproduct. -/
def intervalSectionsDualBiprodIso (i : ℕ) :
    (openCohomology k Q.left.toOpens i).obj P ⊞ (openCohomology k Q.right.toOpens i).obj P ≅
      (moduleDual k).obj (op ((intervalSingularHomology k i f.hom).obj Q.left ⊞
        (intervalSingularHomology k i f.hom).obj Q.right)) := by
  let D := moduleDual k
  have := preservesBinaryBiproducts_of_preservesBiproducts D
  exact biprod.mapIso (intervalSectionsDualIso k hp hB f Q.left i)
    (intervalSectionsDualIso k hp hB f Q.right i) ≪≫ (D.mapBiprod _ _).symm ≪≫
      D.mapIso (biprod.opIso _ _).symm

private theorem pieces_inv (i : ℕ) :
    (intervalSectionsDualBiprodIso k Q hp hB f i).inv =
      biprod.lift
        ((moduleDual k).map biprod.inl.op ≫ (intervalSectionsDualIso k hp hB f Q.left i).inv)
        ((moduleDual k).map biprod.inr.op ≫ (intervalSectionsDualIso k hp hB f Q.right i).inv) := by
  let D := moduleDual k
  apply biprod.hom_ext <;>
    simp only [intervalSectionsDualBiprodIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
      biprod.mapIso_inv, Category.assoc, biprod.map_fst, biprod.map_snd, Functor.mapBiprod_hom,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.lift_fst, biprod.lift_snd]
  · exact (D.map_comp_assoc _ _ _).symm.trans
      (congrArg (fun g => D.map g ≫ _) (biprod.opIso_hom_fst _ _))
  · exact (D.map_comp_assoc _ _ _).symm.trans
      (congrArg (fun g => D.map g ≫ _) (biprod.opIso_hom_snd _ _))

/-- The restriction pair is the transpose of the sum of the two homology inclusions. -/
@[reassoc]
theorem intervalSectionsDualIso_pair (i : ℕ) :
    intervalSectionsMVPair k Q P i ≫ (intervalSectionsDualBiprodIso k Q hp hB f i).hom =
      (intervalSectionsDualIso k hp hB f Q.ne i).hom ≫
        (moduleDual k).map (intervalMVSumMap f.hom Q k i).op := by
  let D := moduleDual k
  let H := intervalSingularHomology k i f.hom
  let g := intervalMVSumMap f.hom Q k i
  have l : biprod.inl ≫ g = H.map (homOfLE Q.left_le_ne) := biprod.inl_desc _ _
  have r : biprod.inr ≫ g = H.map (homOfLE Q.right_le_ne) := biprod.inr_desc _ _
  have hl : D.map g.op ≫ D.map biprod.inl.op = D.map (H.map (homOfLE Q.left_le_ne)).op :=
    (D.map_comp _ _).symm.trans (D.congr_map (congrArg Quiver.Hom.op l))
  have hr : D.map g.op ≫ D.map biprod.inr.op = D.map (H.map (homOfLE Q.right_le_ne)).op :=
    (D.map_comp _ _).symm.trans (D.congr_map (congrArg Quiver.Hom.op r))
  apply (cancel_mono (intervalSectionsDualBiprodIso k Q hp hB f i).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, pieces_inv]
  apply biprod.hom_ext
  · simp only [Category.assoc, intervalSectionsMVPair, biprod.lift_fst]
    change _ = (intervalSectionsDualIso k hp hB f Q.ne i).hom ≫
      D.map g.op ≫ D.map biprod.inl.op ≫ (intervalSectionsDualIso k hp hB f Q.left i).inv
    rw [← Category.assoc (D.map g.op) (D.map biprod.inl.op), hl]
    simpa only [Category.assoc] using (Iso.eq_comp_inv _).2
      (intervalSectionsDualIso_restrict k hp hB f (homOfLE Q.left_le_ne) i)
  · simp only [Category.assoc, intervalSectionsMVPair, biprod.lift_snd]
    change _ = (intervalSectionsDualIso k hp hB f Q.ne i).hom ≫
      D.map g.op ≫ D.map biprod.inr.op ≫ (intervalSectionsDualIso k hp hB f Q.right i).inv
    rw [← Category.assoc (D.map g.op) (D.map biprod.inr.op), hr]
    simpa only [Category.assoc] using (Iso.eq_comp_inv _).2
      (intervalSectionsDualIso_restrict k hp hB f (homOfLE Q.right_le_ne) i)

/-- The left-minus-right restriction is the transpose of the signed overlap inclusion. -/
@[reassoc]
theorem intervalSectionsDualIso_difference (i : ℕ) :
    intervalSectionsMVDifference k Q P i ≫ (intervalSectionsDualIso k hp hB f Q.sw i).hom =
      (intervalSectionsDualBiprodIso k Q hp hB f i).hom ≫
        (moduleDual k).map (intervalMVInterMap f.hom Q k i).op := by
  apply (cancel_epi (intervalSectionsDualBiprodIso k Q hp hB f i).inv).1
  have l := intervalSectionsDualIso_restrict k hp hB f (homOfLE Q.sw_le_left) i
  have r := intervalSectionsDualIso_restrict k hp hB f (homOfLE Q.sw_le_right) i
  rw [Iso.inv_hom_id_assoc, pieces_inv, intervalSectionsMVDifference, ← Category.assoc,
    biprod.lift_desc]
  simp only [Preadditive.comp_neg, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
    l, r, Iso.inv_hom_id_assoc]
  let D := moduleDual k
  let H := intervalSingularHomology k i f.hom
  let l' := H.map (homOfLE Q.sw_le_left)
  let r' := H.map (homOfLE Q.sw_le_right)
  change D.map biprod.inl.op ≫ D.map l'.op + -(D.map biprod.inr.op ≫ D.map r'.op) =
    D.map (biprod.lift l' (-r')).op
  rw [biprod.lift_eq, op_add, D.map_add, op_comp, op_comp, op_neg, D.map_comp, D.map_comp,
    D.map_neg, Preadditive.comp_neg]

include hp hB in
/-- Pullback along an inclusion of interval squares commutes with the cohomological
boundary under evaluation on the singular homology system. -/
@[reassoc]
theorem intervalSectionsMVδ_restrict {Q' : IntervalMVSquare} (h : IntervalMVSquare.Hom Q Q')
    (i : ℕ) :
    openCohomologyRestr k (OpenInterval.toOpensFunctor.map (homOfLE h.sw)).le P i ≫
        intervalSectionsMVδ k Q P i =
      intervalSectionsMVδ k Q' P i ≫
        openCohomologyRestr k (OpenInterval.toOpensFunctor.map (homOfLE h.ne)).le P
          (i + 1 : ℕ) := by
  apply (cancel_mono (intervalSectionsDualIso k hp hB f Q.ne (i + 1)).hom).1
  have hs := intervalSectionsDualIso_restrict k hp hB f (homOfLE h.sw) i
  have hn := intervalSectionsDualIso_restrict k hp hB f (homOfLE h.ne) (i + 1)
  let D := moduleDual k
  rw [Category.assoc, intervalSectionsDualIso_boundary, reassoc_of% hs, Category.assoc,
    hn, intervalSectionsDualIso_boundary_assoc]
  congr 1
  exact ((D.map_comp _ _).symm.trans (D.congr_map
    (congrArg Quiver.Hom.op (intervalMVδ_naturality k i f.hom h)))).trans (D.map_comp _ _)

end Interval

section Realization

open TDA.Simplicial TDA.Sheaf.BandConvolution

variable {J : Type} [Fintype J] (K : PreAbstractSimplicialComplex J) (a : J → ℝ)
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
      [HasDerivedCategory (ModuleCat.{0} k)]

local notation "f" => realizationHeight K a
set_option quotPrecheck false in
local notation "P" => (pushforwardPlus k f).obj (constantCoefficients k (TopCat.of (Realization K)))

/-- For a finite realization height, the ordered sheaf boundary pairs with the
singular interval boundary with positive sign in each degree. -/
theorem heightIntervalDualIso_boundary_apply (Q : IntervalMVSquare) (i : ℕ)
    (ξ : (openCohomology k Q.sw.toOpens i).obj P)
    (z : (intervalSingularHomology k (i + 1) (realizationHeight K a).hom).obj Q.ne) :
    (heightIntervalDualIso k K a Q.ne (i + 1)).hom (intervalSectionsMVδ k Q P i ξ) z =
      (heightIntervalDualIso k K a Q.sw i).hom ξ
        (intervalMVδ (realizationHeight K a).hom Q k i z) :=
  intervalSectionsDualIso_boundary_apply k Q
    (fun W => paracompactSpace_subtype_of_pseudoMetrizable (Y := Realization K) W)
    (Realization.isBasis_contractibleOpens K) f i ξ z

end Realization

end TDA.Sheaf.SingularCochains
