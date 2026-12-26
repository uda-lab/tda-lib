import TDA.Sheaf.ClosedEmbedding
import TDA.Sheaf.IntervalFibration
import Mathlib.Topology.Separation.Regular

/-!
# Sections over compact subspaces

Sections of the inverse image to a compact subspace of a regular space are the filtered colimit
of sections over its open neighbourhoods. The construction also applies when the subspace
topology is induced by a continuous map from the ambient space to a regular space. This form
allows the ambient space to be a pullback along a map from an arbitrary topological space.
-/

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace

namespace TDA.Sheaf

variable {k : Type} [Ring k] {K X A : TopCat.{0}}

section Representatives

variable (i : K ⟶ X) (G : TopologicalSheaf (ModuleCat.{0} k) X)

set_option quotPrecheck false in
local notation "P" => (TopologicalSheaf.pullback (ModuleCat.{0} k) i).obj G

/-- A global section on an inverse image is represented near a given point by a section on the
ambient space, restricted to an open of the source. -/
private theorem localRepresentative (t : (P).presheaf.obj (op ⊤)) (x : K) :
    ∃ (U : Opens X) (s : G.presheaf.obj (op U)) (N : Opens K) (_ : x ∈ N)
      (hN : N ≤ (Opens.map i).obj U),
      (pullbackUnitRes k i G hN).hom s = (P).presheaf.map (homOfLE le_top).op t := by
  let e := stalkPullbackSheafIso k i G x
  obtain ⟨U, hxU, s, hs⟩ := G.presheaf.exists_germ_eq
    (e.inv ((P).presheaf.germ ⊤ x trivial t))
  have hxU' : x ∈ (Opens.map i).obj U := hxU
  have he : (P).presheaf.germ ((Opens.map i).obj U) x hxU'
      ((pullbackUnitRes k i G (le_refl _)).hom s) =
      (P).presheaf.germ ⊤ x trivial t :=
    (germ_pullbackUnitRes k i G.toMathlib (le_refl ((Opens.map i).obj U)) s x hxU').trans
      ((congrArg (fun z => e.hom z) hs).trans (Iso.inv_hom_id_apply e _))
  obtain ⟨N, hxN, a, b, hab⟩ := (P).presheaf.germ_eq (V := ⊤) x hxU' trivial _ _ he
  refine ⟨U, s, N, hxN, leOfHom a, ?_⟩
  have hr : pullbackUnitRes k i G (le_refl ((Opens.map i).obj U)) ≫ (P).presheaf.map a.op =
      pullbackUnitRes k i G (leOfHom a) := by
    rw [show a = homOfLE (leOfHom a) from Subsingleton.elim _ _]
    have hmap := pullbackUnitRes_map k i G.toMathlib (le_refl ((Opens.map i).obj U))
      (leOfHom a) (leOfHom a) (le_refl U)
    simp at hmap
    exact hmap
  exact (ConcreteCategory.congr_hom hr s).symm.trans hab

/-- If two ambient sections represent a section on the preimages of their domains, they agree
on an open of their intersection containing the preimage of that intersection. -/
private theorem exists_agreement {U V : Opens X} (s : G.presheaf.obj (op U))
    (t : G.presheaf.obj (op V)) (a : (P).presheaf.obj (op ⊤))
    (hs : (pullbackUnitRes k i G (le_refl ((Opens.map i).obj U))).hom s =
      (P).presheaf.map (homOfLE le_top).op a)
    (ht : (pullbackUnitRes k i G (le_refl ((Opens.map i).obj V))).hom t =
      (P).presheaf.map (homOfLE le_top).op a) :
    ∃ (W : Opens X) (hW : W ≤ U ⊓ V), (Opens.map i).obj (U ⊓ V) ≤ (Opens.map i).obj W ∧
      G.presheaf.map (homOfLE (hW.trans inf_le_left)).op s =
        G.presheaf.map (homOfLE (hW.trans inf_le_right)).op t := by
  let B := U ⊓ V
  let s' := G.presheaf.map (homOfLE (inf_le_left : B ≤ U)).op s
  let t' := G.presheaf.map (homOfLE (inf_le_right : B ≤ V)).op t
  have restrict {D : Opens X} (h : B ≤ D) (b : G.presheaf.obj (op D))
      (hb : (pullbackUnitRes k i G (le_refl ((Opens.map i).obj D))).hom b =
        (P).presheaf.map (homOfLE le_top).op a) :
      (pullbackUnitRes k i G (le_refl ((Opens.map i).obj B))).hom
        (G.presheaf.map (homOfLE h).op b) = (P).presheaf.map (homOfLE le_top).op a := by
    rw [← ConcreteCategory.comp_apply, ← pullbackUnitRes_map k i G (le_refl _)
      (le_refl ((Opens.map i).obj B)) ((Opens.map i).monotone h) h, ConcreteCategory.comp_apply]
    change (P).presheaf.map _ ((pullbackUnitRes k i G (le_refl _)).hom b) = _
    rw [hb, presheaf_map_map_apply]
  have hz : (pullbackUnitRes k i G (le_refl ((Opens.map i).obj B))).hom (s' - t') = 0 := by
    rw [map_sub, restrict inf_le_left s hs, restrict inf_le_right t ht]
    exact sub_self _
  obtain ⟨W, hW, hpre, he⟩ := exists_le_eq_zero_of_pullback_eq_zero i G (s' - t') le_rfl hz
  refine ⟨W, hW, hpre, ?_⟩
  simpa [s', t', map_sub, presheaf_map_map_apply, sub_eq_zero] using he

/-- A section of the inverse image to a compact space extends to a neighbourhood of its image
if a continuous map from the ambient space to a regular space induces the source topology. -/
theorem exists_pullbackUnitRes_eq_of_compactSpace [CompactSpace K] [RegularSpace A]
    (r : X ⟶ A) (hi : Topology.IsInducing (i ≫ r))
    (t : (P).presheaf.obj (op ⊤)) :
    ∃ (W : Opens X) (hW : ⊤ ≤ (Opens.map i).obj W) (s : G.presheaf.obj (op W)),
      (pullbackUnitRes k i G hW).hom s = t := by
  classical
  have localData (x : K) : ∃ (U : Opens X) (s : G.presheaf.obj (op U)) (C : Set A),
      IsClosed C ∧ r (i x) ∈ interior C ∧
      (pullbackUnitRes k i G (le_refl ((Opens.map i).obj U))).hom s =
        (P).presheaf.map (homOfLE le_top).op t ∧
      ∀ y : K, r (i y) ∈ C → i y ∈ U := by
    obtain ⟨U₀, s₀, N, hxN, hN, hs₀⟩ := localRepresentative i G t x
    obtain ⟨D, hD, hDN⟩ := hi.isOpen_iff.mp N.isOpen
    have hxD : r (i x) ∈ D := by
      change x ∈ (i ≫ r) ⁻¹' D
      rwa [hDN]
    obtain ⟨C, hxC, hC, hCD⟩ := exists_mem_nhds_isClosed_subset (hD.mem_nhds hxD)
    let U := U₀ ⊓ (Opens.map r).obj ⟨D, hD⟩
    have hU₀ : U ≤ U₀ := inf_le_left
    have hUN : (Opens.map i).obj U ≤ N := by
      intro y hy
      change y ∈ (N : Set K)
      rw [← hDN]
      exact hy.2
    refine ⟨U, G.presheaf.map (homOfLE hU₀).op s₀, C, hC,
      mem_interior_iff_mem_nhds.mpr hxC, ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply,
        ← pullbackUnitRes_map k i G hN (le_refl ((Opens.map i).obj U)) hUN hU₀,
        ConcreteCategory.comp_apply]
      change (P).presheaf.map _ ((pullbackUnitRes k i G hN).hom s₀) = _
      rw [hs₀, presheaf_map_map_apply]
    · intro y hy
      have hyD := hCD hy
      have hyN : y ∈ N := by
        change y ∈ (N : Set K)
        rw [← hDN]
        exact hyD
      exact ⟨hN hyN, hyD⟩
  choose U s C hC hxC hs hCU using localData
  obtain ⟨indices, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (i ≫ r) ⁻¹' interior (C x))
    (fun _ => (i ≫ r).hom.continuous.isOpen_preimage _ isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, hxC x⟩)
  let I := {x // x ∈ indices}
  have pair (a b : I) := exists_agreement i G (s a.1) (s b.1) t (hs a.1) (hs b.1)
  choose E hE hpre he using pair
  let bad (a b : I) : Set X := r ⁻¹' (C a.1 ∩ C b.1) \ (E a b : Set X)
  have hbad (a b : I) : IsClosed (bad a b) :=
    (((hC a.1).inter (hC b.1)).preimage r.hom.continuous).inter
      (E a b).isOpen.isClosed_compl
  let O : Opens X := ⟨(⋃ a : I, ⋃ b : I, bad a b)ᶜ,
    (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite (hbad a)).isOpen_compl⟩
  have hxO (x : K) : i x ∈ O := by
    change i x ∉ ⋃ a : I, ⋃ b : I, bad a b
    intro hx
    obtain ⟨a, hx⟩ := mem_iUnion.mp hx
    obtain ⟨b, hx⟩ := mem_iUnion.mp hx
    exact hx.2 (hpre a b ⟨hCU a.1 x hx.1.1, hCU b.1 x hx.1.2⟩)
  let V (a : I) : Opens X :=
    (U a.1 ⊓ (Opens.map r).obj ⟨interior (C a.1), isOpen_interior⟩) ⊓ O
  have hVU (a : I) : V a ≤ U a.1 := inf_le_left.trans inf_le_left
  have hVE (a b : I) : V a ⊓ V b ≤ E a b := by
    intro z hz
    by_contra hn
    exact hz.1.2 (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b,
      ⟨⟨interior_subset hz.1.1.2, interior_subset hz.2.1.2⟩, hn⟩⟩⟩)
  let v (a : I) := G.presheaf.map (homOfLE (hVU a)).op (s a.1)
  obtain ⟨q, hq, -⟩ := G.existsUnique_gluing V v (fun a b => by
    change G.presheaf.map (homOfLE (inf_le_left : V a ⊓ V b ≤ V a)).op (v a) =
      G.presheaf.map (homOfLE (inf_le_right : V a ⊓ V b ≤ V b)).op (v b)
    dsimp [v]
    rw [presheaf_map_map_apply, presheaf_map_map_apply, ← presheaf_map_map_apply _ (hVE a b)
      ((hE a b).trans inf_le_left), ← presheaf_map_map_apply _ (hVE a b)
      ((hE a b).trans inf_le_right), he])
  have hxV (x : K) : ∃ a : I, i x ∈ V a := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨haI, hax⟩ := mem_iUnion.mp ha
    exact ⟨⟨a, haI⟩, ⟨⟨hCU a x (interior_subset hax), hax⟩, hxO x⟩⟩
  have hW : (⊤ : Opens K) ≤ (Opens.map i).obj (iSup V) := fun x _ =>
    Opens.mem_iSup.mpr (hxV x)
  refine ⟨iSup V, hW, q, TopCat.Presheaf.section_ext (P) _ _ _ fun x hx => ?_⟩
  obtain ⟨a, hxa⟩ := hxV x
  have hres : G.presheaf.map (homOfLE (le_iSup V a)).op q = v a := hq a
  have hxa' : x ∈ (Opens.map i).obj (V a) := hxa
  have hq' : (pullbackUnitRes k i G (le_refl ((Opens.map i).obj (V a)))).hom (v a) =
      (P).presheaf.map (homOfLE le_top).op t := by
    dsimp [v]
    rw [← ConcreteCategory.comp_apply, ← pullbackUnitRes_map k i G (le_refl _)
      (le_refl ((Opens.map i).obj (V a))) ((Opens.map i).monotone (hVU a)) (hVU a),
      ConcreteCategory.comp_apply]
    change (P).presheaf.map _ ((pullbackUnitRes k i G (le_refl _)).hom (s a.1)) = _
    rw [hs, presheaf_map_map_apply]
  let e := stalkPullbackSheafIso k i G.toMathlib x
  have hg := (G.presheaf.germ_res_apply (homOfLE (le_iSup V a)) (i x) hxa q).symm.trans
    (congrArg (fun z => G.presheaf.germ (V a) (i x) hxa z) hres)
  have hη := germ_pullbackUnitRes k i G.toMathlib (le_refl ((Opens.map i).obj (V a)))
    (v a) x hxa'
  have hqg := congrArg (fun z => (P).presheaf.germ ((Opens.map i).obj (V a)) x hxa' z) hq'
  exact (germ_pullbackUnitRes k i G.toMathlib hW q x hx).trans
    ((congrArg (fun z => e.hom z) hg).trans
      (hη.symm.trans (hqg.trans ((P).presheaf.germ_res_apply (homOfLE le_top) x hxa' t))))

end Representatives

/-- Open neighbourhoods of the image of a continuous map, ordered by inclusion. -/
abbrev OpenNhdsOfImage (i : K ⟶ X) := { U : Opens X // ⊤ ≤ (Opens.map i).obj U }

instance (i : K ⟶ X) : SemilatticeInf (OpenNhdsOfImage i) where
  inf U V := ⟨U.1 ⊓ V.1, fun _ hx => ⟨U.2 hx, V.2 hx⟩⟩
  inf_le_left _ _ := inf_le_left (α := Opens X)
  inf_le_right _ _ := inf_le_right (α := Opens X)
  le_inf _ _ _ := le_inf (α := Opens X)

instance (i : K ⟶ X) : Nonempty (OpenNhdsOfImage i) := ⟨⟨⊤, le_rfl⟩⟩

/-- The diagram of sections on open neighbourhoods of the image of `i`, with transition maps
given by restriction. -/
def openNhdsSections (i : K ⟶ X) (G : TopologicalSheaf (ModuleCat.{0} k) X) :
    (OpenNhdsOfImage i)ᵒᵖ ⥤ ModuleCat.{0} k :=
  ((Subtype.mono_coe _).functor : OpenNhdsOfImage i ⥤ Opens X).op ⋙ G.presheaf

/-- The canonical cocone from neighbourhood sections to global sections of the inverse image
along `i`. Its legs are the maps `pullbackUnitRes`. -/
def compactSectionsCocone (i : K ⟶ X) (G : TopologicalSheaf (ModuleCat.{0} k) X) :
    Cocone (openNhdsSections i G) where
  pt := ((TopologicalSheaf.pullback (ModuleCat.{0} k) i).obj G).presheaf.obj (op ⊤)
  ι.app U := pullbackUnitRes k i G U.unop.2
  ι.naturality U V f := by
    change G.presheaf.map (homOfLE (leOfHom f.unop : V.unop.1 ≤ U.unop.1)).op ≫
      pullbackUnitRes k i G V.unop.2 = pullbackUnitRes k i G U.unop.2 ≫ 𝟙 _
    rw [Category.comp_id]
    simpa using (pullbackUnitRes_map k i G U.unop.2 V.unop.2 le_rfl
      (leOfHom f.unop : V.unop.1 ≤ U.unop.1)).symm

/-- The canonical cocone of neighbourhood sections is colimiting for a compact source
when its topology is induced by a continuous map from the ambient space to a regular space. -/
def isColimit_compactSectionsCocone [CompactSpace K] [RegularSpace A] (i : K ⟶ X)
    (r : X ⟶ A) (hi : Topology.IsInducing (i ≫ r)) (G : TopologicalSheaf (ModuleCat.{0} k) X) :
    IsColimit (compactSectionsCocone i G) := by
  let D := openNhdsSections i G
  let c := compactSectionsCocone i G
  have lift (x : ↑(colimit D)) : ∃ (U : (OpenNhdsOfImage i)ᵒᵖ) (s : ↑(D.obj U)),
      colimit.ι D U s = x :=
    Types.jointly_surjective _ (isColimitOfPreserves (forget (ModuleCat.{0} k))
      (colimit.isColimit D)) x
  have hfac (U : (OpenNhdsOfImage i)ᵒᵖ) (s : D.obj U) :
      colimit.desc D c (colimit.ι D U s) = (pullbackUnitRes k i G U.unop.2).hom s := by
    rw [← ConcreteCategory.comp_apply, colimit.ι_desc]
    rfl
  haveI : IsIso ((colimit.isColimit D).desc c) := by
    change IsIso (colimit.desc D c)
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨U, s, rfl⟩ := lift x
      rw [hfac] at hx
      obtain ⟨W, hW, hpre, hzero⟩ :=
        exists_le_eq_zero_of_pullback_eq_zero i G s U.unop.2 hx
      let V : OpenNhdsOfImage i := ⟨W, hpre⟩
      let f : U ⟶ op V := (homOfLE hW : V ⟶ U.unop).op
      have he := colimit.w D f
      have hzero' : D.map f s = 0 := hzero
      rw [← he, ConcreteCategory.comp_apply, hzero', map_zero]
    · intro t
      obtain ⟨W, hW, s, hs⟩ := exists_pullbackUnitRes_eq_of_compactSpace i G r hi t
      let U : OpenNhdsOfImage i := ⟨W, hW⟩
      exact ⟨colimit.ι D (op U) s, (hfac (op U) s).trans hs⟩
  change IsColimit c
  exact (colimit.isColimit D).ofPointIso

/-- For a compact subset of a regular space, the canonical map from neighbourhood sections
exhibits the sections of the inverse image to the subset as their filtered colimit. -/
def isColimit_compactSubsetSectionsCocone [RegularSpace X] (C : Set X) (hC : IsCompact C)
    (G : TopologicalSheaf (ModuleCat.{0} k) X) :
    IsColimit (compactSectionsCocone (subspaceInclusion C) G) := by
  letI := isCompact_iff_compactSpace.mp hC
  exact isColimit_compactSectionsCocone _ (𝟙 X) Topology.IsInducing.subtypeVal G

/-- For a closed map and a compact fibre, the underived point base-change mate is invertible
when the topology on the fibre is induced by a map into a regular space. The map `i`
parametrises the fibre, and `r` supplies the regular space used to shrink neighbourhoods. -/
theorem isIso_baseChangeSheaf_app_of_compactFibre [CompactSpace K] [RegularSpace A]
    {Y : TopCat.{0}} {f : X ⟶ Y} (hf : IsClosedMap f) (y : Y) (i : K ⟶ X)
    (r : X ⟶ A) (hi : Topology.IsInducing (i ≫ r)) (hrange : Set.range i = f ⁻¹' {y})
    (w : i ≫ f = toPt K ≫ ptOf y) (G : TopologicalSheaf (ModuleCat.{0} k) X) :
    IsIso ((baseChangeSheaf k w).app G) := by
  let M := (TopologicalSheaf.pushforward (ModuleCat.{0} k) f).obj G
  have hfib {U : Opens Y} (hyU : y ∈ U) : ⊤ ≤ (Opens.map i).obj ((Opens.map f).obj U) :=
    fun x _ => by
      have hx : i x ∈ f ⁻¹' {y} := hrange ▸ Set.mem_range_self x
      change f (i x) = y at hx
      change f (i x) ∈ U
      rwa [hx]
  have cofinal (W : Opens X) (hW : ⊤ ≤ (Opens.map i).obj W) :
      ∃ U : Opens Y, y ∈ U ∧ (Opens.map f).obj U ≤ W := by
    refine exists_preimage_le_of_isClosedMap hf y W fun z hz => ?_
    have hz' : z ∈ Set.range i := hrange.symm ▸ (show z ∈ f ⁻¹' {y} from hz)
    obtain ⟨x, rfl⟩ := hz'
    exact hW (show x ∈ (⊤ : Opens K) from trivial)
  apply isIso_of_bijective_app_top
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨U, hU, s, rfl⟩ := exists_unit_eq_of_pt (ptOf y) M a
    have hyU : y ∈ U := hU (show (PUnit.unit : pt) ∈ (⊤ : Opens pt) from trivial)
    have ha' := (baseChangeSheaf_app_hom_app_top k w G hU (hfib hyU) s).symm.trans ha
    obtain ⟨O, hO, hNO, hOs⟩ := exists_le_eq_zero_of_pullback_eq_zero i G s (hfib hyU) ha'
    obtain ⟨U', hyU', hU'O⟩ := cofinal O hNO
    have hle : (Opens.map f).obj (U ⊓ U') ≤ O := fun _ hz => hU'O hz.2
    have hs0 : M.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op s = 0 :=
      (presheaf_map_map_apply G.presheaf hle hO s).symm.trans ((congrArg _ hOs).trans (map_zero _))
    have hU'' : ⊤ ≤ (Opens.map (ptOf y)).obj (U ⊓ U') := fun _ _ => ⟨hyU, hyU'⟩
    have e := pullbackUnitRes_map k (ptOf y) M hU hU'' le_rfl inf_le_left
    change (pullbackUnitRes k (ptOf y) M hU).hom s = 0
    have eq := congrArg (fun q => ModuleCat.Hom.hom q s) e
    simpa [hs0] using eq
  · intro t
    obtain ⟨W, hW, s, hs⟩ := exists_pullbackUnitRes_eq_of_compactSpace i G r hi t
    obtain ⟨U, hyU, hUW⟩ := cofinal W hW
    have hU : ⊤ ≤ (Opens.map (ptOf y)).obj U := fun _ _ => hyU
    let v := G.presheaf.map (homOfLE hUW).op s
    refine ⟨(pullbackUnitRes k (ptOf y) M hU).hom v, ?_⟩
    refine (baseChangeSheaf_app_hom_app_top k w G hU (hfib hyU) v).trans ?_
    change (pullbackUnitRes k i G (hfib hyU)).hom v = t
    have e := pullbackUnitRes_map k i G hW (hfib hyU) le_rfl hUW
    have eq := congrArg (fun q => ModuleCat.Hom.hom q s) e
    simpa [v, hs] using eq.symm

end TDA.Sheaf
