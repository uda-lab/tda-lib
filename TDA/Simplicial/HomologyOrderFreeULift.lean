import TDA.Simplicial.HomologyOrderFree
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Order.ULift

set_option autoImplicit false

/-!
# Order-free homology under a vertex universe lift

The complex obtained by applying `ULift.up` to every vertex has the same homology, after
the canonical carrier lift in `ModuleCat`. The comparison is natural for inclusions.
-/

universe u v r

namespace TDA.Simplicial

open CategoryTheory

noncomputable section

/-- A functor preserving homology commutes with homology of chain complexes. -/
noncomputable def homologyFunctorMapIso
    {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D]
    [CategoryWithHomology C] [CategoryWithHomology D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (c : ComplexShape ℕ) (n : ℕ) :
    HomologicalComplex.homologyFunctor C c n ⋙ F ≅
      F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c n := by
  refine NatIso.ofComponents (fun X => ((X.sc n).mapHomologyIso F).symm) ?_
  intro X Y f
  let φ := (HomologicalComplex.shortComplexFunctor C c n).map f
  change F.map (ShortComplex.homologyMap φ) ≫ ((Y.sc n).mapHomologyIso F).inv =
    ((X.sc n).mapHomologyIso F).inv ≫
      ShortComplex.homologyMap (F.mapShortComplex.map φ)
  exact ShortComplex.mapHomologyIso_inv_naturality (F := F) (φ := φ)

local instance {V : Type u} : DecidableEq (ULift.{r} V) := Classical.decEq _

def simplicialComplexULift {V : Type u} (K : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (ULift.{r} V) :=
  PreAbstractSimplicialComplex.map K (ULift.up : V → ULift.{r} V)

theorem simplicialComplexULift_mono {V : Type u} {K L : PreAbstractSimplicialComplex V}
    (h : K ≤ L) : simplicialComplexULift K ≤ simplicialComplexULift L := by
  intro s hs
  change ∃ t ∈ K.faces, t.image ULift.up = s at hs
  rcases hs with ⟨t, ht, rfl⟩
  exact ⟨t, h ht, rfl⟩

private theorem uliftUp_injective {V : Type u} :
    Function.Injective (ULift.up : V → ULift.{r} V) := by
  intro x y h
  exact congrArg ULift.down h

private def faceULiftMap {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    Face K n → Face (simplicialComplexULift.{u, r} K) n := fun s =>
  ⟨s.1.image (ULift.up : V → ULift.{r} V), (by
      change s.1.image (ULift.up : V → ULift.{r} V) ∈
        K.faces.image (fun t => t.image (ULift.up : V → ULift.{r} V))
      exact ⟨s.1, s.2.1, rfl⟩), by
    rw [Finset.card_image_of_injective _ uliftUp_injective]
    exact s.2.2⟩

private theorem faceULiftMap_injective {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    Function.Injective (faceULiftMap K n) := by
  intro s t h
  apply Subtype.ext
  exact (Finset.image_injective uliftUp_injective) (congrArg Subtype.val h)

private theorem faceULiftMap_surjective {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    Function.Surjective (faceULiftMap K n) := by
  intro t
  have hmem := t.property.1
  change ∃ s ∈ K.faces, s.image ULift.up = t.1 at hmem
  rcases hmem with ⟨s, hs, hst⟩
  have hcard : s.card = n + 1 := by
    calc
      s.card = (s.image ULift.up).card :=
        (Finset.card_image_of_injective _ uliftUp_injective).symm
      _ = n + 1 := by rw [hst]; exact t.property.2
  refine ⟨⟨s, hs, hcard⟩, ?_⟩
  apply Subtype.ext
  exact hst

private def faceULiftEquiv {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    Face K n ≃ Face (simplicialComplexULift.{u, r} K) n :=
  Equiv.ofBijective (faceULiftMap K n)
    ⟨faceULiftMap_injective K n, faceULiftMap_surjective K n⟩

private def uliftUpOrderEmbedding {V : Type u} [LinearOrder V] :
    V ↪o ULift.{r} V where
  toFun := ULift.up
  inj' := uliftUp_injective
  map_rel_iff' := by intro a b; rfl

private theorem orderEmb_image_ulift {V : Type u} [LinearOrder V]
    (s : Finset V) {m : ℕ} (hs : s.card = m) :
    (s.image (ULift.up : V → ULift.{r} V)).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ uliftUp_injective, hs]) =
      (s.orderEmbOfFin hs).comp uliftUpOrderEmbedding := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_image.mpr
    ⟨s.orderEmbOfFin hs i, Finset.orderEmbOfFin_mem _ _ _, rfl⟩

private theorem faceULiftMap_val {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) (s : Face K n) :
    (faceULiftMap.{u, r} K n s).1 = s.1.image (ULift.up : V → ULift.{r} V) := rfl

private theorem deletedFace_val {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ)
    (s : Face K (n + 1)) (i : Fin (n + 2)) :
    (deletedFace K n s i).1 = s.1.erase (s.1.orderEmbOfFin s.2.2 i) := rfl

private theorem faceULiftMap_deletedFace {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ)
    (s : Face K (n + 1)) (i : Fin (n + 2)) :
    faceULiftMap.{u, r} K n (deletedFace K n s i) =
      deletedFace (simplicialComplexULift.{u, r} K) n
        (faceULiftMap.{u, r} K (n + 1) s) i := by
  apply Subtype.ext
  simp only [faceULiftMap_val, deletedFace_val]
  rw [Finset.image_erase uliftUp_injective]
  have hpoint :
      (s.1.image (ULift.up : V → ULift.{r} V)).orderEmbOfFin
          (by rw [Finset.card_image_of_injective _ uliftUp_injective, s.2.2]) i =
        ULift.up (s.1.orderEmbOfFin s.2.2 i) :=
    congrArg (fun f : Fin (n + 2) ↪o ULift.{r} V => f i)
      (orderEmb_image_ulift (s := s.1) (hs := s.2.2))
  apply Finset.ext
  intro x
  simp only [Finset.mem_erase, Finset.mem_image]
  rw [hpoint]

private noncomputable def chainULiftEquiv {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    Chain K k n ≃ₗ[k] Chain (simplicialComplexULift.{u, r} K) k n :=
  Finsupp.domLCongr (faceULiftEquiv K n)

private theorem chainULiftEquiv_single {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ)
    (s : Face K n) (a : k) :
    (chainULiftEquiv K k n).toLinearMap (Finsupp.single s a) =
      Finsupp.single (faceULiftMap K n s) a := by
  change Finsupp.domLCongr (faceULiftEquiv K n) (Finsupp.single s a) = _
  rw [Finsupp.domLCongr_single]
  rfl

private theorem chainULiftEquiv_boundary {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    (chainULiftEquiv K k n).toLinearMap.comp (boundary K k n) =
      (boundary (simplicialComplexULift.{u, r} K) k n).comp
        (chainULiftEquiv K k (n + 1)).toLinearMap := by
  apply Finsupp.lhom_ext
  intro s a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_single]
  rw [map_smul, map_sum]
  simp_rw [chainULiftEquiv_single]
  rw [boundary_single]
  apply congrArg (fun z => a • z)
  apply Finset.sum_congr rfl
  intro i hi
  rw [faceULiftMap_deletedFace]

private noncomputable def chainULiftMappedComponentIso {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    ModuleCat.of k (ULift.{r} (Chain K k n)) ≅
      ModuleCat.of k (Chain (simplicialComplexULift.{u, r} K) k n) := by
  let e : ULift.{r} (Chain K k n) ≃ₗ[k]
      Chain (simplicialComplexULift.{u, r} K) k n :=
    (ULift.moduleEquiv.{v, max u v, r} (R := k) (M := Chain K k n)).trans
      (chainULiftEquiv.{u, v, r} K k n)
  exact {
    hom := ModuleCat.ofHom e.toLinearMap
    inv := ModuleCat.ofHom e.symm.toLinearMap
    hom_inv_id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact e.symm_apply_apply c
    inv_hom_id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact e.apply_symm_apply c
  }

/-- The carrier lift of the ordered chain complex is isomorphic to the chain complex
on the lifted vertices with their inherited order. -/
noncomputable def chainULiftMappedComplexIso {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] :
    ((ModuleCat.uliftFunctor.{r, max u v} k).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (simplicialChainComplex K k) ≅
      simplicialChainComplex (simplicialComplexULift.{u, r} K) k :=
  HomologicalComplex.Hom.isoOfComponents (chainULiftMappedComponentIso K k) (by
    intro i j hij
    change j + 1 = i at hij
    subst i
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp,
      Functor.mapHomologicalComplex_obj_d,
      simplicialChainComplex_d, simplicialChainComplex_d]
    apply LinearMap.ext
    intro c
    change boundary (simplicialComplexULift.{u, r} K) k j
        ((chainULiftEquiv.{u, v, r} K k (j + 1)) c.down) =
      (chainULiftEquiv.{u, v, r} K k j) (boundary K k j c.down)
    exact congrArg (fun f => f c.down)
      (chainULiftEquiv_boundary.{u, v, r} K k j).symm)

/-- The chain lift sends each face generator to the generator of its vertex image. -/
theorem chainULiftMappedComplexIso_hom_f_single
    {V : Type u} [LinearOrder V] (K : PreAbstractSimplicialComplex V)
    (k : Type v) [Ring k] (n : ℕ) (s : Face K n) :
    ∃ t : Face (simplicialComplexULift.{u, r} K) n,
      t.1 = s.1.image (ULift.up : V → ULift.{r} V) ∧
      ∀ a : k, ((chainULiftMappedComplexIso.{u, v, r} K k).hom.f n).hom
          (ULift.up (Finsupp.single s a)) = Finsupp.single t a := by
  refine ⟨faceULiftMap.{u, r} K n s, rfl, ?_⟩
  intro a
  exact chainULiftEquiv_single K k n s a

/-- The order-free homology of a vertex lift, with the source homology carrier lifted to the
same universe as the lifted vertices. -/
noncomputable def simplicialHomologyOrderFreeULiftIso {V : Type u}
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    (ModuleCat.uliftFunctor.{r, max u v} k).obj (simplicialHomologyOrderFree K k n) ≅
      simplicialHomologyOrderFree (simplicialComplexULift.{u, r} K) k n := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  exact
    (ModuleCat.uliftFunctor.{r, max u v} k).mapIso (simplicialHomologyOrderFreeIso K k n) ≪≫
      (homologyFunctorMapIso (ModuleCat.uliftFunctor.{r, max u v} k)
        (ComplexShape.down ℕ) n).app (simplicialChainComplex K k) ≪≫
      HomologicalComplex.homologyMapIso (chainULiftMappedComplexIso K k) n ≪≫
      (simplicialHomologyOrderFreeIso (simplicialComplexULift.{u, r} K) k n).symm

private theorem faceULiftMap_inclusion {V : Type u} [LinearOrder V]
    {K L : PreAbstractSimplicialComplex V} (h : K ≤ L) (n : ℕ) (s : Face K n) :
    faceULiftMap L n (faceIncl h n s) =
      faceIncl (simplicialComplexULift_mono h) n (faceULiftMap K n s) := by
  apply Subtype.ext
  rfl

private theorem chainULiftEquiv_natural {V : Type u} [LinearOrder V]
    {K L : PreAbstractSimplicialComplex V} (h : K ≤ L) (k : Type v) [Ring k] (n : ℕ) :
    (chainULiftEquiv.{u, v, r} L k n).toLinearMap.comp (chainIncl k h n) =
      (chainIncl k (simplicialComplexULift_mono h) n).comp
        (chainULiftEquiv.{u, v, r} K k n).toLinearMap := by
  apply Finsupp.lhom_ext
  intro s a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chainIncl_single,
    chainULiftEquiv_single, chainULiftEquiv_single, chainIncl_single,
    faceULiftMap_inclusion]

private theorem chainULiftMappedComplexIso_natural {V : Type u} [LinearOrder V]
    {K L : PreAbstractSimplicialComplex V} (h : K ≤ L) (k : Type v) [Ring k] :
    ((ModuleCat.uliftFunctor.{r, max u v} k).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (simplicialChainIncl k h) ≫ (chainULiftMappedComplexIso L k).hom =
      (chainULiftMappedComplexIso K k).hom ≫
        simplicialChainIncl k (simplicialComplexULift_mono h) := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.comp_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  apply LinearMap.ext
  intro c
  change (chainULiftEquiv.{u, v, r} L k i) (chainIncl k h i c.down) =
    chainIncl k (simplicialComplexULift_mono h) i
      ((chainULiftEquiv.{u, v, r} K k i) c.down)
  exact congrArg (fun f => f c.down) (chainULiftEquiv_natural h k i)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem pasteIsoSquares {C : Type*} [Category C]
    {X₀ X₁ X₂ X₃ X₄ Y₀ Y₁ Y₂ Y₃ Y₄ : C}
    (a : X₀ ≅ X₁) (a' : Y₀ ≅ Y₁)
    (b : X₁ ≅ X₂) (b' : Y₁ ≅ Y₂)
    (c : X₂ ≅ X₃) (c' : Y₂ ≅ Y₃)
    (d : X₃ ≅ X₄) (d' : Y₃ ≅ Y₄)
    {f₀ : X₀ ⟶ Y₀} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    {f₃ : X₃ ⟶ Y₃} {f₄ : X₄ ⟶ Y₄}
    (ha : f₀ ≫ a'.hom = a.hom ≫ f₁)
    (hb : f₁ ≫ b'.hom = b.hom ≫ f₂)
    (hc : f₂ ≫ c'.hom = c.hom ≫ f₃)
    (hd : f₃ ≫ d'.hom = d.hom ≫ f₄) :
    f₀ ≫ (a' ≪≫ b' ≪≫ c' ≪≫ d').hom =
      (a ≪≫ b ≪≫ c ≪≫ d).hom ≫ f₄ := by
  simp only [Iso.trans_hom, Category.assoc,
    reassoc_of% ha, reassoc_of% hb, reassoc_of% hc, hd]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem simplicialHomologyOrderFreeULiftIso_naturality {V : Type u}
    {K L : PreAbstractSimplicialComplex V} (h : K ≤ L) (k : Type v) [Ring k] (n : ℕ) :
    (ModuleCat.uliftFunctor.{r, max u v} k).map
        (simplicialHomologyMapOrderFree k n (inclusionVertexMap h)) ≫
      (simplicialHomologyOrderFreeULiftIso L k n).hom =
    (simplicialHomologyOrderFreeULiftIso K k n).hom ≫
      simplicialHomologyMapOrderFree k n
        (inclusionVertexMap (simplicialComplexULift_mono h)) := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let F : ModuleCat.{max u v} k ⥤ ModuleCat.{max (max u v) r} k :=
    ModuleCat.uliftFunctor.{r, max u v} k
  let α := homologyFunctorMapIso F (ComplexShape.down ℕ) n
  let S_K := simplicialHomologyOrderFreeIso K k n
  let S_L := simplicialHomologyOrderFreeIso L k n
  let T_K := simplicialHomologyOrderFreeIso (simplicialComplexULift.{u, r} K) k n
  let T_L := simplicialHomologyOrderFreeIso (simplicialComplexULift.{u, r} L) k n
  let c₀ := simplicialChainComplex K k
  let c₁ := simplicialChainComplex L k
  let f₀ := simplicialChainIncl k h
  let h' := simplicialComplexULift_mono.{u, r} h
  let B_K := HomologicalComplex.homologyMapIso
    (chainULiftMappedComplexIso.{u, v, r} K k) n
  let B_L := HomologicalComplex.homologyMapIso
    (chainULiftMappedComplexIso.{u, v, r} L k) n
  let m := simplicialHomologyMapOrderFree k n (inclusionVertexMap h)
  let m' := simplicialHomologyMapOrderFree k n (inclusionVertexMap h')
  let g := simplicialHomologyIncl k h n
  let g' := simplicialHomologyIncl k h' n
  let f₁ := simplicialChainIncl k h'
  let q := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map f₀) n
  have hs : F.map m ≫ F.map S_L.hom = F.map S_K.hom ≫ F.map g := by
    simpa only [Functor.map_comp, simplicialHomologyMap_inclusion] using
      F.congr_map
        (simplicialHomologyMapOrderFree_iso_naturality k n (inclusionVertexMap h))
  have ha : F.map g ≫ (α.app c₁).hom = (α.app c₀).hom ≫ q :=
    α.hom.naturality f₀
  have hb : q ≫ B_L.hom = B_K.hom ≫ g' := by
    change HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map f₀) n ≫
      HomologicalComplex.homologyMap (chainULiftMappedComplexIso L k).hom n =
      HomologicalComplex.homologyMap (chainULiftMappedComplexIso K k).hom n ≫
        HomologicalComplex.homologyMap f₁ n
    rw [← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp,
      chainULiftMappedComplexIso_natural h k]
  have ht₀ : m' ≫ T_L.hom = T_K.hom ≫ g' := by
    simpa only [simplicialHomologyMap_inclusion] using
      (simplicialHomologyMapOrderFree_iso_naturality k n
        (inclusionVertexMap h'))
  have ht : g' ≫ T_L.inv = T_K.inv ≫ m' := by
    apply T_L.comp_inv_eq.mpr
    simp only [Category.assoc, ht₀, Iso.inv_hom_id_assoc]
  exact pasteIsoSquares (F.mapIso S_K) (F.mapIso S_L) (α.app c₀) (α.app c₁)
    B_K B_L T_K.symm T_L.symm hs ha hb ht

end

end TDA.Simplicial
