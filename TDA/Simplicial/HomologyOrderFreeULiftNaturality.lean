import TDA.Simplicial.VertexMapULift
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Order.ULift

set_option autoImplicit false

/-!
# Naturality of order-free homology under a vertex lift

The homology comparison for a universe lift is natural for every simplicial vertex map. The
chain-level comparison reindexes face generators and preserves their orientation signs.
-/

universe u v r

namespace TDA.Simplicial

open CategoryTheory

noncomputable section

local instance {V : Type u} : DecidableEq (ULift.{r} V) := Classical.decEq _

private noncomputable def homologyFunctorMapIso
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
    Function.Surjective (faceULiftMap.{u, r} K n) := by
  intro t
  have hmem := t.property.1
  change ∃ s ∈ K.faces, s.image (ULift.up : V → ULift.{r} V) = t.1 at hmem
  rcases hmem with ⟨s, hs, hst⟩
  have hcard : s.card = n + 1 := by
    calc
      s.card = (s.image (ULift.up : V → ULift.{r} V)).card :=
        (Finset.card_image_of_injective _ uliftUp_injective).symm
      _ = n + 1 := by rw [hst]; exact t.property.2
  refine ⟨⟨s, hs, hcard⟩, ?_⟩
  apply Subtype.ext
  exact hst

private def faceULiftEquiv {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    Face K n ≃ Face (simplicialComplexULift.{u, r} K) n :=
  Equiv.ofBijective (faceULiftMap.{u, r} K n)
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

private theorem faceLiftTuple_mem_iff {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V)
    {n : ℕ} (x : Fin (n + 1) → V) :
    Finset.univ.image (ULift.up ∘ x) ∈ simplicialComplexULift.{u, r} K ↔
      Finset.univ.image x ∈ K := by
  classical
  constructor
  · intro hx
    change ∃ s ∈ K.faces, s.image (ULift.up : V → ULift.{r} V) =
      Finset.univ.image (ULift.up ∘ x) at hx
    rcases hx with ⟨s, hs, hEq⟩
    have hEq' : s.image (ULift.up : V → ULift.{r} V) =
        (Finset.univ.image x).image (ULift.up : V → ULift.{r} V) := by
      rw [Finset.image_image]
      exact hEq
    have hsEq : s = Finset.univ.image x :=
      Finset.image_injective uliftUp_injective hEq'
    change s ∈ K.faces at hs
    change Finset.univ.image x ∈ K.faces
    rw [← hsEq]
    exact hs
  · intro hx
    change ∃ s ∈ K.faces, s.image (ULift.up : V → ULift.{r} V) =
      Finset.univ.image (ULift.up ∘ x)
    refine ⟨Finset.univ.image x, hx, ?_⟩
    rw [Finset.image_image]

private theorem tupleSort_ulift {V : Type u} [LinearOrder V] {n : ℕ} (x : Fin (n + 1) → V)
    (hx : Function.Injective x) :
    Tuple.sort (ULift.up ∘ x) = Tuple.sort x := by
  symm
  apply Tuple.eq_sort_iff.mpr
  constructor
  · exact (uliftUpOrderEmbedding.monotone).comp (Tuple.monotone_sort x)
  · intro i j hij heq
    have hval : x (Tuple.sort x i) = x (Tuple.sort x j) := uliftUp_injective heq
    have hidx : Tuple.sort x i = Tuple.sort x j := hx hval
    exact False.elim ((ne_of_lt hij) ((Tuple.sort x).injective hidx))

private theorem chainULiftEquiv_orientedTuple {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] {n : ℕ}
    (x : Fin (n + 1) → V) :
    (chainULiftEquiv K k n).toLinearMap (orientedTuple K k x) =
      orientedTuple (simplicialComplexULift.{u, r} K) k (ULift.up ∘ x) := by
  classical
  by_cases hx : Function.Injective x
  · by_cases hk : Finset.univ.image x ∈ K
    · have hy : Function.Injective (ULift.up ∘ x) := uliftUp_injective.comp hx
      let s₀ : Finset (ULift.{r} V) := Finset.univ.image (ULift.up ∘ x)
      have hky₀ : s₀ ∈ simplicialComplexULift.{u, r} K := by
        simpa [s₀] using (faceLiftTuple_mem_iff.{u, r} K x).2 hk
      letI : DecidableEq (ULift.{r} V) :=
        (inferInstance : LinearOrder (ULift.{r} V)).toDecidableEq
      have hs₀ : s₀ = Finset.univ.image (ULift.up ∘ x) := by
        ext y
        simp [s₀]
      have hky : Finset.univ.image (ULift.up ∘ x) ∈
          simplicialComplexULift.{u, r} K := hs₀ ▸ hky₀
      have hface : faceULiftMap K n (tupleFace K x hx hk) =
          tupleFace (simplicialComplexULift.{u, r} K) (ULift.up ∘ x) hy hky := by
        apply Subtype.ext
        simp only [faceULiftMap, tupleFace]
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨a, ⟨i, rfl⟩, hay⟩
          exact ⟨i, hay⟩
        · rintro ⟨i, hay⟩
          exact ⟨x i, ⟨i, rfl⟩, hay⟩
      rw [orientedTuple_of_injective K k x hx hk, map_zsmul,
        chainULiftEquiv_single,
        orientedTuple_of_injective (simplicialComplexULift.{u, r} K) k
          (ULift.up ∘ x) hy hky,
        hface, tupleSort_ulift x hx]
    · let s₀ : Finset (ULift.{r} V) := Finset.univ.image (ULift.up ∘ x)
      have hky₀ : s₀ ∉ simplicialComplexULift.{u, r} K := by
        intro h
        exact hk ((faceLiftTuple_mem_iff.{u, r} K x).1 (by simpa [s₀] using h))
      letI : DecidableEq (ULift.{r} V) :=
        (inferInstance : LinearOrder (ULift.{r} V)).toDecidableEq
      have hs₀ : s₀ = Finset.univ.image (ULift.up ∘ x) := by
        ext y
        simp [s₀]
      have hky' : Finset.univ.image (ULift.up ∘ x) ∉
          simplicialComplexULift.{u, r} K := by
        intro h
        apply hky₀
        rw [← hs₀] at h
        exact h
      have hs : orientedTuple K k x = 0 := by
        simp [orientedTuple, hx, hk]
      have ht : orientedTuple (simplicialComplexULift.{u, r} K) k
          (ULift.up ∘ x) = 0 := by
        simp [orientedTuple, uliftUp_injective.comp hx, hky']
      rw [hs, ht, map_zero]
  · have hy : ¬Function.Injective (ULift.up ∘ x) := by
      intro hy
      apply hx
      intro i j hij
      exact hy (congrArg ULift.up hij)
    rw [orientedTuple_of_not_injective K k x hx,
      orientedTuple_of_not_injective (simplicialComplexULift.{u, r} K) k
        (ULift.up ∘ x) hy, map_zero]

private theorem chainULiftEquiv_natural_vertexMap {V W : Type u}
    [LinearOrder V] [LinearOrder W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : VertexMap K L)
    (k : Type v) [Ring k] (n : ℕ) :
    (chainULiftEquiv.{u, v, r} L k n).toLinearMap.comp (vertexChainMap k f n) =
      (vertexChainMap k (VertexMap.uliftTo.{u, u, r, r} f) n).comp
        (chainULiftEquiv.{u, v, r} K k n).toLinearMap := by
  apply Finsupp.lhom_ext
  intro s a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, vertexChainMap_single,
    map_smul, chainULiftEquiv_orientedTuple, chainULiftEquiv_single,
    vertexChainMap_single]
  have henum := orderEmb_image_ulift.{u, r} s.1 s.2.2
  congr 2
  funext i
  simp only [VertexMap.uliftTo, Function.comp_apply, faceULiftMap_val]
  rw [henum]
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

private noncomputable def chainULiftMappedComponentIso {V : Type u}
    [LinearOrder V] (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k]
    (n : ℕ) :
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

private noncomputable def chainULiftMappedComplexIso {V : Type u} [LinearOrder V]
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
    exact congrArg (fun g => g c.down)
      (chainULiftEquiv_boundary K k j).symm)

private theorem chainULiftMappedComplexIso_natural_vertexMap {V W : Type u}
    [LinearOrder V] [LinearOrder W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : VertexMap K L)
    (k : Type v) [Ring k] :
    ((ModuleCat.uliftFunctor.{r, max u v} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (simplicialChainMap k f) ≫
        (chainULiftMappedComplexIso L k).hom =
      (chainULiftMappedComplexIso K k).hom ≫
        simplicialChainMap k (VertexMap.uliftTo.{u, u, r, r} f) := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.comp_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  apply LinearMap.ext
  intro c
  change (chainULiftEquiv.{u, v, r} L k i)
      (vertexChainMap k f i c.down) =
    vertexChainMap k (VertexMap.uliftTo.{u, u, r, r} f) i
      ((chainULiftEquiv.{u, v, r} K k i) c.down)
  exact congrArg (fun g => g c.down) (chainULiftEquiv_natural_vertexMap f k i)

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
/-- Naturality of the order-free homology ULift isomorphism for every vertex map. -/
theorem simplicialHomologyOrderFreeULiftIso_naturality_vertexMap {V W : Type u}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (k : Type v) [Ring k] (n : ℕ)
    (f : VertexMap K L) :
    (ModuleCat.uliftFunctor.{r, max u v} k).map
        (simplicialHomologyMapOrderFree k n f) ≫
      (simplicialHomologyOrderFreeULiftIso.{u, v, r} L k n).hom =
    (simplicialHomologyOrderFreeULiftIso.{u, v, r} K k n).hom ≫
      simplicialHomologyMapOrderFree k n (VertexMap.uliftTo.{u, u, r, r} f) := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder W := IsWellOrder.linearOrder WellOrderingRel
  let F : ModuleCat.{max u v} k ⥤ ModuleCat.{max (max u v) r} k :=
    ModuleCat.uliftFunctor.{r, max u v} k
  let α := homologyFunctorMapIso F (ComplexShape.down ℕ) n
  let S_K := simplicialHomologyOrderFreeIso K k n
  let S_L := simplicialHomologyOrderFreeIso L k n
  let T_K := simplicialHomologyOrderFreeIso (simplicialComplexULift.{u, r} K) k n
  let T_L := simplicialHomologyOrderFreeIso (simplicialComplexULift.{u, r} L) k n
  let c₀ := simplicialChainComplex K k
  let c₁ := simplicialChainComplex L k
  let f₀ := simplicialChainMap k f
  let f₁ := simplicialChainMap k (VertexMap.uliftTo.{u, u, r, r} f)
  let B_K := HomologicalComplex.homologyMapIso
    (chainULiftMappedComplexIso.{u, v, r} K k) n
  let B_L := HomologicalComplex.homologyMapIso
    (chainULiftMappedComplexIso.{u, v, r} L k) n
  let m := simplicialHomologyMapOrderFree k n f
  let m' := simplicialHomologyMapOrderFree k n (VertexMap.uliftTo.{u, u, r, r} f)
  let g := simplicialHomologyMap k f n
  let g' := simplicialHomologyMap k (VertexMap.uliftTo.{u, u, r, r} f) n
  let q := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map f₀) n
  have hs : F.map m ≫ F.map S_L.hom = F.map S_K.hom ≫ F.map g := by
    exact F.congr_map (simplicialHomologyMapOrderFree_iso_naturality k n f)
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
      chainULiftMappedComplexIso_natural_vertexMap f k]
  have ht₀ : m' ≫ T_L.hom = T_K.hom ≫ g' := by
    exact simplicialHomologyMapOrderFree_iso_naturality k n
      (VertexMap.uliftTo.{u, u, r, r} f)
  have ht : g' ≫ T_L.inv = T_K.inv ≫ m' := by
    apply T_L.comp_inv_eq.mpr
    simp only [Category.assoc, ht₀, Iso.inv_hom_id_assoc]
  exact pasteIsoSquares (F.mapIso S_K) (F.mapIso S_L) (α.app c₀) (α.app c₁)
    B_K B_L T_K.symm T_L.symm hs ha hb ht

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem simplicialHomologyOrderFreeULiftIso_chain_classes
    {V : Type u} (K : PreAbstractSimplicialComplex V)
    (R : Type v) [Ring R] (n : ℕ) :
    letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
    letI : LinearOrder (ULift.{r} V) := IsWellOrder.linearOrder WellOrderingRel
    let L := simplicialComplexULift.{u,r} K
    ∃ A : Chain K R n →ₗ[R] Chain L R n,
      (∀ x : Fin (n + 1) → V, Finset.univ.image x ∈ K →
        A (orientedTuple K R x) = orientedTuple L R (ULift.up ∘ x)) ∧
      (∀ z : simplicialCycles K R n, ∃ w : simplicialCycles L R n,
        (w : Chain L R n) = A (z : Chain K R n) ∧
        (simplicialHomologyOrderFreeULiftIso.{u,v,r} K R n).hom.hom
            (ULift.up (simplicialHomologyClass R K n z)) =
          simplicialHomologyClass R L n w) := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let p : LinearOrder (ULift.{r} V) := inferInstance
  letI : LinearOrder (ULift.{r} V) := IsWellOrder.linearOrder WellOrderingRel
  let p₀ : LinearOrder (ULift.{r} V) := inferInstance
  let L := simplicialComplexULift.{u,r} K
  let F : ModuleCat.{max u v} R ⥤ ModuleCat.{max (max u v) r} R :=
    ModuleCat.uliftFunctor.{r, max u v} R
  let e := chainULiftMappedComplexIso.{u,v,r} K R
  let q := @simplicialChainMap (ULift.{r} V) (ULift.{r} V) p p₀
    L L R _ (VertexMap.id L)
  let A := (@vertexChainMap (ULift.{r} V) (ULift.{r} V) p p₀
    L L R _ (VertexMap.id L) n).comp
      (chainULiftEquiv.{u,v,r} K R n).toLinearMap
  let S := (simplicialChainComplex K R).sc n
  let T := (simplicialChainComplex L R).sc n
  let φ : S.map F ⟶ T :=
    (HomologicalComplex.shortComplexFunctor _ _ n).map (e.hom ≫ q)
  have horder :
      @simplicialHomologyMap (ULift.{r} V) (ULift.{r} V) p p₀ L L R _
          (VertexMap.id L) n ≫
        (simplicialHomologyIso_of_linearOrder
          (IsWellOrder.linearOrder WellOrderingRel) p₀ L R n).inv =
      (simplicialHomologyIso_of_linearOrder
        (IsWellOrder.linearOrder WellOrderingRel) p L R n).inv := by
    change
      @simplicialHomologyMap (ULift.{r} V) (ULift.{r} V) p p₀ L L R _
          (VertexMap.id L) n ≫
        @simplicialHomologyMap (ULift.{r} V) (ULift.{r} V) p₀
          (IsWellOrder.linearOrder WellOrderingRel) L L R _ (VertexMap.id L) n =
      @simplicialHomologyMap (ULift.{r} V) (ULift.{r} V) p
        (IsWellOrder.linearOrder WellOrderingRel) L L R _ (VertexMap.id L) n
    rw [← @simplicialHomologyMap_comp (ULift.{r} V) (ULift.{r} V) (ULift.{r} V)
      p p₀ (IsWellOrder.linearOrder WellOrderingRel) L L L R _
      (VertexMap.id L) (VertexMap.id L) n]
    rfl
  have hformula :
      (simplicialHomologyOrderFreeULiftIso.{u,v,r} K R n).hom =
        (S.mapHomologyIso F).inv ≫ ShortComplex.homologyMap φ := by
    dsimp only [simplicialHomologyOrderFreeULiftIso, simplicialHomologyOrderFreeIso,
      simplicialHomologyOrderFree, simplicialHomology]
    rw [← HomologicalComplex.homologyMap_comp]
    rw [← horder]
    rw [← HomologicalComplex.homologyMap_comp]
    congr 1
    simp only [simplicialHomologyOrderFreeIso, simplicialHomologyIso_of_linearOrder,
      simplicialHomologyMap_id, Iso.refl_hom, Category.id_comp]
    rfl
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    let y : Fin (n + 1) → ULift.{r} V := ULift.up ∘ x
    letI : DecidableEq (ULift.{r} V) := p.toDecidableEq
    have hfin :
        @Finset.image (Fin (n + 1)) (ULift.{r} V) p.toDecidableEq
            (ULift.up ∘ x) Finset.univ =
          @Finset.image (Fin (n + 1)) (ULift.{r} V) (Classical.decEq _)
            (ULift.up ∘ x) Finset.univ := by
      apply Finset.ext
      intro a
      simp
    have hxLift₀ :
        @Finset.image (Fin (n + 1)) (ULift.{r} V) (Classical.decEq _)
          (ULift.up ∘ x) Finset.univ ∈ L :=
      (faceLiftTuple_mem_iff.{u,r} K x).2 hx
    have hxLift : Finset.univ.image (ULift.up ∘ x) ∈ L := by
      rw [hfin]
      exact hxLift₀
    have h₁ :
        (chainULiftEquiv.{u,v,r} K R n).toLinearMap
            (@orientedTuple V (IsWellOrder.linearOrder WellOrderingRel) K R _ n x) =
          @orientedTuple (ULift.{r} V) p L R _ n y := by
      letI : LinearOrder (ULift.{r} V) := p
      exact chainULiftEquiv_orientedTuple K R x
    have h₂ := @vertexChainMap_orientedTuple (ULift.{r} V) (ULift.{r} V)
      p p₀ L L R _ (VertexMap.id L) n y hxLift
    dsimp only [A, LinearMap.comp_apply]
    exact (congrArg (fun c =>
      @vertexChainMap (ULift.{r} V) (ULift.{r} V) p p₀ L L R _
        (VertexMap.id L) n c) h₁).trans h₂
  · intro z
    let d := S.moduleCatLeftHomologyData
    let dF : (S.map F).LeftHomologyData := d.map F
    let zD : ↑d.K := by
      change simplicialCycles K R n
      exact z
    let zLift : ↑dF.K := by
      change ULift.{r, max u v} ↑d.K
      exact ULift.up zD
    let w : simplicialCycles L R n :=
      (dF.cyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
        T.moduleCatCyclesIso.hom).hom zLift
    refine ⟨w, ?_, ?_⟩
    · change (T.moduleCatLeftHomologyData.i).hom
        ((dF.cyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
          T.moduleCatCyclesIso.hom).hom zLift) = _
      rw [ShortComplex.moduleCatCyclesIso_hom_i, ← Category.assoc,
        ShortComplex.cyclesMap_i, ← Category.assoc,
        ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles]
      change φ.τ₂.hom (ULift.up (d.i.hom zD)) = _
      change φ.τ₂.hom (ULift.up (z : Chain K R n)) = _
      rfl
    · have hproj :
          F.map (S.moduleCatCyclesIso.inv ≫ S.homologyπ) ≫
              (S.mapHomologyIso F).inv =
            dF.cyclesIso.inv ≫ (S.map F).homologyπ := by
        change F.map (d.cyclesIso.inv ≫ S.homologyπ) ≫
            (S.mapHomologyIso F).inv =
          (d.map F).cyclesIso.inv ≫ (S.map F).homologyπ
        rw [← d.π_comp_homologyIso_inv, d.mapHomologyIso_eq]
        simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
        rw [← F.map_comp]
        simp only [Iso.inv_hom_id, Functor.map_id, Category.id_comp]
        rw [← dF.π_comp_homologyIso_inv]
      rw [hformula]
      change (ShortComplex.homologyMap φ).hom
          ((S.mapHomologyIso F).inv.hom
            (F.map (S.moduleCatCyclesIso.inv ≫ S.homologyπ)).hom zLift) = _
      rw [hproj]
      have hnat := congrArg (fun m => m.hom (dF.cyclesIso.inv.hom zLift))
        (ShortComplex.homologyπ_naturality φ)
      change _ = T.homologyπ.hom
        ((ShortComplex.cyclesMap φ).hom (dF.cyclesIso.inv.hom (ULift.up z))) at hnat
      simpa [w, simplicialHomologyClass] using hnat

end

end TDA.Simplicial
