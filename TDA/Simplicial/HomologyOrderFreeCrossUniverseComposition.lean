import TDA.Simplicial.HomologyOrderFreeCrossUniverseLaws

set_option autoImplicit false

/-!
# Composition of order-free homology maps across vertex universes

Repeated module lifts are flattened to one lift level before comparing the homology maps.
-/

namespace TDA.Simplicial

open CategoryTheory

noncomputable section

/-- Swap the order of two universe lifts on a module carrier. -/
def moduleCatULiftSwapIso.{a,b,s,v} (R : Type v) [Ring R] (X : ModuleCat.{s} R) :
    (ModuleCat.uliftFunctor.{b, max s a} R).obj
        ((ModuleCat.uliftFunctor.{a, s} R).obj X) ≅
      (ModuleCat.uliftFunctor.{a, max s b} R).obj
        ((ModuleCat.uliftFunctor.{b, s} R).obj X) := by
  let e : ULift.{b} (ULift.{a} X) ≃ₗ[R] ULift.{a} (ULift.{b} X) := {
    toFun := fun x => ULift.up (ULift.up x.down.down)
    invFun := fun x => ULift.up (ULift.up x.down.down)
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
  }
  exact {
    hom := ModuleCat.ofHom e.toLinearMap
    inv := ModuleCat.ofHom e.symm.toLinearMap
    hom_inv_id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact e.symm_apply_apply x
    inv_hom_id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact e.apply_symm_apply x
  }

private noncomputable def moduleCatULiftFlattenIso.{a,b,s,v}
    (R : Type v) [Ring R] (X : ModuleCat.{s} R) :
    (ModuleCat.uliftFunctor.{b, max s a} R).obj
        ((ModuleCat.uliftFunctor.{a, s} R).obj X) ≅
      (ModuleCat.uliftFunctor.{max a b, s} R).obj X := by
  let e : ULift.{b} (ULift.{a} X) ≃ₗ[R] ULift.{max a b} X := {
    toFun := fun x => ULift.up x.down.down
    invFun := fun x => ULift.up (ULift.up x.down)
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
  }
  exact {
    hom := ModuleCat.ofHom e.toLinearMap
    inv := ModuleCat.ofHom e.symm.toLinearMap
    hom_inv_id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact e.symm_apply_apply x
    inv_hom_id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact e.apply_symm_apply x
  }

private theorem moduleCatULiftFlattenIso_naturality.{a,b,s,v}
    {R : Type v} [Ring R] {X Y : ModuleCat.{s} R} (f : X ⟶ Y) :
    (ModuleCat.uliftFunctor.{b, max s a} R).map
        ((ModuleCat.uliftFunctor.{a, s} R).map f) ≫
      (moduleCatULiftFlattenIso.{a,b,s,v} R Y).hom =
    (moduleCatULiftFlattenIso.{a,b,s,v} R X).hom ≫
      (ModuleCat.uliftFunctor.{max a b, s} R).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private theorem moduleCatULiftSwapIso_flatten.{a,b,s,v}
    (R : Type v) [Ring R] (X : ModuleCat.{s} R) :
    (moduleCatULiftSwapIso.{a,b,s,v} R X).hom ≫
      (moduleCatULiftFlattenIso.{b,a,s,v} R X).hom =
    (moduleCatULiftFlattenIso.{a,b,s,v} R X).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private def vertexLiftFlatten.{u,a,b} {V : Type u}
    (K : PreAbstractSimplicialComplex V) :
    VertexMap
      (simplicialComplexULift.{max u a, b} (simplicialComplexULift.{u, a} K))
      (simplicialComplexULift.{u, max a b} K) where
  toFun := fun x => ULift.up x.down.down
  map_face s hs := by
    change ∃ s₁ ∈ (simplicialComplexULift.{u, a} K).faces,
      @Finset.image _ _ (Classical.decEq _) ULift.up s₁ = s at hs
    rcases hs with ⟨s₁, hs₁, rfl⟩
    change ∃ t ∈ K.faces, @Finset.image _ _ (Classical.decEq _) ULift.up t = s₁ at hs₁
    rcases hs₁ with ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [Finset.image_image] <;> rfl

private theorem liftTuple_mem.{u,a} {V : Type u} [DecidableEq V]
    [DecidableEq (ULift.{a} V)] {K : PreAbstractSimplicialComplex V}
    {n : ℕ} (x : Fin n → V) (hx : Finset.univ.image x ∈ K) :
    Finset.univ.image (ULift.up ∘ x) ∈ simplicialComplexULift.{u,a} K := by
  let e := Classical.decEq (ULift.{a} V)
  change ∃ t ∈ K.faces, @Finset.image _ _ e ULift.up t = _
  refine ⟨Finset.univ.image x, hx, ?_⟩
  apply Finset.ext
  intro y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨x i, ⟨i, rfl⟩, rfl⟩

private noncomputable def homologyOrderFreeULiftIsoIterated.{u,v,a,b}
    {V : Type u} (K : PreAbstractSimplicialComplex V)
    (R : Type v) [Ring R] (n : ℕ) :
    (ModuleCat.uliftFunctor.{b, max (max u v) a} R).obj
        ((ModuleCat.uliftFunctor.{a, max u v} R).obj
          (simplicialHomologyOrderFree K R n)) ≅
      simplicialHomologyOrderFree
        (simplicialComplexULift.{u, max a b} K) R n :=
  moduleCatULiftFlattenIso.{a,b,max u v,v} R
      (simplicialHomologyOrderFree K R n) ≪≫
    simplicialHomologyOrderFreeULiftIso.{u, v, max a b} K R n

private theorem chainMaps_flatten.{u,v,a,b}
    {V : Type u} [LinearOrder V] [LinearOrder (ULift.{a} V)]
    [LinearOrder (ULift.{b} (ULift.{a} V))] [LinearOrder (ULift.{max a b} V)]
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ) :
    let K₁ := simplicialComplexULift.{u,a} K
    let K₂ := simplicialComplexULift.{max u a,b} K₁
    let Kf := simplicialComplexULift.{u,max a b} K
    ∀ (A : Chain K R n →ₗ[R] Chain K₁ R n)
      (B : Chain K₁ R n →ₗ[R] Chain K₂ R n)
      (C : Chain K R n →ₗ[R] Chain Kf R n),
      (∀ x : Fin (n + 1) → V, Finset.univ.image x ∈ K →
        A (orientedTuple K R x) = orientedTuple K₁ R (ULift.up ∘ x)) →
      (∀ x : Fin (n + 1) → ULift.{a} V,
        @Finset.image _ _ (inferInstance : LinearOrder (ULift.{a} V)).toDecidableEq
          x Finset.univ ∈ K₁ →
        B (orientedTuple K₁ R x) = orientedTuple K₂ R (ULift.up ∘ x)) →
      (∀ x : Fin (n + 1) → V, Finset.univ.image x ∈ K →
        C (orientedTuple K R x) = orientedTuple Kf R (ULift.up ∘ x)) →
      (vertexChainMap R (vertexLiftFlatten.{u,a,b} K) n).comp (B.comp A) = C := by
  let K₁ := simplicialComplexULift.{u,a} K
  let K₂ := simplicialComplexULift.{max u a,b} K₁
  let flat := vertexLiftFlatten.{u,a,b} K
  intro A B C hA hB hC
  letI : DecidableEq (ULift.{a} V) := (inferInstance : LinearOrder _).toDecidableEq
  letI : DecidableEq (ULift.{b} (ULift.{a} V)) :=
    (inferInstance : LinearOrder _).toDecidableEq
  apply Finsupp.lhom_ext
  intro s c
  let x : Fin (n + 1) → V := s.1.orderEmbOfFin s.2.2
  have hx : Finset.univ.image x ∈ K := by
    simpa only [x, Finset.image_orderEmbOfFin_univ] using s.2.1
  have hx₁ : Finset.univ.image (ULift.up ∘ x) ∈ K₁ := liftTuple_mem x hx
  have hx₂ : Finset.univ.image (ULift.up ∘ (ULift.up ∘ x)) ∈ K₂ :=
    liftTuple_mem (ULift.up ∘ x) hx₁
  have hgen : Finsupp.single s c = c • orientedTuple K R x := by
    rw [show orientedTuple K R x = Finsupp.single s (1 : R) from orientedTuple_face K R s]
    simp
  change (vertexChainMap R flat n) (B (A (Finsupp.single s c))) = C (Finsupp.single s c)
  rw [hgen]
  simp only [map_smul, hA x hx, hB (ULift.up ∘ x) hx₁, hC x hx]
  rw [vertexChainMap_orientedTuple R flat _ hx₂] <;> rfl

private theorem orderFreeMap_comp {V W U : Type u}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {M : PreAbstractSimplicialComplex U}
    (R : Type v) [Ring R] (n : ℕ) (f : VertexMap K L) (g : VertexMap L M) :
    simplicialHomologyMapOrderFree R n (VertexMap.comp f g) =
      simplicialHomologyMapOrderFree R n f ≫ simplicialHomologyMapOrderFree R n g :=
  @simplicialHomologyMap_comp V W U (IsWellOrder.linearOrder WellOrderingRel)
    (IsWellOrder.linearOrder WellOrderingRel) (IsWellOrder.linearOrder WellOrderingRel)
    K L M R _ f g n

private theorem liftIso_flatten_vertex.{u,v,a,b}
    {V : Type u} (K : PreAbstractSimplicialComplex V)
    (R : Type v) [Ring R] (n : ℕ) :
    (ModuleCat.uliftFunctor.{b, max (max u v) a} R).map
        (simplicialHomologyOrderFreeULiftIso.{u,v,a} K R n).hom ≫
      (simplicialHomologyOrderFreeULiftIso.{max u a,v,b}
        (simplicialComplexULift.{u,a} K) R n).hom ≫
      simplicialHomologyMapOrderFree R n (vertexLiftFlatten.{u,a,b} K) =
    (homologyOrderFreeULiftIsoIterated.{u,v,a,b} K R n).hom := by
  let K₁ := simplicialComplexULift.{u,a} K
  let K₂ := simplicialComplexULift.{max u a,b} K₁
  let Kf := simplicialComplexULift.{u,max a b} K
  let flat := vertexLiftFlatten.{u,a,b} K
  let ea := simplicialHomologyOrderFreeULiftIso.{u,v,a} K R n
  let eb := simplicialHomologyOrderFreeULiftIso.{max u a,v,b} K₁ R n
  let ef := simplicialHomologyOrderFreeULiftIso.{u,v,max a b} K R n
  obtain ⟨A, ha, ca⟩ :=
    simplicialHomologyOrderFreeULiftIso_chain_classes.{u,v,a} K R n
  obtain ⟨B, hb, cb⟩ :=
    simplicialHomologyOrderFreeULiftIso_chain_classes.{max u a,v,b} K₁ R n
  obtain ⟨C, hf, cf⟩ :=
    simplicialHomologyOrderFreeULiftIso_chain_classes.{u,v,max a b} K R n
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder (ULift.{a} V) := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder (ULift.{b} (ULift.{a} V)) :=
    IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder (ULift.{max a b} V) := IsWellOrder.linearOrder WellOrderingRel
  have hchain : (vertexChainMap R flat n).comp (B.comp A) = C :=
    chainMaps_flatten K R n A B C ha hb hf
  let S := (simplicialChainComplex K R).sc n
  have hsurj : Function.Surjective (simplicialHomologyClass R K n) := by
    change Function.Surjective
      ((S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom)
    exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨⟨y⟩⟩
  obtain ⟨z, rfl⟩ := hsurj y
  obtain ⟨za, hza, hca⟩ := ca z
  obtain ⟨zb, hzb, hcb⟩ := cb za
  obtain ⟨zf, hzf, hcf⟩ := cf z
  have hw : vertexChainMap R flat n (zb : Chain K₂ R n) =
      (zf : Chain Kf R n) := by
    rw [hzb, hza, hzf]
    exact LinearMap.congr_fun hchain (z : Chain K R n)
  change (simplicialHomologyMapOrderFree R n flat).hom
      (eb.hom.hom (ULift.up
        (ea.hom.hom (ULift.up (simplicialHomologyClass R K n z))))) =
    ef.hom.hom (ULift.up (simplicialHomologyClass R K n z))
  rw [hca, hcb, hcf]
  exact simplicialHomologyMap_class R flat n zb zf hw

private theorem crossUniverseMap_liftFlatten_naturality.{u,u',v,b}
    {V : Type u} {W : Type u'}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (R : Type v) [Ring R] (n : ℕ) (f : VertexMap K L) :
    (ModuleCat.uliftFunctor.{b, max (max u v) u'} R).map
        (simplicialHomologyMapOrderFreeCrossUniverse R n f) ≫
      (homologyOrderFreeULiftIsoIterated.{u',v,u,b} L R n).hom =
    (homologyOrderFreeULiftIsoIterated.{u,v,u',b} K R n).hom ≫
      simplicialHomologyMapOrderFree R n
        (VertexMap.uliftTo.{u,u',max u' b,max u b} f) := by
  let fₗ := VertexMap.ulift f
  let dK := vertexLiftFlatten.{u,u',b} K
  let dL := vertexLiftFlatten.{u',u,b} L
  let fflat := VertexMap.uliftTo.{u,u',max u' b,max u b} f
  let ua := simplicialHomologyOrderFreeULiftIso.{u,v,u'} K R n
  let ul := simplicialHomologyOrderFreeULiftIso.{u',v,u} L R n
  let ubK := simplicialHomologyOrderFreeULiftIso.{max u u',v,b}
    (simplicialComplexULift.{u,u'} K) R n
  let ubL := simplicialHomologyOrderFreeULiftIso.{max u u',v,b}
    (simplicialComplexULift.{u',u} L) R n
  have hK := liftIso_flatten_vertex.{u,v,u',b} K R n
  have hL := liftIso_flatten_vertex.{u',v,u,b} L R n
  have hnat := simplicialHomologyOrderFreeULiftIso_naturality_vertexMap.{max u u',v,b}
    R n fₗ
  have hv :
      VertexMap.comp
          (VertexMap.uliftTo.{max u u',max u u',b,b} fₗ) dL =
        VertexMap.comp dK fflat := by
    apply VertexMap.ext
    intro x
    rfl
  have hmap :
      simplicialHomologyMapOrderFree R n
          (VertexMap.uliftTo.{max u u',max u u',b,b} fₗ) ≫
        simplicialHomologyMapOrderFree R n dL =
      simplicialHomologyMapOrderFree R n dK ≫
        simplicialHomologyMapOrderFree R n fflat := by
    exact ((orderFreeMap_comp R n _ dL).symm.trans
      (congrArg (simplicialHomologyMapOrderFree R n) hv)).trans
      (orderFreeMap_comp R n dK fflat)
  let F := ModuleCat.uliftFunctor.{b, max (max u v) u'} R
  have hl : F.map (simplicialHomologyMapOrderFreeCrossUniverse R n f) ≫ F.map ul.hom =
      F.map ua.hom ≫ F.map (simplicialHomologyMapOrderFree R n fₗ) := by
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    simp only [simplicialHomologyMapOrderFreeCrossUniverse, ua, ul, fₗ,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = F.map (simplicialHomologyMapOrderFreeCrossUniverse R n f) ≫
        F.map ul.hom ≫ ubL.hom ≫ simplicialHomologyMapOrderFree R n dL := by
      rw [← hL]
    _ = F.map ua.hom ≫ ubK.hom ≫
        simplicialHomologyMapOrderFree R n dK ≫ simplicialHomologyMapOrderFree R n fflat := by
      rw [reassoc_of% hl, reassoc_of% hnat, hmap]
    _ = _ := by rw [← reassoc_of% hK]

private theorem moduleCatULiftSwapIso_homologyOrderFreeULiftIsoIterated.{u,v,a,b}
    {V : Type u} (K : PreAbstractSimplicialComplex V)
    (R : Type v) [Ring R] (n : ℕ) :
    (moduleCatULiftSwapIso.{a,b,max u v,v} R
      (simplicialHomologyOrderFree K R n)).hom ≫
        (homologyOrderFreeULiftIsoIterated.{u,v,b,a} K R n).hom =
      (homologyOrderFreeULiftIsoIterated.{u,v,a,b} K R n).hom := by
  simp only [homologyOrderFreeULiftIsoIterated, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% moduleCatULiftSwapIso_flatten R
    (simplicialHomologyOrderFree K R n)]

/-- Cross-universe homology maps compose after swapping the two module carrier lifts in the
middle. -/
theorem simplicialHomologyMapOrderFreeCrossUniverse_comp.{u,u',u'',v}
    {V : Type u} {W : Type u'} {U : Type u''}
    {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W}
    {M : PreAbstractSimplicialComplex U}
    (R : Type v) [Ring R] (n : ℕ)
    (f : VertexMap K L) (g : VertexMap L M) :
    let Ff := ModuleCat.uliftFunctor.{u'', max (max u v) u'} R
    let Fg := ModuleCat.uliftFunctor.{u, max (max u' v) u''} R
    let Ffg := ModuleCat.uliftFunctor.{u', max (max u v) u''} R
    let eK := moduleCatULiftSwapIso.{u'', u', max u v, v} R
      (simplicialHomologyOrderFree K R n)
    let eL := moduleCatULiftSwapIso.{u, u'', max u' v, v} R
      (simplicialHomologyOrderFree L R n)
    let eM := moduleCatULiftSwapIso.{u', u, max u'' v, v} R
      (simplicialHomologyOrderFree M R n)
    Ffg.map (simplicialHomologyMapOrderFreeCrossUniverse R n
      (VertexMap.comp f g)) =
      eK.hom ≫
        Ff.map (simplicialHomologyMapOrderFreeCrossUniverse R n f) ≫
        eL.hom ≫
        Fg.map (simplicialHomologyMapOrderFreeCrossUniverse R n g) ≫
        eM.hom := by
  let Ff := ModuleCat.uliftFunctor.{u'', max (max u v) u'} R
  let Fg := ModuleCat.uliftFunctor.{u, max (max u' v) u''} R
  let Ffg := ModuleCat.uliftFunctor.{u', max (max u v) u''} R
  let eK := moduleCatULiftSwapIso.{u'',u',max u v,v} R
    (simplicialHomologyOrderFree K R n)
  let eL := moduleCatULiftSwapIso.{u,u'',max u' v,v} R
    (simplicialHomologyOrderFree L R n)
  let eM := moduleCatULiftSwapIso.{u',u,max u'' v,v} R
    (simplicialHomologyOrderFree M R n)
  let I_K := homologyOrderFreeULiftIsoIterated.{u,v,u'',u'} K R n
  let I_L := homologyOrderFreeULiftIsoIterated.{u',v,u'',u} L R n
  let I_M := homologyOrderFreeULiftIsoIterated.{u'',v,u,u'} M R n
  let fflat := VertexMap.uliftTo.{u,u',max u' u'',max u u''} f
  let gflat := VertexMap.uliftTo.{u',u'',max u'' u,max u' u} g
  let fgflat := VertexMap.uliftTo.{u,u'',max u'' u',max u u'}
    (VertexMap.comp f g)
  have hcomp := crossUniverseMap_liftFlatten_naturality.{u,u'',v,u'}
    R n (VertexMap.comp f g)
  have hf := crossUniverseMap_liftFlatten_naturality.{u,u',v,u''} R n f
  have hg := crossUniverseMap_liftFlatten_naturality.{u',u'',v,u} R n g
  have heq : VertexMap.comp fflat gflat = fgflat := by
    apply VertexMap.ext
    intro x
    rfl
  have hmaps :
      simplicialHomologyMapOrderFree R n fflat ≫
        simplicialHomologyMapOrderFree R n gflat =
      simplicialHomologyMapOrderFree R n fgflat := by
    exact (orderFreeMap_comp R n fflat gflat).symm.trans
      (congrArg (simplicialHomologyMapOrderFree R n) heq)
  let J_K := homologyOrderFreeULiftIsoIterated.{u,v,u',u''} K R n
  let J_L := homologyOrderFreeULiftIsoIterated.{u',v,u,u''} L R n
  let J_M := homologyOrderFreeULiftIsoIterated.{u'',v,u',u} M R n
  have hK : eK.hom ≫ J_K.hom = I_K.hom :=
    moduleCatULiftSwapIso_homologyOrderFreeULiftIsoIterated.{u,v,u'',u'} K R n
  have hL : eL.hom ≫ I_L.hom = J_L.hom :=
    moduleCatULiftSwapIso_homologyOrderFreeULiftIsoIterated.{u',v,u,u''} L R n
  have hM : eM.hom ≫ I_M.hom = J_M.hom :=
    moduleCatULiftSwapIso_homologyOrderFreeULiftIsoIterated.{u'',v,u',u} M R n
  have hfc : Ff.map (simplicialHomologyMapOrderFreeCrossUniverse R n f) ≫ J_L.hom =
      J_K.hom ≫ simplicialHomologyMapOrderFree R n fflat := hf
  have hgc : Fg.map (simplicialHomologyMapOrderFreeCrossUniverse R n g) ≫ J_M.hom =
      I_L.hom ≫ simplicialHomologyMapOrderFree R n gflat := hg
  have hfgc :
      Ffg.map (simplicialHomologyMapOrderFreeCrossUniverse R n (VertexMap.comp f g)) ≫
        I_M.hom = I_K.hom ≫ simplicialHomologyMapOrderFree R n fgflat := hcomp
  change Ffg.map (simplicialHomologyMapOrderFreeCrossUniverse R n (VertexMap.comp f g)) =
    eK.hom ≫ Ff.map (simplicialHomologyMapOrderFreeCrossUniverse R n f) ≫
      eL.hom ≫ Fg.map (simplicialHomologyMapOrderFreeCrossUniverse R n g) ≫ eM.hom
  apply (cancel_mono I_M.hom).mp
  rw [hfgc]
  symm
  simp only [Category.assoc, hM, reassoc_of% hgc, reassoc_of% hL,
    reassoc_of% hfc, reassoc_of% hK, hmaps]

end

end TDA.Simplicial
