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
      ext x
      exact e.symm_apply_apply x
    inv_hom_id := by
      apply ModuleCat.hom_ext
      ext x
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
      ext x
      exact e.symm_apply_apply x
    inv_hom_id := by
      apply ModuleCat.hom_ext
      ext x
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
  ext x
  rfl

private theorem moduleCatULiftSwapIso_flatten.{a,b,s,v}
    (R : Type v) [Ring R] (X : ModuleCat.{s} R) :
    (moduleCatULiftSwapIso.{a,b,s,v} R X).hom ≫
      (moduleCatULiftFlattenIso.{b,a,s,v} R X).hom =
    (moduleCatULiftFlattenIso.{a,b,s,v} R X).hom := by
  apply ModuleCat.hom_ext
  ext x
  rfl

private def vertexLiftFlatten.{u,a,b} {V : Type u}
    (K : PreAbstractSimplicialComplex V) :
    VertexMap
      (simplicialComplexULift.{max u a, b} (simplicialComplexULift.{u, a} K))
      (simplicialComplexULift.{u, max a b} K) where
  toFun := fun x => ULift.up x.down.down
  map_face s hs := by
    change ∃ s₁ ∈ (simplicialComplexULift.{u, a} K).faces,
      s₁.image (ULift.up : ULift.{a} V → ULift.{b} (ULift.{a} V)) = s.1 at hs
    rcases hs with ⟨s₁, hs₁, hs₂⟩
    change ∃ t ∈ K.faces, t.image (ULift.up : V → ULift.{a} V) = s₁ at hs₁
    rcases hs₁ with ⟨t, ht, ht₁⟩
    refine ⟨t, ht, ?_⟩
    rw [← hs₂, ← ht₁]
    simp only [Finset.image_image]
    congr 1
    funext x
    rfl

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
  have hchain : (vertexChainMap R flat n).comp (B.comp A) = C := by
    apply Finsupp.lhom_ext
    intro s c
    let x : Fin (n + 1) → V := s.1.orderEmbOfFin s.2.2
    have hx : Finset.univ.image x ∈ K := by
      simpa only [x, Finset.image_orderEmbOfFin_univ] using s.2.1
    have hx₁ : Finset.univ.image (ULift.up ∘ x) ∈ K₁ :=
      (faceLiftTuple_mem_iff.{u,a} K x).2 hx
    have hx₂ : Finset.univ.image (ULift.up ∘ (ULift.up ∘ x)) ∈ K₂ :=
      (faceLiftTuple_mem_iff.{max u a,b} K₁ (ULift.up ∘ x)).2 hx₁
    have hgen : Finsupp.single s c = c • orientedTuple K R x := by
      rw [show orientedTuple K R x = Finsupp.single s (1 : R) from
        orientedTuple_face K R s]
      simp
    rw [hgen]
    simp only [LinearMap.comp_apply, map_smul, ha x hx,
      hb (ULift.up ∘ x) hx₁,
      vertexChainMap_orientedTuple R flat _ hx₂, hf x hx] <;> rfl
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

private theorem homologyOrderFreeULiftIsoIterated_naturality.{u,v,a,b}
    {V W : Type u} {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W}
    (R : Type v) [Ring R] (n : ℕ) (f : VertexMap K L) :
    (ModuleCat.uliftFunctor.{b, max (max u v) a} R).map
        ((ModuleCat.uliftFunctor.{a, max u v} R).map
          (simplicialHomologyMapOrderFree R n f)) ≫
      (homologyOrderFreeULiftIsoIterated.{u,v,a,b} L R n).hom =
    (homologyOrderFreeULiftIsoIterated.{u,v,a,b} K R n).hom ≫
      simplicialHomologyMapOrderFree R n
        (VertexMap.uliftTo.{u, u, max a b, max a b} f) := by
  let Fₐ := ModuleCat.uliftFunctor.{a, max u v} R
  let Fᵦ := ModuleCat.uliftFunctor.{b, max (max u v) a} R
  let F := ModuleCat.uliftFunctor.{max a b, max u v} R
  let flattenK := moduleCatULiftFlattenIso.{a,b,max u v,v} R
    (simplicialHomologyOrderFree K R n)
  let flattenL := moduleCatULiftFlattenIso.{a,b,max u v,v} R
    (simplicialHomologyOrderFree L R n)
  let liftK := simplicialHomologyOrderFreeULiftIso.{u, v, max a b} K R n
  let liftL := simplicialHomologyOrderFreeULiftIso.{u, v, max a b} L R n
  have hflat : Fᵦ.map (Fₐ.map (simplicialHomologyMapOrderFree R n f)) ≫
      flattenL.hom = flattenK.hom ≫
        F.map (simplicialHomologyMapOrderFree R n f) := by
    simpa only [flattenK, flattenL, F, Fₐ, Fᵦ] using
      moduleCatULiftFlattenIso_naturality.{a,b,max u v,v}
        (simplicialHomologyMapOrderFree R n f)
  have hlift := simplicialHomologyOrderFreeULiftIso_naturality_vertexMap.{u, v, max a b}
    R n f
  change (Fᵦ.map (Fₐ.map (simplicialHomologyMapOrderFree R n f)) ≫
      flattenL.hom ≫ liftL.hom) =
    (flattenK.hom ≫ liftK.hom) ≫
      simplicialHomologyMapOrderFree R n
        (VertexMap.uliftTo.{u, u, max a b, max a b} f)
  calc
    _ = (flattenK.hom ≫
          F.map (simplicialHomologyMapOrderFree R n f)) ≫ liftL.hom := by
      rw [hflat]
    _ = (flattenK.hom ≫ liftK.hom) ≫
          simplicialHomologyMapOrderFree R n
            (VertexMap.uliftTo.{u, u, max a b, max a b} f) := by
      rw [Category.assoc, hlift, ← Category.assoc]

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
    (R := R) (n := n) (f := fₗ)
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
    simp only [simplicialHomologyMapOrderFree]
    calc
      _ = simplicialHomologyMap R (VertexMap.comp
            (VertexMap.uliftTo.{max u u',max u u',b,b} fₗ) dL) n := by
          rw [← simplicialHomologyMap_comp]
      _ = simplicialHomologyMap R (VertexMap.comp dK fflat) n := by rw [hv]
      _ = _ := by rw [simplicialHomologyMap_comp]
  calc
    _ = (ModuleCat.uliftFunctor.{b, max (max u v) u'} R).map
          (simplicialHomologyMapOrderFreeCrossUniverse R n f) ≫
        (ModuleCat.uliftFunctor.{b, max (max u' v) u} R).map ul.hom ≫
        ubL.hom ≫ simplicialHomologyMapOrderFree R n dL := by
      rw [← hL]
    _ = (ModuleCat.uliftFunctor.{b, max (max u v) u'} R).map ua.hom ≫
        ubK.hom ≫ simplicialHomologyMapOrderFree R n dK ≫
        simplicialHomologyMapOrderFree R n fflat := by
      dsimp only [simplicialHomologyMapOrderFreeCrossUniverse, fₗ, dK, dL,
        fflat, ua, ul, ubK, ubL]
      simp only [Functor.map_comp, Category.assoc]
      rw [show (ModuleCat.uliftFunctor.{b, max (max u' v) u} R).map ul.inv ≫
          (ModuleCat.uliftFunctor.{b, max (max u' v) u} R).map ul.hom = 𝟙 _ by simp]
      rw [hnat, hmap]
      simp only [Category.assoc]
    _ = (homologyOrderFreeULiftIsoIterated.{u,v,u',b} K R n).hom ≫
        simplicialHomologyMapOrderFree R n fflat := by rw [hK]

private theorem moduleCatULiftSwapIso_homologyOrderFreeULiftIsoIterated.{u,v,a,b}
    {V : Type u} (K : PreAbstractSimplicialComplex V)
    (R : Type v) [Ring R] (n : ℕ) :
    (moduleCatULiftSwapIso.{a,b,max u v,v} R
      (simplicialHomologyOrderFree K R n)).hom ≫
        (homologyOrderFreeULiftIsoIterated.{u,v,b,a} K R n).hom =
      (homologyOrderFreeULiftIsoIterated.{u,v,a,b} K R n).hom := by
  simp only [homologyOrderFreeULiftIsoIterated, Iso.trans_hom, Category.assoc]
  rw [moduleCatULiftSwapIso_flatten]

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
    calc
      _ = simplicialHomologyMapOrderFree R n (VertexMap.comp fflat gflat) := by
        simp only [simplicialHomologyMapOrderFree]
        rw [← simplicialHomologyMap_comp]
      _ = _ := by rw [heq]
  apply (cancel_mono I_M.hom)
  calc
    Ffg.map (simplicialHomologyMapOrderFreeCrossUniverse R n (VertexMap.comp f g)) ≫
        I_M.hom =
      I_K.hom ≫ simplicialHomologyMapOrderFree R n fgflat := hcomp
    _ = eK.hom ≫ Ff.map (simplicialHomologyMapOrderFreeCrossUniverse R n f) ≫
        eL.hom ≫ Fg.map (simplicialHomologyMapOrderFreeCrossUniverse R n g) ≫
        eM.hom ≫ I_M.hom := by
      rw [moduleCatULiftSwapIso_homologyOrderFreeULiftIsoIterated
        (R := R) (n := n) (K := M), hg, moduleCatULiftSwapIso_homologyOrderFreeULiftIsoIterated
        (R := R) (n := n) (K := L), hf,
        moduleCatULiftSwapIso_homologyOrderFreeULiftIsoIterated
          (R := R) (n := n) (K := K)]
      rw [hmaps]

end

end TDA.Simplicial
