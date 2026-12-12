import TDA.Sheaf.RightDerivedHomology

/-!
# Naturality of homology of derived single objects

A comparison on single complexes induces the same comparison on their derived objects.
In degree zero, the natural isomorphism for a left exact additive functor identifies
the map induced by a natural transformation with its value on the original object.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits

namespace TDA.Sheaf

/-- The inverse single-complex identification on the underlying cochain complex. -/
theorem singlePlusFunctorCompIso_inv_app_ι_map {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] (A : C) :
    (CochainComplex.Plus.ι D).map ((singlePlusFunctorCompIso F 0).inv.app A) =
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A := by
  simp [singlePlusFunctorCompIso, Functor.mapCochainComplexSingleFunctor]
  rfl

/-- The single-complex identification of a composite functor factors through those of its
constituent functors. -/
theorem singlePlusFunctorCompIso_inv_app_comp {C D E : Type*}
    [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (A : C) :
    (singlePlusFunctorCompIso (F ⋙ G) 0).inv.app A =
      (singlePlusFunctorCompIso G 0).inv.app (F.obj A) ≫
        G.mapCochainComplexPlus.map ((singlePlusFunctorCompIso F 0).inv.app A) := by
  apply (CochainComplex.Plus.ι E).map_injective
  simp only [Functor.map_comp, singlePlusFunctorCompIso_inv_app_ι_map]
  have he : (CochainComplex.Plus.ι E).map
      (G.mapCochainComplexPlus.map ((singlePlusFunctorCompIso F 0).inv.app A)) =
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((CochainComplex.Plus.ι D).map ((singlePlusFunctorCompIso F 0).inv.app A)) := rfl
  rw [he, singlePlusFunctorCompIso_inv_app_ι_map]
  exact HomologicalComplex.singleMapHomologicalComplex_comp_inv_app F G (ComplexShape.up ℤ) 0 A

private theorem singleTermwise_app {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (A : C) :
    (singlePlusFunctorCompIso F 0).inv.app A ≫
      (NatTrans.mapCochainComplexPlus τ).app (singlePlus 0 A) =
        (singlePlusFunctor D 0).map (τ.app A) ≫ (singlePlusFunctorCompIso G 0).inv.app A := by
  apply (CochainComplex.Plus.ι D).map_injective
  simp only [Functor.map_comp, singlePlusFunctorCompIso_inv_app_ι_map]
  change (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A ≫
      (τ.mapHomologicalComplex _).app _ = _
  rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj, Iso.inv_hom_id_app_assoc]
  rfl

/-- A commuting square on single complexes descends to the derived single objects. -/
theorem singleRightDerivedComparison_naturality {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] {R S : Plus C ⥤ Plus D}
    (τ : F ⟶ G) (ρ : R ⟶ S) (A : C)
    (α : Plus.Q.obj (F.mapCochainComplexPlus.obj (singlePlus 0 A)) ⟶
      R.obj (Plus.Q.obj (singlePlus 0 A)))
    (β : Plus.Q.obj (G.mapCochainComplexPlus.obj (singlePlus 0 A)) ⟶
      S.obj (Plus.Q.obj (singlePlus 0 A)))
    (h : α ≫ ρ.app (Plus.Q.obj (singlePlus 0 A)) =
      Plus.Q.map ((τ.mapCochainComplexPlus).app (singlePlus 0 A)) ≫ β) :
    ((singleFunctorIsoCompQPlus D 0).hom.app (F.obj A) ≫
      Plus.Q.map ((singlePlusFunctorCompIso F 0).inv.app A) ≫ α ≫
      R.map ((singleFunctorIsoCompQPlus C 0).inv.app A)) ≫
        ρ.app ((Plus.singleFunctor C 0).obj A) =
      (Plus.singleFunctor D 0).map (τ.app A) ≫
        (singleFunctorIsoCompQPlus D 0).hom.app (G.obj A) ≫
        Plus.Q.map ((singlePlusFunctorCompIso G 0).inv.app A) ≫ β ≫
        S.map ((singleFunctorIsoCompQPlus C 0).inv.app A) := by
  simp only [Category.assoc]
  rw [ρ.naturality, reassoc_of% h, ← Functor.map_comp_assoc, singleTermwise_app,
    Functor.map_comp, Category.assoc]
  have hn := (singleFunctorIsoCompQPlus D 0).hom.naturality (τ.app A)
  exact ((reassoc_of% hn) _).symm

/-- Apply degree-zero homology to a commuting square whose sources are single objects. -/
theorem homologyZero_single_comparison_naturality {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {A B : C} {X Y : Plus C}
    (f : A ⟶ B) (g : X ⟶ Y)
    (c : (Plus.singleFunctor C 0).obj A ⟶ X)
    (d : (Plus.singleFunctor C 0).obj B ⟶ Y)
    (h : c ≫ g = (Plus.singleFunctor C 0).map f ≫ d) :
    ((singleFunctorCompHomologyFunctorIsoPlus C 0).inv.app A ≫
        (Plus.homologyFunctor C 0).map c) ≫ (Plus.homologyFunctor C 0).map g =
      f ≫ (singleFunctorCompHomologyFunctorIsoPlus C 0).inv.app B ≫
        (Plus.homologyFunctor C 0).map d := by
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp]
  have hn := (singleFunctorCompHomologyFunctorIsoPlus C 0).inv.naturality f
  exact ((reassoc_of% hn) _).symm

/-- The degree-zero comparison for additive left exact functors is natural in the functor.
For `τ : F ⟶ G`, the map `H⁰(Rτ(X[0]))` corresponds to `τ.app X`. -/
@[reassoc]
theorem homologyZeroRightDerivedSingleIso_inv_naturality
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    {F G : C ⥤ D} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (τ : F ⟶ G) (A : C) :
    (homologyZeroRightDerivedSingleIso F).inv.app A ≫
        (Plus.homologyFunctor D 0).map
          (τ.rightDerivedFunctorPlus.app ((Plus.singleFunctor C 0).obj A)) =
      τ.app A ≫ (homologyZeroRightDerivedSingleIso G).inv.app A := by
  have h :
      (singleRightDerivedFunctorPlusComparison F 0).app A ≫
          τ.rightDerivedFunctorPlus.app ((Plus.singleFunctor C 0).obj A) =
        (Plus.singleFunctor D 0).map (τ.app A) ≫
          (singleRightDerivedFunctorPlusComparison G 0).app A := by
    rw [singleRightDerivedFunctorPlusComparison_app, singleRightDerivedFunctorPlusComparison_app]
    exact singleRightDerivedComparison_naturality τ τ.rightDerivedFunctorPlus A _ _
      (τ.rightDerivedFunctorPlus_fac_app (singlePlus 0 A))
  simp only [homologyZeroRightDerivedSingleIso_inv, toHomologyZeroRightDerivedSingle_app]
  exact homologyZero_single_comparison_naturality _ _ _ _ h

end TDA.Sheaf
