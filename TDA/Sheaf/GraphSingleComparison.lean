import TDA.Sheaf.BandIntervalMaps
import TDA.Sheaf.BaseChangePasting
import TDA.Sheaf.CorrespondenceComposition

/-!
# Degree-zero comparisons for graph correspondences

For two self-maps, composition of their graph correspondences acts on sheaves in degree
zero through the ordinary inverse-image compositor. For two additive functors, the paired
comparison composes their right-derived comparisons.
-/

noncomputable section

open CategoryTheory Limits TopCat DerivedCategory

namespace TDA.Sheaf

-- Use the same smallness instance in the terms of the cochain and derived comparisons.
attribute [local instance 2000] UnivLE.self

variable (k : Type) [Ring k]
set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "Sh[" X "]" => TopologicalSheaf Mod X
local notation "P[" f "]" => TopologicalSheaf.pullback Mod f
local notation "R[" f "]" => TopologicalSheaf.pushforward Mod f

variable {X Y : TopCat.{0}}

private theorem graphBaseChange (g : X ⟶ Y) (M : Sh[Y]) :
    (baseChangeSheaf k (show g ≫ 𝟙 Y = 𝟙 X ≫ g from rfl)).app M = 𝟙 ((P[g]).obj M) := by
  let A := TopologicalSheaf.pullbackPushforwardAdjunction Mod g
  let f : (P[g]).obj M ⟶ (P[g]).obj M :=
    (baseChangeSheaf k (show g ≫ 𝟙 Y = 𝟙 X ≫ g from rfl)).app M
  change f = 𝟙 _
  apply (A.homEquiv M ((P[g]).obj M)).injective
  change A.unit.app M ≫ (R[g]).map f = A.unit.app M ≫ (R[g]).map (𝟙 _)
  rw [CategoryTheory.Functor.map_id]
  have e := unit_baseChangeSheaf k (show g ≫ 𝟙 Y = 𝟙 X ≫ g from rfl) M
  exact e

section

variable {C D E D' : Type*} [Category* C] [Category* D] [Category* E] [Category* D']
  [Abelian C] [Abelian D] [Abelian E] [Abelian D']
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [HasDerivedCategory D']
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives D']
local notation "S[" X "]" => Plus.singleFunctor X 0
private abbrev singleComparisonAt (F : C ⥤ D) [F.Additive] (A : C) :=
  (singleRightDerivedFunctorPlusComparison F 0).app A

/-- The comparison from the composite in degree zero to the successive right derived functors. -/
abbrev pairedSingleComparison (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (A : C) :
    S[E].obj (G.obj (F.obj A)) ⟶ G.rightDerivedFunctorPlus.obj
      (F.rightDerivedFunctorPlus.obj (S[C].obj A)) :=
  singleComparisonAt G (F.obj A) ≫ G.rightDerivedFunctorPlus.map (singleComparisonAt F A)

private abbrev pairedCochainComparison (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    (K : CochainComplex.Plus C) :
    Plus.Q.obj ((F ⋙ G).mapCochainComplexPlus.obj K) ⟶
      G.rightDerivedFunctorPlus.obj (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) :=
  G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
    G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)

private theorem liftPairedComparison (F : C ⥤ D) (G : D ⥤ E) (F' : C ⥤ D') (G' : D' ⥤ E)
    [F.Additive] [G.Additive] [F'.Additive] [G'.Additive] (A : C)
    (t : F ⋙ G ⟶ F' ⋙ G') (v : F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ⟶
      F'.rightDerivedFunctorPlus ⋙ G'.rightDerivedFunctorPlus)
    (h : pairedCochainComparison F G (singlePlus 0 A) ≫ v.app (Plus.Q.obj (singlePlus 0 A)) =
      Plus.Q.map (t.mapCochainComplexPlus.app (singlePlus 0 A)) ≫
        pairedCochainComparison F' G' (singlePlus 0 A)) :
    pairedSingleComparison F G A ≫ v.app (S[C].obj A) =
      S[E].map (t.app A) ≫ pairedSingleComparison F' G' A := by
  have e := singleRightDerivedComparison_naturality t v A _ _ h
  unfold pairedSingleComparison singleComparisonAt
  rw [BandConvolution.singleComparison_comp_fac, BandConvolution.singleComparison_comp_fac]
  simpa only [pairedCochainComparison, Category.assoc] using e

end

private theorem cancelUnits
    {AX AY AH AB DX DY DH DB : Type*}
    [Category* AX] [Category* AY] [Category* AH] [Category* AB]
    [Category* DX] [Category* DY] [Category* DH] [Category* DB]
    (QX : AX ⥤ DX) (QY : AY ⥤ DY) (QH : AH ⥤ DH) (QB : AB ⥤ DB)
    (F : AX ⥤ AY) (G : AY ⥤ AB) (L : AX ⥤ AH) (R : AH ⥤ AB)
    (F' : DX ⥤ DY) (G' : DY ⥤ DB) (L' : DX ⥤ DH) (R' : DH ⥤ DB)
    (f : F ⋙ QY ⟶ QX ⋙ F') (g : G ⋙ QB ⟶ QY ⋙ G')
    (l : L ⋙ QH ⟶ QX ⋙ L') (d : R ⋙ QB ⟶ QH ⋙ R')
    (b : F ⋙ G ⟶ L ⋙ R) (v : F' ⋙ G' ⟶ L' ⋙ R') (K : AX)
    [IsIso (g.app (F.obj K))]
    (e : G'.map (f.app K) ≫ v.app (QX.obj K) =
      inv (g.app (F.obj K)) ≫ QB.map (b.app K) ≫ d.app (L.obj K) ≫ R'.map (l.app K)) :
    (g.app (F.obj K) ≫ G'.map (f.app K)) ≫ v.app (QX.obj K) =
      QB.map (b.app K) ≫ d.app (L.obj K) ≫ R'.map (l.app K) := by
  rw [Category.assoc, e, IsIso.hom_inv_id_assoc]

private theorem baseChange_cancelUnit {A B H U : TopCat.{0}}
    [HasDerivedCategory Sh[A]] [HasDerivedCategory Sh[B]]
    [HasDerivedCategory Sh[H]] [HasDerivedCategory Sh[U]]
    (q : A ⟶ U) (g : B ⟶ U) (l : H ⟶ A) (d : H ⟶ B)
    (w : l ≫ q = d ≫ g) (K : CochainComplex.Plus Sh[A]) :
    ((P[g]).rightDerivedFunctorPlusUnit.app ((R[q]).mapCochainComplexPlus.obj K) ≫
      (pullbackPlus k g).map ((R[q]).rightDerivedFunctorPlusUnit.app K)) ≫
        (baseChange k w).app (Plus.Q.obj K) =
      Plus.Q.map ((baseChangeCochain k w).app K) ≫
        (R[d]).rightDerivedFunctorPlusUnit.app ((P[l]).mapCochainComplexPlus.obj K) ≫
        (pushforwardPlus k d).map ((P[l]).rightDerivedFunctorPlusUnit.app K) :=
  cancelUnits Plus.Q Plus.Q Plus.Q Plus.Q
    (R[q]).mapCochainComplexPlus (P[g]).mapCochainComplexPlus
    (P[l]).mapCochainComplexPlus (R[d]).mapCochainComplexPlus
    (pushforwardPlus k q) (pullbackPlus k g) (pullbackPlus k l) (pushforwardPlus k d)
    (R[q]).rightDerivedFunctorPlusUnit (P[g]).rightDerivedFunctorPlusUnit
    (P[l]).rightDerivedFunctorPlusUnit (R[d]).rightDerivedFunctorPlusUnit
    (baseChangeCochain k w) (baseChange k w) K (baseChange_app_Q k w K)

private theorem baseChange_cochainAlong {A B H U : TopCat.{0}}
    [HasDerivedCategory Sh[A]] [HasDerivedCategory Sh[B]]
    [HasDerivedCategory Sh[H]] [HasDerivedCategory Sh[U]]
    (q : A ⟶ U) (g : B ⟶ U)
    (l : H ⟶ A) (d : H ⟶ B) (w : l ≫ q = d ≫ g) (τ : R[q] ⋙ P[g] ⟶ P[l] ⋙ R[d])
    (v : pushforwardPlus k q ⋙ pullbackPlus k g ⟶ pullbackPlus k l ⋙ pushforwardPlus k d)
    (ht : τ = baseChangeSheaf k w) (hv : v = baseChange k w) (K : CochainComplex.Plus Sh[A]) :
    pairedCochainComparison (R[q]) (P[g]) K ≫ v.app (Plus.Q.obj K) =
      Plus.Q.map (τ.mapCochainComplexPlus.app K) ≫ pairedCochainComparison (P[l]) (R[d]) K := by
  subst v
  have e : (baseChangeCochain k w).app K = τ.mapCochainComplexPlus.app K := by
    ext n : 2
    subst τ
    exact baseChangeCochain_app_hom_f k w K n
  rw [← e]
  exact baseChange_cancelUnit k q g l d w K

private theorem baseChange_singleAlong {A B H U : TopCat.{0}}
    [HasDerivedCategory Sh[A]] [HasDerivedCategory Sh[B]]
    [HasDerivedCategory Sh[H]] [HasDerivedCategory Sh[U]]
    (q : A ⟶ U) (g : B ⟶ U)
    (l : H ⟶ A) (d : H ⟶ B) (w : l ≫ q = d ≫ g) (τ : R[q] ⋙ P[g] ⟶ P[l] ⋙ R[d])
    (v : pushforwardPlus k q ⋙ pullbackPlus k g ⟶ pullbackPlus k l ⋙ pushforwardPlus k d)
    (ht : τ = baseChangeSheaf k w) (hv : v = baseChange k w) (M : Sh[A]) :
    pairedSingleComparison (R[q]) (P[g]) M ≫ v.app ((Plus.singleFunctor _ 0).obj M) =
      (Plus.singleFunctor _ 0).map (τ.app M) ≫
        pairedSingleComparison (P[l]) (R[d]) M :=
  liftPairedComparison (R[q]) (P[g]) (P[l]) (R[d]) M τ v
    (baseChange_cochainAlong k q g l d w τ v ht hv (singlePlus 0 M))

private theorem baseChange_single {A B H U : TopCat.{0}}
    [HasDerivedCategory Sh[A]] [HasDerivedCategory Sh[B]]
    [HasDerivedCategory Sh[H]] [HasDerivedCategory Sh[U]]
    (q : A ⟶ U) (g : B ⟶ U)
    (l : H ⟶ A) (d : H ⟶ B) (w : l ≫ q = d ≫ g) (M : Sh[A]) :
    pairedSingleComparison (R[q]) (P[g]) M ≫ (baseChange k w).app ((Plus.singleFunctor _ 0).obj M) =
      (Plus.singleFunctor _ 0).map ((baseChangeSheaf k w).app M) ≫
        pairedSingleComparison (P[l]) (R[d]) M :=
  baseChange_singleAlong k q g l d w (baseChangeSheaf k w) (baseChange k w) rfl rfl M

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D]
local notation "S[" X "]" => Plus.singleFunctor X 0
private theorem liftCompositeComparison (F : C ⥤ D) (G : D ⥤ E) (J : C ⥤ E)
    [F.Additive] [G.Additive] [J.Additive] (A : C)
    (t : F ⋙ G ⟶ J) (v : F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ⟶
      J.rightDerivedFunctorPlus)
    (h : pairedCochainComparison F G (singlePlus 0 A) ≫ v.app (Plus.Q.obj (singlePlus 0 A)) =
      Plus.Q.map (t.mapCochainComplexPlus.app (singlePlus 0 A)) ≫
        J.rightDerivedFunctorPlusUnit.app (singlePlus 0 A)) :
    pairedSingleComparison F G A ≫ v.app (S[C].obj A) =
      S[E].map (t.app A) ≫ singleComparisonAt J A := by
  have e := singleRightDerivedComparison_naturality t v A _ _ h
  unfold pairedSingleComparison singleComparisonAt
  rw [BandConvolution.singleComparison_comp_fac, singleRightDerivedFunctorPlusComparison_app J]
  simpa only [pairedCochainComparison, Category.assoc] using e

end

section

variable {X Y Z : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]

private theorem pull_single (f : X ⟶ Y) (g : Y ⟶ Z) (M : Sh[Z]) :
    pairedSingleComparison (P[g]) (P[f]) M ≫
        (pullbackPlusCompIso k f g).hom.app ((Plus.singleFunctor _ 0).obj M) =
      (Plus.singleFunctor _ 0).map ((pullbackCompIso k f g).hom.app M) ≫
        singleComparisonAt (P[f ≫ g]) M := by
  apply liftCompositeComparison (P[g]) (P[f]) (P[f ≫ g]) M (pullbackCompIso k f g).hom
    (pullbackPlusCompIso k f g).hom
  let K := singlePlus 0 M
  exact (Category.assoc _ _ _).trans (pullbackPlusCompIso_hom_fac_app k f g K)

private theorem push_single (f : X ⟶ Y) (g : Y ⟶ Z) (M : Sh[X]) :
    pairedSingleComparison (R[f]) (R[g]) M ≫
        (pushforwardPlusCompIso k f g).inv.app ((Plus.singleFunctor _ 0).obj M) =
      (Plus.singleFunctor _ 0).map ((pushforwardCompIso k f g).hom.app M) ≫
        singleComparisonAt (R[f ≫ g]) M := by
  apply liftCompositeComparison (R[f]) (R[g]) (R[f ≫ g]) M (pushforwardCompIso k f g).hom
    (pushforwardPlusCompIso k f g).inv
  let K := singlePlus 0 M
  let e := (pushforwardPlusCompIso k f g).app (Plus.Q.obj K)
  have eq : (R[f ≫ g]).rightDerivedFunctorPlusUnit.app K ≫ e.hom =
      pairedCochainComparison (R[f]) (R[g]) K := pushforwardPlusComp_fac_app k f g K
  rw [← eq]
  change (_ ≫ e.hom) ≫ e.inv = Plus.Q.map (𝟙 _) ≫ _
  rw [Category.assoc, e.hom_inv_id, Category.comp_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

end

section

open DerivedCategory
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]
omit [EnoughInjectives C] in
private theorem component_Q (A : C) :
    (singleFunctorIsoCompQPlus C 0).app A = singleFunctorIsoQ 0 A := by
  apply Iso.ext
  apply Plus.ι.map_injective
  simp [singleFunctorIsoCompQPlus, singleFunctorIsoQ]
  simp only [Functor.FullyFaithful.ofFullyFaithful]
  exact congrArg (fun m => (Plus.ι.preimage (X := (Plus.singleFunctor C 0).obj A)
    (Y := Plus.Q.obj (singlePlus 0 A)) ((Plus.singleFunctorιIso C 0).hom.app A ≫ m)).hom)
    (Category.comp_id ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app A))

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D] in
private theorem component_term (F : C ⥤ D) [F.Additive] (A : C) :
    (singlePlusFunctorCompIso F 0).inv.app A =
      ((CochainComplex.Plus.fullyFaithfulι D).preimageIso
        (X := F.mapCochainComplexPlus.obj (singlePlus 0 A)) (Y := singlePlus 0 (F.obj A))
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app A)).inv := by
  apply (CochainComplex.Plus.ι D).map_injective
  rw [singlePlusFunctorCompIso_inv_app_ι_map]
  rfl

omit [EnoughInjectives D] in
private theorem comparison_inv_single (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (A : C) :
    (singleRightDerivedFunctorPlusComparison F 0).app A =
      (rightDerivedFunctorPlusSingleIso F 0 A).inv := by
  rw [singleRightDerivedFunctorPlusComparison_app]
  change ((singleFunctorIsoCompQPlus D 0).app (F.obj A)).hom ≫
      Plus.Q.map ((singlePlusFunctorCompIso F 0).inv.app A) ≫
      F.rightDerivedFunctorPlusUnit.app (singlePlus 0 A) ≫
      F.rightDerivedFunctorPlus.map (((singleFunctorIsoCompQPlus C 0).app A).inv) = _
  rw [component_Q, component_Q, component_term]
  simp [rightDerivedFunctorPlusSingleIso, Category.assoc]

end

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D]
  [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D]
local notation "S[" X "]" => Plus.singleFunctor X 0

/-- Transport an ordinary map out of the first functor through the single-object
comparisons of two exact functors. -/
theorem pairedSingleComparison_exact_map (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (A : C) (B : D) (m : F.obj A ⟶ B) :
    pairedSingleComparison F G A ≫ G.rightDerivedFunctorPlus.map
        ((rightDerivedFunctorPlusSingleIso F 0 A).hom ≫ S[D].map m) ≫
        (rightDerivedFunctorPlusSingleIso G 0 B).hom = S[E].map (G.map m) := by
  let R := G.rightDerivedFunctorPlus
  let e := rightDerivedFunctorPlusSingleIso F 0 A
  let a := singleComparisonAt G (F.obj A)
  let c := rightDerivedFunctorPlusSingleIso G 0 B
  let s := S[E].map (G.map m)
  have hn : s ≫ c.inv = a ≫ R.map (S[D].map m) := by
    rw [← comparison_inv_single]
    exact (singleRightDerivedFunctorPlusComparison G 0).naturality m
  have hp : pairedSingleComparison F G A = a ≫ R.map e.inv :=
    congrArg (fun t => a ≫ R.map t) (comparison_inv_single F A)
  rw [hp, Category.assoc, ← R.map_comp_assoc, e.inv_hom_id_assoc,
    ← reassoc_of% hn, c.inv_hom_id, Category.comp_id]

/-- The paired comparison is natural in the input object. -/
theorem pairedSingleComparison_naturality (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    {A B : C} (f : A ⟶ B) :
    S[E].map (G.map (F.map f)) ≫ pairedSingleComparison F G B =
      pairedSingleComparison F G A ≫
        (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).map (S[C].map f) := by
  let c := singleRightDerivedFunctorPlusComparison F 0
  let d := singleRightDerivedFunctorPlusComparison G 0
  let R := G.rightDerivedFunctorPlus
  have e : S[E].map (G.map (F.map f)) ≫ d.app (F.obj B) =
      d.app (F.obj A) ≫ R.map (S[D].map (F.map f)) := d.naturality _
  have g : S[D].map (F.map f) ≫ c.app B =
      c.app A ≫ F.rightDerivedFunctorPlus.map (S[C].map f) := c.naturality f
  change _ ≫ d.app _ ≫ R.map (c.app _) =
    (d.app _ ≫ R.map (c.app _)) ≫ R.map (F.rightDerivedFunctorPlus.map (S[C].map f))
  rw [← Category.assoc, e, Category.assoc, ← R.map_comp, g, R.map_comp, Category.assoc]

/-- The paired comparison is invertible for exact functors. -/
theorem isIso_pairedSingleComparison (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (A : C) :
    IsIso (pairedSingleComparison F G A) := by
  unfold pairedSingleComparison singleComparisonAt
  infer_instance

end

private theorem pasteGraphComparisons {D : Type*} [Category* D] (J Y : D ⥤ D)
    (v : J ⋙ Y ⟶ Y ⋙ J) (push : J ⋙ J ⟶ J) {A B T X Z : D}
    (x : A ⟶ X) (b : B ⟶ Y.obj A) (c : T ⟶ Z)
    (jA : A ⟶ J.obj A) (jB : B ⟶ J.obj B) (jT : T ⟶ J.obj T)
    (m : Y.obj X ⟶ Z) (u : B ⟶ T)
    (bc : (b ≫ Y.map jA) ≫ v.app A = jB ≫ J.map b)
    (hp : (jB ≫ J.map jB) ≫ push.app B = jB)
    (hm : (b ≫ Y.map x) ≫ m = u ≫ c)
    (hj : jB ≫ J.map u = u ≫ jT) :
    (jB ≫ J.map b) ≫ J.map (Y.map (jA ≫ J.map x)) ≫
      (J.map (v.app X) ≫ push.app (Y.obj X) ≫ J.map m) = u ≫ jT ≫ J.map c := by
  have n := v.naturality x
  change Y.map (J.map x) ≫ v.app X = v.app A ≫ J.map (Y.map x) at n
  have h : b ≫ Y.map (jA ≫ J.map x) ≫ v.app X = jB ≫ J.map (b ≫ Y.map x) := by
    simp only [Y.map_comp, J.map_comp, Category.assoc]
    rw [n]
    simpa only [Category.assoc] using congrArg (· ≫ J.map (Y.map x)) bc
  have z := push.naturality (b ≫ Y.map x)
  change J.map (J.map (b ≫ Y.map x)) ≫ push.app (Y.obj X) =
    push.app B ≫ J.map (b ≫ Y.map x) at z
  calc
    _ = jB ≫ J.map (b ≫ Y.map (jA ≫ J.map x) ≫ v.app X) ≫
          push.app (Y.obj X) ≫ J.map m := by simp only [J.map_comp, Category.assoc]
    _ = jB ≫ J.map jB ≫ push.app B ≫ J.map (b ≫ Y.map x) ≫ J.map m := by
      rw [h, J.map_comp, Category.assoc, reassoc_of% z]
    _ = jB ≫ J.map ((b ≫ Y.map x) ≫ m) := by
      simpa only [J.map_comp, Category.assoc] using congrArg (· ≫ J.map (b ≫ Y.map x) ≫ J.map m) hp
    _ = _ := by rw [hm, J.map_comp, ← Category.assoc, hj, Category.assoc]

section

variable {X : TopCat.{0}} [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]

private theorem cancelMappedId {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {U : C} {X : D} {m : U ⟶ U} (hm : m = 𝟙 U) {x y : F.obj U ⟶ X}
    (h : x = F.map m ≫ y) : x = y := by
  subst m
  simpa only [F.map_id, Category.id_comp] using h

private theorem useChain {D : Type*} [Category* D] {A B C E : D}
    (p : A ⟶ B) (q : B ⟶ C) {v w : C ⟶ E} (hv : v = w) {t : A ⟶ E}
    (h : p ≫ q ≫ w = t) : p ≫ q ≫ v = t := by rw [hv, h]

private theorem graphBaseChange_single (g : X ⟶ X) (N : TopologicalSheaf Mod X) :
    pairedSingleComparison (R[𝟙 X]) (P[g]) N ≫
        (baseChange k (show g ≫ 𝟙 X = 𝟙 X ≫ g from rfl)).app ((Plus.singleFunctor _ 0).obj N) =
      pairedSingleComparison (P[g]) (R[𝟙 X]) N := by
  have e := baseChange_single k (𝟙 X) g g (𝟙 X) (show g ≫ 𝟙 X = 𝟙 X ≫ g from rfl) N
  exact cancelMappedId (Plus.singleFunctor _ 0) (graphBaseChange k g N) e

private theorem graphPushforward_single (N : TopologicalSheaf Mod X) :
    pairedSingleComparison (R[𝟙 X]) (R[𝟙 X]) N ≫
        (pushforwardPlusCompIso k (𝟙 X) (𝟙 X)).inv.app ((Plus.singleFunctor _ 0).obj N) =
      singleComparisonAt (R[𝟙 X]) N := by
  have e := push_single k (𝟙 X) (𝟙 X) N
  exact cancelMappedId (Plus.singleFunctor _ 0)
    (m := (pushforwardCompIso k (𝟙 X) (𝟙 X)).hom.app N) rfl e

/-- On a sheaf in degree zero, the composition map for two graphs intertwines the paired
comparisons with the ordinary inverse-image composition isomorphism. -/
theorem corrCompToChain_graph_singleComparison (f g : X ⟶ X) (M : TopologicalSheaf Mod X) :
    pairedSingleComparison (P[g]) (R[𝟙 X]) ((P[f]).obj M) ≫
      (pullbackPlus k g ⋙ pushforwardPlus k (𝟙 X)).map (pairedSingleComparison (P[f]) (R[𝟙 X]) M) ≫
      (corrCompToChain k f (𝟙 X) g (𝟙 X) g (𝟙 X) rfl).app ((Plus.singleFunctor _ 0).obj M) =
    (Plus.singleFunctor _ 0).map ((pullbackCompIso k g f).hom.app M) ≫
      pairedSingleComparison (P[g ≫ f]) (R[𝟙 X]) M := by
  let S := Plus.singleFunctor (TopologicalSheaf Mod X) 0
  let J := pushforwardPlus k (𝟙 X)
  let Y := pullbackPlus k g
  let A := (P[f]).obj M
  let B := (P[g]).obj A
  let T := (P[g ≫ f]).obj M
  let u := (pullbackCompIso k g f).hom.app M
  let v := baseChange k (show g ≫ 𝟙 X = 𝟙 X ≫ g from rfl)
  let z := (pushforwardPlusCompIso k (𝟙 X) (𝟙 X)).inv
  let m := (pullbackPlusCompIso k g f).hom.app (S.obj M)
  have hj : singleComparisonAt (R[𝟙 X]) B ≫ J.map (S.map u) =
      S.map u ≫ singleComparisonAt (R[𝟙 X]) T :=
    ((singleRightDerivedFunctorPlusComparison (R[𝟙 X]) 0).naturality u).symm
  apply useChain _ _ (corrCompToChain_app_whisker k f (𝟙 X) g (𝟙 X) g (𝟙 X) rfl (S.obj M))
  exact pasteGraphComparisons J Y v z
    (singleComparisonAt (P[f]) M) (singleComparisonAt (P[g]) A)
    (singleComparisonAt (P[g ≫ f]) M)
    (singleComparisonAt (R[𝟙 X]) A) (singleComparisonAt (R[𝟙 X]) B)
    (singleComparisonAt (R[𝟙 X]) T) m (S.map u)
    (graphBaseChange_single k g A) (graphPushforward_single k B) (pull_single k g f M) hj

end

end TDA.Sheaf
