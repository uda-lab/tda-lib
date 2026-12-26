import Mathlib.Analysis.Convex.Basic
import TDA.Sheaf.BandIntervalDegreeOne
import TDA.Sheaf.BandThickening
import TDA.Sheaf.IntervalFibration
import TDA.Sheaf.OpenDerivedSections

/-!
# Derived sections of a band convolution on an open window

The tube over an order-connected open window retracts over the first coordinate onto
a section of the projection to the thickened window. The derived unit on a product with
the compact unit interval identifies the restrictions at the endpoints of this deformation.

Consequently the pullback of an injective sheaf to the band is acyclic for sections on
the tube. The underived thickening formula then induces the comparison on cochain models.
This description identifies the maps for changes of window and radius.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory Limits TopologicalSpace Opposite

namespace TDA.Sheaf.BandConvolution

variable (k : Type) [Ring k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

private abbrev cylinder (X : TopCat.{0}) := TopCat.of (X × Set.Icc (0 : ℝ) 1)

private def cylinderProj (X : TopCat.{0}) : cylinder X ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private def atTime (X : TopCat.{0}) (t : Set.Icc (0 : ℝ) 1) : X ⟶ cylinder X :=
  TopCat.ofHom ⟨fun x => (x, t), continuous_id.prodMk continuous_const⟩

private def cylinderFibration (X : TopCat.{0}) : IntervalFibration (cylinderProj X) where
  t := ⟨fun z => z.2.1, continuous_subtype_val.comp continuous_snd⟩
  isInducing := Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  isClosedMap := isClosedMap_fst_of_compactSpace
  lo := fun _ => 0
  hi := fun _ => 1
  e x := TopCat.ofHom ⟨fun t => (x, t), continuous_const.prodMk continuous_id⟩
  isFibreParam _ := {
    comp_eq := rfl
    t_apply := fun _ => rfl
    mem_range := fun z h => ⟨z.2, Prod.ext h.symm rfl⟩ }

section Over

variable {B X Y Z : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]

private abbrev spanSections (a : X ⟶ B) := pullbackPlus k a ⋙ pushforwardPlus k (toPt X)

private def overRestr (f : X ⟶ Y) (a : Y ⟶ B) (b : X ⟶ B) (w : f ≫ a = b) :
    spanSections k a ⟶ spanSections k b :=
  corrRestr k f a (toPt Y) ≫ (congrIsoOfEq (spanSections k) w).hom

private theorem overRestr_id (a : X ⟶ B) : overRestr k (𝟙 X) a a rfl = 𝟙 _ := by
  change corrRestr k (𝟙 X) a (toPt X) ≫ 𝟙 _ = _
  rw [Category.comp_id, corrRestr_id]

private theorem overRestr_comp (f : X ⟶ Y) (g : Y ⟶ Z) (c : Z ⟶ B) (b : Y ⟶ B)
    (a : X ⟶ B) (wg : g ≫ c = b) (wf : f ≫ b = a) :
    overRestr k g c b wg ≫ overRestr k f b a wf =
      overRestr k (f ≫ g) c a (by rw [Category.assoc, wg, wf]) := by
  subst b
  subst a
  have hg : overRestr k g c (g ≫ c) rfl = corrRestr k g c (toPt Z) := Category.comp_id _
  have hf : overRestr k f (g ≫ c) (f ≫ g ≫ c) rfl =
      corrRestr k f (g ≫ c) (g ≫ toPt Z) := Category.comp_id _
  have hfg : overRestr k (f ≫ g) c (f ≫ g ≫ c) (Category.assoc f g c) =
      corrRestr k (f ≫ g) c (toPt Z) := Category.comp_id _
  rw [hg, hf, hfg]
  exact corrRestr_comp k f g c (toPt Z)

private theorem overRestr_congr {f g : X ⟶ Y} (e : f = g) (b : Y ⟶ B) (a : X ⟶ B)
    (wf : f ≫ b = a) (wg : g ≫ b = a) :
    overRestr k f b a wf = overRestr k g b a wg := by subst g; rfl

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (cylinder X))]

private theorem overRestr_endpoints (a : X ⟶ B) (s t : Set.Icc (0 : ℝ) 1) :
    overRestr k (atTime X s) (cylinderProj X ≫ a) a rfl =
      overRestr k (atTime X t) (cylinderProj X ≫ a) a rfl := by
  let instFibres (y : X) : HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc ((cylinderFibration X).lo y)
      ((cylinderFibration X).hi y)))) := HasDerivedCategory.standard _
  have := (cylinderFibration X).isIso_derivedUnit k (fun _ => zero_le_one)
  have := isIso_corrRestr_of_isIso_derivedUnit k (cylinderProj X) a (toPt X)
  let u := overRestr k (cylinderProj X) a (cylinderProj X ≫ a) rfl
  have hu : u = corrRestr k (cylinderProj X) a (toPt X) := Category.comp_id _
  have : IsIso u := by rw [hu]; infer_instance
  apply (cancel_epi u).1
  exact (overRestr_comp k (atTime X s) (cylinderProj X) a _ a rfl rfl).trans
    (overRestr_comp k (atTime X t) (cylinderProj X) a _ a rfl rfl).symm

end Over

private abbrev tube (r : ℝ) (I : Opens realLine) := (Opens.map (q r)).obj I
private abbrev space {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U

private def proj (r : ℝ) (I : Opens realLine) : space (tube r I) ⟶ space (bandOpen r I) :=
  TopCat.ofHom ⟨fun z => ⟨p r z.1, tube_le_bandOpen r I z.2⟩, by fun_prop⟩

private def clampTo (r c x : ℝ) : ℝ := max (x - r) (min c (x + r))

private theorem clamp_dist {r : ℝ} (hr : 0 ≤ r) (c x : ℝ) : dist x (clampTo r c x) ≤ r := by
  rw [Real.dist_eq, abs_le]
  have hl := le_max_left (x - r) (min c (x + r))
  have hu : clampTo r c x ≤ x + r := max_le (by linarith) (min_le_right _ _)
  dsimp [clampTo] at *
  constructor <;> linarith

private theorem clamp_mem {r c x : ℝ} {I : Opens realLine} (hI : (I : Set ℝ).OrdConnected)
    (hc : (I : Set ℝ).Nonempty → c ∈ I) (hx : x ∈ bandOpen r I) : clampTo r c x ∈ I := by
  obtain ⟨y, hy, hd⟩ := hx
  have hc' := hc ⟨y, hy⟩
  rw [Real.dist_eq, abs_le] at hd
  apply Set.OrdConnected.uIcc_subset hI hc' hy
  change min c y ≤ max (x - r) (min c (x + r)) ∧ max (x - r) (min c (x + r)) ≤ max c y
  exact ⟨le_trans (le_min (min_le_left _ _) ((min_le_right c y).trans (by linarith [hd.1])))
    (le_max_right _ _), max_le ((show x - r ≤ y by linarith [hd.2]).trans (le_max_right _ _))
    ((min_le_left _ _).trans (le_max_left _ _))⟩

private def windowSection {r : ℝ} (hr : 0 ≤ r) {I : Opens realLine}
    (hI : (I : Set ℝ).OrdConnected) (c : ℝ) (hc : (I : Set ℝ).Nonempty → c ∈ I) :
    space (bandOpen r I) ⟶ space (tube r I) :=
  TopCat.ofHom ⟨fun x => ⟨⟨(x.1, clampTo r c x.1), clamp_dist hr c x.1⟩,
    clamp_mem hI hc x.2⟩, by dsimp [clampTo]; fun_prop⟩

private theorem blend_mem {S : Set ℝ} (hS : S.OrdConnected) {a b : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (t : Set.Icc (0 : ℝ) 1) : (1 - t.1) * a + t.1 * b ∈ S :=
  hS.convex ha hb (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

private def deformation {r : ℝ} (hr : 0 ≤ r) {I : Opens realLine}
    (hI : (I : Set ℝ).OrdConnected) (c : ℝ) (hc : (I : Set ℝ).Nonempty → c ∈ I) :
    cylinder (space (tube r I)) ⟶ space (tube r I) :=
  TopCat.ofHom ⟨fun ⟨z, t⟩ => ⟨⟨(p r z.1, (1 - t.1) * q r z.1 + t.1 * clampTo r c (p r z.1)),
    by
      rw [mem_band, dist_comm]
      apply blend_mem (S := Metric.closedBall (p r z.1) r)
      · rw [Real.closedBall_eq_Icc]
        exact Set.ordConnected_Icc
      · exact (dist_comm _ _).trans_le z.1.2
      · exact (dist_comm _ _).trans_le (clamp_dist hr c _)⟩,
    blend_mem hI z.2 (clamp_mem hI hc (tube_le_bandOpen r I z.2)) t⟩,
    by dsimp [p, q, clampTo]; fun_prop⟩

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]

attribute [local instance] HasDerivedCategory.standard

private theorem isIso_windowProjection {r : ℝ} (hr : 0 ≤ r) {I : Opens realLine}
    (hI : (I : Set ℝ).OrdConnected) :
    IsIso (overRestr k (proj r I) (bandOpen r I).inclusion' ((tube r I).inclusion' ≫ p r) rfl) := by
  classical
  let X := space (tube r I)
  let a := (tube r I).inclusion' ≫ p r
  let b := (bandOpen r I).inclusion'
  let f := proj r I
  let c := if h : (I : Set ℝ).Nonempty then h.choose else 0
  have hc (h : (I : Set ℝ).Nonempty) : c ∈ I := by simpa [c, h] using h.choose_spec
  let s := windowSection hr hI c hc
  let H := deformation hr hI c hc
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have e₀ : atTime X t₀ ≫ H = 𝟙 X := by
    apply TopCat.ext
    intro z
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (by
      change (1 - 0 : ℝ) * _ + 0 * _ = _
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      rfl)))
  have e₁ : atTime X t₁ ≫ H = f ≫ s := by
    apply TopCat.ext
    intro z
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (by
      change (1 - 1 : ℝ) * _ + 1 * _ = _
      simp only [sub_self, zero_mul, one_mul, zero_add]
      rfl)))
  refine ⟨overRestr k s a b rfl, ?_, ?_⟩
  · exact (overRestr_comp k s f b a b rfl rfl).trans (overRestr_id k b)
  · calc
      _ = overRestr k (f ≫ s) a a rfl := overRestr_comp k f s a b a rfl rfl
      _ = overRestr k (atTime X t₁ ≫ H) a a rfl := overRestr_congr k e₁.symm a a rfl rfl
      _ = overRestr k H a (cylinderProj X ≫ a) rfl ≫
          overRestr k (atTime X t₁) (cylinderProj X ≫ a) a rfl :=
        (overRestr_comp k (atTime X t₁) H a _ a rfl rfl).symm
      _ = overRestr k H a (cylinderProj X ≫ a) rfl ≫
          overRestr k (atTime X t₀) (cylinderProj X ≫ a) a rfl :=
        congrArg (_ ≫ ·) (overRestr_endpoints k a t₁ t₀)
      _ = overRestr k (atTime X t₀ ≫ H) a a rfl := overRestr_comp k _ H a _ a rfl rfl
      _ = overRestr k (𝟙 X) a a rfl := overRestr_congr k e₀ a a rfl rfl
      _ = 𝟙 _ := overRestr_id k a

variable [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D r))]
  [HasDerivedCategory (ModuleCat.{0} k)]

/-- Derived sections of the radius-`r` convolution on an order-connected window are
derived sections of the input on its closed `r`-thickening, naturally in the input. -/
private def geometryIso {r : ℝ} (hr : 0 ≤ r) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) :
    T k r ⋙ derivedSections k I ≅ derivedSections k (bandOpen r I) := by
  let E := derivedSections k (⊤ : Opens pt)
  let V := tube r I
  let W := bandOpen r I
  let u := overRestr k (proj r I) W.inclusion' (V.inclusion' ≫ p r) rfl
  haveI : IsIso u := isIso_windowProjection k hr hI
  exact Functor.isoWhiskerLeft (pullbackPlus k (p r)) (derivedSectionsPushforwardIso k (q r) I) ≪≫
    Functor.isoWhiskerLeft (pullbackPlus k (p r)) (derivedSectionsOpenIso k V) ≪≫
    Functor.isoWhiskerRight (pullbackPlusCompIso k V.inclusion' (p r))
      (pushforwardPlus k (toPt (space V)) ⋙ E) ≪≫
    Functor.isoWhiskerRight (asIso u).symm E ≪≫ (derivedSectionsOpenIso k W).symm

/-! ## Acyclic sheaves for sections over the tube -/

section Acyclic

variable {C D' : Type*} [Category C] [Category D'] [Abelian C] [Abelian D']
  [HasDerivedCategory C] [HasDerivedCategory D'] [EnoughInjectives C]

/-- All positive cohomology objects of the right derived functor on a single object vanish. -/
abbrev positiveAcyclic (F : C ⥤ D') [F.Additive] (A : C) :=
  ∀ n : ℤ, 0 < n → IsZero ((Plus.homologyFunctor D' n).obj
    (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj A)))

private theorem positiveAcyclic_injective (F : C ⥤ D') [F.Additive] (A : C) [Injective A] :
    positiveAcyclic F A := by
  have (n : ℤ) : Injective ((singlePlus 0 A).obj.X n) := by
    by_cases hn : n = 0
    · subst n
      exact Injective.of_iso (HomologicalComplex.singleObjXSelf _ 0 A).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).injective
  have := isIso_rightDerivedFunctorPlusUnit_app_of_injective F (singlePlus 0 A)
  have h : IsIso ((singleRightDerivedFunctorPlusComparison F 0).app A) := by
    rw [singleRightDerivedFunctorPlusComparison_app]
    infer_instance
  intro n hn
  exact (isZero_of_isLE ((singleFunctor D' 0).obj (F.obj A)) 0 n hn).of_iso
    ((Plus.homologyFunctor D' n).mapIso
      (asIso ((singleRightDerivedFunctorPlusComparison F 0).app A)).symm)

/-- For a left exact additive functor, objects with vanishing positive derived functors
form an acyclic class. -/
theorem acyclicClass_positive (F : C ⥤ D') [F.Additive] [PreservesFiniteLimits F] :
    AcyclicClass F (positiveAcyclic F) where
  zero X h := by have := h.injective; exact positiveAcyclic_injective F X
  quot S hS h₁ h₂ n hn := by
    let G := F.rightDerivedFunctorPlus ⋙ Plus.ι
    let T := G.mapTriangle.obj (singleTrianglePlus hS)
    have ht := G.map_distinguished _ (singleTrianglePlus_distinguished hS)
    exact ((homologyFunctor D' 0).homologySequence_exact₃ T ht n (n+1) rfl).isZero_of_both_isZero
      (h₂ n hn) (h₁ (n+1) (by omega))
  retract p₁ i₁ p₂ i₂ h₁ h₂ h n hn := by
    let H := Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D' n
    have e := congrArg H.map h
    rw [Functor.map_add, CategoryTheory.Functor.map_id, Functor.map_comp, Functor.map_comp,
      (h₁ n hn).eq_of_tgt (H.map p₁) 0, (h₂ n hn).eq_of_tgt (H.map p₂) 0,
      zero_comp, zero_comp, zero_add] at e
    exact (IsZero.iff_id_eq_zero _).2 e.symm
  shortExact S hS h₁ := by
    let G := F.rightDerivedFunctorPlus ⋙ Plus.ι
    let T := G.mapTriangle.obj (singleTrianglePlus hS)
    have ht := G.map_distinguished _ (singleTrianglePlus_distinguished hS)
    let H := Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D' 0
    have : Epi (H.map S.g) :=
      ((homologyFunctor D' 0).homologySequence_exact₃ T ht 0 1 rfl).epi_f_iff.mpr
        ((h₁ 1 zero_lt_one).eq_of_tgt _ _)
    let e := homologyZeroRightDerivedSingleIso F
    have he : Epi (e.hom.app S.X₂ ≫ F.map S.g) := by rw [← e.hom.naturality]; infer_instance
    have := hS.mono_f
    exact ShortComplex.ShortExact.mk' (hS.exact.map_of_mono_of_preservesKernel F
      inferInstance inferInstance) (inferInstanceAs (Mono (F.map S.f)))
      (epi_of_epi (e.hom.app S.X₂) (F.map S.g))
  injective A _ := positiveAcyclic_injective F A

end Acyclic

private abbrev pull (r : ℝ) := TopologicalSheaf.pullback (ModuleCat.{0} k) (p r)

private local instance (r : ℝ) (I : Opens realLine) : (openSections k (tube r I)).Additive :=
  openSections_additive k _

private local instance (I : Opens realLine) : (openSections k I).Additive :=
  openSections_additive k I

private local instance (r : ℝ) (I : Opens realLine) :
    PreservesFiniteLimits (openSections k (tube r I)) :=
  openSections_preservesFiniteLimits k _

private theorem positiveAcyclic_pull {r : ℝ} (hr : 0 ≤ r) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) (A : TopologicalSheaf Mod realLine) [Injective A] :
    positiveAcyclic (openSections k (tube r I)) ((pull k r).obj A) := by
  let S := Plus.singleFunctor (TopologicalSheaf Mod realLine) 0
  let e := (derivedSections k (tube r I)).mapIso ((singleRightDerivedFunctorPlusIso
    (pull k r) 0).app A) ≪≫ ((derivedSectionsPushforwardIso k (q r) I).app
    ((pullbackPlus k (p r)).obj (S.obj A))).symm ≪≫ (geometryIso k hr I hI).app (S.obj A)
  intro n hn
  exact (positiveAcyclic_injective (openSections k (bandOpen r I)) A n hn).of_iso
    ((Plus.homologyFunctor Mod n).mapIso e)

local notation "η" => Functor.rightDerivedFunctorPlusUnit

/-! ## The comparison induced by the underived thickening formula -/

private def tubeComparison (r : ℝ) (I : Opens realLine) (hI : (I : Set ℝ).OrdConnected) :
    derivedSections k (bandOpen r I) ⟶ pullbackPlus k (p r) ⋙ derivedSections k (tube r I) :=
  Functor.natTransOfIsRightDerivedFunctorComp
    (mapCochainComplexPlusCompIso (F := pull k r) (G := openSections k (tube r I))
      (H := openSections k (bandOpen r I)) (thickeningSectionsNatIso k r I hI))
    Plus.Q Plus.Q Plus.Q (CochainComplex.Plus.quasiIso _)
    (η (pull k r)) (η (openSections k (tube r I))) (η (openSections k (bandOpen r I)))

private theorem isIso_tubeComparison {r : ℝ} (hr : 0 ≤ r) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) : IsIso (tubeComparison k r I hI) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  obtain ⟨i, hi⟩ := M.property
  have : M.IsGE i := (M.isGE_ι_obj_iff i).1 hi
  obtain ⟨L, _, ⟨e⟩⟩ := Plus.exists_injective_nonempty_iso M i
  rw [← NatTrans.isIso_app_iff_of_iso _ e]
  let K := (InjectiveObject.ι (TopologicalSheaf Mod realLine)).mapCochainComplexPlus.obj L
  have (n : ℤ) : Injective (K.obj.X n) := (L.obj.X n).property
  have := isIso_rightDerivedFunctorPlusUnit_app_of_injective (openSections k (bandOpen r I)) K
  have := isIso_rightDerivedFunctorPlusUnit_app_of_acyclicClass
    (acyclicClass_positive (openSections k (tube r I))) ((pull k r).mapCochainComplexPlus.obj K)
    (fun n => positiveAcyclic_pull k hr I hI (K.obj.X n))
  have := isIso_rightDerivedFunctorPlusUnit_app_of_injective (pull k r) K
  unfold tubeComparison
  exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ K

/-- Derived sections of a band convolution on an order-connected open window identify
with derived sections on its thickening, naturally in the bounded-below input. -/
def bandWindowSectionsIso {r : ℝ} (hr : 0 ≤ r) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) : T k r ⋙ derivedSections k I ≅
      derivedSections k (bandOpen r I) := by
  haveI := isIso_tubeComparison k hr I hI
  exact Functor.isoWhiskerLeft (pullbackPlus k (p r)) (derivedSectionsPushforwardIso k (q r) I) ≪≫
    (asIso (tubeComparison k r I hI)).symm

/-! ## The comparison on sheaves in degree zero -/

local notation "σ(" F ")" => singleRightDerivedFunctorPlusComparison F 0

section Single

variable {A B C : Type*} [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]

private theorem single_comp (P : A ⥤ B) (S : B ⥤ C) (F : A ⥤ C)
    [P.Additive] [S.Additive] [F.Additive] (e : P ⋙ S ≅ F)
    (u : F.rightDerivedFunctorPlus ⟶ P.rightDerivedFunctorPlus ⋙ S.rightDerivedFunctorPlus)
    (hu : ∀ K : CochainComplex.Plus A, (η F).app K ≫ u.app (Plus.Q.obj K) =
      Plus.Q.map ((mapCochainComplexPlusCompIso e).inv.app K) ≫
        (η S).app (P.mapCochainComplexPlus.obj K) ≫ S.rightDerivedFunctorPlus.map ((η P).app K))
    (X : A) :
    σ(F).app X ≫ u.app ((Plus.singleFunctor A 0).obj X) =
      (Plus.singleFunctor C 0).map (e.inv.app X) ≫ σ(S).app (P.obj X) ≫
        S.rightDerivedFunctorPlus.map (σ(P).app X) := by
  let K := singlePlus 0 X
  have hn := singleRightDerivedComparison_naturality e.inv u X ((η F).app K)
    ((η S).app (P.mapCochainComplexPlus.obj K) ≫ S.rightDerivedFunctorPlus.map ((η P).app K))
    (hu K)
  rw [singleRightDerivedFunctorPlusComparison_app, singleComparison_comp_fac]
  exact hn.trans (by simp only [K, Category.assoc])

end Single

local notation "Single" => Plus.singleFunctor (TopologicalSheaf Mod realLine) 0
local notation "H₀" => Plus.homologyFunctor Mod 0

private abbrev push (r : ℝ) := TopologicalSheaf.pushforward (ModuleCat.{0} k) (q r)

private def singleThickeningMap (r : ℝ) (F : TopologicalSheaf Mod realLine) :
    (Single).obj ((thickening k r).obj F) ⟶ (T k r).obj ((Single).obj F) :=
  σ(push k r).app ((pull k r).obj F) ≫ (pushforwardPlus k (q r)).map (σ(pull k r).app F)

private theorem tubeComparison_fac (r : ℝ) (I : Opens realLine) (hI : (I : Set ℝ).OrdConnected)
    (K : CochainComplex.Plus (TopologicalSheaf Mod realLine)) :
    (η (openSections k (bandOpen r I))).app K ≫ (tubeComparison k r I hI).app (Plus.Q.obj K) =
      Plus.Q.map ((mapCochainComplexPlusCompIso (F := thickening k r) (G := openSections k I)
        (H := openSections k (bandOpen r I)) (thickeningSectionsNatIso k r I hI)).inv.app K) ≫
        (η (openSections k (tube r I))).app ((pull k r).mapCochainComplexPlus.obj K) ≫
        (derivedSections k (tube r I)).map ((η (pull k r)).app K) :=
  Functor.comp_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ K

private theorem single_window {r : ℝ} (hr : 0 ≤ r) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) (F : TopologicalSheaf Mod realLine) :
    σ(openSections k (bandOpen r I)).app F ≫
        (bandWindowSectionsIso k hr I hI).inv.app ((Single).obj F) =
      (Plus.singleFunctor Mod 0).map ((thickeningSectionsIso k r F I hI).inv) ≫
        σ(openSections k I).app ((thickening k r).obj F) ≫
        (derivedSections k I).map (singleThickeningMap k r F) := by
  let P := pull k r
  let Q := push k r
  let eq := derivedSectionsPushforwardIso k (q r) I
  let W := bandOpen r I
  let V := tube r I
  have ht := single_comp P (openSections k V) (openSections k W) (thickeningSectionsNatIso k r I hI)
    (tubeComparison k r I hI) (tubeComparison_fac k r I hI) F
  have hq := single_comp Q (openSections k I) (openSections k V) (Iso.refl _) eq.inv (fun K => by
    refine (derivedSectionsPushforwardIso_inv_fac_app k (q r) I K).trans ?_
    change _ = Plus.Q.map (𝟙 _) ≫ _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]) (P.obj F)
  have hn := eq.inv.naturality (σ(P).app F)
  change _ ≫ (tubeComparison k r I hI).app ((Single).obj F) ≫ eq.inv.app _ = _
  rw [reassoc_of% ht]
  change _ ≫ _ ≫ _ ≫ eq.inv.app _ = _
  erw [hn, reassoc_of% hq]
  simp only [Iso.refl_inv, NatTrans.id_app, singleThickeningMap, Functor.map_comp]
  erw [(Plus.singleFunctor Mod 0).map_id, Category.id_comp]
  rfl

private theorem homology_map_comp {C D : Type*} [Category C] [Category D] (H : C ⥤ D)
    {A B C' : C} {V W : D} (s : V ⟶ W) (l : W ⟶ H.obj A) (d : A ⟶ B) (u : B ⟶ C') :
    s ≫ l ≫ H.map (d ≫ u) = s ≫ (l ≫ H.map d) ≫ H.map u := by
  rw [H.map_comp, Category.assoc]

private theorem edge_cancel {C : Type*} [Category C] {X Y Z A B : C}
    (v : X ⟶ Y) (s : Y ⟶ Z) (a : A ≅ Z) (j : B ≅ A) :
    (v ≫ s ≫ a.inv ≫ j.inv) ≫ j.hom ≫ a.hom = v ≫ s := by simp

/-- The edge map from sections of the degree-zero cohomology sheaf of a convolution
to degree-zero derived sections, for a sheaf placed in degree zero. -/
def bandWindowH0Edge (r : ℝ) (I : Opens realLine) (F : TopologicalSheaf Mod realLine) :
    (openSections k I).obj ((Plus.homologyFunctor _ 0).obj ((T k r).obj ((Single).obj F))) ⟶
      (H₀).obj ((derivedSections k I).obj ((T k r).obj ((Single).obj F))) :=
  (openSections k I).map ((H0TIso k r).hom.app F) ≫
    (derivedSectionsH0Iso k I).inv.app ((thickening k r).obj F) ≫
    (H₀).map ((derivedSections k I).map (singleThickeningMap k r F))

/-- In degree zero on a single sheaf, the window comparison gives the thickening
isomorphism on sections through the edge map. -/
theorem bandWindowSectionsIso_homologyZero {r : ℝ} (hr : 0 ≤ r) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) (F : TopologicalSheaf Mod realLine) :
    bandWindowH0Edge k r I F ≫
        (H₀).map ((bandWindowSectionsIso k hr I hI).hom.app ((Single).obj F)) ≫
        (derivedSectionsH0Iso k (bandOpen r I)).hom.app F =
      (H0TSectionsIso k r F I hI).hom := by
  let e := (bandWindowSectionsIso k hr I hI).app ((Single).obj F)
  let s := thickeningSectionsIso k r F I hI
  let u := (derivedSections k I).map (singleThickeningMap k r F)
  have h := single_window k hr I hI F
  have hn := homologyZero_single_comparison_naturality s.inv e.inv
    (σ(openSections k (bandOpen r I)).app F)
    (σ(openSections k I).app ((thickening k r).obj F) ≫ u) h
  let a := (derivedSectionsH0Iso k (bandOpen r I)).app F
  let b := (derivedSectionsH0Iso k I).app ((thickening k r).obj F)
  have hc : a.inv ≫ (H₀).map e.inv = s.inv ≫ b.inv ≫ (H₀).map u :=
    hn.trans (homology_map_comp (H₀) s.inv _ _ u)
  have hc' : b.inv ≫ (H₀).map u = s.hom ≫ a.inv ≫ (H₀).map e.inv := by
    exact (s.inv_comp_eq.mp hc.symm)
  change (_ ≫ b.inv ≫ (H₀).map u) ≫ (H₀).map e.hom ≫ a.hom = _ ≫ s.hom
  rw [hc']
  exact edge_cancel _ s.hom a ((H₀).mapIso e)

/-! ## Window restriction, radius restriction and augmentation -/

private theorem factor_comparison {C : Type*} [Category C] {A B C' D E F G H : C}
    {u : A ⟶ B} {t : B ⟶ C'} {a : A ⟶ D} {b : D ⟶ E} {c : E ⟶ C'} {e : C' ⟶ F}
    {e₀ : E ⟶ G} {d : G ⟶ F} {v : D ⟶ H} {w : H ⟶ G}
    (h₁ : u ≫ t = a ≫ b ≫ c) (h₂ : c ≫ e = e₀ ≫ d) (h₃ : b ≫ e₀ = v ≫ w) :
    u ≫ t ≫ e = a ≫ v ≫ w ≫ d := by
  rw [← Category.assoc, h₁]
  simp only [Category.assoc, h₂, reassoc_of% h₃]

/-- On cochain models, the inverse window comparison takes the underived thickening
isomorphism into the section and correspondence comparisons. -/
theorem bandWindowSectionsIso_inv_fac {r : ℝ} (hr : 0 ≤ r) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) (K : CochainComplex.Plus (TopologicalSheaf Mod realLine)) :
    letI := openSections_additive k I
    letI := openSections_additive k (bandOpen r I)
    (η (openSections k (bandOpen r I))).app K ≫
        (bandWindowSectionsIso k hr I hI).inv.app (Plus.Q.obj K) =
      Plus.Q.map ((mapCochainComplexPlusCompIso (F := thickening k r) (G := openSections k I)
        (H := openSections k (bandOpen r I)) (thickeningSectionsNatIso k r I hI)).inv.app K) ≫
        (η (openSections k I)).app ((thickening k r).mapCochainComplexPlus.obj K) ≫
        (derivedSections k I).map (corrComparison k (p r) (q r) K) := by
  let A := (pull k r).mapCochainComplexPlus.obj K
  let V := tube r I
  let R := derivedSections k I
  let m := (η (pull k r)).app K
  let e := (derivedSectionsPushforwardIso k (q r) I).inv
  have hn : (derivedSections k V).map m ≫ e.app _ = e.app (Plus.Q.obj A) ≫
      R.map ((pushforwardPlus k (q r)).map m) := e.naturality m
  have fac := factor_comparison (tubeComparison_fac k r I hI K) hn
    (derivedSectionsPushforwardIso_inv_fac_app k (q r) I A)
  exact fac.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (R.map_comp _ _).symm))

private abbrev thickeningModel (r : ℝ) (I : Opens realLine) (hI : (I : Set ℝ).OrdConnected)
    (K : CochainComplex.Plus (TopologicalSheaf Mod realLine)) :=
  (mapCochainComplexPlusCompIso (F := thickening k r) (G := openSections k I)
    (H := openSections k (bandOpen r I)) (thickeningSectionsNatIso k r I hI)).inv.app K

private theorem comparison_square {C : Type*} [Category C] {A B C' D E V W X Y Z : C}
    {u : A ⟶ B} {f : B ⟶ C'} {t : C' ⟶ D} {s : B ⟶ E} {g : E ⟶ D}
    {a : A ⟶ V} {b : V ⟶ W} {c : W ⟶ C'} {x : A ⟶ X} {u' : X ⟶ E}
    {y : X ⟶ Y} {z : Y ⟶ Z} {d : Z ⟶ D} {v : V ⟶ Y} {w : W ⟶ Z}
    (hf : u ≫ f = a ≫ b ≫ c) (hs : u ≫ s = x ≫ u') (hg : u' ≫ g = y ≫ z ≫ d)
    (ht : c ≫ t = w ≫ d) (hw : b ≫ w = v ≫ z) (hv : a ≫ v = x ≫ y) :
    u ≫ f ≫ t = u ≫ s ≫ g := by
  calc
    _ = a ≫ b ≫ c ≫ t := by rw [← Category.assoc, hf]; simp only [Category.assoc]
    _ = x ≫ y ≫ z ≫ d := by rw [ht, reassoc_of% hw, reassoc_of% hv]
    _ = _ := by rw [← Category.assoc u, hs, Category.assoc, hg]

private theorem inv_window_restrict {r : ℝ} (hr : 0 ≤ r) {I J : Opens realLine}
    (h : J ≤ I) (hI : (I : Set ℝ).OrdConnected) (hJ : (J : Set ℝ).OrdConnected) :
    (bandWindowSectionsIso k hr I hI).inv ≫ Functor.whiskerLeft (T k r) (derivedSectionsRestr k h) =
      derivedSectionsRestr k (bandOpen_mono_right r h) ≫ (bandWindowSectionsIso k hr J hJ).inv := by
  apply Functor.rightDerived_ext _ (η (openSections k (bandOpen r I)))
    (CochainComplex.Plus.quasiIso _) _ _ _
  apply NatTrans.ext
  funext K
  let t := derivedSectionsRestr k h
  let s := derivedSectionsRestr k (bandOpen_mono_right r h)
  let m := corrComparison k (p r) (q r) K
  let B := (thickening k r).mapCochainComplexPlus.obj K
  let hKI := (η (openSections k (bandOpen r I))).app K
  change hKI ≫ (bandWindowSectionsIso k hr I hI).inv.app _ ≫ t.app _ =
    hKI ≫ s.app _ ≫ (bandWindowSectionsIso k hr J hJ).inv.app _
  have hn : (derivedSections k I).map m ≫ t.app _ = t.app (Plus.Q.obj B) ≫
      (derivedSections k J).map m := t.naturality m
  refine comparison_square (bandWindowSectionsIso_inv_fac k hr I hI K)
    (derivedSectionsRestr_fac_app k (bandOpen_mono_right r h) K)
    (bandWindowSectionsIso_inv_fac k hr J hJ K) hn (derivedSectionsRestr_fac_app k h B) ?_
  let a := thickeningModel k r I hI K
  let v := (openSectionsRestr k h).mapCochainComplexPlus.app B
  let x := (openSectionsRestr k (bandOpen_mono_right r h)).mapCochainComplexPlus.app K
  let y := thickeningModel k r J hJ K
  have hv : a ≫ v = x ≫ y := by
    apply (CochainComplex.Plus.ι _).map_injective
    ext n : 1
    exact thickeningSectionsIso_inv_map k r (K.obj.X n) h hJ hI
  exact (Plus.Q.map_comp a v).symm.trans ((congrArg Plus.Q.map hv).trans (Plus.Q.map_comp x y))

/-- The window comparison intertwines derived restrictions along inclusions of
order-connected opens with the restrictions along their thickenings. -/
theorem bandWindowSectionsIso_restrict {r : ℝ} (hr : 0 ≤ r) {I J : Opens realLine}
    (h : J ≤ I) (hI : (I : Set ℝ).OrdConnected) (hJ : (J : Set ℝ).OrdConnected) :
    Functor.whiskerLeft (T k r) (derivedSectionsRestr k h) ≫ (bandWindowSectionsIso k hr J hJ).hom =
      (bandWindowSectionsIso k hr I hI).hom ≫ derivedSectionsRestr k (bandOpen_mono_right r h) := by
  apply (bandWindowSectionsIso k hr I hI).inv_comp_eq.mp
  rw [← Category.assoc, inv_window_restrict k hr h hI hJ, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

omit [HasDerivedCategory (TopologicalSheaf Mod realLine)] [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf Mod (D r))]
  [HasDerivedCategory Mod] in
private theorem thickening_radius {r s : ℝ} (h : r ≤ s) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) (F : TopologicalSheaf Mod realLine) :
    (thickeningSectionsIso k s F I hI).inv ≫
        ((corrSheaf k (incl h) (p s) (q s)).app F).hom.app (op I) =
      F.presheaf.map (homOfLE (bandOpen_mono h I)).op ≫ (thickeningSectionsIso k r F I hI).inv := by
  let h' := (tube_le_bandOpen r I).trans ((Opens.map (p r)).monotone (bandOpen_mono h I))
  have hu := corrSheaf_unitRes k (incl h) (p s) (q s) F I (bandOpen s I) (tube_le_bandOpen s I) h'
  have ht := pullbackUnitRes_map k (p r) F h' (tube_le_bandOpen r I) le_rfl (bandOpen_mono h I)
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id] at ht
  exact hu.trans ht

private theorem inv_radius {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) :
    (bandWindowSectionsIso k (hr.trans h) I hI).inv ≫
        Functor.whiskerRight (restr k h) (derivedSections k I) =
      derivedSectionsRestr k (bandOpen_mono h I) ≫ (bandWindowSectionsIso k hr I hI).inv := by
  apply Functor.rightDerived_ext _ (η (openSections k (bandOpen s I)))
    (CochainComplex.Plus.quasiIso _) _ _ _
  apply NatTrans.ext
  funext K
  let W := bandOpen s I
  let R := derivedSections k I
  let t := derivedSectionsRestr k (bandOpen_mono h I)
  let m := (corrSheaf k (incl h) (p s) (q s)).mapCochainComplexPlus.app K
  let u := η (openSections k I)
  have hn : u.app _ ≫ R.map (Plus.Q.map m) =
      Plus.Q.map ((openSections k I).mapCochainComplexPlus.map m) ≫ u.app _ := (u.naturality m).symm
  change (η (openSections k W)).app K ≫ (bandWindowSectionsIso k _ I hI).inv.app _ ≫
      R.map ((restr k h).app _) =
    (η (openSections k W)).app K ≫ t.app _ ≫ (bandWindowSectionsIso k _ I hI).inv.app _
  have hm := congrArg R.map (corrComparison_restr k (incl h) (p s) (q s) K)
  rw [R.map_comp, R.map_comp] at hm
  refine comparison_square (bandWindowSectionsIso_inv_fac k (hr.trans h) I hI K)
    (derivedSectionsRestr_fac_app k (bandOpen_mono h I) K)
    (bandWindowSectionsIso_inv_fac k hr I hI K) hm hn ?_
  let a := thickeningModel k s I hI K
  let v := (openSections k I).mapCochainComplexPlus.map m
  let x := (openSectionsRestr k (bandOpen_mono h I)).mapCochainComplexPlus.app K
  let y := thickeningModel k r I hI K
  have hv : a ≫ v = x ≫ y := by
    apply (CochainComplex.Plus.ι _).map_injective
    ext n : 1
    exact thickening_radius k h I hI (K.obj.X n)
  exact (Plus.Q.map_comp a v).symm.trans ((congrArg Plus.Q.map hv).trans (Plus.Q.map_comp x y))

/-- Under the window comparison the radius map from `s` to `r` is derived restriction
from the `s`-thickening to the `r`-thickening. -/
theorem bandWindowSectionsIso_radius {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) :
    Functor.whiskerRight (restr k h) (derivedSections k I) ≫ (bandWindowSectionsIso k hr I hI).hom =
      (bandWindowSectionsIso k (hr.trans h) I hI).hom ≫
        derivedSectionsRestr k (bandOpen_mono h I) := by
  apply (bandWindowSectionsIso k (hr.trans h) I hI).inv_comp_eq.mp
  rw [← Category.assoc, inv_radius k hr h I hI, Category.assoc, Iso.inv_hom_id, Category.comp_id]

section Zero

variable {X : TopCat.{0}} [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]

private def equalLegUnit {f g : X ⟶ realLine} (w : g = f) :
    𝟭 _ ⟶ TopologicalSheaf.pullback Mod f ⋙ TopologicalSheaf.pushforward Mod g :=
  (TopologicalSheaf.pullbackPushforwardAdjunction Mod g).unit ≫
    Functor.whiskerRight (eqToHom (congrArg (TopologicalSheaf.pullback Mod) w))
      (TopologicalSheaf.pushforward Mod g)

omit [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf Mod (D r))] [HasDerivedCategory Mod] in
private theorem equalLegUnit_model {f g : X ⟶ realLine} (w : g = f)
    (K : CochainComplex.Plus (TopologicalSheaf Mod realLine)) :
    (derivedUnit k g ≫ Functor.whiskerRight (eqToHom (congrArg (pullbackPlus k) w))
      (pushforwardPlus k g)).app (Plus.Q.obj K) =
      Plus.Q.map ((equalLegUnit k w).mapCochainComplexPlus.app K) ≫ corrComparison k f g K := by
  subst f
  simp only [equalLegUnit, eqToHom_refl, Functor.whiskerRight_id', Category.comp_id,
    derivedUnit_app_Q]
  rfl

omit [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf Mod (D r))] [HasDerivedCategory Mod] in
private theorem equalLegUnit_model_inv {f g : X ⟶ realLine} (w : f = g)
    (K : CochainComplex.Plus (TopologicalSheaf Mod realLine)) :
    (derivedUnit k g ≫ Functor.whiskerRight (pullbackPlusCongrIso k w).inv
      (pushforwardPlus k g)).app (Plus.Q.obj K) =
      Plus.Q.map ((equalLegUnit k w.symm).mapCochainComplexPlus.app K) ≫ corrComparison k f g K := by
  subst f
  exact equalLegUnit_model k rfl K

omit [HasDerivedCategory (TopologicalSheaf Mod realLine)] [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf Mod (D r))]
  [HasDerivedCategory Mod] [HasDerivedCategory (TopologicalSheaf Mod X)] in
private theorem sections_equalLegUnit {f g : X ⟶ realLine} (w : g = f) (F : TopologicalSheaf Mod realLine)
    {I W : Opens realLine} (h : I ≤ W) (h' : (Opens.map g).obj I ≤ (Opens.map f).obj W) :
    pullbackUnitRes k f F h' =
      F.presheaf.map (homOfLE h).op ≫ (openSections k I).map ((equalLegUnit k w).app F) := by
  subst f
  simp only [equalLegUnit, eqToHom_refl, Functor.whiskerRight_id', Category.comp_id]
  exact ((TopologicalSheaf.pullbackPushforwardAdjunction Mod g).unit.app F).hom.naturality
    (homOfLE h).op |>.symm

end Zero

private theorem inv_zero (I : Opens realLine) (hI : (I : Set ℝ).OrdConnected) :
    (bandWindowSectionsIso k (r := 0) le_rfl I hI).inv =
      derivedSectionsRestr k (le_bandOpen (ε := 0) le_rfl I) ≫
        Functor.whiskerRight (T0Iso k).inv (derivedSections k I) := by
  apply Functor.rightDerived_ext _ (η (openSections k (bandOpen 0 I)))
    (CochainComplex.Plus.quasiIso _) _ _ _
  apply NatTrans.ext
  funext K
  let h := le_bandOpen (ε := 0) le_rfl I
  let e := bandWindowSectionsIso k (r := 0) le_rfl I hI
  let R := derivedSections k I
  let v := (equalLegUnit k p_zero_eq_q_zero.symm).mapCochainComplexPlus.app K
  have hv : (T0Iso k).inv.app (Plus.Q.obj K) =
      Plus.Q.map v ≫ corrComparison k (p 0) (q 0) K := by
    exact equalLegUnit_model_inv k p_zero_eq_q_zero K
  change (η (openSections k (bandOpen 0 I))).app K ≫ e.inv.app _ =
    (η (openSections k (bandOpen 0 I))).app K ≫ (derivedSectionsRestr k h).app _ ≫ R.map _
  rw [bandWindowSectionsIso_inv_fac, reassoc_of% (derivedSectionsRestr_fac_app k h K),
    hv, Functor.map_comp]
  have hn : (η (openSections k I)).app K ≫ R.map (Plus.Q.map v) =
      Plus.Q.map ((openSections k I).mapCochainComplexPlus.map v) ≫
        (η (openSections k I)).app _ := ((η (openSections k I)).naturality v).symm
  rw [reassoc_of% hn, ← Functor.map_comp_assoc]
  congr 2
  ext n : 2
  exact sections_equalLegUnit k p_zero_eq_q_zero.symm (K.obj.X n) h (tube_le_bandOpen 0 I)

/-- Augmentation from the convolution to its input restricts derived sections from
the thickened window to the original window. -/
theorem bandWindowSectionsIso_aug {r : ℝ} (hr : 0 ≤ r) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) :
    (bandWindowSectionsIso k hr I hI).inv ≫ Functor.whiskerRight (aug k hr) (derivedSections k I) =
      derivedSectionsRestr k (le_bandOpen hr I) := by
  rw [aug, Functor.whiskerRight_comp, ← Category.assoc, inv_radius k le_rfl hr I hI, inv_zero]
  simp only [Category.assoc, ← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id']
  change _ ≫ _ ≫ 𝟙 (derivedSections k I) = _
  rw [Category.comp_id, derivedSectionsRestr_comp]

end TDA.Sheaf.BandConvolution
