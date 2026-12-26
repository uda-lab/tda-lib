import TDA.Sheaf.BandMatchingLowerBound
import TDA.Sheaf.OpenDerivedSections
import TDA.Reeb.Interval

/-!
# Cohomology on open interval windows

Restriction to open intervals determines maps of sheaves on the real line. On these
windows the cohomology of an interval sheaf with at most one omitted endpoint is
concentrated in its sheaf degree, where it identifies with ordinary sections.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace
open TDA.Reeb TDA.Persistence

namespace TDA.Sheaf

set_option quotPrecheck false in
local notation "Mod[" k "]" => ModuleCat.{0} k
set_option quotPrecheck false in
local notation "Sh[" k "]" => TopologicalSheaf (ModuleCat.{0} k) realLine

section Ring

variable (k : Type) [Ring k]

/-- The ordinary section presheaf of a sheaf restricted to open interval windows. -/
abbrev windowSections (F : Sh[k]) : OpenIntervalᵒᵖ ⥤ Mod[k] :=
  OpenInterval.toOpensFunctor.op ⋙ F.presheaf

private theorem isBasis_intervalWindows :
    Opens.IsBasis (Set.range OpenInterval.toOpens) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  refine ⟨(OpenInterval.ioo (x - ε) (x + ε)).toOpens, ⟨_, rfl⟩, ?_, ?_⟩
  · exact ⟨by linarith, by linarith⟩
  · intro y hy
    apply hU
    change x - ε < y ∧ y < x + ε at hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]

/-- Natural maps on interval sections extend uniquely to morphisms of sheaves. -/
def windowSectionsHomEquiv (F G : Sh[k]) :
    (windowSections k F ⟶ windowSections k G) ≃ (F ⟶ G) :=
  have : OpenInterval.toOpensFunctor.Full :=
    ⟨fun f => ⟨homOfLE (OpenInterval.toOpens_le_iff.mp f.le), Subsingleton.elim _ _⟩⟩
  have : OpenInterval.toOpensFunctor.IsCoverDense (Opens.grothendieckTopology realLine) :=
    (TopCat.Opens.coverDense_iff_isBasis (X := realLine) OpenInterval.toOpensFunctor).2
      isBasis_intervalWindows
  (Functor.IsCoverDense.restrictHomEquivHom (G := OpenInterval.toOpensFunctor)
    (ℱ := F.presheaf) (ℱ' := G)).trans
      (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology realLine) Mod[k]).homEquiv.symm

/-- The extension induces the prescribed maps on all interval windows. -/
@[simp]
theorem windowSectionsHomEquiv_apply (F G : Sh[k])
    (a : windowSections k F ⟶ windowSections k G) (U : OpenInterval) :
    (windowSectionsHomEquiv k F G a).hom.app (op U.toOpens) = a.app (op U) := by
  have h := (windowSectionsHomEquiv k F G).symm_apply_apply a
  change Functor.whiskerLeft OpenInterval.toOpensFunctor.op
    (windowSectionsHomEquiv k F G a).hom = a at h
  exact NatTrans.congr_app h (op U)

/-- The inverse equivalence restricts a sheaf morphism to interval windows. -/
@[simp]
theorem windowSectionsHomEquiv_symm_apply (F G : Sh[k]) (f : F ⟶ G) (U : OpenInterval) :
    ((windowSectionsHomEquiv k F G).symm f).app (op U) = f.hom.app (op U.toOpens) := by
  rw [← windowSectionsHomEquiv_apply, Equiv.apply_symm_apply]

section Derived

variable [HasDerivedCategory Sh[k]] [HasDerivedCategory Mod[k]]

set_option quotPrecheck false in
local notation "Single" => Plus.singleFunctor Sh[k]
set_option quotPrecheck false in
local notation "H" => Plus.homologyFunctor Mod[k]

private def windowCohomologyEvaluation (n : ℤ) :
    OpenIntervalᵒᵖ ⥤ (Plus Sh[k] ⥤ Mod[k]) where
  obj U := derivedSections k U.unop.toOpens ⋙ H n
  map i := Functor.whiskerRight
    (derivedSectionsRestr k (OpenInterval.toOpens_monotone i.unop.le)) (H n)
  map_id U := by simp only [derivedSectionsRestr_id, Functor.whiskerRight_id']
  map_comp i j := by
    rw [← Functor.whiskerRight_comp, derivedSectionsRestr_comp]

/-- Cohomology of derived sections in an integer degree, as a presheaf on interval windows. -/
def windowCohomology (n : ℤ) : Plus Sh[k] ⥤ (OpenIntervalᵒᵖ ⥤ Mod[k]) :=
  (windowCohomologyEvaluation k n).flip

/-- Window cohomology is additive in the derived sheaf. -/
instance windowCohomology_additive (n : ℤ) : (windowCohomology k n).Additive where
  map_add {F G} f g := by
    apply NatTrans.ext
    funext U
    change ((derivedSections k U.unop.toOpens ⋙ H n).map (f + g)) =
      (derivedSections k U.unop.toOpens ⋙ H n).map f +
        (derivedSections k U.unop.toOpens ⋙ H n).map g
    have := openSections_additive (X := realLine) k U.unop.toOpens
    exact Functor.map_add _

private def derivedSectionsSingleShiftIso (U : Opens realLine) (n d q : ℤ) (hq : -d + n = q) :
    Single d ⋙ derivedSections k U ⋙ H n ≅ Single 0 ⋙ derivedSections k U ⋙ H q := by
  let R := derivedSections k U
  let A := Single 0
  let s := shiftFunctor (Plus Sh[k]) (-d)
  let t := shiftFunctor (Plus Mod[k]) (-d)
  let e : Single d ≅ A ⋙ s :=
    ((Plus.singleFunctors Sh[k]).shiftIso (-d) d 0 (by omega)).symm
  let c : s ⋙ R ≅ R ⋙ t := R.commShiftIso (-d)
  let h : t ⋙ H n ≅ H q := (H 0).shiftIso (-d) n q hq
  refine NatIso.ofComponents (fun F =>
    (R ⋙ H n).mapIso (e.app F) ≪≫ (H n).mapIso (c.app (A.obj F)) ≪≫
      h.app (R.obj (A.obj F))) ?_
  intro F G f
  have he := e.hom.naturality f
  have hc := c.hom.naturality (A.map f)
  have hh := h.hom.naturality (R.map (A.map f))
  change (Single d).map f ≫ (e.app G).hom = (e.app F).hom ≫ s.map (A.map f) at he
  change R.map (s.map (A.map f)) ≫ (c.app (A.obj G)).hom =
    (c.app (A.obj F)).hom ≫ t.map (R.map (A.map f)) at hc
  change (H n).map (t.map (R.map (A.map f))) ≫ (h.app (R.obj (A.obj G))).hom =
    (h.app (R.obj (A.obj F))).hom ≫ (H q).map (R.map (A.map f)) at hh
  change ((R ⋙ H n).map ((Single d).map f)) ≫
      ((R ⋙ H n).mapIso (e.app G) ≪≫ (H n).mapIso (c.app (A.obj G)) ≪≫
        h.app (R.obj (A.obj G))).hom =
    ((R ⋙ H n).mapIso (e.app F) ≪≫ (H n).mapIso (c.app (A.obj F)) ≪≫
        h.app (R.obj (A.obj F))).hom ≫ (R ⋙ H q).map (A.map f)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, he, Functor.map_comp, Category.assoc]
  simp only [Functor.comp_map]
  rw [← (H n).map_comp_assoc (R.map (s.map (A.map f))), hc, (H n).map_comp]
  simpa only [Category.assoc] using congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hh)

private theorem derivedSectionsSingleShiftIso_restrict {U V : Opens realLine}
    (h : V ≤ U) (n d q : ℤ) (hq : -d + n = q) (F : Sh[k]) :
    (H n).map ((derivedSectionsRestr k h).app ((Single d).obj F)) ≫
        ((derivedSectionsSingleShiftIso k V n d q hq).app F).hom =
      ((derivedSectionsSingleShiftIso k U n d q hq).app F).hom ≫
        (H q).map ((derivedSectionsRestr k h).app ((Single 0).obj F)) := by
  have := openSections_additive (X := realLine) k U
  have := openSections_additive (X := realLine) k V
  let t := derivedSectionsRestr k h
  have : NatTrans.CommShift t ℤ := inferInstanceAs
    (NatTrans.CommShift (openSectionsRestr k h).rightDerivedFunctorPlus ℤ)
  let A := (Single 0).obj F
  let e := ((Plus.singleFunctors Sh[k]).shiftIso (-d) d 0 (by omega)).inv.app F
  let s := shiftFunctor (Plus Mod[k]) (-d)
  let c : s ⋙ H n ⟶ H q := ((H 0).shiftIso (-d) n q hq).hom
  let R := derivedSections k U
  let S := derivedSections k V
  simp only [Iso.app_hom, derivedSectionsSingleShiftIso]
  change (H n).map (t.app ((Single d).obj F)) ≫
      (((H n).map (S.map e) ≫ (H n).map ((S.commShiftIso (-d)).hom.app A)) ≫ c.app (S.obj A)) =
    (((H n).map (R.map e) ≫ (H n).map ((R.commShiftIso (-d)).hom.app A)) ≫ c.app (R.obj A)) ≫
      (H q).map (t.app A)
  simp only [Category.assoc]
  have h₁ := t.naturality e
  have h₂ := (NatTrans.shift_app_comm t (-d) A).symm
  have h₃ := c.naturality (t.app A)
  change R.map e ≫ t.app ((shiftFunctor (Plus Sh[k]) (-d)).obj A) =
    t.app ((Single d).obj F) ≫ S.map e at h₁
  change t.app ((shiftFunctor (Plus Sh[k]) (-d)).obj A) ≫ (S.commShiftIso (-d)).hom.app A =
    (R.commShiftIso (-d)).hom.app A ≫ s.map (t.app A) at h₂
  change (H n).map (s.map (t.app A)) ≫ c.app (S.obj A) =
    c.app (R.obj A) ≫ (H q).map (t.app A) at h₃
  have h₁' := congrArg (H n).map h₁.symm
  have h₂' := congrArg (H n).map h₂
  simp only [Functor.map_comp] at h₁' h₂'
  simp only [reassoc_of% h₁', reassoc_of% h₂', h₃]

/-- In its sheaf degree, the window cohomology of a single is its ordinary sections. -/
def windowCohomologySingleIso (d : ℤ) (F : Sh[k]) :
    (windowCohomology k d).obj ((Single d).obj F) ≅ windowSections k F :=
  NatIso.ofComponents (fun U =>
    ((derivedSectionsSingleShiftIso k U.unop.toOpens d d 0 (by omega)).app F) ≪≫
      (derivedSectionsH0Iso (X := realLine) k U.unop.toOpens).app F) (by
    intro U V i
    have h := OpenInterval.toOpens_monotone i.unop.le
    change (H d).map ((derivedSectionsRestr k h).app _) ≫
      (((derivedSectionsSingleShiftIso k V.unop.toOpens d d 0 (by omega)).app F).hom ≫
        (derivedSectionsH0Iso (X := realLine) k V.unop.toOpens).hom.app F) = _
    rw [← Category.assoc, derivedSectionsSingleShiftIso_restrict, Category.assoc,
      derivedSectionsH0Iso_restrict, ← Category.assoc]
    rfl)

/-- The single-degree identification intertwines a pure derived map with its sheaf map. -/
theorem windowCohomologySingleIso_naturality (d : ℤ) {F G : Sh[k]} (f : F ⟶ G) :
    (windowCohomology k d).map ((Single d).map f) ≫ (windowCohomologySingleIso k d G).hom =
      (windowCohomologySingleIso k d F).hom ≫
        Functor.whiskerLeft OpenInterval.toOpensFunctor.op f.hom := by
  apply NatTrans.ext
  funext U
  let W : Opens realLine := U.unop.toOpens
  let R := derivedSections k W
  let e := derivedSectionsSingleShiftIso k W d d 0 (by omega)
  let h := derivedSectionsH0Iso k W
  change (H d).map (R.map ((Single d).map f)) ≫ ((e.app G).hom ≫ h.hom.app G) =
    ((e.app F).hom ≫ h.hom.app F) ≫ f.hom.app (op W)
  have he := e.hom.naturality f
  have hh := h.hom.naturality f
  change (H d).map (R.map ((Single d).map f)) ≫ (e.app G).hom =
    (e.app F).hom ≫ (H 0).map (R.map ((Single 0).map f)) at he
  change (H 0).map (R.map ((Single 0).map f)) ≫ h.hom.app G =
    h.hom.app F ≫ f.hom.app (op W) at hh
  rw [← Category.assoc, he, Category.assoc, hh, Category.assoc]

end Derived

end Ring

namespace BandConvolution

open RealConstructible RealStratification AlternatingDiagram

variable {k : Type} [Field k] [HasDerivedCategory Sh[k]] [HasDerivedCategory Mod[k]]
  [HasDerivedCategory (TopologicalSheaf Mod[k] pt)]

private theorem exists_omitted_endpoint (E : IntervalEndpoints)
    (hE : E.hasDegreeOneOutput = false) :
    ∃ c : ℝ, closure E.support \ E.support ⊆ {c} := by
  cases E with
  | icc => exact ⟨0, by simp [IntervalEndpoints.support, isClosed_Icc.closure_eq]⟩
  | ici => exact ⟨0, by simp [IntervalEndpoints.support, isClosed_Ici.closure_eq]⟩
  | iic => exact ⟨0, by simp [IntervalEndpoints.support, isClosed_Iic.closure_eq]⟩
  | univ => exact ⟨0, by simp [IntervalEndpoints.support]⟩
  | ioo => cases hE
  | ico a b hab =>
    refine ⟨b, ?_⟩
    rw [IntervalEndpoints.support, closure_Ico hab.ne]
    intro x hx
    exact Set.mem_singleton_iff.mpr (eq_of_le_of_not_lt hx.1.2 (fun h => hx.2 ⟨hx.1.1, h⟩))
  | ioc a b hab =>
    refine ⟨a, ?_⟩
    rw [IntervalEndpoints.support, closure_Ioc hab.ne]
    intro x hx
    exact Set.mem_singleton_iff.mpr
      ((eq_of_le_of_not_lt hx.1.1 (fun h => hx.2 ⟨h, hx.1.2⟩)).symm)
  | ioi a =>
    exact ⟨a, fun x => by simp [IntervalEndpoints.support, closure_Ioi, le_antisymm_iff]⟩
  | iio b =>
    exact ⟨b, fun x => by simp [IntervalEndpoints.support, closure_Iio, le_antisymm_iff]⟩

private theorem isZero_windowCohomology_interval_zero {m : ℕ} {p : Fin m → ℝ}
    (hp : StrictMono p) (J : FiniteInterval (2 * m + 1))
    (E : IntervalEndpoints) (hJ : intervalSet p J = E.support)
    (hE : E.hasDegreeOneOutput = false) (U : OpenInterval) {n : ℤ} (hn : n ≠ 0) :
    IsZero (((windowCohomology k n).obj ((Plus.singleFunctor Sh[k] 0).obj
      ((TopologicalSheaf.asTarget (extension k hp)).obj (AlternatingDiagram.interval _ J)))).obj (op U)) := by
  let F := (TopologicalSheaf.asTarget (extension k hp)).obj (AlternatingDiagram.interval _ J)
  let A := (Plus.singleFunctor Sh[k] 0).obj F
  let W₀ : Opens realLine := U.toOpens
  change IsZero ((Plus.homologyFunctor Mod[k] n).obj ((derivedSections k W₀).obj A))
  rcases lt_or_gt_of_ne hn with hn | hn
  · have := openSections_additive (X := realLine) k W₀
    have : ((derivedSections k W₀).obj A).IsGE 0 :=
      isGE_rightDerivedFunctorPlus_obj (openSections k W₀) A 0
    exact Plus.isZero_homology_of_isGE _ 0 _ hn
  let X := (Opens.toTopCat realLine).obj W₀
  let instX : HasDerivedCategory (TopologicalSheaf Mod[k] ((Opens.toTopCat realLine).obj W₀)) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory (TopologicalSheaf Mod[k] (TopCat.of (U : Set ℝ))) := instX
  let P := TopologicalSheaf.pullback Mod[k] W₀.inclusion'
  let B := (Plus.singleFunctor (TopologicalSheaf Mod[k] X) 0).obj (P.obj F)
  let G := pushforwardPlus k (toPt X)
  let S := derivedSections k (⊤ : Opens pt)
  let e := ((derivedSectionsOpenIso k W₀).app A) ≪≫
    (G ⋙ S).mapIso (rightDerivedFunctorPlusSingleIso P 0 F)
  have := openSections_additive k (⊤ : Opens pt)
  have := openSections_preservesFiniteLimits k (⊤ : Opens pt)
  have := openSections_point_preservesFiniteColimits k
  obtain ⟨a⟩ := nonempty_homology_rightDerivedFunctorPlus_of_exact
    (openSections k (⊤ : Opens pt)) (G.obj B) n
  refine IsZero.of_iso (Functor.map_isZero (openSections k (⊤ : Opens pt)) ?_)
    ((Plus.homologyFunctor Mod[k] n).mapIso e ≪≫ a)
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn'
  · obtain ⟨c, hc⟩ := exists_omitted_endpoint E hE
    apply isZero_H_one_of_germSurjective_away U.ordConnected c
    intro V hV x hx
    let I := intervalSet p J
    let W : Opens realLine :=
      ⟨(closure I \ I)ᶜ, (isLocallyClosed_intervalSet hp J).isOpen_coborder⟩
    have hVW : V ≤ (Opens.map W₀.inclusion').obj W :=
      fun z hz hb => hV z hz (hc (hJ ▸ hb))
    apply germ_pullback_surjective W₀.inclusion' _ hx (W := W) hVW
    by_cases hxI : (x : ℝ) ∈ I
    · exact surjective_germ_extension_interval k hp J
        (fun _ hz => by
          have hzW := hz.2
          exact not_not.mp (fun hn => hzW ⟨hz.1, hn⟩)) (hVW hx) hxI
    · intro g
      exact ⟨0, (ModuleCat.isZero_iff_subsingleton.1
        (isZero_stalk_extension_interval k hp hxI)).elim _ _⟩
  · exact isZero_H_ordConnected U.ordConnected (P.obj F) (by omega)

/-- An interval with at most one omitted endpoint is acyclic on every open interval
window. Its single therefore has zero window cohomology outside its sheaf degree. -/
theorem isZero_windowCohomology_gradedInterval {m : ℕ} {p : Fin m → ℝ}
    (hp : StrictMono p) (J : GradedInterval m)
    (E : IntervalEndpoints) (hJ : intervalSet p J.interval = E.support)
    (hE : E.hasDegreeOneOutput = false) (U : OpenInterval) {n : ℤ} (hn : n ≠ J.degree) :
    IsZero (((windowCohomology k n).obj (J.obj k hp)).obj (op U)) := by
  let F := (TopologicalSheaf.asTarget (extension k hp)).obj (AlternatingDiagram.interval _ J.interval)
  exact (isZero_windowCohomology_interval_zero hp J.interval E hJ hE U
    (show n - J.degree ≠ 0 by omega)).of_iso
    ((derivedSectionsSingleShiftIso k U.toOpens n J.degree (n - J.degree) (by omega)).app F)

end BandConvolution

end TDA.Sheaf
