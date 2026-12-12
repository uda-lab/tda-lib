import TDA.Sheaf.OrthantSheaf
import TDA.Sheaf.StrictBasisLocalization
import Mathlib.Analysis.Convex.Gauge

/-!
# Inverse diagonal translations on orthant sheaves

For `v = -1` the translation `x ↦ x - r • v` adds the radius in each coordinate.
Its pushforward is left adjoint to the orthant shift. The adjunction takes restriction
to the shift transition, and identifies the two double-radius witness equations.
-/

set_option autoImplicit false

universe u v

open CategoryTheory Opposite TopologicalSpace TopCat Set
open TDA.Persistence
open scoped NNReal ENNReal

namespace TDA.Sheaf.OrthantSheaf

open WithOrthant

noncomputable section

variable {n : ℕ}

/-- The gauge body for the negative diagonal is the coordinate cube. -/
theorem diagonal_gaugeBody_eq_Icc :
    ((fun u : Fin n → ℝ => -1 + u) '' Ici 0) ∩
      ((fun u : Fin n → ℝ => 1 - u) '' Ici 0) = Icc (-1) 1 := by
  ext x
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨w, hw, he⟩⟩
    exact ⟨fun i => le_add_of_nonneg_right (hu i),
      fun i => congrFun he i ▸ sub_le_self _ (hw i)⟩
  · rintro ⟨hl, hr⟩
    refine ⟨⟨x + 1, fun i => ?_, by abel⟩,
      ⟨1 - x, fun i => sub_nonneg.mpr (hr i), by abel⟩⟩
    change 0 ≤ x i + 1
    have hi : -1 ≤ x i := hl i
    linarith

/-- The Minkowski gauge of the coordinate cube is the Pi sup norm. -/
theorem gauge_diagonal_cube (x : Fin n → ℝ) : gauge (Icc (-1) 1) x = ‖x‖ := by
  have hbox : Icc (-1 : Fin n → ℝ) 1 = Metric.closedBall 0 1 := by
    ext y
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    change ((∀ i, -1 ≤ y i) ∧ ∀ i, y i ≤ 1) ↔ ∀ i, ‖y i‖ ≤ 1
    simp only [Real.norm_eq_abs, abs_le, forall_and]
  rw [hbox, gauge_closedBall zero_le_one, div_one]

/-- Translation by `-r • v` for the negative diagonal `v`. Its inverse is `orthantTranslate r`. -/
def inverseTranslationIso (r : ℝ≥0) : orthantSpace n ≅ orthantSpace n where
  hom := TopCat.ofHom ⟨fun x => toOrthant (fun i => ofOrthant x i + (r : ℝ)), by
    rw [continuous_def]
    rintro S ⟨hup, hstep⟩
    refine ⟨fun a b hab ha => hup (fun i => add_le_add_left (hab i) _) ha, fun x hx => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hstep _ hx
    refine ⟨δ, hδ, ?_⟩
    change toOrthant (fun i => (x i - δ) + (r : ℝ)) ∈ S
    have e : (fun i => (x i - δ) + (r : ℝ)) = fun i => x i + (r : ℝ) - δ :=
      funext fun _ => by ring
    rw [e]
    exact h⟩
  inv := orthantTranslate r
  hom_inv_id := by
    ext x
    exact funext fun i => add_sub_cancel_right (ofOrthant x i) (r : ℝ)
  inv_hom_id := by
    ext x
    exact funext fun i => sub_add_cancel (ofOrthant x i) (r : ℝ)

/-- The positive point translation pulls the basic orthant at `x` back to that at `x-r • 1`. -/
theorem map_inverseTranslation_orthant (r : ℝ≥0) (x : Fin n → ℝ) :
    (Opens.map (inverseTranslationIso r).hom).obj (orthant x) =
      orthant (fun i => x i - (r : ℝ)) := by
  ext y
  change (∀ i, x i < ofOrthant y i + (r : ℝ)) ↔ ∀ i, x i - (r : ℝ) < ofOrthant y i
  exact forall_congr' fun _ => sub_lt_iff_lt_add.symm

variable (C : Type u) [Category.{v} C]

/-- Pushforward by the positive point translation `x ↦ x + r • 1`. -/
abbrev sourceShift (r : ℝ≥0) : (orthantSpace n).Sheaf C ⥤ (orthantSpace n).Sheaf C :=
  TopCat.Sheaf.pushforward C (inverseTranslationIso r).hom

/-- Inverse translation gives the adjunction from the source shift to the orthant shift. -/
def inverseTranslationAdjunction (r : ℝ≥0) :
    sourceShift (n := n) C r ⊣ (orthantTranslation n).shift C r :=
  (sheafPushforwardEquivalence C (inverseTranslationIso r).symm).symm.toAdjunction

variable {C}

/-- On an open `U`, the adjoint evaluates the given arrow on `U+r • 1`, identifying the
source sections by cancellation of the inverse translations. -/
theorem inverseTranslationAdjunction_homEquiv_app (r : ℝ≥0)
    {F G : (orthantSpace n).Sheaf C} (f : (sourceShift C r).obj F ⟶ G)
    (U : Opens (orthantSpace n)) :
    ((inverseTranslationAdjunction C r).homEquiv F G f).hom.app (op U) =
      (restrictIso F.presheaf (show U =
        (Opens.map (inverseTranslationIso r).hom).obj ((Opens.map (orthantTranslate r)).obj U) by
          ext x
          change x ∈ U ↔ (inverseTranslationIso r).inv ((inverseTranslationIso r).hom x) ∈ U
          rw [TopCat.hom_inv_id_apply])).hom ≫
        f.hom.app (op ((Opens.map (orthantTranslate r)).obj U)) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- Restriction of sections from `U-r • 1` to `U`, for upper opens `U`. -/
def sourceTransition (r : ℝ≥0) (F : (orthantSpace n).Sheaf C) :
    (sourceShift C r).obj F ⟶ F :=
  ObjectProperty.homMk
    { app := fun U => F.presheaf.map (homOfLE (show U.unop ≤
          (Opens.map (inverseTranslationIso r).hom).obj U.unop from fun x hx =>
        isUpperSet_opens U.unop (show ofOrthant x ≤ (fun i => ofOrthant x i + (r : ℝ)) from
          fun _ => le_add_of_nonneg_right r.coe_nonneg) hx)).op
      naturality := fun _ _ _ => presheaf_map_comp_map_eq F.presheaf _ _ _ _ }

/-- The adjoint of the source restriction is the transition to the target shift. -/
theorem homEquiv_sourceTransition (r : ℝ≥0) (F : (orthantSpace n).Sheaf C) :
    (inverseTranslationAdjunction C r).homEquiv F F (sourceTransition r F) =
      ((orthantTranslation n).transition C r).app F := by
  rw [Adjunction.homEquiv_unit]
  apply CategoryTheory.Sheaf.hom_ext
  ext U
  exact presheaf_map_comp_map F.presheaf _ _ _

private theorem map_source_mono {r s : ℝ≥0} (h : r ≤ s) (U : Opens (orthantSpace n)) :
    (Opens.map (inverseTranslationIso r).hom).obj U ≤
      (Opens.map (inverseTranslationIso s).hom).obj U :=
  fun x hx => isUpperSet_opens U (show (fun i => ofOrthant x i + (r : ℝ)) ≤
    (fun i => ofOrthant x i + (s : ℝ)) from
      fun _ => add_le_add_right (NNReal.coe_le_coe.mpr h) _) hx

private theorem map_shift_anti {r s : ℝ≥0} (h : r ≤ s) (U : Opens (orthantSpace n)) :
    (Opens.map (orthantTranslate s)).obj U ≤ (Opens.map (orthantTranslate r)).obj U :=
  fun x hx => isUpperSet_opens U (show (fun i => ofOrthant x i - (s : ℝ)) ≤
    (fun i => ofOrthant x i - (r : ℝ)) from
      fun _ => sub_le_sub_left (NNReal.coe_le_coe.mpr h) _) hx

/-- Restrict from the larger source open `U-s • 1` to `U-r • 1`. -/
def sourceRadiusMap {r s : ℝ≥0} (h : r ≤ s) (F : (orthantSpace n).Sheaf C) :
    (sourceShift C s).obj F ⟶ (sourceShift C r).obj F :=
  ObjectProperty.homMk
    { app := fun U => F.presheaf.map (homOfLE (map_source_mono h U.unop)).op
      naturality := fun _ _ _ => presheaf_map_comp_map_eq F.presheaf _ _ _ _ }

/-- Restrict from the larger target open `U+r • 1` to `U+s • 1`. -/
def targetRadiusMap {r s : ℝ≥0} (h : r ≤ s) (F : (orthantSpace n).Sheaf C) :
    ((orthantTranslation n).shift C r).obj F ⟶ ((orthantTranslation n).shift C s).obj F :=
  ObjectProperty.homMk
    { app := fun U => F.presheaf.map (homOfLE (map_shift_anti h U.unop)).op
      naturality := fun _ _ _ => presheaf_map_comp_map_eq F.presheaf _ _ _ _ }

/-- Increasing the radius on a source arrow increases the radius on its adjoint. -/
theorem homEquiv_radiusMap {r s : ℝ≥0} (h : r ≤ s) {F G : (orthantSpace n).Sheaf C}
    (f : (sourceShift C r).obj F ⟶ G) :
    (inverseTranslationAdjunction C s).homEquiv F G (sourceRadiusMap h F ≫ f) =
      (inverseTranslationAdjunction C r).homEquiv F G f ≫ targetRadiusMap h G := by
  simp only [Adjunction.homEquiv_unit]
  apply CategoryTheory.Sheaf.hom_ext
  ext U
  change F.presheaf.map _ ≫ F.presheaf.map _ ≫ f.hom.app _ =
    (F.presheaf.map _ ≫ f.hom.app _) ≫ G.presheaf.map _
  erw [Category.assoc, ← f.hom.naturality (homOfLE (map_shift_anti h U.unop)).op]
  erw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (presheaf_map_comp_map_eq F.presheaf _ _ _ _)

/-- At radius zero the source restriction is the canonical identification of the same sections. -/
theorem sourceTransition_zero_app (F : (orthantSpace n).Sheaf C) (U : Opens (orthantSpace n)) :
    (sourceTransition 0 F).hom.app (op U) = (restrictIso F.presheaf
      (show (Opens.map (inverseTranslationIso 0).hom).obj U = U by
        ext x
        change toOrthant (fun i => ofOrthant x i + (0 : ℝ)) ∈ U ↔ x ∈ U
        simp)).hom := rfl

/-- The mate of a two-step composite is the composite of the two mates at shifted arguments. -/
theorem homEquiv_sourceComposite (r : ℝ≥0) {F G H : (orthantSpace n).Sheaf C}
    (f : (sourceShift C r).obj F ⟶ G) (g : (sourceShift C r).obj G ⟶ H) :
    ((inverseTranslationAdjunction C r).comp (inverseTranslationAdjunction C r)).homEquiv F H
        ((sourceShift C r).map f ≫ g) =
      (inverseTranslationAdjunction C r).homEquiv F G f ≫
        ((orthantTranslation n).shift C r).map
          ((inverseTranslationAdjunction C r).homEquiv G H g) := by
  rw [Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [(inverseTranslationAdjunction C r).homEquiv_naturality_left f g,
    (inverseTranslationAdjunction C r).homEquiv_naturality_right f]

/-- The source composite is the double restriction precisely when the adjoint maps compose
to the transition at `r+r`. -/
theorem sourceComposite_eq_iff (r : ℝ≥0) {F G : (orthantSpace n).Sheaf C}
    (f : (sourceShift C r).obj F ⟶ G) (g : (sourceShift C r).obj G ⟶ F) :
    (sourceShift C r).map f ≫ g = (sourceShift C r).map (sourceTransition r F) ≫
        sourceTransition r F ↔
      (inverseTranslationAdjunction C r).homEquiv F G f ≫
        ((orthantTranslation n).shift C r).map
          ((inverseTranslationAdjunction C r).homEquiv G F g) ≫
        ((orthantTranslation n).compIso C r r).hom.app F =
      ((orthantTranslation n).transition C (r + r)).app F := by
  let adj := inverseTranslationAdjunction (n := n) C r
  rw [← ((adj.comp adj).homEquiv F F).injective.eq_iff]
  rw [homEquiv_sourceComposite, homEquiv_sourceComposite, homEquiv_sourceTransition]
  rw [← (orthantTranslation n).transition_add r r F, ← Category.assoc, ← Category.assoc,
    cancel_mono]

/-- A fixed-radius orthant witness written with translation on the source of each arrow. -/
structure SourceInterleaving (r : ℝ≥0) (F G : (orthantSpace n).Sheaf C) where
  /-- The forward arrow. -/
  hom : (sourceShift C r).obj F ⟶ G
  /-- The backward arrow. -/
  inv : (sourceShift C r).obj G ⟶ F
  /-- Double restriction on the first sheaf. -/
  hom_inv : (sourceShift C r).map hom ≫ inv =
    (sourceShift C r).map (sourceTransition r F) ≫ sourceTransition r F
  /-- Double restriction on the second sheaf. -/
  inv_hom : (sourceShift C r).map inv ≫ hom =
    (sourceShift C r).map (sourceTransition r G) ≫ sourceTransition r G

/-- Taking the two adjoints identifies source-translation witnesses with target-shift witnesses
at the same radius. -/
def sourceInterleavingEquiv (r : ℝ≥0) (F G : (orthantSpace n).Sheaf C) :
    SourceInterleaving r F G ≃ (orthantTranslation n).Interleaving r F G where
  toFun w := ⟨(inverseTranslationAdjunction C r).homEquiv F G w.hom,
    (inverseTranslationAdjunction C r).homEquiv G F w.inv,
    (sourceComposite_eq_iff r _ _).mp w.hom_inv,
    (sourceComposite_eq_iff r _ _).mp w.inv_hom⟩
  invFun w := ⟨((inverseTranslationAdjunction C r).homEquiv F G).symm w.φ,
    ((inverseTranslationAdjunction C r).homEquiv G F).symm w.ψ,
    (sourceComposite_eq_iff r _ _).mpr (by simpa using w.φ_ψ),
    (sourceComposite_eq_iff r _ _).mpr (by simpa using w.ψ_φ)⟩
  left_inv w := by cases w; simp
  right_inv w := by ext <;> simp

/-- The infimum of source-translation witness radii between orthant images gives their
coordinate interleaving distance. -/
theorem iInf_sourceInterleaving_orthantQ {R : Type u} [Ring R]
    (M N : PModule.{u,0,0} R (Fin n → ℝ)) :
    (⨅ (r : ℝ≥0) (_ : Nonempty (SourceInterleaving r (((orthantBasis n).Q _).obj M)
      (((orthantBasis n).Q _).obj N))), (r : ℝ≥0∞)) = coordinateInterleavingDistance M N := by
  rw [← interleavingDistance_orthantQ M N]
  unfold SpaceTranslation.interleavingDistance
  apply le_antisymm
  · exact le_iInf₂ fun r ⟨w⟩ => iInf₂_le r ⟨(sourceInterleavingEquiv r _ _).symm w⟩
  · exact le_iInf₂ fun r ⟨w⟩ => iInf₂_le r ⟨sourceInterleavingEquiv r _ _ w⟩

end

end TDA.Sheaf.OrthantSheaf
