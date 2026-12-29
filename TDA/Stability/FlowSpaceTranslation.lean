import TDA.Stability.FlowInterleavingDistance
import TDA.Sheaf.SpaceTranslation

/-!
# Sheaf space translations as strong flows

A space translation with fixed zero preimage opens induces a strong flow on sheaves. The
normalization at zero supplies the invertible unit; additive composition and the shrinking
property supply the order maps and coherence.
-/

open CategoryTheory Opposite TopologicalSpace TopCat
open scoped NNReal

universe u v w

namespace TDA.Sheaf.SpaceTranslation

variable {X : TopCat.{w}} (τ : SpaceTranslation X)
variable (C : Type u) [Category.{v} C]

private theorem map_le_of_le {a b : ℝ≥0} (h : a ≤ b) (V : Opens X) :
    (Opens.map (τ.T b)).obj V ≤ (Opens.map (τ.T a)).obj V := by
  rw [← add_tsub_cancel_of_le h, ← τ.map_comp a (b - a) V]
  exact τ.map_le (b - a) ((Opens.map (τ.T a)).obj V)

private def shiftLe {a b : ℝ≥0} (h : a ≤ b) : τ.shift C a ⟶ τ.shift C b where
  app F := ObjectProperty.homMk
    { app := fun V =>
        F.presheaf.map (homOfLE (map_le_of_le τ h V.unop)).op
      naturality := fun _ _ _ => by
        change F.presheaf.map _ ≫ F.presheaf.map _ = F.presheaf.map _ ≫ F.presheaf.map _
        exact TDA.Sheaf.presheaf_map_comp_map_eq _ _ _ _ _ }
  naturality _ _ φ := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V
    exact (φ.hom.naturality _).symm

@[simp] private theorem shiftLe_app_hom_app {a b : ℝ≥0} (h : a ≤ b) (F : X.Sheaf C)
    (V : (Opens X)ᵒᵖ) :
    ((shiftLe τ C h).app F).hom.app V =
      F.presheaf.map (homOfLE (map_le_of_le τ h V.unop)).op :=
  rfl

private theorem shiftMap_app_hom_op (ε : ℝ≥0) {F G : X.Sheaf C} (φ : F ⟶ G)
    (V : (Opens X)ᵒᵖ) :
    ((τ.shift C ε).map φ).hom.app V =
      φ.hom.app (op ((Opens.map (τ.T ε)).obj V.unop)) := by
  simpa using τ.shift_map_hom_app ε φ V.unop

private theorem compIso_hom_app_op (ε δ : ℝ≥0) (F : X.Sheaf C) (V : (Opens X)ᵒᵖ) :
    ((τ.compIso C ε δ).hom.app F).hom.app V =
      F.presheaf.map (homOfLE (τ.map_comp ε δ V.unop).ge).op := by
  simpa using τ.compIso_hom_app_hom_app ε δ F V.unop

/-- The normalized sheaf shift of a space translation is a strong flow. -/
noncomputable def toFlow (h0 : ∀ V : Opens X, (Opens.map (τ.T 0)).obj V = V) :
    TDA.Stability.Flow (X.Sheaf C) where
  obj := τ.shift C
  le := shiftLe τ C
  le_id a := by
    apply NatTrans.ext
    funext F
    apply CategoryTheory.Sheaf.hom_ext
    ext V
    rw [shiftLe_app_hom_app]
    change F.presheaf.map _ = 𝟙 _
    calc
      F.presheaf.map _ = F.presheaf.map (𝟙 _) :=
        TDA.Sheaf.presheaf_map_eq F.presheaf _ _
      _ = 𝟙 _ := F.presheaf.map_id _
  le_comp h h' := by
    apply NatTrans.ext
    funext F
    apply CategoryTheory.Sheaf.hom_ext
    ext V
    exact TDA.Sheaf.presheaf_map_comp_map F.presheaf _ _ _
  zeroIso := NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ <| NatIso.ofComponents
      (fun V => TDA.Sheaf.restrictIso F.presheaf (h0 V.unop))
      (fun _ => by
        change F.presheaf.map _ ≫ F.presheaf.map _ = F.presheaf.map _ ≫ F.presheaf.map _
        exact TDA.Sheaf.presheaf_map_comp_map_eq _ _ _ _ _))
    (fun φ => by
      apply CategoryTheory.Sheaf.hom_ext
      ext V
      exact (φ.hom.naturality _).symm)
  compIso := τ.compIso C
  compIso_hom_le_left h b F := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V
    simp only [TopCat.Sheaf.comp_app, shiftLe_app_hom_app, compIso_hom_app_op]
    exact TDA.Sheaf.presheaf_map_comp_map_eq F.presheaf _ _ _ _
  compIso_hom_le_right a {b b'} h F := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V
    simp only [TopCat.Sheaf.comp_app, shiftLe_app_hom_app, compIso_hom_app_op,
      shiftMap_app_hom_op]
    exact TDA.Sheaf.presheaf_map_comp_map_eq F.presheaf _ _ _ _
  assoc a b c F := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V
    simp only [TopCat.Sheaf.comp_app, shiftLe_app_hom_app, compIso_hom_app_op,
      shiftMap_app_hom_op]
    exact (TDA.Sheaf.presheaf_map_comp_map_eq_comp F.presheaf _ _ _ _ _).symm
  zero_left b F := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V
    simp only [TopCat.Sheaf.comp_app, compIso_hom_app_op, shiftLe_app_hom_app]
    exact TDA.Sheaf.presheaf_map_comp_map F.presheaf _ _ _
  zero_right a F := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V
    simp only [TopCat.Sheaf.comp_app, compIso_hom_app_op, shiftMap_app_hom_op,
      shiftLe_app_hom_app]
    exact TDA.Sheaf.presheaf_map_comp_map F.presheaf _ _ _

/-- The unit of the associated flow at `ε` is the space-translation transition at `ε`. -/
theorem toFlow_unit_eq_transition
    (h0 : ∀ V : Opens X, (Opens.map (τ.T 0)).obj V = V) (ε : ℝ≥0) :
    (τ.toFlow C h0).unit ε = τ.transition C ε := by
  apply NatTrans.ext
  funext F
  apply CategoryTheory.Sheaf.hom_ext
  ext V
  change F.presheaf.map _ ≫ F.presheaf.map _ = F.presheaf.map _
  exact TDA.Sheaf.presheaf_map_comp_map F.presheaf _ _ _

/-- The endofunctor of the associated flow at `ε` is the space-translation shift at `ε`. -/
theorem toFlow_obj
    (h0 : ∀ V : Opens X, (Opens.map (τ.T 0)).obj V = V) (ε : ℝ≥0) :
    (τ.toFlow C h0).obj ε = τ.shift C ε :=
  rfl

/-- The composition isomorphism of the associated flow is the space-translation one. -/
theorem toFlow_compIso
    (h0 : ∀ V : Opens X, (Opens.map (τ.T 0)).obj V = V) (ε δ : ℝ≥0) :
    (τ.toFlow C h0).compIso ε δ = τ.compIso C ε δ :=
  rfl

/-- Space-translation interleavings are precisely interleavings for the associated flow. -/
def interleavingEquiv (h0 : ∀ V : Opens X, (Opens.map (τ.T 0)).obj V = V)
    (ε : ℝ≥0) (F G : X.Sheaf C) :
    τ.Interleaving ε F G ≃ (τ.toFlow C h0).Interleaving ε F G where
  toFun i :=
    { φ := i.φ
      ψ := i.ψ
      φ_ψ := by
        simpa only [toFlow_obj τ C h0, toFlow_compIso τ C h0,
          toFlow_unit_eq_transition τ C h0] using i.φ_ψ
      ψ_φ := by
        simpa only [toFlow_obj τ C h0, toFlow_compIso τ C h0,
          toFlow_unit_eq_transition τ C h0] using i.ψ_φ }
  invFun i :=
    { φ := i.φ
      ψ := i.ψ
      φ_ψ := by
        simpa only [toFlow_obj τ C h0, toFlow_compIso τ C h0,
          toFlow_unit_eq_transition τ C h0] using i.φ_ψ
      ψ_φ := by
        simpa only [toFlow_obj τ C h0, toFlow_compIso τ C h0,
          toFlow_unit_eq_transition τ C h0] using i.ψ_φ }
  left_inv := by intro i; cases i; rfl
  right_inv := by intro i; cases i; rfl

/-- The sheaf space-translation distance equals the extended distance of its strong flow. -/
theorem interleavingDistance_eq_interleavingDist
    (h0 : ∀ V : Opens X, (Opens.map (τ.T 0)).obj V = V) (F G : X.Sheaf C) :
    τ.interleavingDistance F G = (τ.toFlow C h0).interleavingDist F G := by
  apply le_antisymm
  · exact le_iInf₂ fun ε ⟨i⟩ =>
      iInf₂_le ε ⟨(τ.interleavingEquiv C h0 ε F G).symm i⟩
  · exact le_iInf₂ fun ε ⟨i⟩ =>
      iInf₂_le ε ⟨(τ.interleavingEquiv C h0 ε F G) i⟩

/-- Under fixed-zero normalization, the space-translation interleaving distance satisfies the
extended triangle inequality. -/
theorem interleavingDistance_triangle
    (h0 : ∀ V : Opens X, (Opens.map (τ.T 0)).obj V = V) (F G H : X.Sheaf C) :
    τ.interleavingDistance F H ≤ τ.interleavingDistance F G + τ.interleavingDistance G H := by
  rw [τ.interleavingDistance_eq_interleavingDist C h0 F H,
    τ.interleavingDistance_eq_interleavingDist C h0 F G,
    τ.interleavingDistance_eq_interleavingDist C h0 G H]
  exact (τ.toFlow C h0).interleavingDist_triangle F G H

end TDA.Sheaf.SpaceTranslation
