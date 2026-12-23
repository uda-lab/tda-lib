import TDA.Stability.FlowTranslation
import Mathlib.CategoryTheory.Types.Basic

/-!
# Strong flow fixtures

* `trivialFlow C`: the identity endofunctor at every parameter, with identity order maps, unit
  and composition. Every coherence field is proved.
* `addTranslation`: translation of `ℝ≥0` by `(· + a)`, and its flow on `ℝ≥0 ⥤ Type`: the unit
  component evaluates to an image of an order relation, and `zero_left` holds at a nonzero
  diagram.
* `unit_zero` at the parameter `0`, and `unit_comp_le` at `0 ≤ 1`, `1 < 2` and `0 ≤ 0`.
-/

open CategoryTheory
open scoped NNReal

universe v u

namespace TDA.Stability.Examples

open Flow

/-- The trivial strong flow: the identity endofunctor at every parameter. -/
def trivialFlow (C : Type u) [Category.{v} C] : Flow C where
  obj _ := 𝟭 C
  le _ := 𝟙 _
  le_id _ := rfl
  le_comp _ _ := Category.comp_id _
  zeroIso := Iso.refl _
  compIso _ _ := Iso.refl _
  compIso_hom_le_left := by intros; simp
  compIso_hom_le_right := by intros; simp
  assoc := by intros; simp
  zero_left := by intros; simp
  zero_right := by intros; simp

/-- The unit of the trivial flow is the identity at every parameter. -/
example (C : Type u) [Category.{v} C] (a : ℝ≥0) (X : C) :
    ((trivialFlow C).unit a).app X = 𝟙 X := by
  simp [Flow.unit_app, trivialFlow]

/-- Translation of `ℝ≥0` by `(· + a)`. -/
def addTranslation : Translation ℝ≥0 where
  toFun a := ⟨(· + a), fun _ _ h => add_le_add h le_rfl⟩
  apply_le_apply h _ := add_le_add le_rfl h
  apply_zero_le p := (add_zero p).le
  le_apply_zero p := (add_zero p).ge
  apply_apply_le a b p := (add_assoc p a b).le
  le_apply_apply a b p := (add_assoc p a b).ge

/-- The translation flow of `addTranslation` on `ℝ≥0 ⥤ Type`. -/
abbrev addFlow : Flow (ℝ≥0 ⥤ Type) := ofTranslation addTranslation Type

/-- The unit component of the translation flow is the image of `p ≤ p + a`. -/
example (a : ℝ≥0) (F : ℝ≥0 ⥤ Type) (p : ℝ≥0) :
    ((addFlow.unit a).app F).app p = F.map (homOfLE (le_self_add : p ≤ p + a)) :=
  ofTranslation_unit_app_app _ _ _ _

/-- A nonzero diagram: the constant functor at `Bool`. -/
abbrev constBool : ℝ≥0 ⥤ Type := (Functor.const ℝ≥0).obj Bool

/-- The left unit law at a nonzero diagram and a nonzero parameter. -/
example :
    (addFlow.compIso 0 2).hom.app constBool ≫ (addFlow.le (zero_add 2).le).app constBool =
      addFlow.zeroIso.hom.app ((addFlow.obj 2).obj constBool) :=
  addFlow.zero_left 2 constBool

/-- The left unit law at the same diagram, evaluated at a point. -/
example (b : Bool) :
    ((addFlow.compIso 0 2).hom.app constBool ≫
        (addFlow.le (zero_add 2).le).app constBool).app 1 b = b := by
  rw [addFlow.zero_left 2 constBool]
  rfl

/-- `unit_zero` for the translation flow. -/
example : addFlow.unit 0 = addFlow.zeroIso.inv := addFlow.unit_zero

/-- `unit_comp_le` at `ε = 0` and `δ = 1`. -/
example : addFlow.unit 0 ≫ addFlow.le (zero_le_one : (0 : ℝ≥0) ≤ 1) = addFlow.unit 1 :=
  addFlow.unit_comp_le _

/-- `unit_comp_le` at `ε = 1 < δ = 2`. -/
example : addFlow.unit 1 ≫ addFlow.le (one_le_two : (1 : ℝ≥0) ≤ 2) = addFlow.unit 2 :=
  addFlow.unit_comp_le _

/-- `unit_comp_le` at `ε = δ = 0`. -/
example : addFlow.unit 0 ≫ addFlow.le (le_refl (0 : ℝ≥0)) = addFlow.unit 0 :=
  addFlow.unit_comp_le _

/-- `unit_comp_le` for the trivial flow at `ε = 1 < δ = 2`. -/
example (C : Type u) [Category.{v} C] :
    (trivialFlow C).unit 1 ≫ (trivialFlow C).le (one_le_two : (1 : ℝ≥0) ≤ 2) =
      (trivialFlow C).unit 2 :=
  (trivialFlow C).unit_comp_le _

end TDA.Stability.Examples
