import TDA.Stability.FlowInterleavingDistance
import TDA.Stability.FlowExamples

/-!
# Interleaving fixtures over strong flows

* For the trivial flow on `Type`, every `ε`-interleaving is an isomorphism; `PEmpty` and
  `PUnit` admit no interleaving, so their distance is `⊤`; the distance of an object to itself
  is `0`, attained by a `0`-interleaving.
* For an arbitrary strong flow: the triangle inequality with an infinite summand, composition of
  unit witnesses at unequal parameters, enlargement at the boundaries `0 ≤ ε` and `ε ≤ ε`, and
  the round trips of `Interleaving.zeroEquivIso`.
* For the translation flow on `ℝ≥0 ⥤ Type`, composition and enlargement of unit witnesses,
  evaluated componentwise.
-/

open CategoryTheory
open scoped NNReal ENNReal

universe v u

namespace TDA.Stability.Examples

open Flow

/-- For the trivial flow, an interleaving is a pair of mutually inverse morphisms. -/
def trivialFlowIso {C : Type u} [Category.{v} C] {ε : ℝ≥0} {X Y : C}
    (i : (trivialFlow C).Interleaving ε X Y) : X ≅ Y where
  hom := i.φ
  inv := i.ψ
  hom_inv_id := by simpa [trivialFlow, Flow.unit] using i.φ_ψ
  inv_hom_id := by simpa [trivialFlow, Flow.unit] using i.ψ_φ

/-- For the trivial flow on `Type`, every `ε`-interleaving gives an isomorphism. -/
theorem trivialFlow_nonempty_iso {ε : ℝ≥0} {X Y : Type u}
    (i : (trivialFlow (Type u)).Interleaving ε X Y) : Nonempty (X ≅ Y) :=
  ⟨trivialFlowIso i⟩

/-- Empty witness set: `PEmpty` and `PUnit` are at distance `⊤` for the trivial flow. -/
theorem trivialFlow_interleavingDist_pEmpty_pUnit :
    (trivialFlow (Type u)).interleavingDist PEmpty.{u + 1} PUnit.{u + 1} = ⊤ :=
  interleavingDist_eq_top_iff.2 fun _ => ⟨fun i => (i.ψ PUnit.unit).elim⟩

/-- The distance of an object to itself is `0`, attained by the unit witness. -/
example (X : Type u) :
    (trivialFlow (Type u)).interleavingDist X X = 0 ∧
      Nonempty ((trivialFlow (Type u)).Interleaving 0 X X) :=
  ⟨interleavingDist_self _ X, ⟨Interleaving.refl _ 0 X⟩⟩

variable {C : Type u} [Category.{v} C] (T : Flow C)

/-- The triangle inequality with an infinite summand. -/
example (X Y Z : C) (h : T.interleavingDist X Y = ⊤) :
    T.interleavingDist X Z ≤ T.interleavingDist X Y + T.interleavingDist Y Z := by
  simp [h]

/-- Unit witnesses at unequal parameters compose to an interleaving at the sum. -/
example (X : C) : T.Interleaving 3 X X := by
  have i := (Interleaving.refl T 1 X).trans (Interleaving.refl T 2 X)
  norm_num at i
  exact i

/-- Composing unit witnesses: the first map is a composite of units. -/
example (X : C) :
    ((Interleaving.refl T 1 X).trans (Interleaving.refl T 2 X)).φ =
      (T.unit 1).app X ≫ (T.obj 1).map ((T.unit 2).app X) ≫ (T.compIso 1 2).hom.app X :=
  Interleaving.trans_φ _ _

/-- Enlargement from `0`. -/
example {X Y : C} (i : T.Interleaving 0 X Y) (ε : ℝ≥0) : T.Interleaving ε X Y :=
  i.mono (zero_le : 0 ≤ ε)

/-- Enlargement along `ε ≤ ε` keeps the maps up to identity order maps. -/
example {ε : ℝ≥0} {X Y : C} (i : T.Interleaving ε X Y) : i.mono le_rfl = i := by
  ext <;> simp [Interleaving.mono, T.le_app_self]

/-- The round trips of `zeroEquivIso`. -/
example {X Y : C} (i : T.Interleaving 0 X Y) :
    Interleaving.zeroEquivIso.symm (Interleaving.zeroEquivIso i) = i :=
  Interleaving.zeroEquivIso.symm_apply_apply i

example {X Y : C} (e : X ≅ Y) :
    Interleaving.zeroEquivIso (T := T) (Interleaving.zeroEquivIso.symm e) = e :=
  Interleaving.zeroEquivIso.apply_symm_apply e

/-- In the translation flow on `ℝ≥0 ⥤ Type`, the composite of unit witnesses at `1` and `2`
has the components of the image of `p ≤ p + 1 + 2`. -/
example (F : ℝ≥0 ⥤ Type) (p : ℝ≥0) :
    (((Interleaving.refl addFlow 1 F).trans (Interleaving.refl addFlow 2 F)).φ).app p =
      F.map (homOfLE (le_self_add : p ≤ p + (1 + 2))) := by
  simp only [Interleaving.trans_φ, Interleaving.refl, NatTrans.comp_app,
    ofTranslation_unit_app_app, ofTranslation_obj_map_app, ofTranslation_compIso_hom_app_app]
  erw [← F.map_comp, ← F.map_comp]
  rfl

/-- In the translation flow, enlarging the unit witness at `1` to `2` gives the unit
components at `2`. -/
example (F : ℝ≥0 ⥤ Type) (p : ℝ≥0) :
    (((Interleaving.refl addFlow 1 F).mono (one_le_two : (1 : ℝ≥0) ≤ 2)).φ).app p =
      F.map (homOfLE (le_self_add : p ≤ p + 2)) := by
  simp only [Interleaving.mono, Interleaving.refl, NatTrans.comp_app,
    ofTranslation_unit_app_app, ofTranslation_le_app_app]
  erw [← F.map_comp]
  rfl

end TDA.Stability.Examples
