import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Basic.NNReal.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Strong flows on a category

A strong flow on a category `C` is a family of endofunctors `T a` indexed by `a : ℝ≥0`, with
order maps `T a ⟶ T b` for `a ≤ b`, a unit isomorphism `T 0 ≅ 𝟭 C` and composition
isomorphisms `T b ⋙ T a ≅ T (a + b)`, subject to explicit coherence laws: functoriality of the
order maps, naturality of the composition in both parameters, associativity and both unit
laws. The unit and the composition are isomorphisms, not definitional equalities.

The composition is oriented as `(T a).obj ((T b).obj X) ⟶ (T (a + b)).obj X`. The coherence
laws are stated per object; parameter equalities only occur through order maps along `h.le` and
`h.ge` (`Flow.eqIso`), never as equalities of functors.

The derived API provides the unit `η_a : 𝟭 C ⟶ T a`, its compatibility with order maps, the
naturality of the composition and the whiskered-unit laws used by interleavings.

No lax variant is defined: the unit and the composition are always invertible. See
`docs/math/stability-flow.md`.
-/

open CategoryTheory
open scoped NNReal

universe v u

namespace TDA.Stability

/-- A strong flow on `C`: endofunctors `obj a` for `a : ℝ≥0` with order maps, a unit
isomorphism `obj 0 ≅ 𝟭 C`, composition isomorphisms `obj b ⋙ obj a ≅ obj (a + b)` and their
coherence laws (functoriality of the order maps, naturality of the composition in each
parameter, associativity, left and right unit laws). -/
structure Flow (C : Type u) [Category.{v} C] where
  /-- The endofunctor at a parameter. -/
  obj : ℝ≥0 → C ⥤ C
  /-- The order map `obj a ⟶ obj b` for `a ≤ b`. -/
  le {a b : ℝ≥0} (h : a ≤ b) : obj a ⟶ obj b
  le_id (a : ℝ≥0) : le (le_refl a) = 𝟙 (obj a)
  le_comp {a b c : ℝ≥0} (h : a ≤ b) (h' : b ≤ c) : le h ≫ le h' = le (h.trans h')
  /-- The unit isomorphism at parameter `0`. -/
  zeroIso : obj 0 ≅ 𝟭 C
  /-- The composition isomorphism, `(obj a).obj ((obj b).obj X) ≅ (obj (a + b)).obj X`. -/
  compIso (a b : ℝ≥0) : obj b ⋙ obj a ≅ obj (a + b)
  compIso_hom_le_left {a a' : ℝ≥0} (h : a ≤ a') (b : ℝ≥0) (X : C) :
    (compIso a b).hom.app X ≫ (le (add_le_add h le_rfl)).app X =
      (le h).app ((obj b).obj X) ≫ (compIso a' b).hom.app X
  compIso_hom_le_right (a : ℝ≥0) {b b' : ℝ≥0} (h : b ≤ b') (X : C) :
    (compIso a b).hom.app X ≫ (le (add_le_add le_rfl h)).app X =
      (obj a).map ((le h).app X) ≫ (compIso a b').hom.app X
  assoc (a b c : ℝ≥0) (X : C) :
    (obj a).map ((compIso b c).hom.app X) ≫ (compIso a (b + c)).hom.app X ≫
        (le (add_assoc a b c).ge).app X =
      (compIso a b).hom.app ((obj c).obj X) ≫ (compIso (a + b) c).hom.app X
  zero_left (b : ℝ≥0) (X : C) :
    (compIso 0 b).hom.app X ≫ (le (zero_add b).le).app X = zeroIso.hom.app ((obj b).obj X)
  zero_right (a : ℝ≥0) (X : C) :
    (compIso a 0).hom.app X ≫ (le (add_zero a).le).app X = (obj a).map (zeroIso.hom.app X)

namespace Flow

variable {C : Type u} [Category.{v} C] (T : Flow C)

/-- An order map from a parameter to itself is the identity. -/
theorem le_self {a : ℝ≥0} (h : a ≤ a) : T.le h = 𝟙 _ :=
  T.le_id a

/-- Componentwise composition of order maps. -/
@[reassoc]
theorem le_app_comp_le_app {a b c : ℝ≥0} (h : a ≤ b) (h' : b ≤ c) (X : C) :
    (T.le h).app X ≫ (T.le h').app X = (T.le (h.trans h')).app X := by
  rw [← NatTrans.comp_app, T.le_comp]

/-- An order map from a parameter to itself is the identity in each component. -/
theorem le_app_self {a : ℝ≥0} (h : a ≤ a) (X : C) : (T.le h).app X = 𝟙 _ := by
  rw [T.le_self h, NatTrans.id_app]

/-- The identification of the endofunctors at equal parameters, by the two order maps. -/
@[simps]
def eqIso {a b : ℝ≥0} (h : a = b) : T.obj a ≅ T.obj b where
  hom := T.le h.le
  inv := T.le h.ge
  hom_inv_id := by rw [T.le_comp, T.le_self]
  inv_hom_id := by rw [T.le_comp, T.le_self]

theorem eqIso_refl (a : ℝ≥0) : T.eqIso (rfl : a = a) = Iso.refl _ := by
  ext1
  exact T.le_self _

/-- The unit `𝟭 C ⟶ obj a`: the inverse unit isomorphism followed by the order map
from `0`. -/
def unit (a : ℝ≥0) : 𝟭 C ⟶ T.obj a :=
  T.zeroIso.inv ≫ T.le (zero_le : 0 ≤ a)

theorem unit_app (a : ℝ≥0) (X : C) :
    (T.unit a).app X = T.zeroIso.inv.app X ≫ (T.le (zero_le : 0 ≤ a)).app X := rfl

theorem unit_zero : T.unit 0 = T.zeroIso.inv := by
  rw [unit, T.le_self, Category.comp_id]

@[reassoc]
theorem unit_comp_le {a b : ℝ≥0} (h : a ≤ b) : T.unit a ≫ T.le h = T.unit b := by
  rw [unit, Category.assoc, T.le_comp]
  rfl

@[reassoc]
theorem unit_app_comp_le_app {a b : ℝ≥0} (h : a ≤ b) (X : C) :
    (T.unit a).app X ≫ (T.le h).app X = (T.unit b).app X := by
  rw [← NatTrans.comp_app, T.unit_comp_le]

/-- Naturality of the composition isomorphism in the object. -/
@[reassoc]
theorem compIso_hom_app_naturality (a b : ℝ≥0) {X Y : C} (f : X ⟶ Y) :
    (T.obj a).map ((T.obj b).map f) ≫ (T.compIso a b).hom.app Y =
      (T.compIso a b).hom.app X ≫ (T.obj (a + b)).map f :=
  (T.compIso a b).hom.naturality f

/-- Naturality of the inverse composition isomorphism in the object. -/
@[reassoc]
theorem compIso_inv_app_naturality (a b : ℝ≥0) {X Y : C} (f : X ⟶ Y) :
    (T.obj (a + b)).map f ≫ (T.compIso a b).inv.app Y =
      (T.compIso a b).inv.app X ≫ (T.obj a).map ((T.obj b).map f) :=
  (T.compIso a b).inv.naturality f

/-- Naturality of the composition isomorphism in both parameters. -/
@[reassoc]
theorem le_app_comp_map_le_app_comp_compIso_hom_app {a a' b b' : ℝ≥0}
    (ha : a ≤ a') (hb : b ≤ b') (X : C) :
    (T.le ha).app ((T.obj b).obj X) ≫ (T.obj a').map ((T.le hb).app X) ≫
        (T.compIso a' b').hom.app X =
      (T.compIso a b).hom.app X ≫ (T.le (add_le_add ha hb)).app X := by
  rw [← T.compIso_hom_le_right, ← Category.assoc, ← T.compIso_hom_le_left, Category.assoc,
    T.le_app_comp_le_app]

/-- The composition with second parameter `0`, solved for the composition isomorphism. -/
theorem compIso_hom_app_zero_right (a : ℝ≥0) (X : C) :
    (T.compIso a 0).hom.app X =
      (T.obj a).map (T.zeroIso.hom.app X) ≫ (T.le (add_zero a).ge).app X := by
  rw [← T.zero_right, Category.assoc, T.le_app_comp_le_app, T.le_app_self, Category.comp_id]

/-- The composition with first parameter `0`, solved for the composition isomorphism. -/
theorem compIso_hom_app_zero_left (b : ℝ≥0) (X : C) :
    (T.compIso 0 b).hom.app X =
      T.zeroIso.hom.app ((T.obj b).obj X) ≫ (T.le (zero_add b).ge).app X := by
  rw [← T.zero_left, Category.assoc, T.le_app_comp_le_app, T.le_app_self, Category.comp_id]

/-- The unit at the outer parameter, followed by the composition, is the order map
`b ≤ a + b`. -/
@[reassoc]
theorem unit_app_obj_comp_compIso_hom_app (a b : ℝ≥0) (X : C) :
    (T.unit a).app ((T.obj b).obj X) ≫ (T.compIso a b).hom.app X =
      (T.le (le_add_self : b ≤ a + b)).app X := by
  rw [unit_app, Category.assoc, ← T.compIso_hom_le_left, T.compIso_hom_app_zero_left,
    Category.assoc, Iso.inv_hom_id_app_assoc, T.le_app_comp_le_app]

/-- The unit at the inner parameter, mapped by the outer endofunctor and followed by the
composition, is the order map `a ≤ a + b`. -/
@[reassoc]
theorem map_unit_app_comp_compIso_hom_app (a b : ℝ≥0) (X : C) :
    (T.obj a).map ((T.unit b).app X) ≫ (T.compIso a b).hom.app X =
      (T.le (le_self_add : a ≤ a + b)).app X := by
  rw [unit_app, Functor.map_comp, Category.assoc, ← T.compIso_hom_le_right,
    T.compIso_hom_app_zero_right, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, T.le_app_comp_le_app]

/-- Two units, the outer one whiskered, compose with the composition to the unit at the
sum. -/
@[reassoc]
theorem unit_app_comp_unit_app_obj_comp_compIso_hom_app (a b : ℝ≥0) (X : C) :
    (T.unit b).app X ≫ (T.unit a).app ((T.obj b).obj X) ≫ (T.compIso a b).hom.app X =
      (T.unit (a + b)).app X := by
  rw [T.unit_app_obj_comp_compIso_hom_app, T.unit_app_comp_le_app]

/-- Two units, the inner one mapped by the outer endofunctor, compose with the composition to
the unit at the sum. -/
@[reassoc]
theorem unit_app_comp_map_unit_app_comp_compIso_hom_app (a b : ℝ≥0) (X : C) :
    (T.unit a).app X ≫ (T.obj a).map ((T.unit b).app X) ≫ (T.compIso a b).hom.app X =
      (T.unit (a + b)).app X := by
  rw [T.map_unit_app_comp_compIso_hom_app, T.unit_app_comp_le_app]

/-- The flow as a functor from the preorder category `ℝ≥0` to endofunctors. -/
@[simps]
def toFunctor : ℝ≥0 ⥤ (C ⥤ C) where
  obj := T.obj
  map f := T.le f.le
  map_id a := T.le_id a
  map_comp f g := (T.le_comp f.le g.le).symm

end Flow

end TDA.Stability
