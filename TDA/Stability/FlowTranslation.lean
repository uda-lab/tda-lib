import TDA.Stability.Flow
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Translation flows on diagrams over a preorder

A translation of a preorder `P` is a family of order homs `τ a : P →o P` for `a : ℝ≥0` that
increases with `a`, satisfies `τ 0 p ≈ p` and `τ b (τ a p) ≈ τ (a + b) p`, where `≈` means
inequality in both directions. Precomposition with `τ a` is then a strong flow on diagrams
`P ⥤ D` in an arbitrary category `D` (`ofTranslation`). Its order maps, unit isomorphism and
composition isomorphisms have the components `F.map (homOfLE _)` of a diagram `F`, and every
coherence law follows from thinness of the preorder category.

The endofunctor at `a` is `(Functor.whiskeringLeft P P D).obj (τ a).toFunctor`
(`ofTranslation_obj`). See `docs/math/stability-flow.md`.
-/

open CategoryTheory
open scoped NNReal

universe w v u

namespace TDA.Stability

/-- A translation of a preorder: monotone self-maps `toFun a` indexed by `a : ℝ≥0`, increasing in
`a`, with `toFun 0 p` and `p` comparable both ways and `toFun b (toFun a p)` and
`toFun (a + b) p` comparable both ways. -/
structure Translation (P : Type w) [Preorder P] where
  /-- The translation by a parameter. -/
  toFun : ℝ≥0 → P →o P
  apply_le_apply {a b : ℝ≥0} (h : a ≤ b) (p : P) : toFun a p ≤ toFun b p
  apply_zero_le (p : P) : toFun 0 p ≤ p
  le_apply_zero (p : P) : p ≤ toFun 0 p
  apply_apply_le (a b : ℝ≥0) (p : P) : toFun b (toFun a p) ≤ toFun (a + b) p
  le_apply_apply (a b : ℝ≥0) (p : P) : toFun (a + b) p ≤ toFun b (toFun a p)

namespace Translation

variable {P : Type w} [Preorder P] (τ : Translation P)

/-- Every point lies below its translates. -/
theorem le_apply (a : ℝ≥0) (p : P) : p ≤ τ.toFun a p :=
  (τ.le_apply_zero p).trans (τ.apply_le_apply (zero_le : 0 ≤ a) p)

end Translation

namespace Flow

variable {P : Type w} [Preorder P]

/-- Thinness of the preorder category: a diagram identifies parallel morphisms. -/
private theorem map_eq_map {D' : Type*} [Category D'] (F : P ⥤ D') {p q : P} (f g : p ⟶ q) :
    F.map f = F.map g :=
  congrArg F.map (Subsingleton.elim f g)

private theorem map_comp3_eq_comp2 {D' : Type*} [Category D'] (F : P ⥤ D') {p q r s q' : P}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) (f' : p ⟶ q') (g' : q' ⟶ s) :
    F.map f ≫ F.map g ≫ F.map h = F.map f' ≫ F.map g' := by
  rw [← F.map_comp, ← F.map_comp, ← F.map_comp]
  exact map_eq_map F _ _

/-- Precomposition along pointwise comparable index functors, as a natural transformation of
the precomposition endofunctors. -/
private def precompHom (D : Type u) [Category.{v} D] {f g : P ⥤ P} (h : ∀ p, f.obj p ≤ g.obj p) :
    (Functor.whiskeringLeft P P D).obj f ⟶ (Functor.whiskeringLeft P P D).obj g :=
  (Functor.whiskeringLeft P P D).map
    { app := fun p => homOfLE (h p)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

/-- Precomposition along index functors comparable both ways, as an isomorphism of the
precomposition endofunctors. -/
private def precompIso (D : Type u) [Category.{v} D] {f g : P ⥤ P} (h : ∀ p, f.obj p ≤ g.obj p)
    (h' : ∀ p, g.obj p ≤ f.obj p) :
    (Functor.whiskeringLeft P P D).obj f ≅ (Functor.whiskeringLeft P P D).obj g where
  hom := precompHom D h
  inv := precompHom D h'
  hom_inv_id := by
    ext F p
    exact (F.map_comp _ _).symm.trans ((map_eq_map F _ _).trans (F.map_id _))
  inv_hom_id := by
    ext F p
    exact (F.map_comp _ _).symm.trans ((map_eq_map F _ _).trans (F.map_id _))

/-- The strong flow of a translation on diagrams `P ⥤ D`: precomposition with the translates,
with order maps, unit and composition given componentwise by images of order relations. -/
def ofTranslation (τ : Translation P) (D : Type u) [Category.{v} D] : Flow (P ⥤ D) where
  obj a := (Functor.whiskeringLeft P P D).obj (τ.toFun a).toFunctor
  le h := precompHom D (τ.apply_le_apply h)
  le_id a := by
    ext F p
    exact (map_eq_map F _ _).trans (F.map_id _)
  le_comp h h' := by
    ext F p
    exact (F.map_comp _ _).symm.trans (map_eq_map F _ _)
  zeroIso := precompIso (g := 𝟭 P) D τ.apply_zero_le τ.le_apply_zero
  compIso a b :=
    precompIso (f := (τ.toFun a).toFunctor ⋙ (τ.toFun b).toFunctor) D
      (τ.apply_apply_le a b) (τ.le_apply_apply a b)
  compIso_hom_le_left h b X := by
    ext p
    exact (X.map_comp _ _).symm.trans ((map_eq_map X _ _).trans (X.map_comp _ _))
  compIso_hom_le_right a b b' h X := by
    ext p
    exact (X.map_comp _ _).symm.trans ((map_eq_map X _ _).trans (X.map_comp _ _))
  assoc a b c X := by
    ext p
    exact map_comp3_eq_comp2 X _ _ _ _ _
  zero_left b X := by
    ext p
    exact (X.map_comp _ _).symm.trans (map_eq_map X _ _)
  zero_right a X := by
    ext p
    exact (X.map_comp _ _).symm.trans (map_eq_map X _ _)

variable {D : Type u} [Category.{v} D] (τ : Translation P)

theorem ofTranslation_obj (a : ℝ≥0) :
    (ofTranslation τ D).obj a =
      (Functor.whiskeringLeft P P D).obj (τ.toFun a).toFunctor := rfl

@[simp]
theorem ofTranslation_obj_obj_obj (a : ℝ≥0) (F : P ⥤ D) (p : P) :
    (((ofTranslation τ D).obj a).obj F).obj p = F.obj (τ.toFun a p) := rfl

@[simp]
theorem ofTranslation_obj_obj_map (a : ℝ≥0) (F : P ⥤ D) {p q : P} (f : p ⟶ q) :
    (((ofTranslation τ D).obj a).obj F).map f = F.map (homOfLE ((τ.toFun a).monotone f.le)) :=
  rfl

@[simp]
theorem ofTranslation_obj_map_app (a : ℝ≥0) {F G : P ⥤ D} (α : F ⟶ G) (p : P) :
    (((ofTranslation τ D).obj a).map α).app p = α.app (τ.toFun a p) := rfl

@[simp]
theorem ofTranslation_le_app_app {a b : ℝ≥0} (h : a ≤ b) (F : P ⥤ D) (p : P) :
    (((ofTranslation τ D).le h).app F).app p = F.map (homOfLE (τ.apply_le_apply h p)) := rfl

@[simp]
theorem ofTranslation_zeroIso_hom_app_app (F : P ⥤ D) (p : P) :
    ((ofTranslation τ D).zeroIso.hom.app F).app p = F.map (homOfLE (τ.apply_zero_le p)) := rfl

@[simp]
theorem ofTranslation_zeroIso_inv_app_app (F : P ⥤ D) (p : P) :
    ((ofTranslation τ D).zeroIso.inv.app F).app p = F.map (homOfLE (τ.le_apply_zero p)) := rfl

@[simp]
theorem ofTranslation_compIso_hom_app_app (a b : ℝ≥0) (F : P ⥤ D) (p : P) :
    (((ofTranslation τ D).compIso a b).hom.app F).app p =
      F.map (homOfLE (τ.apply_apply_le a b p)) := rfl

@[simp]
theorem ofTranslation_compIso_inv_app_app (a b : ℝ≥0) (F : P ⥤ D) (p : P) :
    (((ofTranslation τ D).compIso a b).inv.app F).app p =
      F.map (homOfLE (τ.le_apply_apply a b p)) := rfl

@[simp]
theorem ofTranslation_unit_app_app (a : ℝ≥0) (F : P ⥤ D) (p : P) :
    (((ofTranslation τ D).unit a).app F).app p = F.map (homOfLE (τ.le_apply a p)) :=
  (F.map_comp _ _).symm.trans (map_eq_map F _ _)

end Flow

end TDA.Stability
