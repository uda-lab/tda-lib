import TDA.Stability.Flow

/-!
# Interleavings over a strong flow

For a strong flow `T` on a category `C`, an `ε`-interleaving of objects `X` and `Y` is a pair
`φ : X ⟶ (T.obj ε).obj Y`, `ψ : Y ⟶ (T.obj ε).obj X` whose shifted composites, followed by the
composition isomorphism `T.compIso ε ε`, are the units at `ε + ε`. Interleavings are symmetric,
reflexive with the unit as witness, enlarge along `ε ≤ ε'`, compose with added parameters, are
transported along isomorphisms of both objects, and at parameter `0` are equivalent to
isomorphisms (`Interleaving.zeroEquivIso`). See `docs/math/stability-flow.md`.
-/

open CategoryTheory
open scoped NNReal

universe v u

namespace TDA.Stability

namespace Flow

variable {C : Type u} [Category.{v} C] (T : Flow C)

/-- Naturality of the unit, with the identity functor unfolded. -/
@[reassoc]
theorem unit_app_naturality (a : ℝ≥0) {X Y : C} (f : X ⟶ Y) :
    f ≫ (T.unit a).app Y = (T.unit a).app X ≫ (T.obj a).map f :=
  (T.unit a).naturality f

/-- Naturality of the unit isomorphism, with the identity functor unfolded. -/
@[reassoc]
theorem zeroIso_hom_app_naturality {X Y : C} (f : X ⟶ Y) :
    (T.obj 0).map f ≫ T.zeroIso.hom.app Y = T.zeroIso.hom.app X ≫ f :=
  T.zeroIso.hom.naturality f

/-- The unit at a sum, against the inverse composition isomorphism, is the unit at the outer
parameter followed by the mapped unit at the inner parameter. -/
@[reassoc]
theorem unit_app_comp_compIso_inv_app (a b : ℝ≥0) (X : C) :
    (T.unit (a + b)).app X ≫ (T.compIso a b).inv.app X =
      (T.unit a).app X ≫ (T.obj a).map ((T.unit b).app X) := by
  rw [← T.unit_app_comp_map_unit_app_comp_compIso_hom_app, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app]
  erw [Category.comp_id]

/-- The pair `(φ, ψ)` is an `ε`-interleaving: both shifted composites, followed by the
composition isomorphism, are the unit at `ε + ε`. -/
def IsInterleaving (ε : ℝ≥0) {X Y : C} (φ : X ⟶ (T.obj ε).obj Y)
    (ψ : Y ⟶ (T.obj ε).obj X) : Prop :=
  φ ≫ (T.obj ε).map ψ ≫ (T.compIso ε ε).hom.app X = (T.unit (ε + ε)).app X ∧
    ψ ≫ (T.obj ε).map φ ≫ (T.compIso ε ε).hom.app Y = (T.unit (ε + ε)).app Y

/-- An `ε`-interleaving of `X` and `Y` over the strong flow `T`. -/
structure Interleaving (ε : ℝ≥0) (X Y : C) where
  /-- The map from `X` to the shift of `Y`. -/
  φ : X ⟶ (T.obj ε).obj Y
  /-- The map from `Y` to the shift of `X`. -/
  ψ : Y ⟶ (T.obj ε).obj X
  φ_ψ : φ ≫ (T.obj ε).map ψ ≫ (T.compIso ε ε).hom.app X = (T.unit (ε + ε)).app X
  ψ_φ : ψ ≫ (T.obj ε).map φ ≫ (T.compIso ε ε).hom.app Y = (T.unit (ε + ε)).app Y

namespace Interleaving

variable {T} {ε δ : ℝ≥0} {X Y Z : C}

@[ext]
theorem ext {i j : T.Interleaving ε X Y} (hφ : i.φ = j.φ) (hψ : i.ψ = j.ψ) : i = j := by
  cases i
  cases j
  cases hφ
  cases hψ
  rfl

theorem isInterleaving (i : T.Interleaving ε X Y) : T.IsInterleaving ε i.φ i.ψ :=
  ⟨i.φ_ψ, i.ψ_φ⟩

/-- The interleaving given by a pair satisfying `IsInterleaving`. -/
def ofIsInterleaving {φ : X ⟶ (T.obj ε).obj Y} {ψ : Y ⟶ (T.obj ε).obj X}
    (h : T.IsInterleaving ε φ ψ) : T.Interleaving ε X Y :=
  ⟨φ, ψ, h.1, h.2⟩

theorem nonempty_iff : Nonempty (T.Interleaving ε X Y) ↔
    ∃ (φ : X ⟶ (T.obj ε).obj Y) (ψ : Y ⟶ (T.obj ε).obj X), T.IsInterleaving ε φ ψ :=
  ⟨fun ⟨i⟩ => ⟨i.φ, i.ψ, i.isInterleaving⟩, fun ⟨_, _, h⟩ => ⟨ofIsInterleaving h⟩⟩

@[reassoc]
theorem φ_comp_map_ψ (i : T.Interleaving ε X Y) :
    i.φ ≫ (T.obj ε).map i.ψ = (T.unit (ε + ε)).app X ≫ (T.compIso ε ε).inv.app X := by
  rw [← i.φ_ψ, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]

@[reassoc]
theorem ψ_comp_map_φ (i : T.Interleaving ε X Y) :
    i.ψ ≫ (T.obj ε).map i.φ = (T.unit (ε + ε)).app Y ≫ (T.compIso ε ε).inv.app Y := by
  rw [← i.ψ_φ, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]

/-- Interleavings are symmetric: exchange the two maps. -/
def symm (i : T.Interleaving ε X Y) : T.Interleaving ε Y X :=
  ⟨i.ψ, i.φ, i.ψ_φ, i.φ_ψ⟩

@[simp]
theorem symm_symm (i : T.Interleaving ε X Y) : i.symm.symm = i := rfl

variable (T) in
/-- The unit at `ε` is an `ε`-interleaving of an object with itself. -/
def refl (ε : ℝ≥0) (X : C) : T.Interleaving ε X X :=
  ⟨(T.unit ε).app X, (T.unit ε).app X,
    T.unit_app_comp_map_unit_app_comp_compIso_hom_app ε ε X,
    T.unit_app_comp_map_unit_app_comp_compIso_hom_app ε ε X⟩

@[simp]
theorem symm_φ (i : T.Interleaving ε X Y) : i.symm.φ = i.ψ := rfl

@[simp]
theorem symm_ψ (i : T.Interleaving ε X Y) : i.symm.ψ = i.φ := rfl

private theorem mono_eq (φ : X ⟶ (T.obj ε).obj Y) (ψ : Y ⟶ (T.obj ε).obj X)
    (h : φ ≫ (T.obj ε).map ψ ≫ (T.compIso ε ε).hom.app X = (T.unit (ε + ε)).app X)
    {ε' : ℝ≥0} (hε : ε ≤ ε') :
    (φ ≫ (T.le hε).app Y) ≫ (T.obj ε').map (ψ ≫ (T.le hε).app X) ≫
        (T.compIso ε' ε').hom.app X = (T.unit (ε' + ε')).app X := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← NatTrans.naturality_assoc (T.le hε) ψ, T.le_app_comp_map_le_app_comp_compIso_hom_app,
    reassoc_of% h, T.unit_app_comp_le_app]

/-- Enlarge an interleaving along `ε ≤ ε'` by the order maps. -/
def mono (i : T.Interleaving ε X Y) {ε' : ℝ≥0} (h : ε ≤ ε') : T.Interleaving ε' X Y :=
  ⟨i.φ ≫ (T.le h).app Y, i.ψ ≫ (T.le h).app X, mono_eq i.φ i.ψ i.φ_ψ h,
    mono_eq i.ψ i.φ i.ψ_φ h⟩

theorem mono_φ (i : T.Interleaving ε X Y) {ε' : ℝ≥0} (h : ε ≤ ε') :
    (i.mono h).φ = i.φ ≫ (T.le h).app Y := rfl

theorem mono_ψ (i : T.Interleaving ε X Y) {ε' : ℝ≥0} (h : ε ≤ ε') :
    (i.mono h).ψ = i.ψ ≫ (T.le h).app X := rfl

/-- The inner part of the composite of two interleavings. -/
private theorem trans_inner (i : T.Interleaving ε X Y) (j : T.Interleaving δ Y Z) :
    j.φ ≫ (T.obj δ).map (j.ψ ≫ (T.obj δ).map i.ψ ≫ (T.compIso δ ε).hom.app X) =
      i.ψ ≫ (T.le (le_add_self : ε ≤ δ + ε)).app X ≫
        (T.unit δ).app ((T.obj (δ + ε)).obj X) := by
  simp only [Functor.map_comp]
  rw [j.φ_comp_map_ψ_assoc, ← T.compIso_inv_app_naturality_assoc,
    ← T.unit_app_naturality_assoc, T.unit_app_comp_compIso_inv_app_assoc, ← Functor.map_comp,
    T.unit_app_obj_comp_compIso_hom_app, ← T.unit_app_naturality]

/-- The composite of two interleavings, at the upper parameters `ε + δ` and `δ + ε`. -/
private theorem trans_core (i : T.Interleaving ε X Y) (j : T.Interleaving δ Y Z) :
    i.φ ≫ (T.obj ε).map j.φ ≫ (T.compIso ε δ).hom.app Z ≫
        (T.obj (ε + δ)).map (j.ψ ≫ (T.obj δ).map i.ψ ≫ (T.compIso δ ε).hom.app X) ≫
        (T.compIso (ε + δ) (δ + ε)).hom.app X =
      (T.unit ((ε + δ) + (δ + ε))).app X := by
  rw [← T.compIso_hom_app_naturality_assoc, ← Functor.map_comp_assoc, trans_inner i j]
  simp only [Functor.map_comp, Category.assoc]
  rw [T.map_unit_app_comp_compIso_hom_app_assoc,
    NatTrans.naturality_assoc (T.le (le_self_add : ε ≤ ε + δ)),
    T.le_app_comp_map_le_app_comp_compIso_hom_app, reassoc_of% i.φ_ψ, T.unit_app_comp_le_app]

/-- The composite of two interleavings with free upper parameters `s ≥ ε + δ` and
`t ≥ δ + ε`; both equations of `trans` are instances. -/
private theorem trans_equation (i : T.Interleaving ε X Y) (j : T.Interleaving δ Y Z)
    {s t : ℝ≥0} (hs : ε + δ ≤ s) (ht : δ + ε ≤ t) :
    (i.φ ≫ (T.obj ε).map j.φ ≫ (T.compIso ε δ).hom.app Z ≫ (T.le hs).app Z) ≫
        (T.obj s).map (j.ψ ≫ (T.obj δ).map i.ψ ≫ (T.compIso δ ε).hom.app X ≫
          (T.le ht).app X) ≫
        (T.compIso s t).hom.app X =
      (T.unit (s + t)).app X := by
  rw [show j.ψ ≫ (T.obj δ).map i.ψ ≫ (T.compIso δ ε).hom.app X ≫ (T.le ht).app X =
      (j.ψ ≫ (T.obj δ).map i.ψ ≫ (T.compIso δ ε).hom.app X) ≫ (T.le ht).app X by
    simp only [Category.assoc], Functor.map_comp]
  simp only [Category.assoc]
  have hl := T.compIso_hom_le_left hs (δ + ε) X
  rw [← T.compIso_hom_le_right,
    ← NatTrans.naturality_assoc (T.le hs) (j.ψ ≫ (T.obj δ).map i.ψ ≫ (T.compIso δ ε).hom.app X),
    ← reassoc_of% hl, T.le_app_comp_le_app, reassoc_of% (trans_core i j),
    T.unit_app_comp_le_app]

/-- The composite of an `ε`-interleaving of `X, Y` and a `δ`-interleaving of `Y, Z`, an
`(ε + δ)`-interleaving of `X, Z`. -/
def trans (i : T.Interleaving ε X Y) (j : T.Interleaving δ Y Z) :
    T.Interleaving (ε + δ) X Z where
  φ := i.φ ≫ (T.obj ε).map j.φ ≫ (T.compIso ε δ).hom.app Z
  ψ := j.ψ ≫ (T.obj δ).map i.ψ ≫ (T.compIso δ ε).hom.app X ≫ (T.le (add_comm δ ε).le).app X
  φ_ψ := by
    simpa only [T.le_app_self, Category.comp_id] using
      trans_equation i j le_rfl (add_comm δ ε).le
  ψ_φ := by
    simpa only [T.le_app_self, Category.comp_id, symm_φ, symm_ψ] using
      trans_equation j.symm i.symm (add_comm δ ε).le le_rfl

theorem trans_φ (i : T.Interleaving ε X Y) (j : T.Interleaving δ Y Z) :
    (i.trans j).φ = i.φ ≫ (T.obj ε).map j.φ ≫ (T.compIso ε δ).hom.app Z := rfl

theorem trans_ψ (i : T.Interleaving ε X Y) (j : T.Interleaving δ Y Z) :
    (i.trans j).ψ = j.ψ ≫ (T.obj δ).map i.ψ ≫ (T.compIso δ ε).hom.app X ≫
      (T.le (add_comm δ ε).le).app X := rfl

private theorem ofIso_eq (e : X ≅ Y) :
    (e.hom ≫ (T.unit 0).app Y) ≫ (T.obj 0).map (e.inv ≫ (T.unit 0).app X) ≫
        (T.compIso 0 0).hom.app X = (T.unit (0 + 0)).app X := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← T.unit_app_naturality_assoc, Iso.hom_inv_id_assoc,
    T.unit_app_comp_map_unit_app_comp_compIso_hom_app]

/-- An isomorphism, followed by the unit at `0`, is a `0`-interleaving. -/
def ofIso (e : X ≅ Y) : T.Interleaving 0 X Y :=
  ⟨e.hom ≫ (T.unit 0).app Y, e.inv ≫ (T.unit 0).app X, ofIso_eq e, ofIso_eq e.symm⟩

theorem ofIso_φ (e : X ≅ Y) : (ofIso (T := T) e).φ = e.hom ≫ (T.unit 0).app Y := rfl

theorem ofIso_ψ (e : X ≅ Y) : (ofIso (T := T) e).ψ = e.inv ≫ (T.unit 0).app X := rfl

private theorem toIso_eq (φ : X ⟶ (T.obj 0).obj Y) (ψ : Y ⟶ (T.obj 0).obj X)
    (h : φ ≫ (T.obj 0).map ψ ≫ (T.compIso 0 0).hom.app X = (T.unit (0 + 0)).app X) :
    (φ ≫ T.zeroIso.hom.app Y) ≫ ψ ≫ T.zeroIso.hom.app X = 𝟙 X := by
  simp only [Category.assoc]
  erw [← T.zeroIso_hom_app_naturality_assoc ψ]
  rw [← T.zero_left 0 X]
  simp only [Category.assoc]
  rw [reassoc_of% h, T.unit_app_comp_le_app_assoc, T.unit_zero, Iso.inv_hom_id_app]
  rfl

/-- A `0`-interleaving, followed by the unit isomorphism, is an isomorphism. -/
def toIso (i : T.Interleaving 0 X Y) : X ≅ Y where
  hom := i.φ ≫ T.zeroIso.hom.app Y
  inv := i.ψ ≫ T.zeroIso.hom.app X
  hom_inv_id := toIso_eq i.φ i.ψ i.φ_ψ
  inv_hom_id := toIso_eq i.ψ i.φ i.ψ_φ

theorem toIso_hom (i : T.Interleaving 0 X Y) : i.toIso.hom = i.φ ≫ T.zeroIso.hom.app Y := rfl

theorem toIso_inv (i : T.Interleaving 0 X Y) : i.toIso.inv = i.ψ ≫ T.zeroIso.hom.app X := rfl

/-- `0`-interleavings are equivalent to isomorphisms. -/
def zeroEquivIso : T.Interleaving 0 X Y ≃ (X ≅ Y) where
  toFun := toIso
  invFun := ofIso
  left_inv i := by
    ext
    · simp [toIso, ofIso, T.unit_zero]
    · simp [toIso, ofIso, T.unit_zero]
  right_inv e := by
    ext
    simp [toIso, ofIso, T.unit_zero]

theorem nonempty_zero_iff : Nonempty (T.Interleaving 0 X Y) ↔ Nonempty (X ≅ Y) :=
  zeroEquivIso.nonempty_congr

private theorem congr_eq {X' Y' : C} (φ : X ⟶ (T.obj ε).obj Y) (ψ : Y ⟶ (T.obj ε).obj X)
    (h : φ ≫ (T.obj ε).map ψ ≫ (T.compIso ε ε).hom.app X = (T.unit (ε + ε)).app X)
    (e : X ≅ X') (d : Y ≅ Y') :
    (e.inv ≫ φ ≫ (T.obj ε).map d.hom) ≫ (T.obj ε).map (d.inv ≫ ψ ≫ (T.obj ε).map e.hom) ≫
        (T.compIso ε ε).hom.app X' = (T.unit (ε + ε)).app X' := by
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
  rw [T.compIso_hom_app_naturality, reassoc_of% h, ← T.unit_app_naturality,
    Iso.inv_hom_id_assoc]

/-- Transport an interleaving along isomorphisms of both objects. -/
def congr {X' Y' : C} (i : T.Interleaving ε X Y) (e : X ≅ X') (d : Y ≅ Y') :
    T.Interleaving ε X' Y' :=
  ⟨e.inv ≫ i.φ ≫ (T.obj ε).map d.hom, d.inv ≫ i.ψ ≫ (T.obj ε).map e.hom,
    congr_eq i.φ i.ψ i.φ_ψ e d, congr_eq i.ψ i.φ i.ψ_φ d e⟩

theorem congr_φ {X' Y' : C} (i : T.Interleaving ε X Y) (e : X ≅ X') (d : Y ≅ Y') :
    (i.congr e d).φ = e.inv ≫ i.φ ≫ (T.obj ε).map d.hom := rfl

theorem congr_ψ {X' Y' : C} (i : T.Interleaving ε X Y) (e : X ≅ X') (d : Y ≅ Y') :
    (i.congr e d).ψ = d.inv ≫ i.ψ ≫ (T.obj ε).map e.hom := rfl

end Interleaving

end Flow

end TDA.Stability
