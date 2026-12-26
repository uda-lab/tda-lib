import TDA.Sheaf.DerivedPlus
import TDA.Sheaf.StalkPullback
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Limits.Colimits
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Tensor products of module-valued sheaves

The sheaf tensor is the sheafification of the sectionwise tensor. The external tensor is
the sheaf tensor of the inverse images along the two projections. The stalk comparisons
are natural in both arguments. Over a field the external tensor with a fixed first
factor is exact and acts termwise on bounded-below complexes.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace

namespace TDA.Sheaf

variable (k : Type) [CommRing k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

variable {X Y : TopCat.{0}}

/-- The sectionwise tensor of presheaves of modules. -/
abbrev presheafTensor (X : TopCat.{0}) : X.Presheaf Mod × X.Presheaf Mod ⥤ X.Presheaf Mod :=
  MonoidalCategory.tensor ((Opens X)ᵒᵖ ⥤ Mod)

/-- Tensor product of sheaves of modules, obtained by sheafifying the sectionwise tensor. -/
def sheafTensor (X : TopCat.{0}) : TopologicalSheaf Mod X × TopologicalSheaf Mod X ⥤ TopologicalSheaf Mod X :=
  (TopologicalSheaf.forget Mod X).prod (TopologicalSheaf.forget Mod X) ⋙ presheafTensor k X ⋙
    presheafToSheaf (Opens.grothendieckTopology X) Mod

/-- The sheafification map from the sectionwise tensor to the underlying presheaf
of the sheaf tensor. -/
def toSheafTensor (E G : TopologicalSheaf Mod X) :
    (presheafTensor k X).obj (E.presheaf, G.presheaf) ⟶
      ((sheafTensor k X).obj (E, G)).presheaf :=
  toSheafify (Opens.grothendieckTopology X) _

private def stalkTensorPresheafIso (E G : X.Presheaf Mod) (x : X) :
    ((presheafTensor k X).obj (E, G)).stalk x ≅ E.stalk x ⊗ G.stalk x :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    ((colimit.isColimit ((OpenNhds.inclusion x).op ⋙ E)).tensor
      (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ G)))

private theorem germ_stalkTensorPresheafIso_hom (E G : X.Presheaf Mod) (U : Opens X) (x : X)
    (hx : x ∈ U) :
    ((presheafTensor k X).obj (E, G)).germ U x hx ≫ (stalkTensorPresheafIso k E G x).hom =
      E.germ U x hx ⊗ₘ G.germ U x hx := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ (op (⟨U, hx⟩ : OpenNhds x))

private theorem isIso_stalk_toSheafTensor (E G : TopologicalSheaf Mod X) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor Mod x).map (toSheafTensor k E G)) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x Mod _

/-- The stalk of the sheaf tensor is the tensor of the two stalks. -/
def stalkSheafTensorIso (E G : TopologicalSheaf Mod X) (x : X) :
    ((sheafTensor k X).obj (E, G)).presheaf.stalk x ≅ E.presheaf.stalk x ⊗ G.presheaf.stalk x :=
  letI := isIso_stalk_toSheafTensor k E G x
  (asIso ((TopCat.Presheaf.stalkFunctor Mod x).map (toSheafTensor k E G))).symm ≪≫
    stalkTensorPresheafIso k E.presheaf G.presheaf x

/-- A tensor of sections maps on stalks to the tensor of the corresponding germs. -/
@[reassoc]
theorem toSheafTensor_germ (E G : TopologicalSheaf Mod X) (U : Opens X) (x : X) (hx : x ∈ U) :
    (toSheafTensor k E G).app (op U) ≫ ((sheafTensor k X).obj (E, G)).presheaf.germ U x hx ≫
      (stalkSheafTensorIso k E G x).hom =
    E.presheaf.germ U x hx ⊗ₘ G.presheaf.germ U x hx := by
  let S := TopCat.Presheaf.stalkFunctor Mod x
  let := isIso_stalk_toSheafTensor k E G x
  let η := asIso (S.map (toSheafTensor k E G))
  have h := TopCat.Presheaf.stalkFunctor_map_germ_assoc U x hx (toSheafTensor k E G)
    (stalkSheafTensorIso k E G x).hom
  refine h.symm.trans ?_
  change _ ≫ η.hom ≫ η.inv ≫ (stalkTensorPresheafIso k _ _ x).hom = _
  erw [Iso.hom_inv_id_assoc]
  exact germ_stalkTensorPresheafIso_hom k _ _ U x hx

/-- The germ of the image of a pure tensor of sections is the pure tensor of their germs. -/
theorem stalkSheafTensorIso_germ_tmul (E G : TopologicalSheaf Mod X)
    (U : Opens X) (x : X) (hx : x ∈ U)
    (e : E.presheaf.obj (op U)) (g : G.presheaf.obj (op U)) :
    (stalkSheafTensorIso k E G x).hom
      (((sheafTensor k X).obj (E, G)).presheaf.germ U x hx
        ((toSheafTensor k E G).app (op U) (TensorProduct.tmul k e g))) =
      TensorProduct.tmul k (E.presheaf.germ U x hx e) (G.presheaf.germ U x hx g) := by
  exact ConcreteCategory.congr_hom (toSheafTensor_germ k E G U x hx)
    (TensorProduct.tmul k e g)

private theorem stalkTensorPresheafIso_naturality {E E' G G' : X.Presheaf Mod}
    (f : E ⟶ E') (g : G ⟶ G') (x : X) :
    (TopCat.Presheaf.stalkFunctor Mod x).map ((presheafTensor k X).map (f, g)) ≫
      (stalkTensorPresheafIso k E' G' x).hom =
    (stalkTensorPresheafIso k E G x).hom ≫
      ((TopCat.Presheaf.stalkFunctor Mod x).map f ⊗ₘ
        (TopCat.Presheaf.stalkFunctor Mod x).map g) := by
  let S := TopCat.Presheaf.stalkFunctor Mod x
  let α : (presheafTensor k X).obj (E, G) ⟶ (presheafTensor k X).obj (E', G') :=
    (presheafTensor k X).map (f, g)
  apply TopCat.Presheaf.stalk_hom_ext ((presheafTensor k X).obj (E, G))
  intro U hx
  have h₁ := TopCat.Presheaf.stalkFunctor_map_germ_assoc U x hx α
    (stalkTensorPresheafIso k E' G' x).hom
  have h₂ := germ_stalkTensorPresheafIso_hom k E' G' U x hx
  have h₃ := germ_stalkTensorPresheafIso_hom k E G U x hx
  refine h₁.trans ?_
  erw [h₂, ← Category.assoc, h₃]
  change (f.app (op U) ⊗ₘ g.app (op U)) ≫ (E'.germ U x hx ⊗ₘ G'.germ U x hx) =
    (E.germ U x hx ⊗ₘ G.germ U x hx) ≫ (S.map f ⊗ₘ S.map g)
  exact (tensorHom_comp_tensorHom _ _ _ _).trans
    ((congrArg₂ (· ⊗ₘ ·)
      (TopCat.Presheaf.stalkFunctor_map_germ U x hx f).symm
      (TopCat.Presheaf.stalkFunctor_map_germ U x hx g).symm).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)

/-- The stalk comparison commutes with tensoring two sheaf morphisms. -/
theorem stalkSheafTensorIso_naturality {E E' G G' : TopologicalSheaf Mod X}
    (f : E ⟶ E') (g : G ⟶ G') (x : X) :
    (TopCat.Presheaf.stalkFunctor Mod x).map ((sheafTensor k X).map (f, g)).hom ≫
      (stalkSheafTensorIso k E' G' x).hom =
    (stalkSheafTensorIso k E G x).hom ≫
      ((TopCat.Presheaf.stalkFunctor Mod x).map f.hom ⊗ₘ
        (TopCat.Presheaf.stalkFunctor Mod x).map g.hom) := by
  let S := TopCat.Presheaf.stalkFunctor Mod x
  let α : (presheafTensor k X).obj (E.presheaf, G.presheaf) ⟶
      (presheafTensor k X).obj (E'.presheaf, G'.presheaf) :=
    (presheafTensor k X).map (f.hom, g.hom)
  let β : ((sheafTensor k X).obj (E, G)).presheaf ⟶
      ((sheafTensor k X).obj (E', G')).presheaf := ((sheafTensor k X).map (f, g)).hom
  let := isIso_stalk_toSheafTensor k E G x
  let := isIso_stalk_toSheafTensor k E' G' x
  let η := asIso (S.map (toSheafTensor k E G))
  let η' := asIso (S.map (toSheafTensor k E' G'))
  have h : α ≫ toSheafTensor k E' G' = toSheafTensor k E G ≫ β :=
    toSheafify_naturality (Opens.grothendieckTopology X) α
  have hh : S.map α ≫ η'.hom = η.hom ≫ S.map β := by
    exact (S.map_comp _ _).symm.trans ((congrArg S.map h).trans (S.map_comp _ _))
  let l := (stalkTensorPresheafIso k E.presheaf G.presheaf x).hom
  let r := (stalkTensorPresheafIso k E'.presheaf G'.presheaf x).hom
  let m := S.map f.hom ⊗ₘ S.map g.hom
  change S.map β ≫ η'.inv ≫ r = (η.inv ≫ l) ≫ m
  apply (Iso.cancel_iso_hom_left η _ _).1
  have hα : (S.map α ≫ η'.hom) ≫ η'.inv ≫ r = S.map α ≫ r :=
    (Category.assoc _ _ _).trans (congrArg (S.map α ≫ ·) (η'.hom_inv_id_assoc r))
  have hβ : η.hom ≫ S.map β ≫ η'.inv ≫ r = S.map α ≫ r :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η'.inv ≫ r) hh.symm).trans hα)
  have hm : η.hom ≫ (η.inv ≫ l) ≫ m = l ≫ m :=
    (congrArg (η.hom ≫ ·) (Category.assoc η.inv l m)).trans (η.hom_inv_id_assoc (l ≫ m))
  exact hβ.trans ((stalkTensorPresheafIso_naturality k f.hom g.hom x).trans hm.symm)

/-- The external tensor product is the sheaf tensor of the two projection pullbacks. -/
def externalTensor (X Y : TopCat.{0}) :
    TopologicalSheaf Mod X × TopologicalSheaf Mod Y ⥤ TopologicalSheaf Mod (TopCat.of (X × Y)) :=
  (TopologicalSheaf.pullback Mod TopCat.prodFst).prod (TopologicalSheaf.pullback Mod TopCat.prodSnd) ⋙
    sheafTensor k (TopCat.of (X × Y))

/-- The stalk of the external product at `(x,y)` is the tensor of the stalks at `x` and `y`. -/
def stalkExternalTensorIso (E : TopologicalSheaf Mod X) (G : TopologicalSheaf Mod Y) (x : X) (y : Y) :
    ((externalTensor k X Y).obj (E, G)).presheaf.stalk (x, y) ≅
      E.presheaf.stalk x ⊗ G.presheaf.stalk y :=
  stalkSheafTensorIso k (X := TopCat.of (X × Y)) _ _ (x, y) ≪≫
    tensorIso (stalkPullbackSheafIso k TopCat.prodFst E (x, y)).symm
      (stalkPullbackSheafIso k TopCat.prodSnd G (x, y)).symm

/-- The external product stalk comparison commutes with maps in both factors. -/
@[reassoc]
theorem stalkExternalTensorIso_naturality {E E' : TopologicalSheaf Mod X} {G G' : TopologicalSheaf Mod Y}
    (f : E ⟶ E') (g : G ⟶ G') (x : X) (y : Y) :
    (TopCat.Presheaf.stalkFunctor Mod (X := TopCat.of (X × Y)) (x, y)).map
        ((externalTensor k X Y).map (f, g)).hom ≫ (stalkExternalTensorIso k E' G' x y).hom =
    (stalkExternalTensorIso k E G x y).hom ≫
      ((TopCat.Presheaf.stalkFunctor Mod x).map f.hom ⊗ₘ
        (TopCat.Presheaf.stalkFunctor Mod y).map g.hom) := by
  let P := TopCat.of (X × Y)
  let L := TopologicalSheaf.pullback Mod (TopCat.prodFst : P ⟶ X)
  let R := TopologicalSheaf.pullback Mod (TopCat.prodSnd : P ⟶ Y)
  let z : P := (x, y)
  let η (A : TopologicalSheaf Mod X) := (stalkPullbackSheafIso k TopCat.prodFst A z).inv
  let ε (B : TopologicalSheaf Mod Y) := (stalkPullbackSheafIso k TopCat.prodSnd B z).inv
  let S := TopCat.Presheaf.stalkFunctor Mod z
  let f' := (TopCat.Presheaf.stalkFunctor Mod x).map f.hom
  let g' := (TopCat.Presheaf.stalkFunctor Mod y).map g.hom
  let e := (stalkSheafTensorIso k (L.obj E) (R.obj G) z).hom
  change _ ≫ ((stalkSheafTensorIso k (L.obj E') (R.obj G') z).hom ≫ (η E' ⊗ₘ ε G')) =
    (e ≫ (η E ⊗ₘ ε G)) ≫ (f' ⊗ₘ g')
  have hL : S.map (L.map f).hom ≫ η E' = η E ≫ f' :=
    (stalkPullbackSheafNatIso k TopCat.prodFst z).inv.naturality f
  have hR : S.map (R.map g).hom ≫ ε G' = ε G ≫ g' :=
    (stalkPullbackSheafNatIso k TopCat.prodSnd z).inv.naturality g
  have h := stalkSheafTensorIso_naturality k (L.map f) (R.map g) z
  have hh : (S.map (L.map f).hom ⊗ₘ S.map (R.map g).hom) ≫ (η E' ⊗ₘ ε G') =
      (η E ⊗ₘ ε G) ≫ (f' ⊗ₘ g') :=
    (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (· ⊗ₘ ·) hL hR).trans (tensorHom_comp_tensorHom _ _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (η E' ⊗ₘ ε G')) h).trans
    ((Category.assoc e _ _).trans ((congrArg (e ≫ ·) hh).trans (Category.assoc e _ _).symm)))

/-- The external product as a functor of the second argument, with the first held fixed. -/
def externalTensorLeft (Y : TopCat.{0}) (E : TopologicalSheaf Mod X) :
    TopologicalSheaf Mod Y ⥤ TopologicalSheaf Mod (TopCat.of (X × Y)) :=
  (Functor.curry.obj (externalTensor k X Y)).obj E

/-- A map of first factors induces a natural transformation of external products. -/
def externalTensorLeftMap (Y : TopCat.{0}) {E E' : TopologicalSheaf Mod X} (f : E ⟶ E') :
    externalTensorLeft k Y E ⟶ externalTensorLeft k Y E' :=
  (Functor.curry.obj (externalTensor k X Y)).map f

-- Index by the functor, since the carrier projections in the target can reduce at concrete spaces.
instance externalTensorLeft_additive (E : TopologicalSheaf Mod X) :
    @Functor.Additive _ (no_index (TopologicalSheaf Mod (TopCat.of (X × Y)))) _ _ _ _
      (externalTensorLeft k Y E) where
  map_add {G H} f g := by
    let P := TopCat.of (X × Y)
    let L := TopologicalSheaf.pullback Mod (TopCat.prodFst : P ⟶ X)
    let R := TopologicalSheaf.pullback Mod (TopCat.prodSnd : P ⟶ Y)
    have : R.Additive := pullback_additive k (TopCat.prodSnd : P ⟶ Y)
    let I := (L.map (𝟙 E)).hom
    let S : ((Opens P)ᵒᵖ ⥤ Mod) ⥤ TopologicalSheaf Mod P :=
      presheafToSheaf (Opens.grothendieckTopology P) Mod
    have : S.Additive := presheafToSheaf_additive
    change S.map (I ⊗ₘ (R.map (f + g)).hom) =
      S.map (I ⊗ₘ (R.map f).hom) + S.map (I ⊗ₘ (R.map g).hom)
    have h : (I ⊗ₘ (R.map (f + g)).hom) =
        (I ⊗ₘ (R.map f).hom) + (I ⊗ₘ (R.map g).hom) := by
      have hmap : R.map (f + g) = R.map f + R.map g := Functor.map_add R
      have ha : (R.map (f + g)).hom = (R.map f).hom + (R.map g).hom :=
        congrArg (fun (z : R.obj G ⟶ R.obj H) => z.hom) hmap
      erw [ha]
      apply NatTrans.ext
      funext U
      exact MonoidalPreadditive.tensor_add (I.app U) ((R.map f).hom.app U) ((R.map g).hom.app U)
    exact (congrArg S.map h).trans (Functor.map_add S)

private def externalTensorLeftStalkIso (E : TopologicalSheaf Mod X) (x : X) (y : Y) :
    externalTensorLeft k Y E ⋙ TopologicalSheaf.forget Mod (TopCat.of (X × Y)) ⋙
        TopCat.Presheaf.stalkFunctor Mod (X := TopCat.of (X × Y)) (x, y) ≅
      TopologicalSheaf.forget Mod Y ⋙ TopCat.Presheaf.stalkFunctor Mod y ⋙
        tensorLeft (E.presheaf.stalk x) :=
  NatIso.ofComponents (fun G => stalkExternalTensorIso k E G x y) (by
    intro G H g
    have h := stalkExternalTensorIso_naturality k (𝟙 E) g x y
    change _ = _ ≫
      ((TopCat.Presheaf.stalkFunctor Mod x).map (𝟙 E.presheaf) ⊗ₘ
        (TopCat.Presheaf.stalkFunctor Mod y).map g.hom) at h
    erw [(TopCat.Presheaf.stalkFunctor Mod x).map_id E.presheaf, id_tensorHom] at h
    exact h)

end TDA.Sheaf

namespace TDA.Sheaf

variable (k : Type) [Field k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

variable {X Y : TopCat.{0}}

/-- Over a field, external tensor with a fixed first factor preserves finite limits and
finite colimits. -/
theorem externalTensorLeft_exact (E : TopologicalSheaf Mod X) :
    PreservesFiniteLimits (externalTensorLeft k Y E) ∧
      PreservesFiniteColimits (externalTensorLeft k Y E) := by
  apply ((externalTensorLeft k Y E).exact_tfae.out 2 4).1
  intro S hS
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).2
  rintro ⟨x, y⟩
  let L := externalTensorLeft k Y E
  have : L.Additive := externalTensorLeft_additive k E
  let A := TopologicalSheaf.forget Mod (TopCat.of (X × Y)) ⋙
    TopCat.Presheaf.stalkFunctor Mod (X := TopCat.of (X × Y)) (x, y)
  classical
  let adj := stalkSkyscraperSheafAdjunction (C := Mod) (X := TopCat.of (X × Y)) (x, y)
  let sky := skyscraperSheafFunctor (C := Mod) (X := TopCat.of (X × Y)) (x, y)
  have : PreservesLimits sky := adj.rightAdjoint_preservesLimits
  have : sky.Additive := Functor.additive_of_preserves_binary_products sky
  have : A.Additive := adj.left_adjoint_additive
  let B := TopologicalSheaf.forget Mod Y ⋙ TopCat.Presheaf.stalkFunctor Mod y
  let T := tensorLeft (E.presheaf.stalk x)
  have h : (S.map (B ⋙ T)).Exact := hS.map (B ⋙ T)
  change (S.map (L ⋙ A)).Exact
  exact (ShortComplex.exact_iff_of_iso
    (S.mapNatIso (externalTensorLeftStalkIso k E x y))).2 h

instance externalTensorLeft_preservesFiniteLimits (E : TopologicalSheaf Mod X) :
    @PreservesFiniteLimits _ _ (no_index (TopologicalSheaf Mod (TopCat.of (X × Y)))) _
      (externalTensorLeft k Y E) := (externalTensorLeft_exact k E).1

instance externalTensorLeft_preservesFiniteColimits (E : TopologicalSheaf Mod X) :
    @PreservesFiniteColimits _ _ (no_index (TopologicalSheaf Mod (TopCat.of (X × Y)))) _
      (externalTensorLeft k Y E) := (externalTensorLeft_exact k E).2

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (X × Y)))]

/-- External product with a fixed sheaf in degree zero on the bounded-below derived category.
The exact-functor comparison computes it by termwise external product. -/
abbrev externalTensorLeftPlus (E : TopologicalSheaf Mod X) :
    DerivedCategory.Plus (TopologicalSheaf Mod Y) ⥤ DerivedCategory.Plus (TopologicalSheaf Mod (TopCat.of (X × Y))) :=
  (externalTensorLeft k Y E).rightDerivedFunctorPlus

/-- The bounded-below derived external product map induced by a map in the first factor. -/
def externalTensorLeftPlusMap {E E' : TopologicalSheaf Mod X} (f : E ⟶ E') :
    externalTensorLeftPlus k (Y := Y) E ⟶ externalTensorLeftPlus k (Y := Y) E' :=
  (externalTensorLeftMap k Y f).rightDerivedFunctorPlus

end TDA.Sheaf
