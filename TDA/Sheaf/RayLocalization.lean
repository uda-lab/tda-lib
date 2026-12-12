import TDA.Sheaf.RaySheaf
import TDA.Sheaf.StrictBasisLocalization
import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Topology.Sheaves.Limits

/-!
# Ray sheaves as the localization of persistence modules at ephemeral modules

This module continues `TDA.Sheaf.RaySheaf`, with `rayQ C : (ℝ ⥤ C) ⥤ raySpace.Sheaf C` and
`rayB C : raySpace.Sheaf C ⥤ (ℝ ⥤ C)`. The value category is `C : Type u` with
`[Category.{0} C] [HasLimits C]`; the ephemeral diagrams use `[HasZeroMorphisms C]`, and the
Serre localization uses `[Abelian C]`. The abelian structure of `ℝ ⥤ C` is Mathlib's
`functorCategoryAbelian`.

* `rayAdjunction C : rayQ C ⊣ rayB C` has unit `rayUnit C` and counit `(rayCounitIso C).hom`
  (`rayAdjunction_unit`, `rayAdjunction_counit`); a map `Q M ⟶ F` corresponds to `η_M`
  followed by its `B` image, and a map `M ⟶ B F` to its `Q` image followed by the counit
  (`rayAdjunction_homEquiv_apply`, `rayAdjunction_homEquiv_symm_apply`). The triangles are
  checked on the limit projections `rayProj` and the restrictions to rays.
* `rayBFullyFaithful C`: `B` is fully faithful, since the counit is an isomorphism.
* `rayQ_isLocalization`: `Q` is a localization functor at the morphisms it inverts, by
  Mathlib's `Adjunction.isLocalization`.
* `rayQ_preservesLimits` (pushforward of sheaves is computed on presheaves, after the Alexandrov
  equivalence) and `rayQ_preservesColimits` (as a left adjoint): `Q` is exact.
* `rayEphemeral C`: the diagrams whose strict maps `M(s ≤ t)`, `s < t`, are all zero.
  `rayEphemeral_iff`: `M` is ephemeral exactly when `Q M` is zero, so `rayEphemeral C` is the
  kernel of `Q` (`rayEphemeral_eq_kernel`). `isZero_rayB_iff`: `B F` is zero exactly when `F` is.
* For abelian `C`, `raySheafAbelian C` is the abelian structure on ray sheaves obtained from
  `Q ⊣ B` and `QB ≅ 𝟭` by `abelianOfAdjunction`; the ephemeral diagrams form a Serre class
  (`rayEphemeral_isSerreClass`).
* `rayEphemeral_isoModSerre`: the morphisms inverted by `Q` are `(rayEphemeral C).isoModSerre`,
  so `isIso_rayQ_map_iff`: `Q f` is an isomorphism exactly when `kernel f` and `cokernel f` are
  ephemeral. `rayQ_isLocalization_isoModSerre`: `Q` is a localization functor at
  `(rayEphemeral C).isoModSerre`, and `rayLocalizationEquivalence C` compares Mathlib's
  localization `(rayEphemeral C).isoModSerre.Localization` with `raySpace.Sheaf C`, compatibly
  with `Q` (`rayLocalizationEquivalenceCompIso`).
* The ray adjunction and counit, together with the exactness and Serre localization statements,
  are identified with the corresponding `StrictBasis` constructions at `rayStrictBasis`.

`TDA.Sheaf.RayLocalizationExamples` checks an endpoint alteration that `Q` inverts, a positive
interval with nonzero image and an ephemeral singleton.
-/

set_option autoImplicit false

universe u

open CategoryTheory Limits Opposite TopologicalSpace Topology TopCat

namespace TDA.Sheaf.RaySheaf

noncomputable section

section Adjunction

variable (C : Type u) [Category.{0} C] [HasLimits C]

/-- The right triangle at `F`: `η_{B F}` followed by `B(ε_F)` is the identity. -/
private theorem rayUnit_app_rayB_comp (F : raySpace.Sheaf C) :
    (rayUnit C).app ((rayB C).obj F) ≫ (rayB C).map ((rayCounitIso C).hom.app F) = 𝟙 _ := by
  have h : (rayUnit C).app ((rayB C).obj F) = (rayB C).map ((rayCounitIso C).inv.app F) := by
    ext t
    exact rayProj_ext _ fun s hs =>
      (rayUnit_app_app_rayProj _ hs).trans (rayCounitIso_inv_app_hom_app_rayProj F hs).symm
  rw [h, ← Functor.map_comp, Iso.inv_hom_id_app]
  exact (rayB C).map_id F

/-- The left triangle at `M`: `Q(η_M)` followed by `ε_{Q M}` is the identity. -/
private theorem rayQ_map_rayUnit_comp (M : ℝ ⥤ C) :
    (rayQ C).map ((rayUnit C).app M) ≫ (rayCounitIso C).hom.app ((rayQ C).obj M) = 𝟙 _ := by
  have h : (rayQ C).map ((rayUnit C).app M) = (rayCounitIso C).inv.app ((rayQ C).obj M) := by
    apply (rayB C).map_injective
    ext t
    refine rayProj_ext _ fun s hs => ?_
    refine (map_app_rayProj ((rayUnit C).app M) hs).trans
      (Eq.trans ?_ (rayCounitIso_inv_app_hom_app_rayProj ((rayQ C).obj M) hs).symm)
    refine rayProj_ext M fun s' hs' => ?_
    refine ((Category.assoc _ _ _).trans
      ((congrArg (rayProj M hs ≫ ·) (rayUnit_app_app_rayProj M hs')).trans
        (rayProj_comp_map M hs _))).trans ?_
    exact (map_rayProj M (homOfLE hs.le) hs').symm
  rw [h]
  exact Iso.inv_hom_id_app _ _

/-- The adjunction `Q ⊣ B`, with unit `rayUnit` and counit `rayCounitIso.hom`. -/
def rayAdjunction : rayQ C ⊣ rayB C :=
  Adjunction.mkOfUnitCounit
    { unit := rayUnit C
      counit := (rayCounitIso C).hom
      left_triangle := by
        refine NatTrans.ext (funext fun M => ?_)
        simpa using rayQ_map_rayUnit_comp C M
      right_triangle := by
        refine NatTrans.ext (funext fun F => ?_)
        simpa using rayUnit_app_rayB_comp C F }

private theorem rayAdjunction_eq : rayAdjunction C = rayStrictBasis.adjunction C := by
  apply Adjunction.ext
  rfl

private theorem rayStrictBasis_counitIso_eq :
    rayStrictBasis.counitIso C = rayCounitIso C := by
  apply Iso.ext
  exact (congrArg (fun a : rayQ C ⊣ rayB C => a.counit) (rayAdjunction_eq C)).symm

@[simp]
theorem rayAdjunction_unit : (rayAdjunction C).unit = rayUnit C :=
  rfl

@[simp]
theorem rayAdjunction_counit : (rayAdjunction C).counit = (rayCounitIso C).hom :=
  (congrArg (fun a : rayQ C ⊣ rayB C => a.counit) (rayAdjunction_eq C)).trans
    ((rayStrictBasis.adjunction_counit C).trans
      (congrArg Iso.hom (rayStrictBasis_counitIso_eq C)))

variable {C}

/-- A map `Q M ⟶ F` corresponds to `η_M` followed by its image under `B`. -/
theorem rayAdjunction_homEquiv_apply (M : ℝ ⥤ C) (F : raySpace.Sheaf C)
    (φ : (rayQ C).obj M ⟶ F) :
    (rayAdjunction C).homEquiv M F φ = (rayUnit C).app M ≫ (rayB C).map φ :=
  Adjunction.homEquiv_unit _ _ _ _

/-- A map `M ⟶ B F` corresponds to its image under `Q` followed by the counit. -/
theorem rayAdjunction_homEquiv_symm_apply (M : ℝ ⥤ C) (F : raySpace.Sheaf C)
    (ψ : M ⟶ (rayB C).obj F) :
    ((rayAdjunction C).homEquiv M F).symm ψ = (rayQ C).map ψ ≫ (rayCounitIso C).hom.app F :=
  Adjunction.homEquiv_counit _ _ _ _

variable (C)

/-- `B` is fully faithful: the counit of `Q ⊣ B` is the isomorphism `rayCounitIso`. -/
def rayBFullyFaithful : (rayB C).FullyFaithful :=
  rayStrictBasis.BFullyFaithful C

/-- `B` is full. -/
instance rayB_full : (rayB C).Full :=
  (rayBFullyFaithful C).full

/-- `Q` is a localization functor at the morphisms that it inverts. -/
instance rayQ_isLocalization :
    (rayQ C).IsLocalization ((MorphismProperty.isomorphisms _).inverseImage (rayQ C)) :=
  rayStrictBasis.Q_isLocalization C

/-- `Q` preserves limits: pushforward of sheaves is computed on presheaves, and the Alexandrov
sheaf functor is an equivalence. -/
instance rayQ_preservesLimits : PreservesLimits (rayQ C) :=
  rayStrictBasis.Q_preservesLimits C

/-- `Q` preserves colimits, as the left adjoint of `B`. -/
instance rayQ_preservesColimits : PreservesColimits (rayQ C) :=
  rayStrictBasis.Q_preservesColimits C

example : PreservesFiniteLimits (rayQ C) := inferInstance
example : PreservesFiniteColimits (rayQ C) := inferInstance

end Adjunction

/-! ## Ephemeral modules -/

section Ephemeral

variable (C : Type u) [Category.{0} C]

/-- The ephemeral diagrams: every strict map `M(s ≤ t)` with `s < t` is zero. -/
def rayEphemeral [HasZeroMorphisms C] : ObjectProperty (ℝ ⥤ C) :=
  fun M => ∀ (s t : ℝ) (h : s < t), M.map (homOfLE h.le) = 0

/-- The ephemeral class of the ray basis is `rayEphemeral`. -/
theorem rayStrictBasis_ephemeral (C : Type u) [Category.{0} C] [HasZeroMorphisms C] :
    rayStrictBasis.ephemeral C = rayEphemeral C :=
  rfl

variable {C} [HasZeroMorphisms C] [HasLimits C]

/-- A sheaf on the ray space is zero exactly when its values on rays are. -/
theorem isZero_rayB_iff (F : raySpace.Sheaf C) : IsZero ((rayB C).obj F) ↔ IsZero F :=
  rayStrictBasis.isZero_B_iff F

/-- `Q M` is zero exactly when `M` is ephemeral. -/
theorem rayEphemeral_iff (M : ℝ ⥤ C) : rayEphemeral C M ↔ IsZero ((rayQ C).obj M) :=
  rayStrictBasis.ephemeral_iff M

/-- The ephemeral diagrams are the kernel of `Q`. -/
theorem rayEphemeral_eq_kernel : rayEphemeral C = (rayQ C).kernel :=
  rayStrictBasis.ephemeral_eq_kernel

end Ephemeral

/-! ## The Serre localization -/

section Serre

variable (C : Type u) [Category.{0} C] [Abelian C] [HasLimits C]

/-- The category of sheaves on the ray space is abelian, transported along `Q ⊣ B` with
`QB ≅ 𝟭` (`abelianOfAdjunction`). -/
@[instance_reducible]
def raySheafAbelian : Abelian (raySpace.Sheaf C) :=
  rayStrictBasis.sheafAbelian C

/-- The ephemeral diagrams form a Serre class. -/
instance rayEphemeral_isSerreClass : (rayEphemeral C).IsSerreClass :=
  rayStrictBasis.ephemeral_isSerreClass C

/-- The morphisms inverted by `Q` are the isomorphisms modulo ephemeral diagrams. -/
theorem rayEphemeral_isoModSerre :
    (rayEphemeral C).isoModSerre = (MorphismProperty.isomorphisms _).inverseImage (rayQ C) :=
  rayStrictBasis.ephemeral_isoModSerre C

variable {C}

/-- `Q` inverts `f` exactly when the kernel and the cokernel of `f` are ephemeral. -/
theorem isIso_rayQ_map_iff {M N : ℝ ⥤ C} (f : M ⟶ N) :
    IsIso ((rayQ C).map f) ↔ rayEphemeral C (kernel f) ∧ rayEphemeral C (cokernel f) :=
  rayStrictBasis.isIso_Q_map_iff f

variable (C)

/-- `Q` is a localization functor at the isomorphisms modulo ephemeral diagrams. -/
instance rayQ_isLocalization_isoModSerre : (rayQ C).IsLocalization (rayEphemeral C).isoModSerre :=
  rayStrictBasis.Q_isLocalization_isoModSerre C

/-- The comparison of Mathlib's localization at the isomorphisms modulo ephemeral diagrams with
sheaves on the ray space. -/
def rayLocalizationEquivalence :
    (rayEphemeral C).isoModSerre.Localization ≌ raySpace.Sheaf C :=
  rayStrictBasis.localizationEquivalence C

/-- The comparison is compatible with the localization functor and `Q`. -/
def rayLocalizationEquivalenceCompIso :
    (rayEphemeral C).isoModSerre.Q ⋙ (rayLocalizationEquivalence C).functor ≅ rayQ C :=
  rayStrictBasis.localizationEquivalenceCompIso C

end Serre

end

end TDA.Sheaf.RaySheaf
