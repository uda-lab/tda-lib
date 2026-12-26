import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Topology.Sheaves.Abelian

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u v w z uD vD

namespace TDA.Sheaf

/-- The category of sheaves used for derived functors, definitionally equal to
`TopCat.Sheaf C X`. Mathlib's abbreviation exposes the full-subcategory instance path.
This definition fixes the category and abelian instances when forming derived comparisons. -/
def TopologicalSheaf (C : Type u) [Category.{v} C] (X : TopCat.{w}) : Type (max u v w) :=
  TopCat.Sheaf C X

namespace TopologicalSheaf

variable {C : Type u} [Category.{v} C] {X Y : TopCat.{w}}

instance : Category.{max v w} (TopologicalSheaf C X) :=
  inferInstanceAs (Category.{max v w} (TopCat.Sheaf C X))

instance [Abelian (TopCat.Sheaf C X)] : Abelian (TopologicalSheaf C X) :=
  inferInstanceAs (Abelian (TopCat.Sheaf C X))

instance {J : Type*} [Category J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (TopologicalSheaf C X) :=
  inferInstanceAs (HasLimitsOfShape J (TopCat.Sheaf C X))

instance [EnoughInjectives (TopCat.Sheaf C X)] : EnoughInjectives (TopologicalSheaf C X) :=
  inferInstanceAs (EnoughInjectives (TopCat.Sheaf C X))

instance [Abelian (TopCat.Sheaf C X)] [HasDerivedCategory.{z} (TopCat.Sheaf C X)] :
    HasDerivedCategory.{z} (TopologicalSheaf C X) :=
  inferInstanceAs (HasDerivedCategory.{z} (TopCat.Sheaf C X))

/-- Regard a Mathlib sheaf as an object of the carrier for derived functors. -/
def ofMathlib (F : TopCat.Sheaf C X) : TopologicalSheaf C X := F

/-- Regard an object of the carrier for derived functors as a Mathlib sheaf. -/
def toMathlib (F : TopologicalSheaf C X) : TopCat.Sheaf C X := F

/-- Returning a Mathlib sheaf to its original carrier is a public object round trip. -/
@[simp] theorem toMathlib_ofMathlib (F : TopCat.Sheaf C X) :
    toMathlib (ofMathlib F) = F := rfl

instance [Abelian (TopCat.Sheaf C X)] (F G : TopologicalSheaf C X) : HasBinaryBiproduct F G :=
  inferInstanceAs (HasBinaryBiproduct F.toMathlib G.toMathlib)

/-- Regard a morphism on the carrier for derived functors as a morphism of Mathlib sheaves. -/
def homToMathlib {F G : TopologicalSheaf C X} (f : F ⟶ G) :
    F.toMathlib ⟶ G.toMathlib := f

/-- `homToMathlib` returns a morphism that entered through `ofMathlib`. -/
@[simp] theorem homToMathlib_ofMathlib {F G : TopCat.Sheaf C X} (f : F ⟶ G) :
    homToMathlib (f : ofMathlib F ⟶ ofMathlib G) = f := rfl

/-- `homToMathlib` preserves identity morphisms. -/
@[simp] theorem homToMathlib_id (F : TopologicalSheaf C X) :
    homToMathlib (𝟙 F) = 𝟙 F.toMathlib := rfl

/-- `homToMathlib` preserves composition. -/
@[simp, reassoc] theorem homToMathlib_comp {F G H : TopologicalSheaf C X}
    (f : F ⟶ G) (g : G ⟶ H) : homToMathlib (f ≫ g) = homToMathlib f ≫ homToMathlib g := rfl

instance injectiveToMathlib (F : TopologicalSheaf C X) [h : Injective F] :
    Injective F.toMathlib := h

instance epiHomToMathlib {F G : TopologicalSheaf C X} (f : F ⟶ G) [h : Epi f] :
    Epi (homToMathlib f) := h

/-- The underlying presheaf of a sheaf. -/
abbrev presheaf (F : TopologicalSheaf C X) : TopCat.Presheaf C X := (F : TopCat.Sheaf C X).obj

section Functors

variable {D : Type*} [Category D]

/-- Regard a sheaf-valued functor as having the sheaf carrier as target. -/
def asTarget (F : D ⥤ TopCat.Sheaf C X) : D ⥤ TopologicalSheaf C X := F

/-- Regard a functor out of sheaves as having the sheaf carrier as source. -/
def asSource (F : TopCat.Sheaf C X ⥤ D) : TopologicalSheaf C X ⥤ D := F

end Functors

section FunctorLimits

variable {D : Type uD} [Category.{vD} D]

/-- A finite-limit-preserving functor out of Mathlib sheaves still preserves finite limits
when viewed as a functor out of the derived sheaf carrier. -/
instance asSource_preservesFiniteLimits (F : TopCat.Sheaf C X ⥤ D) [PreservesFiniteLimits F] :
    PreservesFiniteLimits (asSource F) where
  preservesFiniteLimits J _ _ := inferInstanceAs (PreservesLimitsOfShape J F)

/-- A right adjoint out of Mathlib sheaves preserves finite limits after it is viewed as a
functor out of the carrier used for derived functors. -/
theorem asSource_preservesFiniteLimits_of_rightAdjoint
    {F : D ⥤ TopCat.Sheaf C X} {G : TopCat.Sheaf C X ⥤ D} (adj : F ⊣ G) :
    PreservesFiniteLimits (asSource G) := by
  letI : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteLimits G := PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} G
  exact asSource_preservesFiniteLimits G

end FunctorLimits

variable (C)

/-- The forgetful functor from sheaves to presheaves. -/
def forget (X : TopCat.{w}) : TopologicalSheaf C X ⥤ TopCat.Presheaf C X :=
  TopCat.Sheaf.forget C X

instance faithful_forget (X : TopCat.{w}) : (forget C X).Faithful :=
  inferInstanceAs (TopCat.Sheaf.forget C X).Faithful

instance reflectsIsomorphisms_forget (X : TopCat.{w}) : (forget C X).ReflectsIsomorphisms :=
  inferInstanceAs (TopCat.Sheaf.forget C X).ReflectsIsomorphisms

instance [HasSheafify (Opens.grothendieckTopology X) C] [Abelian C] :
    (forget C X).Additive :=
  inferInstanceAs (TopCat.Sheaf.forget C X).Additive

instance {J : Type*} [Category J] [HasLimitsOfShape J C] :
    CreatesLimitsOfShape J (forget C X) :=
  inferInstanceAs (CreatesLimitsOfShape J (TopCat.Sheaf.forget C X))

instance [HasFiniteLimits C] : PreservesFiniteLimits (forget C X) where
  preservesFiniteLimits J _ _ :=
    inferInstanceAs (PreservesLimitsOfShape J (TopCat.Sheaf.forget C X))

/-- Direct image along a continuous map. -/
def pushforward (f : X ⟶ Y) : TopologicalSheaf C X ⥤ TopologicalSheaf C Y :=
  TopCat.Sheaf.pushforward C f

/-- The carrier pushforward returns the Mathlib pushforward object through `toMathlib`. -/
@[simp] theorem toMathlib_pushforward_obj (f : X ⟶ Y) (F : TopCat.Sheaf C X) :
    toMathlib ((pushforward C f).obj (ofMathlib F)) =
      (TopCat.Sheaf.pushforward C f).obj F := rfl

/-- The carrier pushforward map returns the Mathlib pushforward map through `homToMathlib`. -/
@[simp] theorem homToMathlib_pushforward_map (f : X ⟶ Y)
    {F G : TopCat.Sheaf C X} (g : F ⟶ G) :
    homToMathlib ((pushforward C f).map (g : ofMathlib F ⟶ ofMathlib G)) =
      (TopCat.Sheaf.pushforward C f).map g := rfl

variable (A : Type*) [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
variable [∀ U V, FunLike (FA U V) (CA U) (CA V)] [ConcreteCategory.{w} A FA]
  [HasColimits A] [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- Inverse image along a continuous map. -/
def pullback (f : X ⟶ Y) : TopologicalSheaf A Y ⥤ TopologicalSheaf A X :=
  TopCat.Sheaf.pullback A f

/-- Inverse image is left adjoint to direct image. -/
def pullbackPushforwardAdjunction (f : X ⟶ Y) :
    pullback A f ⊣ pushforward A f :=
  TopCat.Sheaf.pullbackPushforwardAdjunction A f

instance (f : X ⟶ Y) : (pullback A f).IsLeftAdjoint :=
  (pullbackPushforwardAdjunction A f).isLeftAdjoint

instance (f : X ⟶ Y) : (pushforward A f).IsRightAdjoint :=
  (pullbackPushforwardAdjunction A f).isRightAdjoint

end TopologicalSheaf

section ModuleSheaves

variable (k : Type u) [Ring k] {X Y : TopCat.{u}} (f : X ⟶ Y)

instance stalk_isLeftAdjoint (x : X) :
    (TopologicalSheaf.forget (ModuleCat.{u} k) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).IsLeftAdjoint :=
  inferInstanceAs ((TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).IsLeftAdjoint)

instance stalk_preservesFiniteLimits (x : X) :
    PreservesFiniteLimits (TopologicalSheaf.forget (ModuleCat.{u} k) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x) :=
  inferInstanceAs (PreservesFiniteLimits (TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x))

-- Instance search for exactness of the opaque sheaf pullback needs a larger local bound.
set_option synthInstance.maxHeartbeats 400000 in
/-- The sheaf inverse image is left exact. Instance search does not see through
`TopologicalSheaf.pullback`, so the flat-pullback instance for `Opens.map f` is named. -/
instance pullback_preservesFiniteLimits :
    PreservesFiniteLimits (TopologicalSheaf.pullback (ModuleCat.{u} k) f) :=
  Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
    (Opens.map f) (ModuleCat.{u} k) (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- The sheaf direct image is additive. -/
instance pushforward_additive : (TopologicalSheaf.pushforward (ModuleCat.{u} k) f).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The sheaf inverse image is additive (left adjoint of an additive functor). -/
instance pullback_additive : (TopologicalSheaf.pullback (ModuleCat.{u} k) f).Additive :=
  (TopologicalSheaf.pullbackPushforwardAdjunction _ f).left_adjoint_additive

end ModuleSheaves

end TDA.Sheaf
