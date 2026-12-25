import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Topology.Sheaves.Abelian

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u v w z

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

instance [EnoughInjectives (TopCat.Sheaf C X)] : EnoughInjectives (TopologicalSheaf C X) :=
  inferInstanceAs (EnoughInjectives (TopCat.Sheaf C X))

instance [Abelian (TopCat.Sheaf C X)] [HasDerivedCategory.{z} (TopCat.Sheaf C X)] :
    HasDerivedCategory.{z} (TopologicalSheaf C X) :=
  inferInstanceAs (HasDerivedCategory.{z} (TopCat.Sheaf C X))

/-- Regard a Mathlib sheaf as an object of the carrier for derived functors. -/
def ofMathlib (F : TopCat.Sheaf C X) : TopologicalSheaf C X := F

/-- Regard an object of the carrier for derived functors as a Mathlib sheaf. -/
def toMathlib (F : TopologicalSheaf C X) : TopCat.Sheaf C X := F

/-- The underlying presheaf of a sheaf. -/
abbrev presheaf (F : TopologicalSheaf C X) : TopCat.Presheaf C X := F.toMathlib.presheaf

variable (C)

/-- The forgetful functor from sheaves to presheaves. -/
def forget (X : TopCat.{w}) : TopologicalSheaf C X ⥤ TopCat.Presheaf C X :=
  TopCat.Sheaf.forget C X

/-- Direct image along a continuous map. -/
def pushforward (f : X ⟶ Y) : TopologicalSheaf C X ⥤ TopologicalSheaf C Y :=
  TopCat.Sheaf.pushforward C f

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
