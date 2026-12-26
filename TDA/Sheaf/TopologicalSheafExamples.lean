import TDA.Sheaf.FlasqueAcyclic

/-!
# Definitional equalities for the derived sheaf carrier

The carrier, its functor adapters and the transported structures agree
with the underlying sheaf category by `rfl`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace TDA.Sheaf

universe u v w z

section Carrier

variable (C : Type u) [Category.{v} C] (X : TopCat.{w})

example : TopologicalSheaf C X = TopCat.Sheaf C X := rfl

example : (inferInstance : Category.{max v w} (TopologicalSheaf C X)) =
    (inferInstance : Category.{max v w} (TopCat.Sheaf C X)) := rfl

example [Abelian (TopCat.Sheaf C X)] :
    (inferInstance : Abelian (TopologicalSheaf C X)) =
      (inferInstance : Abelian (TopCat.Sheaf C X)) := rfl

example [EnoughInjectives (TopCat.Sheaf C X)] :
    (inferInstance : EnoughInjectives (TopologicalSheaf C X)) =
      (inferInstance : EnoughInjectives (TopCat.Sheaf C X)) := rfl

example [Abelian (TopCat.Sheaf C X)] [HasDerivedCategory.{z} (TopCat.Sheaf C X)] :
    (inferInstance : HasDerivedCategory.{z} (TopologicalSheaf C X)) =
      (inferInstance : HasDerivedCategory.{z} (TopCat.Sheaf C X)) := rfl

example (F : TopologicalSheaf C X) [h : Injective F] :
    TopologicalSheaf.injectiveToMathlib F = h := rfl

example {F G : TopologicalSheaf C X} (f : F ⟶ G) [h : Epi f] :
    TopologicalSheaf.epiHomToMathlib f = h := rfl

example [Abelian (TopCat.Sheaf C X)] (F G : TopologicalSheaf C X) :
    (inferInstance : HasBinaryBiproduct F G) =
      (inferInstance : HasBinaryBiproduct F.toMathlib G.toMathlib) := rfl

example {J : Type*} [Category J] [HasLimitsOfShape J C] :
    (inferInstance : HasLimitsOfShape J (TopologicalSheaf C X)) =
      (inferInstance : HasLimitsOfShape J (TopCat.Sheaf C X)) := rfl

example {J : Type*} [Category J] [HasLimitsOfShape J C] :
    (inferInstance : CreatesLimitsOfShape J (TopologicalSheaf.forget C X)) =
      (inferInstance : CreatesLimitsOfShape J (TopCat.Sheaf.forget C X)) := rfl

example [HasSheafify (Opens.grothendieckTopology X) C] [Abelian C] :
    (inferInstance : (TopologicalSheaf.forget C X).Additive) =
      (inferInstance : (TopCat.Sheaf.forget C X).Additive) := rfl

example {D : Type*} [Category D] (F : D ⥤ TopCat.Sheaf C X) :
    TopologicalSheaf.asTarget F = F := rfl

example {D : Type*} [Category D] (F : TopCat.Sheaf C X ⥤ D) :
    TopologicalSheaf.asSource F = F := rfl

example : TopologicalSheaf.forget C X = TopCat.Sheaf.forget C X := rfl

example {Y : TopCat.{w}} (f : X ⟶ Y) :
    TopologicalSheaf.pushforward C f = TopCat.Sheaf.pushforward C f := rfl

end Carrier

section ModuleSheaves

variable (k : Type u) [Ring k] {X Y : TopCat.{u}} (f : X ⟶ Y)

example : TopologicalSheaf.pullback (ModuleCat.{u} k) f =
    TopCat.Sheaf.pullback (ModuleCat.{u} k) f := rfl

example : TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f =
    TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f := rfl

example : (inferInstance : (TopologicalSheaf.pullback (ModuleCat.{u} k) f).IsLeftAdjoint) =
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).isLeftAdjoint := rfl

example : (inferInstance : (TopologicalSheaf.pushforward (ModuleCat.{u} k) f).IsRightAdjoint) =
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).isRightAdjoint := rfl

example : pullback_preservesFiniteLimits k f =
    Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
      (Opens.map f) (ModuleCat.{u} k) (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X) :=
  rfl

private local instance mathlibPushforwardAdditive :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k) f).Additive := by
  letI : PreservesLimits (TopCat.Sheaf.pushforward (ModuleCat.{u} k) f) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction
      (ModuleCat.{u} k) f).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

example : pushforward_additive k f = mathlibPushforwardAdditive k f := rfl

example : pullback_additive k f =
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).left_adjoint_additive :=
  rfl

end ModuleSheaves

section ForgetFiniteLimits

variable (C : Type u) [Category.{v} C] (X : TopCat.{w}) [HasFiniteLimits C]

example :
    (inferInstance : PreservesFiniteLimits (TopologicalSheaf.forget C X)) =
      (show PreservesFiniteLimits (TopCat.Sheaf.forget C X) from
        ⟨fun _ _ _ => inferInstance⟩) := rfl

end ForgetFiniteLimits

section ForgetStalk

variable (C : Type u) [Category.{v} C] (X : TopCat.{w})

example : TopologicalSheaf.reflectsIsomorphisms_forget C X =
    (inferInstance : (TopCat.Sheaf.forget C X).ReflectsIsomorphisms) := rfl

variable (k : Type u) [Ring k] {Y : TopCat.{u}} (x : Y)

example : stalk_preservesFiniteLimits k x =
    (inferInstance : PreservesFiniteLimits
      (TopCat.Sheaf.forget (ModuleCat.{u} k) Y ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x)) :=
  rfl

end ForgetStalk

variable {k : Type} [Ring k] {X : TopCat.{0}}

example (A₁ A₂ : TopologicalSheaf (ModuleCat.{0} k) X) :
    TopCat.Sheaf.IsFlasque (A₁ ⊞ A₂ : TopologicalSheaf (ModuleCat.{0} k) X) =
      TopCat.Sheaf.IsFlasque (A₁.toMathlib ⊞ A₂.toMathlib) := rfl
