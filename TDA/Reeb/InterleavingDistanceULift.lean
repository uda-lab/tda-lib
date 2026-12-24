import TDA.Reeb.InterleavingDistance
import TDA.Reeb.IntervalComponents

/-!
# Interleaving distance under fully faithful functors and universe lifts

Let `H : C ⥤ D` be fully faithful. An `ε`-interleaving of `F G : OpenInterval ⥤ C` gives one of
`F ⋙ H` and `G ⋙ H` by applying `H` to both transformations (`Interleaving.whiskerRight`), and
every `ε`-interleaving of `F ⋙ H` and `G ⋙ H` is the image of one of `F` and `G`, obtained by
taking preimages (`Interleaving.ofFullyFaithful`). Hence
`interleavingDistance (F ⋙ H) (G ⋙ H) = interleavingDistance F G`
(`interleavingDistance_comp_of_fullyFaithful`); for `uliftFunctor` this is
`interleavingDistance_comp_uliftFunctor`.

A homeomorphism `e : X ≃ₜ Y` with `g ∘ e = f` identifies the interval path components of `f` and
`g`: `intervalComponentsIsoOfHomeomorph` for carriers in one universe, and
`intervalComponentsULiftIsoOfHomeomorph` after lifting both sides to a common universe when
`X : Type u` and `Y : Type v`.
-/

open Set CategoryTheory
open scoped NNReal ENNReal

universe v u v' u' w

namespace TDA.Reeb

open OpenInterval

section FullyFaithful

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace Interleaving

variable {ε : ℝ≥0} {F G : OpenInterval ⥤ C}

/-- The image of an `ε`-interleaving under a functor `H`: apply `H` to both transformations. -/
def whiskerRight (i : Interleaving ε F G) (H : C ⥤ D) : Interleaving ε (F ⋙ H) (G ⋙ H) :=
  ofApp
    { app := fun I => H.map (i.φ.app I)
      naturality := fun I J f => by
        change H.map (F.map f) ≫ H.map (i.φ.app J) =
          H.map (i.φ.app I) ≫ H.map (G.map ((thickenFunctor ε).map f))
        rw [← H.map_comp, ← H.map_comp]
        exact congrArg H.map (i.φ.naturality f) }
    { app := fun I => H.map (i.ψ.app I)
      naturality := fun I J f => by
        change H.map (G.map f) ≫ H.map (i.ψ.app J) =
          H.map (i.ψ.app I) ≫ H.map (F.map ((thickenFunctor ε).map f))
        rw [← H.map_comp, ← H.map_comp]
        exact congrArg H.map (i.ψ.naturality f) }
    (fun I => by
      change H.map (i.φ.app I) ≫ H.map (i.ψ.app (thicken ε I)) = H.map (F.map _)
      rw [← H.map_comp, i.φ_ψ_app])
    (fun I => by
      change H.map (i.ψ.app I) ≫ H.map (i.φ.app (thicken ε I)) = H.map (G.map _)
      rw [← H.map_comp, i.ψ_φ_app])

/-- An `ε`-interleaving of `F ⋙ H` and `G ⋙ H` for a fully faithful `H` is the image of the
`ε`-interleaving of `F` and `G` made of the preimages of its transformations. -/
def ofFullyFaithful {H : C ⥤ D} (hH : H.FullyFaithful) (j : Interleaving ε (F ⋙ H) (G ⋙ H)) :
    Interleaving ε F G :=
  ofApp
    { app := fun I => hH.preimage (j.φ.app I)
      naturality := fun I J f => hH.map_injective (by
        simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
        exact j.φ.naturality f) }
    { app := fun I => hH.preimage (j.ψ.app I)
      naturality := fun I J f => hH.map_injective (by
        simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
        exact j.ψ.naturality f) }
    (fun I => hH.map_injective (by
      simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
      exact j.φ_ψ_app I))
    (fun I => hH.map_injective (by
      simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
      exact j.ψ_φ_app I))

end Interleaving

/-- A fully faithful functor preserves the interleaving distance of interval precosheaves. -/
theorem interleavingDistance_comp_of_fullyFaithful {H : C ⥤ D} (hH : H.FullyFaithful)
    (F G : OpenInterval ⥤ C) :
    interleavingDistance (F ⋙ H) (G ⋙ H) = interleavingDistance F G := by
  unfold interleavingDistance
  exact iInf_congr fun ε => iInf_congr_Prop
    ⟨fun ⟨j⟩ => ⟨Interleaving.ofFullyFaithful hH j⟩, fun ⟨i⟩ => ⟨i.whiskerRight H⟩⟩
    fun _ => rfl

end FullyFaithful

/-- The interleaving distance of precosheaves of types is invariant under lifting both to a
higher universe. -/
theorem interleavingDistance_comp_uliftFunctor (F G : OpenInterval ⥤ Type u) :
    interleavingDistance (F ⋙ uliftFunctor.{w}) (G ⋙ uliftFunctor.{w}) =
      interleavingDistance F G :=
  interleavingDistance_comp_of_fullyFaithful fullyFaithfulULiftFunctor F G

/-! ### Interval path components along homeomorphisms -/

section Homeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X, ℝ)} {g : C(Y, ℝ)}

/-- `e` restricted to the inverse images of an interval. -/
private def preimageHomeomorph (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) (I : OpenInterval) :
    {x : X // f x ∈ toOpens I} ≃ₜ {y : Y // g y ∈ toOpens I} :=
  e.subtype fun x => by rw [he x]

/-- The bijection of path components at an interval induced by `e`. -/
private def componentsEquiv (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) (I : OpenInterval) :
    (intervalComponents f).obj I ≃ (intervalComponents g).obj I where
  toFun := TDA.Topology.componentMap
    ⟨preimageHomeomorph e he I, (preimageHomeomorph e he I).continuous⟩
  invFun := TDA.Topology.componentMap
    ⟨(preimageHomeomorph e he I).symm, (preimageHomeomorph e he I).symm.continuous⟩
  left_inv c := by
    induction c using ZerothHomotopy.rec with
    | mk x => exact congrArg ZerothHomotopy.mk ((preimageHomeomorph e he I).symm_apply_apply x)
  right_inv c := by
    induction c using ZerothHomotopy.rec with
    | mk y => exact congrArg ZerothHomotopy.mk ((preimageHomeomorph e he I).apply_symm_apply y)

/-- A height-compatible homeomorphism `e : X ≃ₜ Y` between carriers in two universes identifies
the interval path components of `f` and `g` after lifting both to universe `max u v`. -/
def intervalComponentsULiftIsoOfHomeomorph (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) :
    intervalComponents f ⋙ uliftFunctor.{v} ≅ intervalComponents g ⋙ uliftFunctor.{u} :=
  NatIso.ofComponents
    (fun I => (Equiv.ulift.trans ((componentsEquiv e he I).trans Equiv.ulift.symm)).toIso)
    fun {I J} i => by
      ext ⟨c⟩
      induction c using ZerothHomotopy.rec with
      | mk x => rfl

end Homeomorph

section HomeomorphSameUniverse

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] {f : C(X, ℝ)} {g : C(Z, ℝ)}

/-- A height-compatible homeomorphism `e : X ≃ₜ Z` identifies the interval path components of
`f` and `g`. -/
def intervalComponentsIsoOfHomeomorph (e : X ≃ₜ Z) (he : ∀ x, g (e x) = f x) :
    intervalComponents f ≅ intervalComponents g :=
  NatIso.ofComponents (fun I => (componentsEquiv e he I).toIso) fun {I J} i => by
    ext c
    induction c using ZerothHomotopy.rec with
    | mk x => rfl

end HomeomorphSameUniverse

end TDA.Reeb
