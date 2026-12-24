import TDA.Persistence.UniverseDescent
import TDA.Persistence.RealInterleavingDistance
import TDA.Persistence.Constructible

/-!
# Interleavings and constructibility of descended real persistence modules

A real interleaving is carried along every functor `ModuleCat.{w} R ⥤ ModuleCat.{w'} R` applied
to both modules (`RealInterleaving.mapFunctor`), and back along a fully faithful one
(`RealInterleaving.ofFullyFaithful`); in particular along `ModuleCat.uliftFunctor`
(`nonempty_realInterleaving_uliftFunctor_iff`, `realInterleavingDistance_uliftFunctor`).
Through `PModule.descendUliftIso` the descent of pointwise finite-dimensional modules keeps the
real interleaving distance (`realInterleavingDistance_descend`) and finite constructibility
(`FiniteConstructible.IsConstructible.descend`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u w w'

namespace TDA.Persistence

open CategoryTheory
open scoped NNReal ENNReal

open RealShift FiniteConstructible

namespace RealInterleaving

variable {R : Type u} [Ring R] {ε : ℝ≥0}

/-- An interleaving of `M` and `N` gives one of `M ⋙ G` and `N ⋙ G` with the same parameter,
for every functor `G` between categories of modules. -/
def mapFunctor (G : ModuleCat.{w} R ⥤ ModuleCat.{w'} R) {M N : PModule.{u,0,w} R ℝ}
    (i : RealInterleaving ε M N) : RealInterleaving ε (M ⋙ G) (N ⋙ G) :=
  ofApp (Functor.whiskerRight i.φ G : M ⋙ G ⟶ (shift ε).obj (N ⋙ G))
    (Functor.whiskerRight i.ψ G : N ⋙ G ⟶ (shift ε).obj (M ⋙ G))
    (fun t => by
      have h := congrArg (fun f => G.map f) (i.φ_ψ_app t)
      simp only [Functor.map_comp] at h
      exact h)
    (fun t => by
      have h := congrArg (fun f => G.map f) (i.ψ_φ_app t)
      simp only [Functor.map_comp] at h
      exact h)

/-- An interleaving of `M ⋙ G` and `N ⋙ G` for a fully faithful `G` gives one of `M` and `N`
with the same parameter. -/
def ofFullyFaithful {G : ModuleCat.{w} R ⥤ ModuleCat.{w'} R} (hG : G.FullyFaithful)
    {M N : PModule.{u,0,w} R ℝ} (i : RealInterleaving ε (M ⋙ G) (N ⋙ G)) :
    RealInterleaving ε M N :=
  ofApp ((hG.whiskeringRight ℝ).preimage (X := M) (Y := (shift ε).obj N) i.φ)
    ((hG.whiskeringRight ℝ).preimage (X := N) (Y := (shift ε).obj M) i.ψ)
    (fun t => by
      apply hG.map_injective
      simp only [Functor.map_comp, Functor.FullyFaithful.whiskeringRight_preimage_app,
        Functor.FullyFaithful.map_preimage]
      exact i.φ_ψ_app t)
    (fun t => by
      apply hG.map_injective
      simp only [Functor.map_comp, Functor.FullyFaithful.whiskeringRight_preimage_app,
        Functor.FullyFaithful.map_preimage]
      exact i.ψ_φ_app t)

end RealInterleaving

section Functor

variable {R : Type u} [Ring R] {M N : PModule.{u,0,w} R ℝ}

/-- Along a fully faithful functor, interleavings exist for the same parameters. -/
theorem nonempty_realInterleaving_comp_iff {G : ModuleCat.{w} R ⥤ ModuleCat.{w'} R}
    (hG : G.FullyFaithful) (ε : ℝ≥0) :
    Nonempty (RealInterleaving ε (M ⋙ G) (N ⋙ G)) ↔ Nonempty (RealInterleaving ε M N) :=
  ⟨fun ⟨i⟩ => ⟨RealInterleaving.ofFullyFaithful hG i⟩,
    fun ⟨i⟩ => ⟨RealInterleaving.mapFunctor G i⟩⟩

/-- A fully faithful functor keeps the real interleaving distance. -/
theorem realInterleavingDistance_comp_of_fullyFaithful
    {G : ModuleCat.{w} R ⥤ ModuleCat.{w'} R} (hG : G.FullyFaithful) :
    realInterleavingDistance (M ⋙ G) (N ⋙ G) = realInterleavingDistance M N := by
  unfold realInterleavingDistance
  simp only [nonempty_realInterleaving_comp_iff hG]

/-- Interleavings are transported in both directions along `ModuleCat.uliftFunctor`. -/
theorem nonempty_realInterleaving_uliftFunctor_iff (ε : ℝ≥0) :
    Nonempty (RealInterleaving ε (M ⋙ ModuleCat.uliftFunctor.{w', w} R)
        (N ⋙ ModuleCat.uliftFunctor.{w', w} R)) ↔
      Nonempty (RealInterleaving ε M N) :=
  nonempty_realInterleaving_comp_iff (ModuleCat.fullyFaithfulUliftFunctor R) ε

/-- `ModuleCat.uliftFunctor` keeps the real interleaving distance. -/
theorem realInterleavingDistance_uliftFunctor :
    realInterleavingDistance (M ⋙ ModuleCat.uliftFunctor.{w', w} R)
        (N ⋙ ModuleCat.uliftFunctor.{w', w} R) =
      realInterleavingDistance M N :=
  realInterleavingDistance_comp_of_fullyFaithful (ModuleCat.fullyFaithfulUliftFunctor R)

end Functor

section Descend

variable {k : Type u} [Field k] {M N : PModule.{u,0,w} k ℝ}
variable [∀ t, FiniteDimensional k (M.obj t)] [∀ t, FiniteDimensional k (N.obj t)]

/-- An interleaving of two pointwise finite-dimensional modules gives one of their descents with
the same parameter. -/
noncomputable def RealInterleaving.descend {ε : ℝ≥0} (i : RealInterleaving ε M N) :
    RealInterleaving ε (PModule.descend M) (PModule.descend N) :=
  RealInterleaving.ofFullyFaithful (ModuleCat.fullyFaithfulUliftFunctor k)
    ((i.mapFunctor (ModuleCat.uliftFunctor.{u, w} k)).congr
      (PModule.descendUliftIso M) (PModule.descendUliftIso N))

/-- An interleaving of the descents gives one of the original modules with the same
parameter. -/
noncomputable def RealInterleaving.ofDescend {ε : ℝ≥0}
    (i : RealInterleaving ε (PModule.descend M) (PModule.descend N)) :
    RealInterleaving ε M N :=
  RealInterleaving.ofFullyFaithful (ModuleCat.fullyFaithfulUliftFunctor k)
    ((i.mapFunctor (ModuleCat.uliftFunctor.{w, u} k)).congr
      (PModule.descendUliftIso M).symm (PModule.descendUliftIso N).symm)

/-- The descent keeps the real interleaving distance. -/
theorem realInterleavingDistance_descend :
    realInterleavingDistance (PModule.descend M) (PModule.descend N) =
      realInterleavingDistance M N :=
  le_antisymm (le_iInf₂ fun _ ⟨i⟩ => i.descend.distance_le)
    (le_iInf₂ fun _ ⟨i⟩ => i.ofDescend.distance_le)

/-- The descent of a finite-constructible module is finite-constructible on the same grid. -/
theorem FiniteConstructible.IsConstructible.descend {n : ℕ} {c : Fin n ↪o ℝ}
    (hM : IsConstructible c M) :
    IsConstructible c (PModule.descend M) where
  zero_left t ht := by
    have : Subsingleton (M.obj t) := ModuleCat.isZero_iff_subsingleton.mp (hM.zero_left t ht)
    have : Subsingleton ((PModule.descend M).obj t) :=
      (PModule.descendEquiv M t).symm.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  isIso_map s t h hst := by
    have := hM.isIso_map s t h hst
    let E := (PModule.descendEquiv M s).symm.trans
      ((asIso (structureMap M h)).toLinearEquiv.trans (PModule.descendEquiv M t))
    have hE : structureMap (PModule.descend M) h = E.toModuleIso.hom := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl
    rw [hE]
    exact Iso.isIso_hom _

end Descend

end TDA.Persistence
