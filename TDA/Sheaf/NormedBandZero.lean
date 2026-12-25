import TDA.Sheaf.NormedBandWitness

/-! # The diagonal isomorphism at a radius equal to zero

The pullback and pushforward use the derived category of the band at the given radius.
-/

noncomputable section

open CategoryTheory

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Ring k] (E : Type) [NormedAddCommGroup E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]

/-- The projections of a band of radius equal to zero coincide. -/
theorem p_eq_q_of_eq_zero (s : ℝ) (hs : s = 0) : p E s = q E s := by
  subst s
  exact p_zero_eq_q_zero E

private theorem isIso_zeroUnit (s : ℝ) (hs : s = 0)
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E s))] : IsIso (derivedUnit k (q E s)) := by
  subst s
  exact isIso_derivedUnit k (q E 0)

/-- At a radius equal to zero the band functor is isomorphic to the identity. -/
def T0IsoOfEq (s : ℝ) (hs : s = 0) [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E s))] :
    pullbackPlus k (p E s) ⋙ pushforwardPlus k (q E s) ≅ 𝟭 _ := by
  letI := isIso_zeroUnit k E s hs
  exact corrUnitIso k (p_eq_q_of_eq_zero E s hs)

variable [J : ∀ s : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E s))]

/-- At reflexivity the pointwise diagonal is the zero-band isomorphism. -/
theorem T0IsoOfEq_zero : @T0IsoOfEq k _ E _ _ 0 rfl (J 0) = T0Iso k E := rfl

/-- At a radius equal to zero the augmentation is the forward diagonal map. -/
theorem aug_eq_T0IsoOfEq_hom (s : ℝ) (hs : s = 0) :
    aug k E hs.ge = (@T0IsoOfEq k _ E _ _ s hs (J s)).hom := by
  subst s
  exact aug_zero k E

end TDA.Sheaf.NormedBand
