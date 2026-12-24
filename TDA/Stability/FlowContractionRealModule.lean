import TDA.Stability.FlowContraction
import TDA.Stability.FlowRealModule

/-!
# Postcomposition contraction for real modules
-/

open CategoryTheory

universe u u' w w'

namespace TDA.Stability

/-- Postcomposition of real-indexed modules by a functor cannot increase their real interleaving
distance. -/
theorem realInterleavingDistance_postcomp
    {R : Type u} [Ring R] {S : Type u'} [Ring S]
    (M N : TDA.Persistence.PModule.{u,0,w} R ℝ)
    (G : ModuleCat.{w} R ⥤ ModuleCat.{w'} S) :
    TDA.Persistence.realInterleavingDistance (M ⋙ G) (N ⋙ G) ≤
      TDA.Persistence.realInterleavingDistance M N := by
  calc
    TDA.Persistence.realInterleavingDistance (M ⋙ G) (N ⋙ G) =
        (realShift S).interleavingDist (M ⋙ G) (N ⋙ G) :=
      (interleavingDist_realShift (M ⋙ G) (N ⋙ G)).symm
    _ ≤ (realShift R).interleavingDist M N := by
      change
        (Flow.ofTranslation realTranslation (ModuleCat.{w'} S)).interleavingDist
            (M ⋙ G) (N ⋙ G) ≤
          (Flow.ofTranslation realTranslation (ModuleCat.{w} R)).interleavingDist M N
      exact (Translation.compatibleWhiskeringRight realTranslation G).interleavingDist_le M N
    _ = TDA.Persistence.realInterleavingDistance M N := interleavingDist_realShift M N

end TDA.Stability
