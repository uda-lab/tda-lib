import TDA.Stability.FlowContraction
import TDA.Stability.FlowIntervalPrecosheaf

/-!
# Postcomposition contraction for interval precosheaves
-/

open CategoryTheory

universe v u v' u'

namespace TDA.Stability

/-- Postcomposition of interval precosheaves by a functor cannot increase their interleaving
distance. -/
theorem intervalInterleavingDistance_postcomp
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F F' : TDA.Reeb.OpenInterval ⥤ C) (G : C ⥤ D) :
    TDA.Reeb.interleavingDistance (F ⋙ G) (F' ⋙ G) ≤
      TDA.Reeb.interleavingDistance F F' := by
  calc
    TDA.Reeb.interleavingDistance (F ⋙ G) (F' ⋙ G) =
        (intervalSmoothing D).interleavingDist (F ⋙ G) (F' ⋙ G) :=
      (interleavingDist_intervalSmoothing (F ⋙ G) (F' ⋙ G)).symm
    _ ≤ (intervalSmoothing C).interleavingDist F F' := by
      change
        (Flow.ofTranslation intervalThickening D).interleavingDist (F ⋙ G) (F' ⋙ G) ≤
          (Flow.ofTranslation intervalThickening C).interleavingDist F F'
      exact (Translation.compatibleWhiskeringRight intervalThickening G).interleavingDist_le F F'
    _ = TDA.Reeb.interleavingDistance F F' := interleavingDist_intervalSmoothing F F'

end TDA.Stability
