import TDA.Persistence.IntervalMatching
import TDA.Persistence.AlgebraicFamily
import TDA.Persistence.RealInterleaving

/-!
# Interleavings from support matching data

Matched support modules use coefficient-preserving overlap maps. The maps on
algebraic sums follow the partial bijection in the matching datum.
-/

set_option autoImplicit false

universe u w

namespace TDA.Persistence

open CategoryTheory RealShift
open scoped NNReal

namespace RealInterleaving

variable {R : Type u} [Ring R] {ε : ℝ≥0}
  {M N M' N' : PModule.{u,0,w} R ℝ}

/-- Transport an `ε`-interleaving along isomorphisms of both modules. -/
noncomputable def mapIso (i : RealInterleaving ε M N)
    (eM : M ≅ M') (eN : N ≅ N') : RealInterleaving ε M' N' := by
  have hM : (shift ε).map eM.hom ≫ (shift ε).map eM.inv = 𝟙 _ :=
    (Functor.mapIso (shift ε) eM).hom_inv_id
  have hN : (shift ε).map eN.hom ≫ (shift ε).map eN.inv = 𝟙 _ :=
    (Functor.mapIso (shift ε) eN).hom_inv_id
  refine
    { φ := eM.inv ≫ i.φ ≫ (shift ε).map eN.hom
      ψ := eN.inv ≫ i.ψ ≫ (shift ε).map eM.hom
      φ_ψ := ?_
      ψ_φ := ?_ }
  · calc
      eM.inv ≫ i.φ ≫ (shift ε).map eN.hom ≫
          (shift ε).map (eN.inv ≫ i.ψ ≫ (shift ε).map eM.hom) ≫
          (compIso ε ε M').hom =
        (eM.inv ≫ i.φ) ≫
          ((shift ε).map eN.hom ≫ (shift ε).map eN.inv) ≫
          (shift ε).map i.ψ ≫
          (shift ε).map ((shift ε).map eM.hom) ≫ (compIso ε ε M').hom := by
            simp only [Functor.map_comp, Category.assoc]
      _ =
        eM.inv ≫ i.φ ≫ (shift ε).map i.ψ ≫
          (shift ε).map ((shift ε).map eM.hom) ≫ (compIso ε ε M').hom := by
            rw [hN]
            simp only [Category.assoc, Category.id_comp]
      _ = eM.inv ≫
          (i.φ ≫ (shift ε).map i.ψ ≫ (compIso ε ε M).hom) ≫
          (shift (ε + ε)).map eM.hom := by
            rw [RealShift.compIso_naturality]
            simp only [Category.assoc]
      _ = eM.inv ≫ transition (ε + ε) M ≫
          (shift (ε + ε)).map eM.hom := by rw [i.φ_ψ]
      _ = transition (ε + ε) M' := by
            rw [← RealShift.transition_naturality (ε + ε) eM.hom]
            simp
  · calc
      eN.inv ≫ i.ψ ≫ (shift ε).map eM.hom ≫
          (shift ε).map (eM.inv ≫ i.φ ≫ (shift ε).map eN.hom) ≫
          (compIso ε ε N').hom =
        (eN.inv ≫ i.ψ) ≫
          ((shift ε).map eM.hom ≫ (shift ε).map eM.inv) ≫
          (shift ε).map i.φ ≫
          (shift ε).map ((shift ε).map eN.hom) ≫ (compIso ε ε N').hom := by
            simp only [Functor.map_comp, Category.assoc]
      _ =
        eN.inv ≫ i.ψ ≫ (shift ε).map i.φ ≫
          (shift ε).map ((shift ε).map eN.hom) ≫ (compIso ε ε N').hom := by
            rw [hM]
            simp only [Category.assoc, Category.id_comp]
      _ = eN.inv ≫
          (i.ψ ≫ (shift ε).map i.φ ≫ (compIso ε ε N).hom) ≫
          (shift (ε + ε)).map eN.hom := by
            rw [RealShift.compIso_naturality]
            simp only [Category.assoc]
      _ = eN.inv ≫ transition (ε + ε) N ≫
          (shift (ε + ε)).map eN.hom := by rw [i.ψ_φ]
      _ = transition (ε + ε) N' := by
            rw [← RealShift.transition_naturality (ε + ε) eN.hom]
            simp

end RealInterleaving

end TDA.Persistence
