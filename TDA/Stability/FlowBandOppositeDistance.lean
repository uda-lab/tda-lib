import TDA.Stability.FlowBandOpposite
import TDA.Stability.FlowInterleavingDistance
import TDA.Sheaf.BandDistance

/-!
# Real-band witnesses and opposite-flow interleavings

Taking opposites exchanges the two witness maps and identifies the two extended distances.
-/

noncomputable section

open CategoryTheory Opposite
open scoped NNReal ENNReal

namespace TDA.Sheaf.BandConvolution

variable (k : Type) [Ring k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) realLine)]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Set.Icc u v)))]

local notation "D⁺[" k "]" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat k) realLine)

/-- The unit of the opposite flow is the opposite of the band augmentation. -/
theorem bandOpFlow_unit (a : ℝ≥0) :
    (bandOpFlow k).unit a = NatTrans.op (aug k a.coe_nonneg) :=
  rfl

private theorem bandOpFlow_compIso_self (ε : ℝ≥0) :
    (bandOpFlow k).compIso ε ε = (NatIso.op (TComp k ε.coe_nonneg ε.coe_nonneg)).symm := by
  change (NatIso.op (TCompOfEq k ε.coe_nonneg ε.coe_nonneg rfl)).symm = _
  rw [TCompOfEq_rfl]

private theorem bandWitness_equation {ε : ℝ≥0} {F G : D⁺[k]}
    (f : op G ⟶ ((bandOpFlow k).obj ε).obj (op F))
    (g : op F ⟶ ((bandOpFlow k).obj ε).obj (op G)) :
    g ≫ ((bandOpFlow k).obj ε).map f ≫ ((bandOpFlow k).compIso ε ε).hom.app (op F) =
        ((bandOpFlow k).unit (ε + ε)).app (op F) ↔
      (TComp k ε.coe_nonneg ε.coe_nonneg).inv.app F ≫ (T k ε).map f.unop ≫ g.unop =
        (aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app F := by
  rw [bandOpFlow_compIso_self, bandOpFlow_unit]
  constructor
  · intro h
    exact (Category.assoc _ _ _).symm.trans (congrArg Quiver.Hom.unop h)
  · intro h
    apply Quiver.Hom.unop_inj
    exact (Category.assoc _ _ _).trans h

private def witnessToInterleaving {ε : ℝ≥0} {F G : D⁺[k]}
    (w : Witness k ε.coe_nonneg F G) : (bandOpFlow k).Interleaving ε (op F) (op G) :=
  ⟨w.inv.op, w.hom.op, (bandWitness_equation k (ε := ε) (F := F) (G := G)
      w.hom.op w.inv.op).2 w.hom_inv,
    (bandWitness_equation k (ε := ε) (F := G) (G := F) w.inv.op w.hom.op).2 w.inv_hom⟩

private def witnessOfInterleaving {ε : ℝ≥0} {F G : D⁺[k]}
    (i : (bandOpFlow k).Interleaving ε (op F) (op G)) : Witness k ε.coe_nonneg F G :=
  ⟨i.ψ.unop, i.φ.unop, (bandWitness_equation k (ε := ε) (F := F) (G := G) i.ψ i.φ).1 i.φ_ψ,
    (bandWitness_equation k (ε := ε) (F := G) (G := F) i.φ i.ψ).1 i.ψ_φ⟩

/-- Taking opposite maps identifies a real-band witness with an interleaving at the same
radius in the opposite derived category: a witness `w` gives `φ = w.inv.op` and
`ψ = w.hom.op`. -/
def bandWitnessEquiv {ε : ℝ} (hε : 0 ≤ ε) (F G : D⁺[k]) :
    Witness k hε F G ≃ (bandOpFlow k).Interleaving ⟨ε, hε⟩ (op F) (op G) where
  toFun := witnessToInterleaving k (ε := ⟨ε, hε⟩)
  invFun := witnessOfInterleaving k (ε := ⟨ε, hε⟩)
  left_inv w := by cases w; rfl
  right_inv i :=
    TDA.Stability.Flow.Interleaving.ext i.φ.op_unop i.ψ.op_unop

/-- The band distance is the interleaving distance of the opposite band flow. -/
theorem distance_eq_bandOpFlow (F G : D⁺[k]) :
    distance (k := k) F G = (bandOpFlow k).interleavingDist (op F) (op G) := by
  apply le_antisymm
  · exact le_iInf₂ fun ε ⟨i⟩ =>
      iInf₂_le ε ⟨(bandWitnessEquiv k ε.coe_nonneg F G).symm i⟩
  · exact le_iInf₂ fun ε ⟨w⟩ =>
      iInf₂_le ε ⟨bandWitnessEquiv k ε.coe_nonneg F G w⟩

end TDA.Sheaf.BandConvolution
