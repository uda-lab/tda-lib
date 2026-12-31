import TDA.Stability.FlowContractionIntervalPrecosheaf
import TDA.Stability.FlowContractionRealModule
import TDA.Stability.FlowTranslation
import TDA.Stability.FlowSpaceTranslationOrthant
import TDA.Stability.FlowSpaceTranslationRay
import TDA.Stability.FlowBandOppositeDistance
import Mathlib.LinearAlgebra.Prod

open CategoryTheory
open scoped NNReal

namespace TDA.Stability.FlowClientExamples

universe u u' v v' w w' u'' w''

private noncomputable def constantFlowModule :
    TDA.Persistence.PModule.{0, 0, 0} ℚ ℝ :=
  (Functor.const ℝ).obj (ModuleCat.of ℚ ℚ)

/-- The reflexive boundary case of the triangle bound for a named constant module. -/
example :
    (realShift ℚ).interleavingDist constantFlowModule constantFlowModule ≤
      (realShift ℚ).interleavingDist constantFlowModule constantFlowModule +
        (realShift ℚ).interleavingDist constantFlowModule constantFlowModule :=
  (realShift ℚ).interleavingDist_triangle
    constantFlowModule constantFlowModule constantFlowModule

example {R : Type u} [Ring R] {S : Type u'} [Ring S]
    (M N P : TDA.Persistence.PModule.{u, 0, w} R ℝ)
    (G : ModuleCat.{w} R ⥤ ModuleCat.{w'} S) :
    TDA.Persistence.realInterleavingDistance (M ⋙ G) (P ⋙ G) ≤
      TDA.Persistence.realInterleavingDistance M N +
        TDA.Persistence.realInterleavingDistance N P := by
  calc
    TDA.Persistence.realInterleavingDistance (M ⋙ G) (P ⋙ G) =
        (realShift S).interleavingDist (M ⋙ G) (P ⋙ G) :=
      (interleavingDist_realShift (M ⋙ G) (P ⋙ G)).symm
    _ ≤ (realShift S).interleavingDist (M ⋙ G) (N ⋙ G) +
        (realShift S).interleavingDist (N ⋙ G) (P ⋙ G) :=
      (realShift S).interleavingDist_triangle (M ⋙ G) (N ⋙ G) (P ⋙ G)
    _ = TDA.Persistence.realInterleavingDistance (M ⋙ G) (N ⋙ G) +
        TDA.Persistence.realInterleavingDistance (N ⋙ G) (P ⋙ G) := by
      rw [interleavingDist_realShift, interleavingDist_realShift]
    _ ≤ TDA.Persistence.realInterleavingDistance M N +
        TDA.Persistence.realInterleavingDistance N P :=
      add_le_add (realInterleavingDistance_postcomp M N G)
        (realInterleavingDistance_postcomp N P G)

example {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F F' H : TDA.Reeb.OpenInterval ⥤ C) (G : C ⥤ D) :
    TDA.Reeb.interleavingDistance (F ⋙ G) (H ⋙ G) ≤
      TDA.Reeb.interleavingDistance F F' + TDA.Reeb.interleavingDistance F' H := by
  calc
    TDA.Reeb.interleavingDistance (F ⋙ G) (H ⋙ G) =
        (intervalSmoothing D).interleavingDist (F ⋙ G) (H ⋙ G) :=
      (interleavingDist_intervalSmoothing (F ⋙ G) (H ⋙ G)).symm
    _ ≤ (intervalSmoothing D).interleavingDist (F ⋙ G) (F' ⋙ G) +
        (intervalSmoothing D).interleavingDist (F' ⋙ G) (H ⋙ G) :=
      (intervalSmoothing D).interleavingDist_triangle (F ⋙ G) (F' ⋙ G) (H ⋙ G)
    _ = TDA.Reeb.interleavingDistance (F ⋙ G) (F' ⋙ G) +
        TDA.Reeb.interleavingDistance (F' ⋙ G) (H ⋙ G) := by
      rw [interleavingDist_intervalSmoothing, interleavingDist_intervalSmoothing]
    _ ≤ TDA.Reeb.interleavingDistance F F' + TDA.Reeb.interleavingDistance F' H :=
      add_le_add (intervalInterleavingDistance_postcomp F F' G)
        (intervalInterleavingDistance_postcomp F' H G)

example :
    ∃ (M Z : TDA.Persistence.PModule.{0, 0, 0} (ZMod 2) ℝ)
      (G : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} (ZMod 2)),
      TDA.Persistence.realInterleavingDistance (M ⋙ G) (Z ⋙ G) ≤
        TDA.Persistence.realInterleavingDistance M Z +
          TDA.Persistence.realInterleavingDistance Z Z := by
  let M : TDA.Persistence.PModule.{0, 0, 0} (ZMod 2) ℝ :=
    (Functor.const ℝ).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  let Z : TDA.Persistence.PModule.{0, 0, 0} (ZMod 2) ℝ :=
    (Functor.const ℝ).obj (ModuleCat.of (ZMod 2) (ZMod 2 × ZMod 2))
  let G : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} (ZMod 2) := {
    obj := fun V => ModuleCat.of (ZMod 2) (V × ZMod 2)
    map := fun f => ModuleCat.ofHom (f.hom.prodMap LinearMap.id)
    map_id := by
      intro V
      apply ModuleCat.hom_ext
      ext x <;> simp [LinearMap.prodMap]
    map_comp := by
      intro V W X f g
      apply ModuleCat.hom_ext
      ext x <;> simp [LinearMap.prodMap]
  }
  refine ⟨M, Z, G, ?_⟩
  calc
    TDA.Persistence.realInterleavingDistance (M ⋙ G) (Z ⋙ G) ≤
        TDA.Persistence.realInterleavingDistance (M ⋙ G) (Z ⋙ G) +
          TDA.Persistence.realInterleavingDistance (Z ⋙ G) (Z ⋙ G) :=
      TDA.Persistence.realInterleavingDistance_triangle _ _ _
    _ ≤ TDA.Persistence.realInterleavingDistance M Z +
        TDA.Persistence.realInterleavingDistance Z Z :=
      add_le_add (realInterleavingDistance_postcomp M Z G)
        (realInterleavingDistance_postcomp Z Z G)

example {R : Type u} [Ring R] {S : Type u'} [Ring S] {U : Type u''} [Ring U]
    (M N P : TDA.Persistence.PModule.{u, 0, w} R ℝ)
    (G : ModuleCat.{w} R ⥤ ModuleCat.{w'} S)
    (H : ModuleCat.{w'} S ⥤ ModuleCat.{w''} U) {ε δ : ℝ≥0}
    (i : (realShift R).Interleaving ε M N)
    (j : (realShift R).Interleaving δ N P) :
    (realShift U).Interleaving (ε + δ) ((M ⋙ G) ⋙ H) ((P ⋙ G) ⋙ H) := by
  let hId : (realShift R).Compatible (realShift R) (𝟭 _) := {
    comm := fun a => 𝟙 ((realShift R).obj a)
    comm_le := by
      intro a b h M
      simp
    comm_zero := by
      intro M
      simp
    comm_comp := by
      intro a b M
      simp
  }
  let hG := Translation.compatibleWhiskeringRight realTranslation G
  let hH := Translation.compatibleWhiskeringRight realTranslation H
  let k := ((hId.comp hG).comp hH).mapInterleaving (i.trans j)
  exact k

example {R : Type u} [Ring R] {S : Type u'} [Ring S] {U : Type u''} [Ring U]
    (M N P : TDA.Persistence.PModule.{u, 0, w} R ℝ)
    (G : ModuleCat.{w} R ⥤ ModuleCat.{w'} S)
    (H : ModuleCat.{w'} S ⥤ ModuleCat.{w''} U) {ε δ : ℝ≥0}
    (i : (realShift R).Interleaving ε M N)
    (j : (realShift R).Interleaving δ N P) :
    (realShift U).interleavingDist ((M ⋙ G) ⋙ H) ((P ⋙ G) ⋙ H) ≤ ε + δ := by
  let hG := Translation.compatibleWhiskeringRight realTranslation G
  let hH := Translation.compatibleWhiskeringRight realTranslation H
  let k := (hG.comp hH).mapInterleaving (i.trans j)
  exact k.interleavingDist_le

example {R : Type u} [Ring R] {S : Type u'} [Ring S] {U : Type u''} [Ring U]
    (M N : TDA.Persistence.PModule.{u, 0, w} R ℝ)
    (G : ModuleCat.{w} R ⥤ ModuleCat.{w'} S)
    (H : ModuleCat.{w'} S ⥤ ModuleCat.{w''} U) :
    (realShift U).interleavingDist ((M ⋙ G) ⋙ H) ((N ⋙ G) ⋙ H) ≤
      (realShift R).interleavingDist M N := by
  let hG := Translation.compatibleWhiskeringRight realTranslation G
  let hH := Translation.compatibleWhiskeringRight realTranslation H
  exact (hG.comp hH).interleavingDist_le M N

example {R : Type u} [Ring R] {S : Type u'} [Ring S] {U : Type u''} [Ring U]
    (M N : TDA.Persistence.PModule.{u, 0, w} R ℝ)
    (G : ModuleCat.{w} R ⥤ ModuleCat.{w'} S)
    (H : ModuleCat.{w'} S ⥤ ModuleCat.{w''} U)
    (i : (realShift R).Interleaving 0 M N) :
    ((M ⋙ G) ⋙ H) ≅ ((N ⋙ G) ⋙ H) := by
  let hG := Translation.compatibleWhiskeringRight realTranslation G
  let hH := Translation.compatibleWhiskeringRight realTranslation H
  exact ((hG.comp hH).mapInterleaving i).toIso

end TDA.Stability.FlowClientExamples

open CategoryTheory Opposite
open scoped NNReal ENNReal

namespace TDA.Sheaf.BandConvolution

variable (k : Type) [Ring k]
  [HasDerivedCategory (realLine.Sheaf (ModuleCat k))]
  [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat k))]

local notation "D⁺[" k "]" => DerivedCategory.Plus (realLine.Sheaf (ModuleCat k))

example {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (F G H : D⁺[k])
    (w : Witness k hε F G) (v : Witness k hδ G H) :
    distance (k := k) F H ≤ ENNReal.ofReal (ε + δ) := by
  rw [distance_eq_bandOpFlow k F H]
  calc
    (bandOpFlow k).interleavingDist (op F) (op H) ≤
        ((⟨ε, hε⟩ + ⟨δ, hδ⟩ : ℝ≥0) : ℝ≥0∞) :=
      ((bandWitnessEquiv k hε F G w).trans (bandWitnessEquiv k hδ G H v)).interleavingDist_le
    _ = ENNReal.ofReal (ε + δ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (add_nonneg hε hδ)]
      congr 1

example (F G : D⁺[k]) (w : Witness k (le_refl (0 : ℝ)) F G) :
    distance (k := k) F G = 0 :=
  w.distance_eq_zero

example (F G : D⁺[k]) :
    distance (k := k) F G = 0 ↔
      ∀ ε : ℝ≥0, 0 < ε → Nonempty (Witness k ε.coe_nonneg F G) :=
  distance_eq_zero_iff

example {ε δ : ℝ} (hεpos : 0 < ε) (hδpos : 0 < δ) (F : D⁺[k]) :
    distance (k := k) F ((T k δ).obj ((T k ε).obj F)) ≤ ENNReal.ofReal (ε + δ) := by
  let hε : 0 ≤ ε := hεpos.le
  let hδ : 0 ≤ δ := hδpos.le
  let w : Witness k hε F ((T k ε).obj F) := Witness.toConvolution F hε
  let v : Witness k hδ ((T k ε).obj F) ((T k δ).obj ((T k ε).obj F)) :=
    Witness.toConvolution ((T k ε).obj F) hδ
  let i := bandWitnessEquiv k hε F ((T k ε).obj F) w
  let j := bandWitnessEquiv k hδ ((T k ε).obj F) ((T k δ).obj ((T k ε).obj F)) v
  rw [distance_eq_bandOpFlow k F ((T k δ).obj ((T k ε).obj F))]
  calc
    (bandOpFlow k).interleavingDist (op F) (op ((T k δ).obj ((T k ε).obj F)) ) ≤
        ((⟨ε, hε⟩ + ⟨δ, hδ⟩ : ℝ≥0) : ℝ≥0∞) :=
      (i.trans j).interleavingDist_le
    _ = ENNReal.ofReal (ε + δ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (add_nonneg hε hδ)]
      congr 1

end TDA.Sheaf.BandConvolution

namespace TDA.Stability.FlowClientExamples

universe u v w

open TDA.Sheaf.RaySheaf TDA.Sheaf.OrthantSheaf
open TopologicalSpace

example {X : TopCat.{w}} (τ : TDA.Sheaf.SpaceTranslation X)
    {C : Type u} [Category.{v} C]
    (h0 : ∀ V : Opens X, (Opens.map (τ.T 0)).obj V = V)
    (F G H : X.Sheaf C) :
    τ.interleavingDistance F H ≤ τ.interleavingDistance F G + τ.interleavingDistance G H :=
  τ.interleavingDistance_triangle C h0 F G H

example {C : Type u} [Category.{0} C] (F G H : raySpace.Sheaf C) :
    raySheafInterleavingDistance F H ≤
      raySheafInterleavingDistance F G + raySheafInterleavingDistance G H :=
  raySheafInterleavingDistance_triangle F G H

example {C : Type u} [Category.{v} C]
    (F G H : (orthantSpace 2).Sheaf C) :
    (orthantTranslation 2).interleavingDistance F H ≤
      (orthantTranslation 2).interleavingDistance F G +
        (orthantTranslation 2).interleavingDistance G H :=
  orthantTranslation_interleavingDistance_triangle F G H

end TDA.Stability.FlowClientExamples
