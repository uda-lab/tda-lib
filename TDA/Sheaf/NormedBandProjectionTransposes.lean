import TDA.Sheaf.NormedBandProjectionChain

/-!
# Transposes of two-step band comparisons

On a chain of two closed bands, both comparisons transpose to the transported real
band counits in reverse order followed by the projection counit at the first coordinate.
-/

noncomputable section

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Ring k] {E : Type} [NormedAddCommGroup E]
  (ℓ : space E ⟶ space ℝ) (h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y)
  [HasDerivedCategory ((space E).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (realLine.Sheaf (ModuleCat.{0} k))]
  [∀ r : ℝ, HasDerivedCategory ((D E r).Sheaf (ModuleCat.{0} k))]
  [∀ r : ℝ, HasDerivedCategory ((D ℝ r).Sheaf (ModuleCat.{0} k))]

local notation "L" => pullbackPlus k
local notation "P" => pushforwardPlus k ℓ
local notation "V" => T k E
local notation "U" => T k ℝ
local notation "c" => projectionComparison k ℓ h
local notation "δ" => projectionCounit k ℓ

section
variable {W : TopCat.{0}} [HasDerivedCategory (W.Sheaf (ModuleCat.{0} k))] {r : ℝ}

private lemma temporaryTransport (j : W ⟶ D E r)
    (F : Plus ((space E).Sheaf (ModuleCat k))) :
    (L ((j ≫ q E r) ≫ ℓ)).map ((c r).app F) ≫
      (δ (j ≫ q E r)).app ((V r).obj F) ≫
      (transportCounit k j (p E r) (q E r)).app F =
    (transportCounit k (j ≫ projectBand ℓ h r) (p ℝ r) (q ℝ r)).app ((P).obj F) ≫
      (δ (j ≫ p E r)).app F :=
  (bandMate_eq k ℓ j F ((c r).app F)).symm.trans (bandMate_comparison k ℓ h j F)

end

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [∀ a b : ℝ, HasDerivedCategory ((Z E a b).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z ℝ a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ l r : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc l r)).Sheaf (ModuleCat.{0} k))]
  {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)

/-- Compare at radius `a` under the outer real band of radius `b`, compare at `b`,
then compose the bands on `E`. -/
def successive : P ⋙ (U a ⋙ U b) ⟶ V (a + b) ⋙ P :=
  (Functor.associator P (U a) (U b)).inv ≫
    Functor.whiskerRight (c a) (U b) ≫
    (Functor.associator (V a) P (U b)).hom ≫
    Functor.whiskerLeft (V a) (c b) ≫
    (Functor.associator (V a) (V b) P).inv ≫
    Functor.whiskerRight (TComp k E ha hb).hom P

/-- Compose the real bands first and compare at the sum of the radii. -/
def total : P ⋙ (U a ⋙ U b) ⟶ V (a + b) ⋙ P :=
  Functor.whiskerLeft P (TComp k ℝ ha hb).hom ≫ c (a + b)

/-- The two comparisons have equal transposes along the projected output of the chain. -/
theorem comparison_transposes (F : Plus ((space E).Sheaf (ModuleCat k))) :
    bandMate k ℓ (pr₁₃ E a b) F ((successive k ℓ h ha hb).app F) =
    bandMate k ℓ (pr₁₃ E a b) F ((total k ℓ h ha hb).app F) := by
  let i := pr₁₃ E a b
  let z := i ≫ q E (a + b)
  let y := pr₂₃ E a b ≫ p E b
  let M := (P).obj F
  let N := (V a).obj F
  let A := (c a).app F
  let t₂₃ : U b ⋙ L (z ≫ ℓ) ⟶ L (y ≫ ℓ) :=
    transportCounit k (pr₂₃ E a b ≫ projectBand ℓ h b) (p ℝ b) (q ℝ b)
  have paste : (L (z ≫ ℓ)).map ((TComp k ℝ ha hb).hom.app M) ≫
      (transportCounit k (i ≫ projectBand ℓ h (a + b)) (p ℝ (a + b)) (q ℝ (a + b))).app M =
      t₂₃.app ((U a).obj M) ≫
        (transportCounit k (pr₁₂ E a b ≫ projectBand ℓ h a) (p ℝ a) (q ℝ a)).app M :=
    transportCounit_TComp k ℝ (projectChain ℓ h a b) ha hb M
  have outer : (L (z ≫ ℓ)).map ((c b).app N) ≫ (δ z).app ((V b).obj N) ≫
      (transportCounit k (pr₂₃ E a b) (p E b) (q E b)).app N =
      t₂₃.app ((P).obj N) ≫ (δ y).app N :=
    temporaryTransport k ℓ h (pr₂₃ E a b) N
  have slide : (L (z ≫ ℓ)).map ((U b).map A) ≫ t₂₃.app ((P).obj N) =
      t₂₃.app ((U a).obj M) ≫ (L (y ≫ ℓ)).map A :=
    t₂₃.naturality A
  have n : (L (z ≫ ℓ)).map ((P).map ((TComp k E ha hb).hom.app F)) ≫
      (δ z).app ((V (a + b)).obj F) =
      (δ z).app ((V b).obj N) ≫ (L z).map ((TComp k E ha hb).hom.app F) :=
    (δ z).naturality _
  rw [bandMate_eq, bandMate_eq]
  simp only [successive, total, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Category.id_comp, Functor.map_comp, Category.assoc]
  let f := (L (z ≫ ℓ)).map ((U b).map A)
  let g := (L (z ≫ ℓ)).map ((c b).app N)
  let d := (δ z).app ((V b).obj N)
  let s₁₃ := (transportCounit k i (p E (a + b)) (q E (a + b))).app F
  let s₂₃ := (transportCounit k (pr₂₃ E a b) (p E b) (q E b)).app N
  let s₁₂ := (transportCounit k (pr₁₂ E a b) (p E a) (q E a)).app F

  have src := ((CommSq.mk n).w_assoc s₁₃).trans
    (whisker_eq d (TComp_transportCounit k E ha hb F))
  have mid := (whisker_eq g (Category.assoc d s₂₃ s₁₂).symm).trans
    ((CommSq.mk outer).w_assoc s₁₂)
  have inner := ((CommSq.mk slide).w_assoc ((δ y).app N ≫ s₁₂)).trans
    (whisker_eq (t₂₃.app ((U a).obj M))
      (temporaryTransport k ℓ h (pr₁₂ E a b) F))

  have viaSuccessive := (whisker_eq f ((whisker_eq g src).trans mid)).trans inner
  have viaTotal := (whisker_eq
      ((L (z ≫ ℓ)).map ((TComp k ℝ ha hb).hom.app M))
      (temporaryTransport k ℓ h i F)).trans
    ((CommSq.mk paste).w_assoc ((δ (i ≫ p E (a + b))).app F))
  exact viaSuccessive.trans viaTotal.symm

example (F : Plus ((space E).Sheaf (ModuleCat k))) :
    bandMate k ℓ (pr₁₃ E 1 2) F
      ((successive k ℓ h (a := 1) (b := 2) (by norm_num) (by norm_num)).app F) =
    bandMate k ℓ (pr₁₃ E 1 2) F
      ((total k ℓ h (a := 1) (b := 2) (by norm_num) (by norm_num)).app F) :=
  comparison_transposes k ℓ h (a := 1) (b := 2) (by norm_num) (by norm_num) F

end TDA.Sheaf.NormedBand
