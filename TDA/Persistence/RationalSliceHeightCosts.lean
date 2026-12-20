import TDA.Persistence.RationalSliceHeightDiagrams
import TDA.Persistence.ThresholdMatching.RationalSpecification

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence
open TDA.Persistence.RationalBottleneck

/-- Every finite endpoint and essential birth in a rational diagram has height at most
the stated power. -/
def rationalDiagramHeightBound (D : RationalDiagram) (H c : ℕ) : Prop :=
  (∀ p ∈ D.finiteBars, rationalHeight p.1 ≤ H ^ c ∧ rationalHeight p.2 ≤ H ^ c) ∧
    ∀ x ∈ D.essentialBirths, rationalHeight x ≤ H ^ c

private theorem height_pow_mono (H : ℕ) (hH : 2 ≤ H) {a b : ℕ} (hab : a ≤ b) :
    H ^ a ≤ H ^ b :=
  pow_le_pow_right' (by omega) hab

private theorem offDiagonalCoordinates_height_le
    (D : RationalDiagram) (H : ℕ)
    (hD : rationalDiagramHeightBound D H 616) (i : Fin D.offDiagonalBars.length) :
    rationalHeight (D.offDiagonalBars.get i).1 ≤ H ^ 616 ∧
      rationalHeight (D.offDiagonalBars.get i).2 ≤ H ^ 616 := by
  have hp : D.offDiagonalBars.get i ∈ D.offDiagonalBars := List.get_mem _ i
  have hfinite : D.offDiagonalBars.get i ∈ D.finiteBars := (List.mem_filter.mp hp).1
  exact hD.1 _ hfinite

private theorem essentialHeight_le
    (D : RationalDiagram) (H : ℕ)
    (hD : rationalDiagramHeightBound D H 616) (i : Fin D.essentialBirths.length) :
    rationalHeight (D.essentialBirths.get i) ≤ H ^ 616 :=
  hD.2 _ (List.get_mem _ i)

/-- Pair, deletion and essential costs in the direct rational threshold specification have
height bounded by the stated power whenever all diagram endpoints meet the input bound. -/
theorem rationalThresholdCosts_height_le
    (D E : RationalDiagram) (H : ℕ) (hH : 2 ≤ H)
    (hD : rationalDiagramHeightBound D H 616)
    (hE : rationalDiagramHeightBound E H 616) :
    (∀ i : Fin D.offDiagonalBars.length, ∀ j : Fin E.offDiagonalBars.length,
      rationalHeight
        ((ThresholdMatching.rationalFiniteCostTable D E).pairCost i j) ≤ H ^ 1234) ∧
    (∀ i : Fin D.offDiagonalBars.length, rationalHeight
      ((ThresholdMatching.rationalFiniteCostTable D E).leftDeletionCost i) ≤ H ^ 1234) ∧
    (∀ j : Fin E.offDiagonalBars.length, rationalHeight
      ((ThresholdMatching.rationalFiniteCostTable D E).rightDeletionCost j) ≤ H ^ 1234) ∧
    (∀ i : Fin D.essentialBirths.length, ∀ j : Fin E.essentialBirths.length,
      rationalHeight (ThresholdMatching.rationalEssentialCost D E i j) ≤ H ^ 1234) := by
  have htwo : rationalHeight (2 : ℚ) ≤ H ^ 1 := by
    change max 2 1 ≤ H ^ 1
    simp only [Nat.pow_one]
    omega
  constructor
  · intro i j
    rcases offDiagonalCoordinates_height_le D H hD i with ⟨hdi₁, hdi₂⟩
    rcases offDiagonalCoordinates_height_le E H hE j with ⟨hej₁, hej₂⟩
    have hb : rationalHeight
        |(D.offDiagonalBars.get i).1 - (E.offDiagonalBars.get j).1| ≤ H ^ 1233 := by
      rw [rationalHeight_abs]
      exact rationalHeight_sub_pow_le H 616 616 hH _ _ hdi₁ hej₁
    have hd : rationalHeight
        |(D.offDiagonalBars.get i).2 - (E.offDiagonalBars.get j).2| ≤ H ^ 1233 := by
      rw [rationalHeight_abs]
      exact rationalHeight_sub_pow_le H 616 616 hH _ _ hdi₂ hej₂
    change rationalHeight
      (max |(D.offDiagonalBars.get i).1 - (E.offDiagonalBars.get j).1|
        |(D.offDiagonalBars.get i).2 - (E.offDiagonalBars.get j).2|) ≤ H ^ 1234
    exact (rationalHeight_max_le _ _).trans
      (Nat.max_le.mpr ⟨hb.trans (height_pow_mono H hH (by omega)),
        hd.trans (height_pow_mono H hH (by omega))⟩)
  · constructor
    · intro i
      rcases offDiagonalCoordinates_height_le D H hD i with ⟨hdi₁, hdi₂⟩
      have hdiff : rationalHeight
          |(D.offDiagonalBars.get i).2 - (D.offDiagonalBars.get i).1| ≤ H ^ 1233 := by
        rw [rationalHeight_abs]
        exact rationalHeight_sub_pow_le H 616 616 hH _ _ hdi₂ hdi₁
      change rationalHeight
        (|(D.offDiagonalBars.get i).2 - (D.offDiagonalBars.get i).1| / 2) ≤ H ^ 1234
      exact rationalHeight_div_pow_le H 1233 1 _ _ hdiff htwo
    · constructor
      · intro j
        rcases offDiagonalCoordinates_height_le E H hE j with ⟨hej₁, hej₂⟩
        have hdiff : rationalHeight
            |(E.offDiagonalBars.get j).2 - (E.offDiagonalBars.get j).1| ≤ H ^ 1233 := by
          rw [rationalHeight_abs]
          exact rationalHeight_sub_pow_le H 616 616 hH _ _ hej₂ hej₁
        change rationalHeight
          (|(E.offDiagonalBars.get j).2 - (E.offDiagonalBars.get j).1| / 2) ≤ H ^ 1234
        exact rationalHeight_div_pow_le H 1233 1 _ _ hdiff htwo
      · intro i j
        have hdi := essentialHeight_le D H hD i
        have hej := essentialHeight_le E H hE j
        have hcost : rationalHeight
            |D.essentialBirths.get i - E.essentialBirths.get j| ≤ H ^ 1233 := by
          rw [rationalHeight_abs]
          exact rationalHeight_sub_pow_le H 616 616 hH _ _ hdi hej
        change rationalHeight
          |D.essentialBirths.get i - E.essentialBirths.get j| ≤ H ^ 1234
        exact hcost.trans (height_pow_mono H hH (by omega))

private theorem normalizationDenominator_height_le
    (z : Stored.Point) (H : ℕ) (hH : 2 ≤ H)
    (hz : rationalPointHeightBound z H 306) :
    rationalHeight (max z.1 (1 - z.1)) ≤ H ^ 308 := by
  rcases hz with ⟨hzp, hzq⟩
  have hone : rationalHeight (1 : ℚ) ≤ H ^ 1 := by
    rw [rationalHeight_one]
    simp only [Nat.pow_one]
    omega
  have hsub : rationalHeight (1 - z.1) ≤ H ^ 308 :=
    rationalHeight_sub_pow_le H 1 306 hH 1 z.1 hone hzp
  have hfirst : rationalHeight z.1 ≤ H ^ 308 := hzp.trans (height_pow_mono H hH (by omega))
  exact (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨hfirst, hsub⟩)

/-- Dividing each direct threshold cost by the chart normalization adds at most 308 to
the input-height exponent. -/
theorem rationalThresholdNormalizedCosts_height_le
    (D E : RationalDiagram) (H : ℕ) (hH : 2 ≤ H)
    (hD : rationalDiagramHeightBound D H 616)
    (hE : rationalDiagramHeightBound E H 616) (z : Stored.Point)
    (hz : rationalPointHeightBound z H 306) :
    (∀ i : Fin D.offDiagonalBars.length, ∀ j : Fin E.offDiagonalBars.length,
      rationalHeight
        (((ThresholdMatching.rationalFiniteCostTable D E).pairCost i j) /
          max z.1 (1 - z.1)) ≤ H ^ 1542) ∧
    (∀ i : Fin D.offDiagonalBars.length, rationalHeight
      (((ThresholdMatching.rationalFiniteCostTable D E).leftDeletionCost i) /
        max z.1 (1 - z.1)) ≤ H ^ 1542) ∧
    (∀ j : Fin E.offDiagonalBars.length, rationalHeight
      (((ThresholdMatching.rationalFiniteCostTable D E).rightDeletionCost j) /
        max z.1 (1 - z.1)) ≤ H ^ 1542) ∧
    (∀ i : Fin D.essentialBirths.length, ∀ j : Fin E.essentialBirths.length,
      rationalHeight
        ((ThresholdMatching.rationalEssentialCost D E i j) / max z.1 (1 - z.1)) ≤ H ^ 1542) := by
  have hcost := rationalThresholdCosts_height_le D E H hH hD hE
  have hden := normalizationDenominator_height_le z H hH hz
  exact ⟨fun i j => rationalHeight_div_pow_le H 1234 308 _ _ (hcost.1 i j) hden,
    ⟨fun i => rationalHeight_div_pow_le H 1234 308 _ _ (hcost.2.1 i) hden,
      ⟨fun j => rationalHeight_div_pow_le H 1234 308 _ _ (hcost.2.2.1 j) hden,
        fun i j => rationalHeight_div_pow_le H 1234 308 _ _ (hcost.2.2.2 i j) hden⟩⟩⟩

end TDA.Persistence.RationalSliceMatching
