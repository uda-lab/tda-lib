import TDA.Persistence.RationalSlicePolynomialStream
import TDA.Persistence.RationalSliceHeightCosts
import TDA.Persistence.RationalSliceHeightBits
import TDA.Persistence.ThresholdBottleneck

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence
open TDA.Persistence.RationalBottleneck
open TDA.Persistence.ThresholdMatching

def polynomialStoredDiagram (X : Stored.Presentation) (z : Stored.Point) : RationalDiagram :=
  ⟨(Stored.diagram X z).1, (Stored.diagram X z).2⟩

def polynomialCutPairRationalOnPath (f g : Stored.Cut) (q : ℚ) : Prop :=
  q = f.pCoeff * g.qCoeff - f.qCoeff * g.pCoeff ∨
  q = f.qCoeff * g.const - g.qCoeff * f.const ∨
  q = g.pCoeff * f.const - f.pCoeff * g.const ∨
  q = (f.qCoeff * g.const - g.qCoeff * f.const) /
      (f.pCoeff * g.qCoeff - f.qCoeff * g.pCoeff) ∨
  q = (g.pCoeff * f.const - f.pCoeff * g.const) /
      (f.pCoeff * g.qCoeff - f.qCoeff * g.pCoeff)

def polynomialChartRationalOnPath (z a : Stored.Point) (q : ℚ) : Prop :=
  q = z.1 * a.1 ∨ q = 1 - z.1 ∨ q = (1 - z.1) * a.2 ∨
    q = (1 - z.1) * a.2 - z.2 ∨
    q = max (z.1 * a.1) ((1 - z.1) * a.2 - z.2)

def polynomialDiagramCostOnPath (D E : RationalDiagram) (q : ℚ) : Prop :=
  (∃ i : Fin D.offDiagonalBars.length, ∃ j : Fin E.offDiagonalBars.length,
    q = |(D.offDiagonalBars.get i).1 - (E.offDiagonalBars.get j).1| ∨
    q = |(D.offDiagonalBars.get i).2 - (E.offDiagonalBars.get j).2| ∨
    q = (rationalFiniteCostTable D E).pairCost i j) ∨
  (∃ i : Fin D.offDiagonalBars.length,
    q = |(D.offDiagonalBars.get i).2 - (D.offDiagonalBars.get i).1| ∨
    q = (rationalFiniteCostTable D E).leftDeletionCost i) ∨
  (∃ j : Fin E.offDiagonalBars.length,
    q = |(E.offDiagonalBars.get j).2 - (E.offDiagonalBars.get j).1| ∨
    q = (rationalFiniteCostTable D E).rightDeletionCost j) ∨
  (∃ i : Fin D.essentialBirths.length, ∃ j : Fin E.essentialBirths.length,
    q = rationalEssentialCost D E i j)

def polynomialRationalOnPath (I : Stored.Input) (q : ℚ) : Prop :=
  (∃ f ∈ polynomialRawForms I,
    q = f.pCoeff ∨ q = f.qCoeff ∨ q = f.const) ∨
  (∃ f ∈ polynomialRawForms I,
    q = (Stored.normalizeCut f).pCoeff ∨
      q = (Stored.normalizeCut f).qCoeff ∨ q = (Stored.normalizeCut f).const) ∨
  (∃ z ∈ Stored.points I, q = z.1 ∨ q = z.2) ∨
  (∃ f ∈ polynomialRawForms I, ∃ g ∈ polynomialRawForms I,
    polynomialCutPairRationalOnPath (Stored.normalizeCut f) (Stored.normalizeCut g) q) ∨
  (∃ z ∈ Stored.points I, ∃ a ∈ Stored.grades I.1 ++ Stored.grades I.2,
    polynomialChartRationalOnPath z a q) ∨
  (∃ z ∈ Stored.points I, q = max z.1 (1 - z.1)) ∨
  (∃ z ∈ Stored.points I,
    polynomialDiagramCostOnPath (polynomialStoredDiagram I.1 z)
      (polynomialStoredDiagram I.2 z) q) ∨
  (∃ z ∈ Stored.points I, ∃ t : ℚ,
    (thresholdBottleneck (polynomialStoredDiagram I.1 z)
      (polynomialStoredDiagram I.2 z)).value = (t : WithTop ℚ) ∧
    q = t / max z.1 (1 - z.1))

def polynomialPathHeightBound (I : Stored.Input) (H : ℕ) : Prop :=
  ∀ q, polynomialRationalOnPath I q → rationalHeight q ≤ H ^ 1542

private theorem polynomial_height_mono (H : ℕ) (hH : 2 ≤ H) {a b : ℕ}
    (hab : a ≤ b) : H ^ a ≤ H ^ b :=
  pow_le_pow_right' (by omega) hab

private theorem polynomialCutPair_height_le (H : ℕ) (hH : 2 ≤ H)
    (f g : Stored.Cut) (hf : rationalCutHeightBound f H 38)
    (hg : rationalCutHeightBound g H 38) (q : ℚ)
    (hq : polynomialCutPairRationalOnPath f g q) :
    rationalHeight q ≤ H ^ 1542 := by
  have hdet : rationalHeight (f.pCoeff * g.qCoeff - f.qCoeff * g.pCoeff) ≤ H ^ 153 := by
    apply rationalHeight_sub_pow_le H 76 76 hH
    · exact rationalHeight_mul_pow_le H 38 38 _ _ hf.1 hg.2.1
    · exact rationalHeight_mul_pow_le H 38 38 _ _ hf.2.1 hg.1
  have hnum₁ : rationalHeight (f.qCoeff * g.const - g.qCoeff * f.const) ≤ H ^ 153 := by
    apply rationalHeight_sub_pow_le H 76 76 hH
    · exact rationalHeight_mul_pow_le H 38 38 _ _ hf.2.1 hg.2.2
    · exact rationalHeight_mul_pow_le H 38 38 _ _ hg.2.1 hf.2.2
  have hnum₂ : rationalHeight (g.pCoeff * f.const - f.pCoeff * g.const) ≤ H ^ 153 := by
    apply rationalHeight_sub_pow_le H 76 76 hH
    · exact rationalHeight_mul_pow_le H 38 38 _ _ hg.1 hf.2.2
    · exact rationalHeight_mul_pow_le H 38 38 _ _ hf.1 hg.2.2
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact hdet.trans (polynomial_height_mono H hH (by omega))
  · exact hnum₁.trans (polynomial_height_mono H hH (by omega))
  · exact hnum₂.trans (polynomial_height_mono H hH (by omega))
  · exact (rationalHeight_div_pow_le H 153 153 _ _ hnum₁ hdet).trans
      (polynomial_height_mono H hH (by omega))
  · exact (rationalHeight_div_pow_le H 153 153 _ _ hnum₂ hdet).trans
      (polynomial_height_mono H hH (by omega))

private theorem polynomialChart_height_le (H : ℕ) (hH : 2 ≤ H)
    (z a : Stored.Point) (hz : rationalPointHeightBound z H 306)
    (ha : rationalHeight a.1 ≤ H ∧ rationalHeight a.2 ≤ H) (q : ℚ)
    (hq : polynomialChartRationalOnPath z a q) : rationalHeight q ≤ H ^ 1542 := by
  have hone : rationalHeight (1 : ℚ) ≤ H ^ 1 := by
    rw [rationalHeight_one]
    simp only [Nat.pow_one]
    omega
  have hbase : rationalHeight (1 - z.1) ≤ H ^ 308 :=
    rationalHeight_sub_pow_le H 1 306 hH 1 z.1 hone hz.1
  have hfirst : rationalHeight (z.1 * a.1) ≤ H ^ 307 :=
    rationalHeight_mul_pow_le H 306 1 _ _ hz.1 (by simpa [Nat.pow_one] using ha.1)
  have hprod : rationalHeight ((1 - z.1) * a.2) ≤ H ^ 309 :=
    rationalHeight_mul_pow_le H 308 1 _ _ hbase
      (by simpa [Nat.pow_one] using ha.2)
  have hdiff : rationalHeight ((1 - z.1) * a.2 - z.2) ≤ H ^ 616 :=
    rationalHeight_sub_pow_le H 309 306 hH _ _ hprod hz.2
  have hmax : rationalHeight (max (z.1 * a.1) ((1 - z.1) * a.2 - z.2)) ≤ H ^ 616 :=
    (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨
      hfirst.trans (polynomial_height_mono H hH (by omega)), hdiff⟩)
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact hfirst.trans (polynomial_height_mono H hH (by omega))
  · exact hbase.trans (polynomial_height_mono H hH (by omega))
  · exact hprod.trans (polynomial_height_mono H hH (by omega))
  · exact hdiff.trans (polynomial_height_mono H hH (by omega))
  · exact hmax.trans (polynomial_height_mono H hH (by omega))

private theorem polynomialNormalizationDenominator_height_le (H : ℕ) (hH : 2 ≤ H)
    (z : Stored.Point) (hz : rationalPointHeightBound z H 306) :
    rationalHeight (max z.1 (1 - z.1)) ≤ H ^ 308 := by
  have hone : rationalHeight (1 : ℚ) ≤ H ^ 1 := by
    rw [rationalHeight_one]
    simp only [Nat.pow_one]
    omega
  have hsub : rationalHeight (1 - z.1) ≤ H ^ 308 :=
    rationalHeight_sub_pow_le H 1 306 hH 1 z.1 hone hz.1
  exact (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨
    hz.1.trans (polynomial_height_mono H hH (by omega)), hsub⟩)

private theorem polynomialAbsDifference_height_le (H : ℕ) (hH : 2 ≤ H)
    (a b : ℚ) (ha : rationalHeight a ≤ H ^ 616) (hb : rationalHeight b ≤ H ^ 616) :
    rationalHeight |a - b| ≤ H ^ 1233 := by
  rw [rationalHeight_abs]
  exact rationalHeight_sub_pow_le H 616 616 hH a b ha hb

private theorem polynomialDiagramCost_height_le (D E : RationalDiagram) (H : ℕ)
    (hH : 2 ≤ H) (hD : rationalDiagramHeightBound D H 616)
    (hE : rationalDiagramHeightBound E H 616) (q : ℚ)
    (hq : polynomialDiagramCostOnPath D E q) : rationalHeight q ≤ H ^ 1542 := by
  have hcosts := rationalThresholdCosts_height_le D E H hH hD hE
  rcases hq with ⟨i, j, hq | hq | hq⟩ | ⟨i, hq | hq⟩ | ⟨j, hq | hq⟩ | ⟨i, j, hq⟩
  · have hDmem : D.offDiagonalBars.get i ∈ D.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ i)).1
    have hEmem : E.offDiagonalBars.get j ∈ E.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ j)).1
    rw [hq]
    exact (polynomialAbsDifference_height_le H hH _ _
      (hD.1 _ hDmem).1 (hE.1 _ hEmem).1).trans
        (polynomial_height_mono H hH (by omega))
  · have hDmem : D.offDiagonalBars.get i ∈ D.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ i)).1
    have hEmem : E.offDiagonalBars.get j ∈ E.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ j)).1
    rw [hq]
    exact (polynomialAbsDifference_height_le H hH _ _
      (hD.1 _ hDmem).2 (hE.1 _ hEmem).2).trans
        (polynomial_height_mono H hH (by omega))
  · rw [hq]
    exact hcosts.1 i j |>.trans (polynomial_height_mono H hH (by omega))
  · have hDmem : D.offDiagonalBars.get i ∈ D.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ i)).1
    rw [hq]
    exact (polynomialAbsDifference_height_le H hH _ _
      (hD.1 _ hDmem).2 (hD.1 _ hDmem).1).trans
        (polynomial_height_mono H hH (by omega))
  · rw [hq]
    exact hcosts.2.1 i |>.trans (polynomial_height_mono H hH (by omega))
  · have hEmem : E.offDiagonalBars.get j ∈ E.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ j)).1
    rw [hq]
    exact (polynomialAbsDifference_height_le H hH _ _
      (hE.1 _ hEmem).2 (hE.1 _ hEmem).1).trans
        (polynomial_height_mono H hH (by omega))
  · rw [hq]
    exact hcosts.2.2.1 j |>.trans (polynomial_height_mono H hH (by omega))
  · rw [hq]
    exact hcosts.2.2.2 i j |>.trans (polynomial_height_mono H hH (by omega))

theorem polynomialPath_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) :
    polynomialPathHeightBound I H := by
  intro q hq
  rcases hq with hraw | hnormalized | hpoint | hpair | hchart | hden | hcost | hvalue
  · rcases hraw with ⟨f, hf, hq⟩
    have hf' := (polynomialRawForms_mem_formsAt I f).mp hf
    have h := storedFormsAt_height_le I H hH hI f hf'
    rcases hq with rfl | rfl | rfl
    · exact h.1.trans (polynomial_height_mono H hH (by omega))
    · exact h.2.1.trans (polynomial_height_mono H hH (by omega))
    · exact h.2.2.trans (polynomial_height_mono H hH (by omega))
  · rcases hnormalized with ⟨f, hf, hq⟩
    have hf' := (polynomialRawForms_mem_formsAt I f).mp hf
    have h := storedNormalizeCut_height_le I H hH hI f hf'
    rcases hq with rfl | rfl | rfl
    · exact h.1.trans (polynomial_height_mono H hH (by omega))
    · exact h.2.1.trans (polynomial_height_mono H hH (by omega))
    · exact h.2.2.trans (polynomial_height_mono H hH (by omega))
  · rcases hpoint with ⟨z, hz, hq⟩
    rcases storedPoints_height_le I H hH hI z hz with ⟨hz₁, hz₂⟩
    rcases hq with rfl | rfl
    · exact hz₁.trans (polynomial_height_mono H hH (by omega))
    · exact hz₂.trans (polynomial_height_mono H hH (by omega))
  · rcases hpair with ⟨f, hf, g, hg, hq⟩
    have hf' := (polynomialRawForms_mem_formsAt I f).mp hf
    have hg' := (polynomialRawForms_mem_formsAt I g).mp hg
    exact polynomialCutPair_height_le H hH (Stored.normalizeCut f) (Stored.normalizeCut g)
      (storedNormalizeCut_height_le I H hH hI f hf')
      (storedNormalizeCut_height_le I H hH hI g hg') q hq
  · rcases hchart with ⟨z, hz, a, ha, hq⟩
    exact polynomialChart_height_le H hH z a (storedPoints_height_le I H hH hI z hz)
      (hI a ha) q hq
  · rcases hden with ⟨z, hz, rfl⟩
    exact (polynomialNormalizationDenominator_height_le H hH z
      (storedPoints_height_le I H hH hI z hz)).trans
        (polynomial_height_mono H hH (by omega))
  · rcases hcost with ⟨z, hz, hq⟩
    let D := polynomialStoredDiagram I.1 z
    let E := polynomialStoredDiagram I.2 z
    have hdiagrams := storedDiagram_height_le I H hH hI z
      (storedPoints_height_le I H hH hI z hz)
    have hD : rationalDiagramHeightBound D H 616 := by
      constructor
      · intro p hp
        exact hdiagrams.1.1 p hp
      · exact hdiagrams.1.2
    have hE : rationalDiagramHeightBound E H 616 := by
      constructor
      · intro p hp
        exact hdiagrams.2.1 p hp
      · exact hdiagrams.2.2
    change polynomialDiagramCostOnPath D E q at hq
    exact polynomialDiagramCost_height_le D E H hH hD hE q hq
  · rcases hvalue with ⟨z, hz, t, hvalue, rfl⟩
    let D := polynomialStoredDiagram I.1 z
    let E := polynomialStoredDiagram I.2 z
    have hdiagrams := storedDiagram_height_le I H hH hI z
      (storedPoints_height_le I H hH hI z hz)
    have hD : rationalDiagramHeightBound D H 616 := by
      constructor
      · intro p hp
        exact hdiagrams.1.1 p hp
      · exact hdiagrams.1.2
    have hE : rationalDiagramHeightBound E H 616 := by
      constructor
      · intro p hp
        exact hdiagrams.2.1 p hp
      · exact hdiagrams.2.2
    have hselected : leastFeasibleThreshold D E = (t : WithTop ℚ) := by
      calc
        leastFeasibleThreshold D E = exactBottleneck D E :=
          leastFeasibleThreshold_eq_exactBottleneck D E
        _ = (thresholdBottleneck D E).value :=
          thresholdBottleneck_value_eq_exactBottleneck D E |>.symm
        _ = (t : WithTop ℚ) := hvalue
    exact rationalThresholdNormalizedValue_height_le D E H hH hD hE z
      (storedPoints_height_le I H hH hI z hz).1 hselected

theorem polynomialPath_num_den_log2_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (q : ℚ)
    (hq : polynomialRationalOnPath I q) :
    Nat.log2 q.num.natAbs ≤ 1542 * (Nat.log2 H + 1) ∧
      Nat.log2 q.den ≤ 1542 * (Nat.log2 H + 1) := by
  exact rationalSliceHeight_num_den_log2_le q H
    (polynomialPath_height_le I H hH hI q hq)

end TDA.Persistence.RationalSliceMatching
