import TDA.Persistence.RationalSlicePolynomialStream
import TDA.Persistence.RationalSlicePolynomialBounds
import TDA.Persistence.RationalSlicePolynomialMemoryRun
import TDA.Persistence.RationalSliceHeightCosts
import TDA.Persistence.RationalSliceHeightBits
import TDA.Persistence.ThresholdBottleneck
import TDA.Persistence.Reduction.CountedPresentationBarcodeCorrectness

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence
open TDA.Persistence.RationalBottleneck
open TDA.Persistence.ThresholdMatching
open TDA.Persistence.Reduction.Counted.PresentationBarcode

def polynomialStoredDiagram (X : Stored.Presentation) (z : Stored.Point) : RationalDiagram :=
  ⟨(Stored.diagram X z).1, (Stored.diagram X z).2⟩

def polynomialCandidatePointOnPath (I : Stored.Input) (z : Stored.Point) : Prop :=
  ∃ f ∈ (polynomialFormsCounted I).1.2, ∃ g ∈ (polynomialFormsCounted I).1.2,
    Stored.meet (polynomialFormsCounted I).1.1 f g = some z

def polynomialFormConstructionOnPath (I : Stored.Input) (q : ℚ) : Prop :=
  (∃ a ∈ Stored.grades I.1 ++ Stored.grades I.2,
    q = a.1 ∨ q = -a.1 ∨ q = a.2 ∨ q = -a.2 ∨ q = a.1 - -a.2) ∨
  (∃ p ∈ Stored.grades I.1 ++ Stored.grades I.2, ∃ flag : Bool,
    let f := Stored.branch p flag
    q = f.pCoeff ∨ q = f.qCoeff ∨ q = f.const) ∨
  (∃ a ∈ Stored.branches (Stored.grades I.1 ++ Stored.grades I.2),
    ∃ b ∈ Stored.branches (Stored.grades I.1 ++ Stored.grades I.2),
    ∃ flag : Bool,
      let d : ℚ := if flag then 2 else 1
      q = d ∨ q = a.pCoeff - b.pCoeff ∨ q = a.qCoeff - b.qCoeff ∨
        q = a.const - b.const ∨ q = d * (a.pCoeff - b.pCoeff) ∨
        q = d * (a.qCoeff - b.qCoeff) ∨ q = d * (a.const - b.const)) ∨
  (∃ a ∈ Stored.differences (Stored.branches (Stored.grades I.1 ++ Stored.grades I.2)),
    ∃ b ∈ Stored.differences (Stored.branches (Stored.grades I.1 ++ Stored.grades I.2)),
      q = a.pCoeff + b.pCoeff ∨ q = a.const + b.const ∨
        q = a.pCoeff + b.pCoeff - (a.const + b.const) ∨
        q = a.qCoeff + b.qCoeff)

private def polynomialGenRadiusList (X : Stored.Presentation) : List ℚ :=
  (List.finRange X.g).map fun j => max |X.gen j 0| |X.gen j 1|

private def polynomialRelRadiusList (X : Stored.Presentation) : List ℚ :=
  (List.finRange X.r).map fun i => max |X.rel i 0| |X.rel i 1|

def polynomialRadiusRationalOnPath (I : Stored.Input) (q : ℚ) : Prop :=
  (∃ X, (X = I.1 ∨ X = I.2) ∧
    (q = Stored.radius X ∨
      (∃ j : Fin X.g, q = |X.gen j 0| ∨ q = |X.gen j 1|) ∨
      (∃ i : Fin X.r, q = |X.rel i 0| ∨ q = |X.rel i 1|) ∨
      (∃ xs, (xs = polynomialGenRadiusList X ∨ xs = polynomialRelRadiusList X) ∧
        ∃ pre suffix, xs = pre ++ suffix ∧ q = suffix.foldr max 0))) ∨
  q = max (Stored.radius I.1) (Stored.radius I.2) ∨
  q = 1 + max (Stored.radius I.1) (Stored.radius I.2) ∨
  q = (polynomialBoundCounted I).1 ∨ q = -(polynomialBoundCounted I).1

def polynomialCutPairRationalOnPath (f g : Stored.Cut) (q : ℚ) : Prop :=
  q = f.pCoeff * g.qCoeff ∨ q = f.qCoeff * g.pCoeff ∨
  q = f.qCoeff * g.const ∨ q = g.qCoeff * f.const ∨
  q = g.pCoeff * f.const ∨ q = f.pCoeff * g.const ∨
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
  (∃ p ∈ D.finiteBars, q = p.1 ∨ q = p.2) ∨
  (∃ p ∈ E.finiteBars, q = p.1 ∨ q = p.2) ∨
  (∃ x ∈ D.essentialBirths, q = x) ∨ (∃ x ∈ E.essentialBirths, q = x) ∨
  (∃ i : Fin D.offDiagonalBars.length, ∃ j : Fin E.offDiagonalBars.length,
    q = (D.offDiagonalBars.get i).1 - (E.offDiagonalBars.get j).1 ∨
    q = -((D.offDiagonalBars.get i).1 - (E.offDiagonalBars.get j).1) ∨
    q = |(D.offDiagonalBars.get i).1 - (E.offDiagonalBars.get j).1| ∨
    q = (D.offDiagonalBars.get i).2 - (E.offDiagonalBars.get j).2 ∨
    q = -((D.offDiagonalBars.get i).2 - (E.offDiagonalBars.get j).2) ∨
    q = |(D.offDiagonalBars.get i).2 - (E.offDiagonalBars.get j).2| ∨
    q = max |(D.offDiagonalBars.get i).1 - (E.offDiagonalBars.get j).1|
      |(D.offDiagonalBars.get i).2 - (E.offDiagonalBars.get j).2| ∨
    q = (rationalFiniteCostTable D E).pairCost i j) ∨
  (∃ i : Fin D.offDiagonalBars.length,
    q = (D.offDiagonalBars.get i).2 - (D.offDiagonalBars.get i).1 ∨
    q = -((D.offDiagonalBars.get i).2 - (D.offDiagonalBars.get i).1) ∨
    q = |(D.offDiagonalBars.get i).2 - (D.offDiagonalBars.get i).1| ∨
    q = |(D.offDiagonalBars.get i).2 - (D.offDiagonalBars.get i).1| / 2 ∨
    q = (rationalFiniteCostTable D E).leftDeletionCost i) ∨
  (∃ j : Fin E.offDiagonalBars.length,
    q = (E.offDiagonalBars.get j).2 - (E.offDiagonalBars.get j).1 ∨
    q = -((E.offDiagonalBars.get j).2 - (E.offDiagonalBars.get j).1) ∨
    q = |(E.offDiagonalBars.get j).2 - (E.offDiagonalBars.get j).1| ∨
    q = |(E.offDiagonalBars.get j).2 - (E.offDiagonalBars.get j).1| / 2 ∨
    q = (rationalFiniteCostTable D E).rightDeletionCost j) ∨
  (∃ i : Fin D.essentialBirths.length, ∃ j : Fin E.essentialBirths.length,
    q = D.essentialBirths.get i - E.essentialBirths.get j ∨
    q = -(D.essentialBirths.get i - E.essentialBirths.get j) ∨
    q = |D.essentialBirths.get i - E.essentialBirths.get j| ∨
    q = rationalEssentialCost D E i j)

private def polynomialScoreRationalOnPath (D E : RationalDiagram) (z : Stored.Point)
    (q : ℚ) : Prop :=
  (∃ t : ℚ, (thresholdBottleneck D E).value = (t : WithTop ℚ) ∧
    q = t / max z.1 (1 - z.1)) ∨
  polynomialDiagramCostOnPath D E q ∨
  q = max z.1 (1 - z.1) ∨
  q = 1 - z.1 ∨
  (∃ t ∈ rationalThresholdList D E, q = t) ∨
  (∃ i : Fin D.offDiagonalBars.length, ∃ j : Fin E.offDiagonalBars.length,
    q = (rationalFiniteCostTable D E).pairCost i j / max z.1 (1 - z.1)) ∨
  (∃ i : Fin D.offDiagonalBars.length,
    q = (rationalFiniteCostTable D E).leftDeletionCost i / max z.1 (1 - z.1)) ∨
  (∃ j : Fin E.offDiagonalBars.length,
    q = (rationalFiniteCostTable D E).rightDeletionCost j / max z.1 (1 - z.1)) ∨
  (∃ i : Fin D.essentialBirths.length, ∃ j : Fin E.essentialBirths.length,
    q = rationalEssentialCost D E i j / max z.1 (1 - z.1)) ∨
  q = (thresholdBottleneck D E).finite.value ∨
  q = (thresholdBottleneck D E).essentialValue ∨
  q = max (thresholdBottleneck D E).finite.value
    (thresholdBottleneck D E).essentialValue ∨
  (∃ t : ℚ, (thresholdBottleneck D E).value = (t : WithTop ℚ) ∧ q = t) ∨
  q = 0

private def polynomialRunningComparisonRationalOnPath (I : Stored.Input) (q : ℚ) : Prop :=
  q = 0 ∨
  ∃ z, polynomialCandidatePointOnPath I z ∧ ∃ t : ℚ,
    (polynomialCandidateScoreCounted I z).1 = (t : WithTop ℚ) ∧ q = t

def polynomialRationalInverseOnPath (I : Stored.Input) (q : ℚ) : Prop :=
  q = (1 / 2 : ℚ) ∨ q = (2 : ℚ)⁻¹ ∨
  (∃ f ∈ polynomialRawForms I,
    q = (Stored.factor f.pCoeff f.qCoeff)⁻¹) ∨
  (∃ f ∈ polynomialRawForms I, ∃ g ∈ polynomialRawForms I,
    q = ((Stored.normalizeCut f).pCoeff * (Stored.normalizeCut g).qCoeff -
      (Stored.normalizeCut f).qCoeff * (Stored.normalizeCut g).pCoeff)⁻¹) ∨
  (∃ z, polynomialCandidatePointOnPath I z ∧ q = (max z.1 (1 - z.1))⁻¹)

def polynomialRationalOnPath (I : Stored.Input) (q : ℚ) : Prop :=
  polynomialFormConstructionOnPath I q ∨
  polynomialRadiusRationalOnPath I q ∨
  (∃ f ∈ polynomialRawForms I,
    q = f.pCoeff ∨ q = f.qCoeff ∨ q = f.const) ∨
  (∃ f ∈ polynomialRawForms I,
    q = (Stored.normalizeCut f).pCoeff ∨
      q = (Stored.normalizeCut f).qCoeff ∨ q = (Stored.normalizeCut f).const ∨
      q = Stored.factor f.pCoeff f.qCoeff) ∨
  (∃ z ∈ Stored.points I, q = z.1 ∨ q = z.2) ∨
  (∃ z, polynomialCandidatePointOnPath I z ∧ (q = z.1 ∨ q = z.2)) ∨
  (∃ f ∈ polynomialRawForms I, ∃ g ∈ polynomialRawForms I,
    polynomialCutPairRationalOnPath (Stored.normalizeCut f) (Stored.normalizeCut g) q) ∨
  (∃ z ∈ Stored.points I, ∃ a ∈ Stored.grades I.1 ++ Stored.grades I.2,
    polynomialChartRationalOnPath z a q) ∨
  (∃ z ∈ Stored.points I, q = max z.1 (1 - z.1)) ∨
  (∃ z ∈ Stored.points I,
    polynomialDiagramCostOnPath (polynomialStoredDiagram I.1 z)
      (polynomialStoredDiagram I.2 z) q) ∨
  (∃ z, polynomialCandidatePointOnPath I z ∧
    polynomialScoreRationalOnPath (polynomialStoredDiagram I.1 z)
      (polynomialStoredDiagram I.2 z) z q) ∨
  (∃ z, polynomialCandidatePointOnPath I z ∧
    ∃ a ∈ Stored.grades I.1 ++ Stored.grades I.2,
      polynomialChartRationalOnPath z a q) ∨
  polynomialRunningComparisonRationalOnPath I q ∨
  (∃ z ∈ Stored.points I, ∃ t : ℚ,
    (thresholdBottleneck (polynomialStoredDiagram I.1 z)
      (polynomialStoredDiagram I.2 z)).value = (t : WithTop ℚ) ∧
    q = t / max z.1 (1 - z.1)) ∨
  polynomialRationalInverseOnPath I q

def polynomialPathHeightBound (I : Stored.Input) (H : ℕ) : Prop :=
  ∀ q, polynomialRationalOnPath I q → rationalHeight q ≤ H ^ 1542

theorem polynomialRationalOnPath_covers_formConstruction (I : Stored.Input) (q : ℚ)
    (hq : polynomialFormConstructionOnPath I q) : polynomialRationalOnPath I q :=
  Or.inl hq

theorem polynomialPath_covers_radiusConstruction (I : Stored.Input) (q : ℚ)
    (hq : polynomialRadiusRationalOnPath I q) : polynomialRationalOnPath I q := by
  exact Or.inr (Or.inl hq)

theorem polynomialRationalOnPath_covers_normalizedCut (I : Stored.Input) (f : Stored.Cut)
    (hf : f ∈ polynomialRawForms I) :
    polynomialRationalOnPath I (Stored.normalizeCut f).pCoeff ∧
      polynomialRationalOnPath I (Stored.normalizeCut f).qCoeff ∧
      polynomialRationalOnPath I (Stored.normalizeCut f).const ∧
      polynomialRationalOnPath I (Stored.factor f.pCoeff f.qCoeff) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> right <;> right <;> right
  · exact Or.inl ⟨f, hf, Or.inl rfl⟩
  · exact Or.inl ⟨f, hf, Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨f, hf, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact Or.inl ⟨f, hf, Or.inr (Or.inr (Or.inr rfl))⟩

private theorem polynomial_height_mono (H : ℕ) (hH : 2 ≤ H) {a b : ℕ}
    (hab : a ≤ b) : H ^ a ≤ H ^ b :=
  pow_le_pow_right' (by omega) hab

private theorem polynomial_height_le_H_power (H : ℕ) (hH : 2 ≤ H) {q : ℚ}
    (hq : rationalHeight q ≤ H) : rationalHeight q ≤ H ^ 1542 := by
  calc
    rationalHeight q ≤ H := hq
    _ = H ^ 1 := by simp
    _ ≤ H ^ 1542 := polynomial_height_mono H hH (by omega)

private theorem polynomialBranch_height_le (H : ℕ) (hH : 2 ≤ H)
    (p : Stored.Point) (hp : rationalHeight p.1 ≤ H ∧ rationalHeight p.2 ≤ H)
    (flag : Bool) : rationalCutHeightBound (Stored.branch p flag) H 1 := by
  have hzero : rationalHeight (0 : ℚ) ≤ H := by
    rw [rationalHeight_zero]
    omega
  have hnegOne : rationalHeight (-1 : ℚ) ≤ H := by
    rw [rationalHeight_neg, rationalHeight_one]
    omega
  cases p with
  | mk a b =>
    cases flag <;>
      simp [Stored.branch, rationalCutHeightBound, hp.1, hp.2,
        hzero, hnegOne]

private theorem polynomialStoredBranch_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H)
    (f : Stored.Cut) (hf : f ∈ Stored.branches (Stored.grades I.1 ++ Stored.grades I.2)) :
    rationalCutHeightBound f H 1 := by
  have hraw : f ∈ (Stored.grades I.1 ++ Stored.grades I.2).flatMap fun p =>
      Stored.flags.map (Stored.branch p) := by
    simpa [Stored.branches] using hf
  obtain ⟨p, hp', hmap⟩ := List.mem_flatMap.mp hraw
  obtain ⟨flag, _, rfl⟩ := List.mem_map.mp hmap
  exact polynomialBranch_height_le H hH p (hI p hp') flag

private theorem polynomialPart_height_le (H e : ℕ) (hH : 2 ≤ H)
    (a b : Stored.Cut) (ha : rationalCutHeightBound a H e)
    (hb : rationalCutHeightBound b H e) (flag : Bool) :
    rationalCutHeightBound (Stored.part a b flag) H (2 * e + 2) := by
  rcases a with ⟨ap, aq, ac⟩
  rcases b with ⟨bp, bq, bc⟩
  have hd : rationalHeight (if flag then (2 : ℚ) else 1) ≤ H := by
    have hone : rationalHeight (1 : ℚ) ≤ H := by rw [rationalHeight_one]; omega
    have htwo : rationalHeight (2 : ℚ) ≤ H := by
      change max 2 1 ≤ H
      omega
    cases flag <;> simp_all
  have hdPow : rationalHeight (if flag then (2 : ℚ) else 1) ≤ H ^ 1 := by
    simpa [Nat.pow_one] using hd
  have hp := rationalHeight_sub_pow_le H e e hH ap bp ha.1 hb.1
  have hq := rationalHeight_sub_pow_le H e e hH aq bq ha.2.1 hb.2.1
  have hc := rationalHeight_sub_pow_le H e e hH ac bc ha.2.2 hb.2.2
  have hprodP := rationalHeight_mul_pow_le H 1 (e + e + 1)
    (if flag then (2 : ℚ) else 1) (ap - bp) hdPow hp
  have hprodQ := rationalHeight_mul_pow_le H 1 (e + e + 1)
    (if flag then (2 : ℚ) else 1) (aq - bq) hdPow hq
  have hprodC := rationalHeight_mul_pow_le H 1 (e + e + 1)
    (if flag then (2 : ℚ) else 1) (ac - bc) hdPow hc
  have hexp : 1 + (e + e + 1) = 2 * e + 2 := by omega
  unfold Stored.part
  dsimp only
  change rationalHeight ((if flag then (2 : ℚ) else 1) * (ap - bp)) ≤
      H ^ (2 * e + 2) ∧
    rationalHeight ((if flag then (2 : ℚ) else 1) * (aq - bq)) ≤
      H ^ (2 * e + 2) ∧
    rationalHeight ((if flag then (2 : ℚ) else 1) * (ac - bc)) ≤
      H ^ (2 * e + 2)
  simpa [hexp] using And.intro hprodP (And.intro hprodQ hprodC)

private theorem polynomialStoredDifference_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (f : Stored.Cut)
    (hf : f ∈ Stored.differences (Stored.branches (Stored.grades I.1 ++ Stored.grades I.2))) :
    rationalCutHeightBound f H 4 := by
  change f ∈ Stored.distinctForms _ at hf
  have hraw := ((Stored.distinctForms_spec _).2 f).mp hf
  obtain ⟨a, ha, hrest⟩ := List.mem_flatMap.mp hraw
  obtain ⟨b, hb, hmap⟩ := List.mem_flatMap.mp hrest
  obtain ⟨flag, _, rfl⟩ := List.mem_map.mp hmap
  exact polynomialPart_height_le H 1 hH a b
    (polynomialStoredBranch_height_le I H hH hI a ha)
    (polynomialStoredBranch_height_le I H hH hI b hb) flag

private theorem polynomialSumCut_height_le (H : ℕ) (hH : 2 ≤ H)
    (a b : Stored.Cut) (ha : rationalCutHeightBound a H 4)
    (hb : rationalCutHeightBound b H 4) :
    rationalCutHeightBound (Stored.sumCut a b) H 19 := by
  rcases a with ⟨ap, aq, ac⟩
  rcases b with ⟨bp, bq, bc⟩
  have hpAdd := rationalHeight_add_pow_le H 4 4 hH ap bp ha.1 hb.1
  have hcAdd := rationalHeight_add_pow_le H 4 4 hH ac bc ha.2.2 hb.2.2
  have hpSub := rationalHeight_sub_pow_le H 9 9 hH (ap + bp) (ac + bc) hpAdd hcAdd
  have hqAdd := rationalHeight_add_pow_le H 4 4 hH aq bq ha.2.1 hb.2.1
  have hexp : 9 + 9 + 1 = 19 := by omega
  have hsmall : 9 ≤ 19 := by omega
  have hqLift : rationalHeight (aq + bq) ≤ H ^ 19 :=
    hqAdd.trans (polynomial_height_mono H hH hsmall)
  have hcLift : rationalHeight (ac + bc) ≤ H ^ 19 :=
    hcAdd.trans (polynomial_height_mono H hH hsmall)
  change rationalHeight (ap + bp - (ac + bc)) ≤ H ^ 19 ∧
    rationalHeight (aq + bq) ≤ H ^ 19 ∧ rationalHeight (ac + bc) ≤ H ^ 19
  simpa [hexp] using And.intro hpSub (And.intro hqLift hcLift)

private theorem polynomialFormConstruction_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (q : ℚ)
    (hq : polynomialFormConstructionOnPath I q) : rationalHeight q ≤ H ^ 1542 := by
  rcases hq with ⟨a, ha, hq⟩ | ⟨p, hp, flag, hq⟩ |
      ⟨a, ha, b, hb, flag, hq⟩ | ⟨a, ha, b, hb, hq⟩
  · have hcoord := hI a ha
    have hone : rationalHeight (1 : ℚ) ≤ H ^ 1 := by
      rw [rationalHeight_one]
      simp only [Nat.pow_one]
      omega
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact polynomial_height_le_H_power H hH hcoord.1
    · rw [rationalHeight_neg]
      exact polynomial_height_le_H_power H hH hcoord.1
    · exact polynomial_height_le_H_power H hH hcoord.2
    · rw [rationalHeight_neg]
      exact polynomial_height_le_H_power H hH hcoord.2
    · have hneg : rationalHeight (-a.2) ≤ H ^ 1 := by
        rw [rationalHeight_neg]
        simpa [Nat.pow_one] using hcoord.2
      exact (rationalHeight_sub_pow_le H 1 1 hH a.1 (-a.2)
        (by simpa [Nat.pow_one] using hcoord.1) hneg).trans
          (polynomial_height_mono H hH (by omega))
  · have hbranch := polynomialBranch_height_le H hH p (hI p hp) flag
    rcases hq with rfl | rfl | rfl
    · exact hbranch.1.trans (polynomial_height_mono H hH (by omega))
    · exact hbranch.2.1.trans (polynomial_height_mono H hH (by omega))
    · exact hbranch.2.2.trans (polynomial_height_mono H hH (by omega))
  · have haCut := polynomialStoredBranch_height_le I H hH hI a ha
    have hbCut := polynomialStoredBranch_height_le I H hH hI b hb
    have hpart := polynomialPart_height_le H 1 hH a b haCut hbCut flag
    have hd : rationalHeight (if flag then (2 : ℚ) else 1) ≤ H ^ 1 := by
      have hone : rationalHeight (1 : ℚ) ≤ H := by rw [rationalHeight_one]; omega
      have htwo : rationalHeight (2 : ℚ) ≤ H := by change max 2 1 ≤ H; omega
      cases flag with
      | false => simpa [Nat.pow_one] using hone
      | true => simpa [Nat.pow_one] using htwo
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd.trans (polynomial_height_mono H hH (by omega))
    · exact (rationalHeight_sub_pow_le H 1 1 hH a.pCoeff b.pCoeff
        haCut.1 hbCut.1).trans (polynomial_height_mono H hH (by omega))
    · exact (rationalHeight_sub_pow_le H 1 1 hH a.qCoeff b.qCoeff
        haCut.2.1 hbCut.2.1).trans (polynomial_height_mono H hH (by omega))
    · exact (rationalHeight_sub_pow_le H 1 1 hH a.const b.const
        haCut.2.2 hbCut.2.2).trans (polynomial_height_mono H hH (by omega))
    · exact hpart.1.trans (polynomial_height_mono H hH (by omega))
    · exact hpart.2.1.trans (polynomial_height_mono H hH (by omega))
    · exact hpart.2.2.trans (polynomial_height_mono H hH (by omega))
  · have haCut := polynomialStoredDifference_height_le I H hH hI a ha
    have hbCut := polynomialStoredDifference_height_le I H hH hI b hb
    have hpAdd := rationalHeight_add_pow_le H 4 4 hH a.pCoeff b.pCoeff haCut.1 hbCut.1
    have hcAdd := rationalHeight_add_pow_le H 4 4 hH a.const b.const haCut.2.2 hbCut.2.2
    have hsum := polynomialSumCut_height_le H hH a b haCut hbCut
    rcases hq with rfl | rfl | rfl | rfl
    · exact hpAdd.trans (polynomial_height_mono H hH (by omega))
    · exact hcAdd.trans (polynomial_height_mono H hH (by omega))
    · exact hsum.1.trans (polynomial_height_mono H hH (by omega))
    · exact hsum.2.1.trans (polynomial_height_mono H hH (by omega))

private theorem polynomialGenRadiusEntry_height_le (I : Stored.Input) (H : ℕ)
    (_hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (X : Stored.Presentation)
    (hX : X = I.1 ∨ X = I.2) (j : Fin X.g) :
    rationalHeight (max |X.gen j 0| |X.gen j 1|) ≤ H := by
  have hgrade : rationalHeight (X.gen j 0) ≤ H ∧ rationalHeight (X.gen j 1) ≤ H := by
    have hmemX : (X.gen j 0, X.gen j 1) ∈ Stored.grades X := by
      unfold Stored.grades
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, by simp, rfl⟩))
    rcases hX with rfl | rfl
    · exact hI _ (List.mem_append.mpr (Or.inl hmemX))
    · exact hI _ (List.mem_append.mpr (Or.inr hmemX))
  calc
    rationalHeight (max |X.gen j 0| |X.gen j 1|) ≤
        max (rationalHeight |X.gen j 0|) (rationalHeight |X.gen j 1|) :=
      rationalHeight_max_le _ _
    _ = max (rationalHeight (X.gen j 0)) (rationalHeight (X.gen j 1)) := by
      rw [rationalHeight_abs, rationalHeight_abs]
    _ ≤ H := Nat.max_le.mpr hgrade

private theorem polynomialRelRadiusEntry_height_le (I : Stored.Input) (H : ℕ)
    (hI : storedGradeHeightBound I H) (X : Stored.Presentation)
    (hX : X = I.1 ∨ X = I.2) (i : Fin X.r) :
    rationalHeight (max |X.rel i 0| |X.rel i 1|) ≤ H := by
  have hgrade : rationalHeight (X.rel i 0) ≤ H ∧ rationalHeight (X.rel i 1) ≤ H := by
    have hmemX : (X.rel i 0, X.rel i 1) ∈ Stored.grades X := by
      unfold Stored.grades
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, by simp, rfl⟩))
    rcases hX with rfl | rfl
    · exact hI _ (List.mem_append.mpr (Or.inl hmemX))
    · exact hI _ (List.mem_append.mpr (Or.inr hmemX))
  calc
    rationalHeight (max |X.rel i 0| |X.rel i 1|) ≤
        max (rationalHeight |X.rel i 0|) (rationalHeight |X.rel i 1|) :=
      rationalHeight_max_le _ _
    _ = max (rationalHeight (X.rel i 0)) (rationalHeight (X.rel i 1)) := by
      rw [rationalHeight_abs, rationalHeight_abs]
    _ ≤ H := Nat.max_le.mpr hgrade

private theorem polynomialFoldMax_height_le (H : ℕ) (hH : 2 ≤ H)
    (xs : List ℚ) (hxs : ∀ x ∈ xs, rationalHeight x ≤ H) :
    rationalHeight (xs.foldr max 0) ≤ H := by
  induction xs with
  | nil =>
      simpa [rationalHeight_zero] using (show 1 ≤ H from by omega)
  | cons x xs ih =>
      have hx := hxs x (by simp)
      have htail : rationalHeight (xs.foldr max 0) ≤ H := by
        apply ih
        intro y hy
        exact hxs y (by simp [hy])
      calc
        rationalHeight (max x (xs.foldr max 0)) ≤
            max (rationalHeight x) (rationalHeight (xs.foldr max 0)) :=
          rationalHeight_max_le _ _
        _ ≤ H := Nat.max_le.mpr ⟨hx, htail⟩

private theorem polynomialRadiusFoldList_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (X : Stored.Presentation)
    (hX : X = I.1 ∨ X = I.2) (xs : List ℚ)
    (hxs : xs = polynomialGenRadiusList X ∨ xs = polynomialRelRadiusList X) :
    ∀ x ∈ xs, rationalHeight x ≤ H := by
  intro x hx
  rcases hxs with hgen | hrel
  · rw [hgen] at hx
    change x ∈ (List.finRange X.g).map (fun j => max |X.gen j 0| |X.gen j 1|) at hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact polynomialGenRadiusEntry_height_le I H hH hI X hX j
  · rw [hrel] at hx
    change x ∈ (List.finRange X.r).map (fun i => max |X.rel i 0| |X.rel i 1|) at hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact polynomialRelRadiusEntry_height_le I H hI X hX i

private theorem polynomialPresentationRadius_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (X : Stored.Presentation)
    (hX : X = I.1 ∨ X = I.2) : rationalHeight (Stored.radius X) ≤ H := by
  have hgen : ∀ x ∈ polynomialGenRadiusList X, rationalHeight x ≤ H := by
    intro x hx
    exact polynomialRadiusFoldList_height_le I H hH hI X hX _ (Or.inl rfl) x hx
  have hrel : ∀ x ∈ polynomialRelRadiusList X, rationalHeight x ≤ H := by
    intro x hx
    exact polynomialRadiusFoldList_height_le I H hH hI X hX _ (Or.inr rfl) x hx
  unfold Stored.radius
  exact (rationalHeight_max_le _ _).trans
    (Nat.max_le.mpr ⟨polynomialFoldMax_height_le H hH _ hgen,
      polynomialFoldMax_height_le H hH _ hrel⟩)

private theorem polynomialPresentationRadiusPath_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (X : Stored.Presentation)
    (hX : X = I.1 ∨ X = I.2) (q : ℚ)
    (hq : q = Stored.radius X ∨
      (∃ j : Fin X.g, q = |X.gen j 0| ∨ q = |X.gen j 1|) ∨
      (∃ i : Fin X.r, q = |X.rel i 0| ∨ q = |X.rel i 1|) ∨
      (∃ xs, (xs = polynomialGenRadiusList X ∨ xs = polynomialRelRadiusList X) ∧
        ∃ pre suffix, xs = pre ++ suffix ∧ q = suffix.foldr max 0)) :
    rationalHeight q ≤ H ^ 1542 := by
  rcases hq with hradius | hgen | hrel | hfold
  · subst q
    exact polynomial_height_le_H_power H hH
      (polynomialPresentationRadius_height_le I H hH hI X hX)
  · rcases hgen with ⟨j, hq | hq⟩
    · subst q
      rcases polynomialGenRadiusEntry_height_le I H hH hI X hX j with hleft
      have hgrade : rationalHeight (X.gen j 0) ≤ H := by
        have hmemX : (X.gen j 0, X.gen j 1) ∈ Stored.grades X := by
          unfold Stored.grades
          exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, by simp, rfl⟩))
        rcases hX with rfl | rfl
        · exact (hI _ (List.mem_append.mpr (Or.inl hmemX))).1
        · exact (hI _ (List.mem_append.mpr (Or.inr hmemX))).1
      rw [rationalHeight_abs]
      exact polynomial_height_le_H_power H hH hgrade
    · subst q
      have hgrade : rationalHeight (X.gen j 1) ≤ H := by
        have hmemX : (X.gen j 0, X.gen j 1) ∈ Stored.grades X := by
          unfold Stored.grades
          exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, by simp, rfl⟩))
        rcases hX with rfl | rfl
        · exact (hI _ (List.mem_append.mpr (Or.inl hmemX))).2
        · exact (hI _ (List.mem_append.mpr (Or.inr hmemX))).2
      rw [rationalHeight_abs]
      exact polynomial_height_le_H_power H hH hgrade
  · rcases hrel with ⟨i, hq | hq⟩
    · subst q
      have hgrade : rationalHeight (X.rel i 0) ≤ H := by
        have hmemX : (X.rel i 0, X.rel i 1) ∈ Stored.grades X := by
          unfold Stored.grades
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, by simp, rfl⟩))
        rcases hX with rfl | rfl
        · exact (hI _ (List.mem_append.mpr (Or.inl hmemX))).1
        · exact (hI _ (List.mem_append.mpr (Or.inr hmemX))).1
      rw [rationalHeight_abs]
      exact polynomial_height_le_H_power H hH hgrade
    · subst q
      have hgrade : rationalHeight (X.rel i 1) ≤ H := by
        have hmemX : (X.rel i 0, X.rel i 1) ∈ Stored.grades X := by
          unfold Stored.grades
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, by simp, rfl⟩))
        rcases hX with rfl | rfl
        · exact (hI _ (List.mem_append.mpr (Or.inl hmemX))).2
        · exact (hI _ (List.mem_append.mpr (Or.inr hmemX))).2
      rw [rationalHeight_abs]
      exact polynomial_height_le_H_power H hH hgrade
  · rcases hfold with ⟨xs, hxs, pre, suffix, happend, hq⟩
    subst q
    have hxs' := polynomialRadiusFoldList_height_le I H hH hI X hX xs hxs
    have hsuffix : ∀ x ∈ suffix, rationalHeight x ≤ H := by
      intro x hx
      exact hxs' x (by rw [happend]; exact List.mem_append.mpr (Or.inr hx))
    exact polynomial_height_le_H_power H hH
      (polynomialFoldMax_height_le H hH suffix hsuffix)

private theorem polynomialRadius_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (q : ℚ)
    (hq : polynomialRadiusRationalOnPath I q) : rationalHeight q ≤ H ^ 1542 := by
  rcases hq with hpresentation | hq | hq | hq | hq
  · rcases hpresentation with ⟨X, hX, hinner⟩
    rcases hX with rfl | rfl
    · exact polynomialPresentationRadiusPath_height_le I H hH hI I.1 (Or.inl rfl) q hinner
    · exact polynomialPresentationRadiusPath_height_le I H hH hI I.2 (Or.inr rfl) q hinner
  · have hleft := polynomialPresentationRadius_height_le I H hH hI I.1 (Or.inl rfl)
    have hright := polynomialPresentationRadius_height_le I H hH hI I.2 (Or.inr rfl)
    subst q
    exact (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨
      polynomial_height_le_H_power H hH hleft,
      polynomial_height_le_H_power H hH hright⟩)
  · subst q
    exact (storedBoxBound_height_le I H hH hI).trans
      (polynomial_height_mono H hH (show 3 ≤ 1542 by omega))
  · have hbound : (polynomialBoundCounted I).1 =
        1 + max (Stored.radius I.1) (Stored.radius I.2) := by
      calc
        (polynomialBoundCounted I).1 = (polynomialFormsCounted I).1.1 := rfl
        _ = 1 + max (Stored.radius I.1) (Stored.radius I.2) :=
          polynomialFormsCounted_bound_eq I
    rw [hq, hbound]
    exact (storedBoxBound_height_le I H hH hI).trans
      (polynomial_height_mono H hH (show 3 ≤ 1542 by omega))
  · have hbound : (polynomialBoundCounted I).1 =
        1 + max (Stored.radius I.1) (Stored.radius I.2) := by
      calc
        (polynomialBoundCounted I).1 = (polynomialFormsCounted I).1.1 := rfl
        _ = 1 + max (Stored.radius I.1) (Stored.radius I.2) :=
          polynomialFormsCounted_bound_eq I
    rw [hq, hbound, rationalHeight_neg]
    exact (storedBoxBound_height_le I H hH hI).trans
      (polynomial_height_mono H hH (show 3 ≤ 1542 by omega))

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
  have hprod₁ : rationalHeight (f.pCoeff * g.qCoeff) ≤ H ^ 76 :=
    rationalHeight_mul_pow_le H 38 38 _ _ hf.1 hg.2.1
  have hprod₂ : rationalHeight (f.qCoeff * g.pCoeff) ≤ H ^ 76 :=
    rationalHeight_mul_pow_le H 38 38 _ _ hf.2.1 hg.1
  have hprod₃ : rationalHeight (f.qCoeff * g.const) ≤ H ^ 76 :=
    rationalHeight_mul_pow_le H 38 38 _ _ hf.2.1 hg.2.2
  have hprod₄ : rationalHeight (g.qCoeff * f.const) ≤ H ^ 76 :=
    rationalHeight_mul_pow_le H 38 38 _ _ hg.2.1 hf.2.2
  have hprod₅ : rationalHeight (g.pCoeff * f.const) ≤ H ^ 76 :=
    rationalHeight_mul_pow_le H 38 38 _ _ hg.1 hf.2.2
  have hprod₆ : rationalHeight (f.pCoeff * g.const) ≤ H ^ 76 :=
    rationalHeight_mul_pow_le H 38 38 _ _ hf.1 hg.2.2
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hprod₁.trans (polynomial_height_mono H hH (by omega))
  · exact hprod₂.trans (polynomial_height_mono H hH (by omega))
  · exact hprod₃.trans (polynomial_height_mono H hH (by omega))
  · exact hprod₄.trans (polynomial_height_mono H hH (by omega))
  · exact hprod₅.trans (polynomial_height_mono H hH (by omega))
  · exact hprod₆.trans (polynomial_height_mono H hH (by omega))
  · exact hdet.trans (polynomial_height_mono H hH (by omega))
  · exact hnum₁.trans (polynomial_height_mono H hH (by omega))
  · exact hnum₂.trans (polynomial_height_mono H hH (by omega))
  · exact (rationalHeight_div_pow_le H 153 153 _ _ hnum₁ hdet).trans
      (polynomial_height_mono H hH (by omega))
  · exact (rationalHeight_div_pow_le H 153 153 _ _ hnum₂ hdet).trans
      (polynomial_height_mono H hH (by omega))

private theorem polynomialChart_height_le (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) (z a : Stored.Point)
    (hz : rationalPointHeightBound z H 306)
    (ha : a ∈ Stored.grades I.1 ++ Stored.grades I.2) (q : ℚ)
    (hq : polynomialChartRationalOnPath z a q) : rationalHeight q ≤ H ^ 1542 := by
  have hone : rationalHeight (1 : ℚ) ≤ H ^ 1 := by
    rw [rationalHeight_one]
    simp only [Nat.pow_one]
    omega
  have hbase : rationalHeight (1 - z.1) ≤ H ^ 308 :=
    rationalHeight_sub_pow_le H 1 306 hH 1 z.1 hone hz.1
  have hfirst : rationalHeight (z.1 * a.1) ≤ H ^ 307 :=
    rationalHeight_mul_pow_le H 306 1 _ _ hz.1
      (by simpa [Nat.pow_one] using (hI a ha).1)
  have hprod : rationalHeight ((1 - z.1) * a.2) ≤ H ^ 309 :=
    rationalHeight_mul_pow_le H 308 1 _ _ hbase
      (by simpa [Nat.pow_one] using (hI a ha).2)
  have hdiff : rationalHeight ((1 - z.1) * a.2 - z.2) ≤ H ^ 616 :=
    rationalHeight_sub_pow_le H 309 306 hH _ _ hprod hz.2
  have hmax : rationalHeight (max (z.1 * a.1) ((1 - z.1) * a.2 - z.2)) ≤ H ^ 616 :=
    storedChartHeight_height_le I H hH hI z hz a ha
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
  rcases hq with hbarD | hbarE | hessD | hessE |
      ⟨i, j, hq⟩ | ⟨i, hq⟩ | ⟨j, hq⟩ | ⟨i, j, hq⟩
  · rcases hbarD with ⟨p, hp, rfl | rfl⟩
    · exact (hD.1 p hp).1.trans (polynomial_height_mono H hH (by omega))
    · exact (hD.1 p hp).2.trans (polynomial_height_mono H hH (by omega))
  · rcases hbarE with ⟨p, hp, rfl | rfl⟩
    · exact (hE.1 p hp).1.trans (polynomial_height_mono H hH (by omega))
    · exact (hE.1 p hp).2.trans (polynomial_height_mono H hH (by omega))
  · rcases hessD with ⟨x, hx, hq⟩
    rw [hq]
    exact (hD.2 x hx).trans (polynomial_height_mono H hH (by omega))
  · rcases hessE with ⟨x, hx, hq⟩
    rw [hq]
    exact (hE.2 x hx).trans (polynomial_height_mono H hH (by omega))
  · have hDmem : D.offDiagonalBars.get i ∈ D.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ i)).1
    have hEmem : E.offDiagonalBars.get j ∈ E.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ j)).1
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
    · have h := rationalHeight_sub_pow_le H 616 616 hH _ _
        (hD.1 _ hDmem).1 (hE.1 _ hEmem).1
      rw [hq]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · have h := rationalHeight_sub_pow_le H 616 616 hH _ _
        (hD.1 _ hDmem).1 (hE.1 _ hEmem).1
      rw [hq, rationalHeight_neg]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · rw [hq, rationalHeight_abs]
      exact (rationalHeight_sub_pow_le H 616 616 hH _ _
        (hD.1 _ hDmem).1 (hE.1 _ hEmem).1).trans
          (polynomial_height_mono H hH (by omega))
    · have h := rationalHeight_sub_pow_le H 616 616 hH _ _
        (hD.1 _ hDmem).2 (hE.1 _ hEmem).2
      rw [hq]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · have h := rationalHeight_sub_pow_le H 616 616 hH _ _
        (hD.1 _ hDmem).2 (hE.1 _ hEmem).2
      rw [hq, rationalHeight_neg]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · rw [hq, rationalHeight_abs]
      exact (rationalHeight_sub_pow_le H 616 616 hH _ _
        (hD.1 _ hDmem).2 (hE.1 _ hEmem).2).trans
          (polynomial_height_mono H hH (by omega))
    · have hb := polynomialAbsDifference_height_le H hH _ _
        (hD.1 _ hDmem).1 (hE.1 _ hEmem).1
      have hd := polynomialAbsDifference_height_le H hH _ _
        (hD.1 _ hDmem).2 (hE.1 _ hEmem).2
      rw [hq]
      exact (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨
        hb.trans (polynomial_height_mono H hH (by omega)),
        hd.trans (polynomial_height_mono H hH (by omega))⟩)
    · rw [hq]
      exact hcosts.1 i j |>.trans (polynomial_height_mono H hH (by omega))
  · have hDmem : D.offDiagonalBars.get i ∈ D.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ i)).1
    rcases hq with hq | hq | hq | hq | hq
    · have h := rationalHeight_sub_pow_le H 616 616 hH _ _
        (hD.1 _ hDmem).2 (hD.1 _ hDmem).1
      rw [hq]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · have h := rationalHeight_sub_pow_le H 616 616 hH _ _
        (hD.1 _ hDmem).2 (hD.1 _ hDmem).1
      rw [hq, rationalHeight_neg]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · rw [hq, rationalHeight_abs]
      exact (rationalHeight_sub_pow_le H 616 616 hH _ _
        (hD.1 _ hDmem).2 (hD.1 _ hDmem).1).trans
          (polynomial_height_mono H hH (by omega))
    · rw [hq]
      exact hcosts.2.1 i |>.trans (polynomial_height_mono H hH (by omega))
    · rw [hq]
      exact hcosts.2.1 i |>.trans (polynomial_height_mono H hH (by omega))
  · have hEmem : E.offDiagonalBars.get j ∈ E.finiteBars :=
      (List.mem_filter.mp (List.get_mem _ j)).1
    rcases hq with hq | hq | hq | hq | hq
    · have h := rationalHeight_sub_pow_le H 616 616 hH _ _
        (hE.1 _ hEmem).2 (hE.1 _ hEmem).1
      rw [hq]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · have h := rationalHeight_sub_pow_le H 616 616 hH _ _
        (hE.1 _ hEmem).2 (hE.1 _ hEmem).1
      rw [hq, rationalHeight_neg]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · rw [hq, rationalHeight_abs]
      exact (rationalHeight_sub_pow_le H 616 616 hH _ _
        (hE.1 _ hEmem).2 (hE.1 _ hEmem).1).trans
          (polynomial_height_mono H hH (by omega))
    · rw [hq]
      exact hcosts.2.2.1 j |>.trans (polynomial_height_mono H hH (by omega))
    · rw [hq]
      exact hcosts.2.2.1 j |>.trans (polynomial_height_mono H hH (by omega))
  · rcases hq with hq | hq | hq | hq
    · have h := rationalHeight_sub_pow_le H 616 616 hH
        (D.essentialBirths.get i) (E.essentialBirths.get j)
        (hD.2 _ (List.get_mem _ i)) (hE.2 _ (List.get_mem _ j))
      rw [hq]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · have h := rationalHeight_sub_pow_le H 616 616 hH
        (D.essentialBirths.get i) (E.essentialBirths.get j)
        (hD.2 _ (List.get_mem _ i)) (hE.2 _ (List.get_mem _ j))
      rw [hq, rationalHeight_neg]
      exact h.trans (polynomial_height_mono H hH (by omega))
    · rw [hq, rationalHeight_abs]
      exact (rationalHeight_sub_pow_le H 616 616 hH
        (D.essentialBirths.get i) (E.essentialBirths.get j)
        (hD.2 _ (List.get_mem _ i)) (hE.2 _ (List.get_mem _ j))).trans
          (polynomial_height_mono H hH (by omega))
    · rw [hq]
      exact hcosts.2.2.2 i j |>.trans (polynomial_height_mono H hH (by omega))

private theorem polynomialCandidatePoint_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (z : Stored.Point)
    (hz : polynomialCandidatePointOnPath I z) : rationalPointHeightBound z H 306 := by
  rcases hz with ⟨f, hf, g, hg, hmeet⟩
  have hbound := polynomialFormsCounted_bound_eq I
  have hforms := polynomialFormsCounted_forms_eq I
  rw [hbound] at hmeet
  rw [hforms] at hf hg
  obtain ⟨fraw, hfraw, rfl⟩ := List.mem_map.mp hf
  obtain ⟨graw, hgraw, rfl⟩ := List.mem_map.mp hg
  have hfAt := (polynomialRawForms_mem_formsAt I fraw).mp hfraw
  have hgAt := (polynomialRawForms_mem_formsAt I graw).mp hgraw
  exact storedMeet_height_le H hH _ (Stored.normalizeCut fraw) (Stored.normalizeCut graw)
    (storedNormalizeCut_height_le I H hH hI fraw hfAt)
    (storedNormalizeCut_height_le I H hH hI graw hgAt) hmeet

private def polynomialScoredDiagram (X : Stored.Presentation) (z : Stored.Point) :
    RationalDiagram :=
  let output := countedBarcodeOutput (storeRectColumns X.coeff)
    (fun j => max (z.1 * X.gen j 0) ((1 - z.1) * X.gen j 1 - z.2))
    (fun i => max (z.1 * X.rel i 0) ((1 - z.1) * X.rel i 1 - z.2))
  ⟨output.1.1, output.1.2⟩

private theorem polynomialScoredDiagram_eq (X : Stored.Presentation) (z : Stored.Point) :
    polynomialScoredDiagram X z = polynomialStoredDiagram X z := by
  apply congrArg (fun D : Stored.Bars => (⟨D.1, D.2⟩ : RationalDiagram))
  rw [TDA.Persistence.Reduction.Counted.PresentationBarcode.countedBarcodeOutput_eq_stored]
  simp [Stored.diagram, Vector.getElem_ofFn]

private theorem polynomialCandidateScore_value_eq_stored (I : Stored.Input) (z : Stored.Point) :
    (polynomialCandidateScoreCounted I z).1 =
      (thresholdBottleneck (polynomialStoredDiagram I.1 z)
        (polynomialStoredDiagram I.2 z)).value.map (fun q => q / max z.1 (1 - z.1)) := by
  change (polynomialThresholdBottleneckCounted (polynomialScoredDiagram I.1 z)
      (polynomialScoredDiagram I.2 z)).1.value.map
        (fun q => q / max z.1 (1 - z.1)) = _
  rw [polynomialScoredDiagram_eq, polynomialScoredDiagram_eq,
    polynomialThresholdBottleneck_value_eq]

private theorem polynomialCandidateScore_path (I : Stored.Input) (z : Stored.Point)
    (t : ℚ) (hscore : (polynomialCandidateScoreCounted I z).1 = (t : WithTop ℚ)) :
    polynomialScoreRationalOnPath (polynomialStoredDiagram I.1 z)
      (polynomialStoredDiagram I.2 z) z t := by
  have hmapped := polynomialCandidateScore_value_eq_stored I z
  rw [hmapped] at hscore
  cases hvalue : (thresholdBottleneck (polynomialStoredDiagram I.1 z)
      (polynomialStoredDiagram I.2 z)).value using WithTop.recTopCoe with
  | top =>
      have hfalse : False := by simp [hvalue] at hscore
      exact hfalse.elim
  | coe s =>
      have hmappedScore :
          ((s / max z.1 (1 - z.1) : ℚ) : WithTop ℚ) = (t : WithTop ℚ) := by
        simpa [hvalue] using hscore
      have ht : t = s / max z.1 (1 - z.1) :=
        (WithTop.coe_injective hmappedScore).symm
      exact Or.inl ⟨s, hvalue, ht⟩

private theorem polynomial_mem_le_foldr_max (xs : List ℚ) (x : ℚ) (hx : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact le_max_left _ _
    · exact (ih hy).trans (le_max_right _ _)

private theorem polynomial_foldr_max_nonneg (xs : List ℚ) : 0 ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact le_trans ih (le_max_right _ _)

private theorem polynomial_foldr_max_le (xs : List ℚ) (M : ℚ)
    (hM : 0 ≤ M) (hxs : ∀ x ∈ xs, x ≤ M) : xs.foldr max 0 ≤ M := by
  induction xs with
  | nil => simpa using hM
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have htail : ∀ y ∈ xs, y ≤ M := by
      intro y hy
      exact hxs y (by simp [hy])
    exact max_le hx (ih htail)

private theorem polynomial_foldr_max_height_le (H c : ℕ) (hH : 2 ≤ H)
    (xs : List ℚ) (hxs : ∀ x ∈ xs, rationalHeight x ≤ H ^ c) :
    rationalHeight (xs.foldr max 0) ≤ H ^ c := by
  induction xs with
  | nil =>
      change rationalHeight (0 : ℚ) ≤ H ^ c
      rw [rationalHeight_zero]
      exact Nat.one_le_pow c H (by omega)
  | cons x xs ih =>
      have hx := hxs x (by simp)
      have htail : rationalHeight (xs.foldr max 0) ≤ H ^ c := by
        apply ih
        intro y hy
        exact hxs y (by simp [hy])
      exact (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨hx, htail⟩)

private theorem polynomialFiniteMaximum_height_le (D E : RationalDiagram) (H : ℕ)
    (hH : 2 ≤ H) (hD : rationalDiagramHeightBound D H 616)
    (hE : rationalDiagramHeightBound E H 616) :
    rationalHeight (thresholdBottleneck D E).finite.value ≤ H ^ 1234 := by
  let C := rationalFiniteCostTable D E
  have hleast : C.leastFeasibleThreshold = some (treeGrowth C).value :=
    treeGrowth_value_eq_leastFeasibleThreshold C
  have hmem := C.leastFeasibleThreshold_spec hleast |>.1
  have hmemList : (treeGrowth C).value ∈ rationalThresholdList D E := by
    unfold rationalThresholdList
    rw [List.mem_insertionSort]
    exact List.mem_append.mpr (Or.inl (by simpa [C] using hmem))
  have hheight := rationalThresholdList_height_le D E H hH hD hE _ hmemList
  change rationalHeight (treeGrowth C).value ≤ H ^ 1234 at hheight
  simpa [C, thresholdBottleneck, thresholdBottleneckCounted, treeGrowth] using hheight

private theorem polynomialEssentialMaximum_height_le (D E : RationalDiagram) (H : ℕ)
    (hH : 2 ≤ H) (hD : rationalDiagramHeightBound D H 616)
    (hE : rationalDiagramHeightBound E H 616) :
    rationalHeight (thresholdBottleneck D E).essentialValue ≤ H ^ 1234 := by
  let value := (rationalEssentialBottleneckCounted D E).1
  change rationalHeight value ≤ H ^ 1234
  by_cases hlen : D.essentialBirths.length = E.essentialBirths.length
  · obtain ⟨e, he⟩ := (rationalEssentialBottleneck_spec D E hlen).1
    let costs := (List.finRange D.essentialBirths.length).map fun i =>
      rationalEssentialCost D E i (e i)
    have hcostHeight : ∀ x ∈ costs, rationalHeight x ≤ H ^ 1234 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact (rationalThresholdCosts_height_le D E H hH hD hE).2.2.2 i (e i)
    have hvalueNonneg : 0 ≤ value := rationalEssentialBottleneck_nonneg D E
    have hvalueLe : value ≤ costs.foldr max 0 := by
      exact (rationalEssentialBottleneck_spec D E hlen).2 _
        (polynomial_foldr_max_nonneg costs) ⟨e, fun i =>
          polynomial_mem_le_foldr_max costs
            (rationalEssentialCost D E i (e i)) (List.mem_map.mpr ⟨i, by simp, rfl⟩)⟩
    have hfoldLe : costs.foldr max 0 ≤ value :=
      polynomial_foldr_max_le costs value hvalueNonneg (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact he i)
    have hEq : value = costs.foldr max 0 := le_antisymm hvalueLe hfoldLe
    have hheight : rationalHeight (costs.foldr max 0) ≤ H ^ 1234 :=
      polynomial_foldr_max_height_le H 1234 hH costs hcostHeight
    simpa [value, thresholdBottleneck, thresholdBottleneckCounted, hlen, hEq] using hheight
  · have hvalue : value = 0 := by
      simp [value, rationalEssentialBottleneckCounted, hlen]
    rw [hvalue]
    rw [rationalHeight_zero]
    exact Nat.one_le_pow 1234 H (by omega)

private theorem polynomialScoreRational_height_le (D E : RationalDiagram) (z : Stored.Point)
    (H : ℕ) (hH : 2 ≤ H) (hD : rationalDiagramHeightBound D H 616)
    (hE : rationalDiagramHeightBound E H 616)
    (hz : rationalPointHeightBound z H 306) (q : ℚ)
    (hq : polynomialScoreRationalOnPath D E z q) : rationalHeight q ≤ H ^ 1542 := by
  have hcosts := rationalThresholdCosts_height_le D E H hH hD hE
  have hnormalized := rationalThresholdNormalizedCosts_height_le D E H hH hD hE z hz.1
  have hfinite := polynomialFiniteMaximum_height_le D E H hH hD hE
  have hessential := polynomialEssentialMaximum_height_le D E H hH hD hE
  rcases hq with hselectedNorm | hcost | rfl | hbase | hthreshold | hpairNorm | hleftNorm |
      hrightNorm | hessentialNorm | rfl | rfl | rfl | hselected | rfl
  · rcases hselectedNorm with ⟨t, hvalue, hq⟩
    have hleast : leastFeasibleThreshold D E = (t : WithTop ℚ) := by
      calc
        leastFeasibleThreshold D E = RationalBottleneck.exactBottleneck D E :=
          leastFeasibleThreshold_eq_exactBottleneck D E
        _ = (thresholdBottleneck D E).value :=
          (thresholdBottleneck_value_eq_exactBottleneck D E).symm
        _ = (t : WithTop ℚ) := hvalue
    rw [hq]
    exact rationalThresholdNormalizedValue_height_le D E H hH hD hE z hz.1 hleast
  · exact polynomialDiagramCost_height_le D E H hH hD hE q hcost
  · exact polynomialNormalizationDenominator_height_le H hH z hz |>.trans
      (polynomial_height_mono H hH (by omega))
  · rw [hbase]
    have hone : rationalHeight (1 : ℚ) ≤ H ^ 1 := by
      rw [rationalHeight_one]
      simp only [Nat.pow_one]
      omega
    exact (rationalHeight_sub_pow_le H 1 306 hH 1 z.1 hone hz.1).trans
      (polynomial_height_mono H hH (by omega))
  · rcases hthreshold with ⟨t, ht, hq⟩
    rw [hq]
    exact (rationalThresholdList_height_le D E H hH hD hE t ht).trans
      (polynomial_height_mono H hH (by omega))
  · rcases hpairNorm with ⟨i, j, rfl⟩
    exact hnormalized.1 i j
  · rcases hleftNorm with ⟨i, rfl⟩
    exact hnormalized.2.1 i
  · rcases hrightNorm with ⟨j, rfl⟩
    exact hnormalized.2.2.1 j
  · rcases hessentialNorm with ⟨i, j, rfl⟩
    exact hnormalized.2.2.2 i j
  · exact hfinite.trans (polynomial_height_mono H hH (by omega))
  · exact hessential.trans (polynomial_height_mono H hH (by omega))
  · exact (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨
      hfinite.trans (polynomial_height_mono H hH (by omega)),
      hessential.trans (polynomial_height_mono H hH (by omega))⟩)
  · rcases hselected with ⟨t, hvalue, hq⟩
    have hleast : leastFeasibleThreshold D E = (t : WithTop ℚ) := by
      calc
        leastFeasibleThreshold D E = RationalBottleneck.exactBottleneck D E :=
          leastFeasibleThreshold_eq_exactBottleneck D E
        _ = (thresholdBottleneck D E).value :=
          (thresholdBottleneck_value_eq_exactBottleneck D E).symm
        _ = (t : WithTop ℚ) := hvalue
    have hmem := (leastFeasibleThreshold_spec D E hleast).1
    rw [hq]
    exact (rationalThresholdList_height_le D E H hH hD hE t hmem).trans
      (polynomial_height_mono H hH (by omega))
  · rw [rationalHeight_zero]
    exact Nat.one_le_pow 1542 H (by omega)

private theorem polynomialCandidateScore_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (z : Stored.Point)
    (hz : polynomialCandidatePointOnPath I z) (t : ℚ)
    (hscore : (polynomialCandidateScoreCounted I z).1 = (t : WithTop ℚ)) :
    rationalHeight t ≤ H ^ 1542 := by
  let D := polynomialStoredDiagram I.1 z
  let E := polynomialStoredDiagram I.2 z
  have hzBound := polynomialCandidatePoint_height_le I H hH hI z hz
  have hdiagrams := storedDiagram_height_le I H hH hI z hzBound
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
  have hpath := polynomialCandidateScore_path I z t hscore
  change polynomialScoreRationalOnPath D E z t at hpath
  exact polynomialScoreRational_height_le D E z H hH hD hE hzBound t hpath

private theorem polynomialRunningComparison_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (q : ℚ)
    (hq : polynomialRunningComparisonRationalOnPath I q) : rationalHeight q ≤ H ^ 1542 := by
  rcases hq with hzero | ⟨z, hz, t, hscore, rfl⟩
  · rw [hzero, rationalHeight_zero]
    exact Nat.one_le_pow 1542 H (by omega)
  · exact polynomialCandidateScore_height_le I H hH hI z hz q hscore

private theorem polynomialFactor_height_le (H : ℕ) (hH : 2 ≤ H) (f : Stored.Cut)
    (hf : rationalCutHeightBound f H 19) :
    rationalHeight (Stored.factor f.pCoeff f.qCoeff) ≤ H ^ 19 := by
  rcases f with ⟨p, q, c⟩
  change rationalHeight (Stored.factor p q) ≤ H ^ 19
  by_cases hq : q = 0
  · by_cases hp : p = 0
    · simpa [Stored.factor, hq, hp, rationalHeight_one] using
        (Nat.one_le_pow 19 H (by omega))
    · simpa [Stored.factor, hq, hp] using hf.1
  · simpa [Stored.factor, hq] using hf.2.1

private theorem polynomialRationalInverse_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (q : ℚ)
    (hq : polynomialRationalInverseOnPath I q) : rationalHeight q ≤ H ^ 1542 := by
  rcases hq with hhalf | hinvTwo | hfactor | hdet | hdenominator
  · rw [hhalf]
    have hhalfBound : rationalHeight (1 / 2 : ℚ) ≤ H := by
      norm_num [rationalHeight]
      omega
    have hpow : H ≤ H ^ 1542 := by
      simpa [Nat.pow_one] using polynomial_height_mono H hH (by omega : 1 ≤ 1542)
    exact hhalfBound.trans hpow
  · rw [hinvTwo, rationalHeight_inv]
    change rationalHeight (2 : ℚ) ≤ H ^ 1542
    have htwo : rationalHeight (2 : ℚ) ≤ H := by
      norm_num [rationalHeight]
      omega
    have hpow : H ≤ H ^ 1542 := by
      simpa [Nat.pow_one] using polynomial_height_mono H hH (by omega : 1 ≤ 1542)
    exact htwo.trans hpow
  · rcases hfactor with ⟨f, hf, rfl⟩
    have hf' := (polynomialRawForms_mem_formsAt I f).mp hf
    have hraw := storedFormsAt_height_le I H hH hI f hf'
    rw [rationalHeight_inv]
    exact (polynomialFactor_height_le H hH f hraw).trans
      (polynomial_height_mono H hH (by omega))
  · rcases hdet with ⟨f, hf, g, hg, rfl⟩
    have hf' := (polynomialRawForms_mem_formsAt I f).mp hf
    have hg' := (polynomialRawForms_mem_formsAt I g).mp hg
    have hfCut := storedNormalizeCut_height_le I H hH hI f hf'
    have hgCut := storedNormalizeCut_height_le I H hH hI g hg'
    have hdetBound : rationalHeight
        ((Stored.normalizeCut f).pCoeff * (Stored.normalizeCut g).qCoeff -
          (Stored.normalizeCut f).qCoeff * (Stored.normalizeCut g).pCoeff) ≤ H ^ 153 := by
      apply rationalHeight_sub_pow_le H 76 76 hH
      · exact rationalHeight_mul_pow_le H 38 38 _ _ hfCut.1 hgCut.2.1
      · exact rationalHeight_mul_pow_le H 38 38 _ _ hfCut.2.1 hgCut.1
    rw [rationalHeight_inv]
    exact hdetBound.trans (polynomial_height_mono H hH (by omega))
  · rcases hdenominator with ⟨z, hz, rfl⟩
    have hzBound := polynomialCandidatePoint_height_le I H hH hI z hz
    rw [rationalHeight_inv]
    exact (polynomialNormalizationDenominator_height_le H hH z hzBound).trans
      (polynomial_height_mono H hH (by omega))

theorem polynomialPath_height_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) :
    polynomialPathHeightBound I H := by
  intro q hq
  rcases hq with hconstruction | hradius | hraw | hnormalized | hpoint | hstream |
      hpair | hchart | hden | hcost | hscore | hscoreChart | hrunning | hvalue | hinverse
  · exact polynomialFormConstruction_height_le I H hH hI q hconstruction
  · exact polynomialRadius_height_le I H hH hI q hradius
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
    have hfRaw := storedFormsAt_height_le I H hH hI f hf'
    rcases hq with rfl | rfl | rfl | rfl
    · exact h.1.trans (polynomial_height_mono H hH (by omega))
    · exact h.2.1.trans (polynomial_height_mono H hH (by omega))
    · exact h.2.2.trans (polynomial_height_mono H hH (by omega))
    · exact (polynomialFactor_height_le H hH f hfRaw).trans
        (polynomial_height_mono H hH (by omega))
  · rcases hpoint with ⟨z, hz, hq⟩
    rcases storedPoints_height_le I H hH hI z hz with ⟨hz₁, hz₂⟩
    rcases hq with rfl | rfl
    · exact hz₁.trans (polynomial_height_mono H hH (by omega))
    · exact hz₂.trans (polynomial_height_mono H hH (by omega))
  · rcases hstream with ⟨z, hz, hq⟩
    rcases polynomialCandidatePoint_height_le I H hH hI z hz with ⟨hz₁, hz₂⟩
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
    exact polynomialChart_height_le I H hH hI z a
      (storedPoints_height_le I H hH hI z hz) ha q hq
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
  · rcases hscore with ⟨z, hz, hq⟩
    let D := polynomialStoredDiagram I.1 z
    let E := polynomialStoredDiagram I.2 z
    have hzBound := polynomialCandidatePoint_height_le I H hH hI z hz
    have hdiagrams := storedDiagram_height_le I H hH hI z hzBound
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
    change polynomialScoreRationalOnPath D E z q at hq
    exact polynomialScoreRational_height_le D E z H hH hD hE hzBound q hq
  · rcases hscoreChart with ⟨z, hz, a, ha, hq⟩
    exact polynomialChart_height_le I H hH hI z a
      (polynomialCandidatePoint_height_le I H hH hI z hz) ha q hq
  · exact polynomialRunningComparison_height_le I H hH hI q hrunning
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
  · exact polynomialRationalInverse_height_le I H hH hI q hinverse

theorem polynomialRationalOnPath_covers_rawForm (I : Stored.Input) (f : Stored.Cut)
    (hf : f ∈ polynomialRawForms I) :
    polynomialRationalOnPath I f.pCoeff ∧ polynomialRationalOnPath I f.qCoeff ∧
      polynomialRationalOnPath I f.const := by
  refine ⟨?_, ?_, ?_⟩
  · right
    right
    left
    exact ⟨f, hf, Or.inl rfl⟩
  · right
    right
    left
    exact ⟨f, hf, Or.inr (Or.inl rfl)⟩
  · right
    right
    left
    exact ⟨f, hf, Or.inr (Or.inr rfl)⟩

theorem polynomialRationalOnPath_covers_pairComputations (I : Stored.Input)
    (f g : Stored.Cut) (q : ℚ)
    (hf : f ∈ (polynomialFormsCounted I).1.2)
    (hg : g ∈ (polynomialFormsCounted I).1.2)
    (hq : polynomialCutPairRationalOnPath f g q) : polynomialRationalOnPath I q := by
  rw [polynomialFormsCounted_forms_eq] at hf hg
  obtain ⟨fraw, hfraw, rfl⟩ := List.mem_map.mp hf
  obtain ⟨graw, hgraw, rfl⟩ := List.mem_map.mp hg
  right
  right
  right
  right
  right
  right
  left
  exact ⟨fraw, hfraw, graw, hgraw, hq⟩

theorem polynomialRationalOnPath_covers_meet (I : Stored.Input) (z : Stored.Point)
    (f g : Stored.Cut) (hf : f ∈ (polynomialFormsCounted I).1.2)
    (hg : g ∈ (polynomialFormsCounted I).1.2)
    (hmeet : Stored.meet (polynomialFormsCounted I).1.1 f g = some z) :
    polynomialRationalOnPath I z.1 ∧ polynomialRationalOnPath I z.2 := by
  let hz : polynomialCandidatePointOnPath I z := ⟨f, hf, g, hg, hmeet⟩
  constructor
  · right
    right
    right
    right
    right
    left
    exact ⟨z, hz, Or.inl rfl⟩
  · right
    right
    right
    right
    right
    left
    exact ⟨z, hz, Or.inr rfl⟩

theorem polynomialRationalOnPath_covers_candidateChart (I : Stored.Input)
    (z a : Stored.Point) (q : ℚ) (hz : polynomialCandidatePointOnPath I z)
    (ha : a ∈ Stored.grades I.1 ++ Stored.grades I.2)
    (hq : polynomialChartRationalOnPath z a q) : polynomialRationalOnPath I q := by
  right
  right
  right
  right
  right
  right
  right
  right
  right
  right
  right
  left
  exact ⟨z, hz, a, ha, hq⟩

theorem polynomialRationalOnPath_covers_candidateCosts (I : Stored.Input)
    (z : Stored.Point) (q : ℚ) (hz : polynomialCandidatePointOnPath I z)
    (hq : polynomialDiagramCostOnPath (polynomialStoredDiagram I.1 z)
      (polynomialStoredDiagram I.2 z) q) : polynomialRationalOnPath I q := by
  right
  right
  right
  right
  right
  right
  right
  right
  right
  right
  left
  exact ⟨z, hz, Or.inr (Or.inl hq)⟩

theorem polynomialRationalOnPath_covers_candidateScore (I : Stored.Input)
    (z : Stored.Point) (t : ℚ) (hz : polynomialCandidatePointOnPath I z)
    (hscore : (polynomialCandidateScoreCounted I z).1 = (t : WithTop ℚ)) :
    polynomialRationalOnPath I t := by
  have hpath := polynomialCandidateScore_path I z t hscore
  right
  right
  right
  right
  right
  right
  right
  right
  right
  right
  left
  exact ⟨z, hz, hpath⟩

theorem polynomialPath_covers_runningComparisonScore (I : Stored.Input)
    (z : Stored.Point) (t : ℚ) (hz : polynomialCandidatePointOnPath I z)
    (hscore : (polynomialCandidateScoreCounted I z).1 = (t : WithTop ℚ)) :
    polynomialRationalOnPath I t := by
  right
  right
  right
  right
  right
  right
  right
  right
  right
  right
  right
  right
  left
  exact Or.inr ⟨z, hz, t, hscore, rfl⟩

/-- Arithmetic transfer from the run's numeric upper bound to a logarithmic bound. -/
theorem polynomialBoundedNat_log2_le (I : Stored.Input) {k : ℕ}
    (hk : k ≤ 562949953421312 * (polynomialInputSize I + 1) ^ 11) :
    Nat.log2 (k + 1) ≤ 64 + 11 * Nat.log2 (polynomialInputSize I + 2) := by
  let x := polynomialInputSize I + 2
  let logX := Nat.log2 x
  have hcoef : 562949953421312 = 2 ^ 49 := by norm_num
  have hx : polynomialInputSize I + 1 ≤ x := by
    dsimp [x]
    omega
  have hpow : (polynomialInputSize I + 1) ^ 11 ≤ x ^ 11 :=
    Nat.pow_le_pow_left hx 11
  have hcount : k ≤ 2 ^ 49 * x ^ 11 := by
    rw [hcoef] at hk
    exact hk.trans (Nat.mul_le_mul_left (2 ^ 49) hpow)
  have hxpos : 1 ≤ x ^ 11 := by
    apply Nat.one_le_pow
    dsimp [x]
    omega
  have hfactor : 1 ≤ 2 ^ 49 * x ^ 11 := by
    nlinarith [hxpos]
  have hcountPlus : k + 1 ≤ 2 ^ 50 * x ^ 11 := by
    calc
      k + 1 ≤ 2 ^ 49 * x ^ 11 + 2 ^ 49 * x ^ 11 := by
        omega
      _ = 2 ^ 50 * x ^ 11 := by
        have htwo : 2 ^ 50 = 2 * 2 ^ 49 := by norm_num
        rw [htwo]
        ring
  have hbase : x ≤ 2 ^ (logX + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hpower : x ^ 11 ≤ (2 ^ (logX + 1)) ^ 11 := Nat.pow_le_pow_left hbase 11
  let L := 50 + (logX + 1) * 11
  have hlogBound : k + 1 ≤ 2 ^ L := by
    calc
      k + 1 ≤ 2 ^ 50 * x ^ 11 := hcountPlus
      _ ≤ 2 ^ 50 * (2 ^ (logX + 1)) ^ 11 := Nat.mul_le_mul_left _ hpower
      _ = 2 ^ L := by
        calc
          2 ^ 50 * (2 ^ (logX + 1)) ^ 11 = 2 ^ 50 * 2 ^ ((logX + 1) * 11) := by
            rw [← Nat.pow_mul]
          _ = 2 ^ (50 + (logX + 1) * 11) := by rw [← Nat.pow_add]
          _ = 2 ^ L := by rfl
  have hstrict : k + 1 < 2 ^ (L + 1) := by
    calc
      k + 1 ≤ 2 ^ L := hlogBound
      _ < 2 ^ (L + 1) := by
        have hpositive : 0 < 2 ^ L := by positivity
        calc
          2 ^ L < 2 ^ L * 2 := by omega
          _ = 2 ^ (L + 1) := by rw [Nat.pow_succ]
  have hlog := (Nat.log2_lt (by omega : k + 1 ≠ 0)).2 hstrict
  have hresult : Nat.log2 (k + 1) ≤ L :=
    Nat.le_of_lt_succ hlog
  change Nat.log2 (k + 1) ≤
    64 + 11 * Nat.log2 (polynomialInputSize I + 2)
  dsimp [L, logX, x] at hresult ⊢
  omega

/-- Logarithmic bound for the raw form list length. -/
theorem polynomialRawFormsLength_log2_le (I : Stored.Input) :
    Nat.log2 ((polynomialRawForms I).length + 1) ≤
      64 + 11 * Nat.log2 (polynomialInputSize I + 2) := by
  apply polynomialBoundedNat_log2_le I
  let n := polynomialInputSize I
  have hn : 1 ≤ n + 1 := by omega
  have hpow4 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hpow : (n + 1) ^ 4 ≤ (n + 1) ^ 11 := by
    calc
      (n + 1) ^ 4 = (n + 1) ^ 4 * 1 := by simp
      _ ≤ (n + 1) ^ 4 * (n + 1) ^ 7 := Nat.mul_le_mul_left _
        (Nat.one_le_pow 7 (n + 1) hn)
      _ = (n + 1) ^ 11 := by rw [← pow_add]
  have hnsmall : n ≤ (n + 1) ^ 11 := by
    have hnle : n ≤ n + 1 := by omega
    have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ 11 := by
      calc
        (n + 1) ^ 2 = (n + 1) ^ 2 * 1 := by simp
        _ ≤ (n + 1) ^ 2 * (n + 1) ^ 9 :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow 9 (n + 1) hn)
        _ = (n + 1) ^ 11 := by rw [← pow_add]
    have hbase : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    exact hnle.trans (hbase.trans hpow2)
  dsimp [n] at hpow4 hpow hnsmall
  have hpow11 : 1 ≤ (polynomialInputSize I + 1) ^ 11 :=
    Nat.one_le_pow 11 _ (by omega)
  have hsmallPlus : polynomialInputSize I + 6 ≤
      7 * (polynomialInputSize I + 1) ^ 11 := by omega
  rw [polynomialRawForms_length]
  calc
    64 * (polynomialInputSize I) ^ 4 + polynomialInputSize I + 6 ≤
        64 * (polynomialInputSize I + 1) ^ 4 +
          8 * (polynomialInputSize I + 1) ^ 11 := by
      nlinarith [hpow4, hsmallPlus]
    _ ≤ 72 * (polynomialInputSize I + 1) ^ 11 := by nlinarith [hpow]
    _ ≤ 562949953421312 * (polynomialInputSize I + 1) ^ 11 := by
      exact Nat.mul_le_mul_right _ (by norm_num)

/-- Logarithmic bound for the complete unordered-pair tally. -/
theorem polynomialPairCount_log2_le (I : Stored.Input) :
    Nat.log2 (polynomialPairCount I + 1) ≤
      64 + 11 * Nat.log2 (polynomialInputSize I + 2) := by
  apply polynomialBoundedNat_log2_le I
  let n := polynomialInputSize I
  let m := (polynomialRawForms I).length
  have hm : m ≤ 1024 * (n + 1) ^ 4 := by
    change (polynomialRawForms I).length ≤ 1024 * (n + 1) ^ 4
    rw [polynomialRawForms_length]
    have hpow4 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    nlinarith [hpow4, Nat.zero_le n]
  have hpair : polynomialPairCount I ≤ m ^ 2 := by
    unfold polynomialPairCount
    have hmone : (polynomialRawForms I).length - 1 ≤ (polynomialRawForms I).length := by omega
    have hprod : (polynomialRawForms I).length *
        ((polynomialRawForms I).length - 1) ≤ (polynomialRawForms I).length ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ hmone
    change (polynomialRawForms I).length *
      ((polynomialRawForms I).length - 1) / 2 ≤ _
    exact (Nat.div_le_self _ _).trans hprod
  have hbound : m ^ 2 ≤ 562949953421312 * (n + 1) ^ 11 := by
    have hn : 1 ≤ n + 1 := by omega
    have hpow : (n + 1) ^ 8 ≤ (n + 1) ^ 11 := by
      calc
        (n + 1) ^ 8 = (n + 1) ^ 8 * 1 := by simp
        _ ≤ (n + 1) ^ 8 * (n + 1) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow 3 (n + 1) hn)
        _ = (n + 1) ^ 11 := by rw [← pow_add]
    calc
      m ^ 2 ≤ (1024 * (n + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left hm 2
      _ = 1024 ^ 2 * (n + 1) ^ 8 := by ring
      _ ≤ 562949953421312 * (n + 1) ^ 8 :=
        Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 562949953421312 * (n + 1) ^ 11 := Nat.mul_le_mul_left _ hpow
  exact hpair.trans hbound

/-- Logarithmic bound for the sum of the two off-diagonal list lengths. -/
theorem polynomialCandidateDimension_log2_le (I : Stored.Input) (z : Stored.Point) :
    Nat.log2 ((polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length +
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length + 1) ≤
      64 + 11 * Nat.log2 (polynomialInputSize I + 2) := by
  apply polynomialBoundedNat_log2_le I
  have hleft := polynomialCountedBarcodeOutput_size (storeRectColumns I.1.coeff)
    (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
    (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
  have hright := polynomialCountedBarcodeOutput_size (storeRectColumns I.2.coeff)
    (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
    (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
  have hsum : (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length +
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ≤
      2 * polynomialInputSize I := by
    have hleftFinite : (polynomialCountedStoredDiagram I.1 z).finiteBars.length ≤
        2 * (I.1.g + I.1.r) := by
      have h' : (polynomialCountedStoredDiagram I.1 z).finiteBars.length +
          (polynomialCountedStoredDiagram I.1 z).essentialBirths.length ≤
          2 * (I.1.g + I.1.r) := by
        simpa [polynomialCountedStoredDiagram] using hleft
      omega
    have hrightFinite : (polynomialCountedStoredDiagram I.2 z).finiteBars.length ≤
        2 * (I.2.g + I.2.r) := by
      have h' : (polynomialCountedStoredDiagram I.2 z).finiteBars.length +
          (polynomialCountedStoredDiagram I.2 z).essentialBirths.length ≤
          2 * (I.2.g + I.2.r) := by
        simpa [polynomialCountedStoredDiagram] using hright
      omega
    have hleftFilter : (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length ≤
        (polynomialCountedStoredDiagram I.1 z).finiteBars.length := by
      unfold RationalBottleneck.RationalDiagram.offDiagonalBars
      exact List.length_filter_le _ _
    have hrightFilter : (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ≤
        (polynomialCountedStoredDiagram I.2 z).finiteBars.length := by
      unfold RationalBottleneck.RationalDiagram.offDiagonalBars
      exact List.length_filter_le _ _
    dsimp [polynomialInputSize]
    omega
  have hN : 1 ≤ (polynomialInputSize I + 1) ^ 11 :=
    Nat.one_le_pow 11 _ (by omega)
  have hsize : polynomialInputSize I ≤
      (polynomialInputSize I + 1) ^ 11 := by
    have hx : 1 ≤ polynomialInputSize I + 1 := by omega
    have hbase : polynomialInputSize I + 1 ≤
        (polynomialInputSize I + 1) ^ 11 := by
      calc
        polynomialInputSize I + 1 = (polynomialInputSize I + 1) * 1 := by simp
        _ ≤ (polynomialInputSize I + 1) * (polynomialInputSize I + 1) ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow 10 _ hx)
        _ = (polynomialInputSize I + 1) ^ 10 * (polynomialInputSize I + 1) := by ring
        _ = (polynomialInputSize I + 1) ^ 11 := by rw [← pow_succ]
    omega
  calc
    (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length +
        (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ≤
        2 * polynomialInputSize I := hsum
    _ ≤ 562949953421312 * (polynomialInputSize I + 1) ^ 11 := by
      nlinarith [hN, hsize]

/-- The finite and essential barcode output lengths on both sides fit the same
logarithmic envelope as the run counter. -/
theorem polynomialCandidateBarcodeLengths_log2_le (I : Stored.Input) (z : Stored.Point) :
    Nat.log2 (
      (polynomialCountedStoredDiagram I.1 z).finiteBars.length +
      (polynomialCountedStoredDiagram I.1 z).essentialBirths.length +
      (polynomialCountedStoredDiagram I.2 z).finiteBars.length +
      (polynomialCountedStoredDiagram I.2 z).essentialBirths.length + 1) ≤
      64 + 11 * Nat.log2 (polynomialInputSize I + 2) := by
  apply polynomialBoundedNat_log2_le I
  have hleft := polynomialCountedBarcodeOutput_size (storeRectColumns I.1.coeff)
    (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
    (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
  have hright := polynomialCountedBarcodeOutput_size (storeRectColumns I.2.coeff)
    (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
    (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
  have hlen :
      (polynomialCountedStoredDiagram I.1 z).finiteBars.length +
      (polynomialCountedStoredDiagram I.1 z).essentialBirths.length +
      (polynomialCountedStoredDiagram I.2 z).finiteBars.length +
      (polynomialCountedStoredDiagram I.2 z).essentialBirths.length ≤
      2 * polynomialInputSize I := by
    simp only [polynomialCountedStoredDiagram, polynomialInputSize] at ⊢
    omega
  have hn : 1 ≤ polynomialInputSize I + 1 := by omega
  have hpow : (polynomialInputSize I + 1) ^ 1 ≤ (polynomialInputSize I + 1) ^ 11 :=
    pow_le_pow_right' hn (by omega)
  rw [pow_one] at hpow
  omega

theorem polynomialRunCounter_log2_le (I : Stored.Input) :
    Nat.log2 ((polynomialRunCounted I).2 + 1) ≤
      64 + 11 * Nat.log2 (polynomialInputSize I + 2) := by
  apply polynomialBoundedNat_log2_le I
  exact polynomialRun_count_le I

/-- Logarithmic bounds for the three counters summed by the evaluator. -/
theorem polynomialStageCounters_log2_le (I : Stored.Input) :
    Nat.log2 ((polynomialFormsCounted I).2 + 1) ≤
        64 + 11 * Nat.log2 (polynomialInputSize I + 2) ∧
    Nat.log2 ((polynomialPairsCounted I (polynomialFormsCounted I).1.1
      (polynomialFormsCounted I).1.2).2.1 + 1) ≤
        64 + 11 * Nat.log2 (polynomialInputSize I + 2) ∧
    Nat.log2 ((polynomialPairsCounted I (polynomialFormsCounted I).1.1
      (polynomialFormsCounted I).1.2).2.2 + 1) ≤
        64 + 11 * Nat.log2 (polynomialInputSize I + 2) := by
  have hcompose := polynomialRun_count_composition I
  have hrun := polynomialRun_count_le I
  have hforms : (polynomialFormsCounted I).2 ≤ (polynomialRunCounted I).2 := by
    rw [hcompose]
    omega
  have hpairs : (polynomialPairsCounted I (polynomialFormsCounted I).1.1
      (polynomialFormsCounted I).1.2).2.1 ≤ (polynomialRunCounted I).2 := by
    rw [hcompose]
    omega
  have hcandidates : (polynomialPairsCounted I (polynomialFormsCounted I).1.1
      (polynomialFormsCounted I).1.2).2.2 ≤ (polynomialRunCounted I).2 := by
    rw [hcompose]
    omega
  exact ⟨polynomialBoundedNat_log2_le I (hforms.trans hrun),
    polynomialBoundedNat_log2_le I (hpairs.trans hrun),
    polynomialBoundedNat_log2_le I (hcandidates.trans hrun)⟩

private theorem log2_succ_mono {a b : ℕ} (h : a ≤ b) :
    Nat.log2 (a + 1) ≤ Nat.log2 (b + 1) :=
  Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right h 1) Nat.lt_log2_self))

/-- Logarithmic bound for the attempt tally returned by the actual pair fold. -/
theorem polynomialPairAttempts_log2_le (I : Stored.Input) :
    Nat.log2 ((polynomialPairsCountedWithAttempts I (polynomialFormsCounted I).1.1
      (polynomialFormsCounted I).1.2).2.2.2 + 1) ≤
        64 + 11 * Nat.log2 (polynomialInputSize I + 2) := by
  rw [polynomialPairsCounted_attempt_count_eq, polynomialFormsCounted_forms_eq, List.length_map]
  exact polynomialPairCount_log2_le I

private theorem workingSet_le_counterEnvelope (I : Stored.Input) (z : Stored.Point) :
    polynomialRunWorkingSetEntries I z ≤ 562949953421312 * (polynomialInputSize I + 1) ^ 11 := by
  have hpow : (polynomialInputSize I + 1) ^ 4 ≤ (polynomialInputSize I + 1) ^ 11 :=
    pow_le_pow_right' (by omega) (by omega)
  have hb := polynomialRunWorkingSetEntries_le I z
  omega

/-- Logarithmic bound for each of the named lengths in the candidate's stored structures. -/
theorem polynomialStoredLength_log2_le (I : Stored.Input) (z : Stored.Point) {k : ℕ}
    (h : k ∈ polynomialRunStoredLengths I z) :
    Nat.log2 (k + 1) ≤ 64 + 11 * Nat.log2 (polynomialInputSize I + 2) :=
  polynomialBoundedNat_log2_le I
    ((polynomialRunStoredLength_le I z h).trans (workingSet_le_counterEnvelope I z))

/-- Logarithmic bound for the sum of array and path lengths at a reached growth-call input. -/
theorem polynomialReachedGrowthStorage_log2_le (I : Stored.Input) (z : Stored.Point)
    {state : GrowthState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ}
    (h : state ∈ polynomialCandidateGrowthMemoryTrace I z) :
    Nat.log2 (growthStateStorageEntries state + 1) ≤
      64 + 11 * Nat.log2 (polynomialInputSize I + 2) :=
  polynomialBoundedNat_log2_le I
    ((polynomialReachedGrowthStorage_le I z h).trans (workingSet_le_counterEnvelope I z))

/-- Logarithmic bound for the six named arrays and each stored path in a recorded state. -/
theorem polynomialReachedGrowthLength_log2_le (I : Stored.Input) (z : Stored.Point)
    {state : GrowthState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ}
    (hstate : state ∈ polynomialCandidateGrowthMemoryTrace I z) {k : ℕ}
    (h : k ∈ [state.matching.left.size, state.matching.right.size, state.reachedLeft.size,
      state.reachedRight.size, state.pathLeft.size, state.best.size] ∨
      ∃ l, k = (pathAt state l).length) :
    Nat.log2 (k + 1) ≤ 64 + 11 * Nat.log2 (polynomialInputSize I + 2) := by
  obtain ⟨⟨hlen, hpath⟩, _⟩ := polynomialCandidateGrowthMemoryTrace_state I z state hstate
  rcases hlen with ⟨h1, h2, h3, h4, h5, h6⟩
  have hk : k ≤ (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length +
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length := by
    rcases h with h | ⟨l, rfl⟩
    · simp only [h1, h2, h3, h4, h5, h6, List.mem_cons, List.not_mem_nil, or_false,
        or_self] at h
      omega
    · exact hpath l
  exact (log2_succ_mono hk).trans (polynomialCandidateDimension_log2_le I z)

/-- The denominator subtraction is covered at a candidate even if both grade lists are empty. -/
theorem polynomialPath_covers_normalizationOperand (I : Stored.Input)
    (z : Stored.Point) (hz : polynomialCandidatePointOnPath I z) :
    polynomialRationalOnPath I (1 - z.1) := by
  right; right; right; right; right; right; right; right; right; right; left
  exact ⟨z, hz, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

theorem polynomialPath_num_den_log2_le (I : Stored.Input) (H : ℕ)
    (hH : 2 ≤ H) (hI : storedGradeHeightBound I H) (q : ℚ)
    (hq : polynomialRationalOnPath I q) :
    Nat.log2 q.num.natAbs ≤ 1542 * (Nat.log2 H + 1) ∧
      Nat.log2 q.den ≤ 1542 * (Nat.log2 H + 1) := by
  exact rationalSliceHeight_num_den_log2_le q H
    (polynomialPath_height_le I H hH hI q hq)

/-- The stored grade height bound of an encoded raw input bounds both coordinates of every
generator and relation grade of both raw presentations. -/
theorem storedGradeHeightBound_encode_iff (I : RationalPresentationInput.RawInput) (H : ℕ) :
    storedGradeHeightBound (encode I) H ↔
      (∀ j c, rationalHeight (I.left.generatorGrade j c) ≤ H) ∧
        (∀ i c, rationalHeight (I.left.relationGrade i c) ≤ H) ∧
          (∀ j c, rationalHeight (I.right.generatorGrade j c) ≤ H) ∧
            ∀ i c, rationalHeight (I.right.relationGrade i c) ≤ H := by
  simp only [storedGradeHeightBound, encode, encodePresentation, Stored.grades,
    List.mem_append, List.mem_map, List.mem_finRange, true_and, or_imp, forall_and,
    forall_exists_index, forall_apply_eq_imp_iff, Fin.forall_fin_two, forall_and]
  tauto

end TDA.Persistence.RationalSliceMatching
