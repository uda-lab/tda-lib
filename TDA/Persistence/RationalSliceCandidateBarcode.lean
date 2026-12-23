import TDA.Persistence.RationalPresentationInput
import TDA.Persistence.RationalBottleneck
import TDA.Persistence.Reduction.PresentationBarcode
import TDA.Persistence.Reduction.PresentationBarcodeCorrectness
import TDA.Persistence.CompactSliceCandidateValue
import TDA.Persistence.MatrixPresentationEssentialCountDiagram
import TDA.Persistence.DiagramLaws
import TDA.Persistence.RationalSliceCandidateGeometry

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalBottleneck
open TDA.Persistence.Reduction
open TDA.Persistence.Reduction.PresentationBarcode

private theorem regradeLabels_congr {k : Type*} [Field k] {P : Type*} [Preorder P]
    {g r : ℕ} (M : MatrixPresentation k P g r)
    {generatorHeight₁ generatorHeight₂ : Fin g → ℝ}
    {relationHeight₁ relationHeight₂ : Fin r → ℝ}
    (hgen : generatorHeight₁ = generatorHeight₂)
    (hrel : relationHeight₁ = relationHeight₂)
    (hsupport₁ : ∀ i j, M.coefficients i j ≠ 0 →
      generatorHeight₁ j ≤ relationHeight₁ i)
    (hsupport₂ : ∀ i j, M.coefficients i j ≠ 0 →
      generatorHeight₂ j ≤ relationHeight₂ i) :
    M.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁ =
      M.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂ := by
  cases hgen
  cases hrel
  have hproof : hsupport₁ = hsupport₂ := Subsingleton.elim _ _
  cases hproof
  rfl

/-- Rational generator heights in the compact chart coordinates `(p,q)`. -/
def generatorHeights (X : RawPresentation) (z : ℚ × ℚ) :
    Fin X.generatorCount → ℚ :=
  fun j => max (z.1 * X.generatorGrade j 0)
    ((1 - z.1) * X.generatorGrade j 1 - z.2)

/-- Rational relation heights in the compact chart coordinates `(p,q)`. -/
def relationHeights (X : RawPresentation) (z : ℚ × ℚ) :
    Fin X.relationCount → ℚ :=
  fun i => max (z.1 * X.relationGrade i 0)
    ((1 - z.1) * X.relationGrade i 1 - z.2)

/-- The executable barcode obtained by reducing any raw presentation at a rational chart point.
Agreement with the regraded ordinary barcode applies to validated input with `0 ≤ z.1 ≤ 1`. -/
def chartDiagram (X : RawPresentation) (z : ℚ × ℚ) : RationalDiagram :=
  let output := PresentationBarcode.barcodeOutput X.coefficients
    (generatorHeights X z) (relationHeights X z)
  ⟨output.1, output.2⟩

/-- The rational diagram formed from the one-parameter barcode output is exactly its real
barcode diagram. The executable finite bars have strictly increasing endpoints, so filtering
the diagonal removes no output occurrence. -/
theorem barcodeOutput_toRealDiagram {g r : ℕ}
    (A : Matrix (Fin r) (Fin g) (ZMod 2))
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (⟨PresentationBarcode.finiteBars A hg hr,
      PresentationBarcode.essentialBirths A hg hr⟩ : RationalDiagram).toRealDiagram =
      PresentationBarcode.barcodeOutputDiagram A hg hr := by
  have hfinite :
      (PresentationBarcode.finiteBars A hg hr).filter (fun b => ! decide (b.1 = b.2)) =
        PresentationBarcode.finiteBars A hg hr := by
    apply List.filter_eq_self.mpr
    intro b hb
    have hne : b.1 ≠ b.2 :=
      ne_of_lt (PresentationBarcode.finiteBars_birth_lt_death A hg hr b hb)
    simpa [hne]
  apply Diagram.ext
  simp [RationalDiagram.toRealDiagram, RationalDiagram.offDiagonalBars,
    PresentationBarcode.barcodeOutputDiagram, PresentationBarcode.barcodeOutput_fst,
    PresentationBarcode.barcodeOutput_snd, hfinite]

private theorem generatorHeights_cast (X : RawPresentation) (z : ℚ × ℚ)
    (j : Fin X.generatorCount) :
    (generatorHeights X z j : ℝ) =
      compactSliceHeight
        (fun c => (X.generatorGrade j c : ℝ)) (z.1 : ℝ) (z.2 : ℝ) := by
  simp [generatorHeights, compactSliceHeight]

private theorem relationHeights_cast (X : RawPresentation) (z : ℚ × ℚ)
    (i : Fin X.relationCount) :
    (relationHeights X z i : ℝ) =
      compactSliceHeight
        (fun c => (X.relationGrade i c : ℝ)) (z.1 : ℝ) (z.2 : ℝ) := by
  simp [relationHeights, compactSliceHeight]

/-- At every closed-chart rational point, the executable rational barcode agrees with the
ordinary barcode of the actual regraded validated presentation. -/
theorem chartDiagram_to_ordinaryBarcode (X : ValidatedPresentation) (z : ℚ × ℚ)
    (hp : 0 ≤ z.1) (hp1 : z.1 ≤ 1) :
    (chartDiagram X.raw z).toRealDiagram =
      (compactSliceRegrade X.toMatrixPresentation
        ⟨(z.1 : ℝ), ⟨by exact_mod_cast hp, by exact_mod_cast hp1⟩⟩
        (z.2 : ℝ)).ordinaryBarcode := by
  let M := X.toMatrixPresentation
  let p : CompactSliceParameter :=
    ⟨(z.1 : ℝ), ⟨by exact_mod_cast hp, by exact_mod_cast hp1⟩⟩
  let q : ℝ := z.2
  have hsupportQ : ∀ i j, M.coefficients i j ≠ 0 →
      generatorHeights X.raw z j ≤ relationHeights X.raw z i := by
    intro i j hij
    have hcoordR : M.generatorGrade j ≤ M.relationGrade i := by
      intro c
      change (X.raw.generatorGrade j c : ℝ) ≤ (X.raw.relationGrade i c : ℝ)
      exact_mod_cast X.support i j hij c
    have hheight := compactSliceHeight_monotone p q hcoordR
    have hheight' :
        (generatorHeights X.raw z j : ℝ) ≤ (relationHeights X.raw z i : ℝ) := by
      rw [generatorHeights_cast, relationHeights_cast]
      simpa [M, p, q, ValidatedPresentation.toMatrixPresentation] using hheight
    exact_mod_cast hheight'
  have hsupport : ∀ i j, M.coefficients i j ≠ 0 →
      (generatorHeights X.raw z j : ℝ) ≤ (relationHeights X.raw z i : ℝ) := by
    intro i j hij
    exact_mod_cast hsupportQ i j hij
  have hgen :
      (fun j => (generatorHeights X.raw z j : ℝ)) =
        fun j => compactSliceHeight (M.generatorGrade j) p.1 q := by
    funext j
    simpa [M, p, q, ValidatedPresentation.toMatrixPresentation] using
      generatorHeights_cast X.raw z j
  have hrel :
      (fun i => (relationHeights X.raw z i : ℝ)) =
        fun i => compactSliceHeight (M.relationGrade i) p.1 q := by
    funext i
    simpa [M, p, q, ValidatedPresentation.toMatrixPresentation] using
      relationHeights_cast X.raw z i
  have hRegrade :
      M.regradeLabels (fun j => (generatorHeights X.raw z j : ℝ))
        (fun i => (relationHeights X.raw z i : ℝ)) hsupport =
        compactSliceRegrade M p q := by
    have hsupport' : ∀ i j, M.coefficients i j ≠ 0 →
        compactSliceHeightOrderHom p q (M.generatorGrade j) ≤
          compactSliceHeightOrderHom p q (M.relationGrade i) :=
      fun i j hij => (compactSliceHeightOrderHom p q).monotone (M.support i j hij)
    calc
      M.regradeLabels (fun j => (generatorHeights X.raw z j : ℝ))
          (fun i => (relationHeights X.raw z i : ℝ)) hsupport =
        M.regradeLabels (fun j => compactSliceHeightOrderHom p q (M.generatorGrade j))
          (fun i => compactSliceHeightOrderHom p q (M.relationGrade i)) hsupport' :=
            regradeLabels_congr M hgen hrel hsupport hsupport'
      _ = compactSliceRegrade M p q :=
        MatrixPresentation.regradeLabels_eq_regrade M (compactSliceHeightOrderHom p q)
  calc
    (chartDiagram X.raw z).toRealDiagram =
        PresentationBarcode.barcodeOutputDiagram X.raw.coefficients
          (generatorHeights X.raw z) (relationHeights X.raw z) := by
            simpa [chartDiagram, PresentationBarcode.barcodeOutput_fst,
              PresentationBarcode.barcodeOutput_snd] using
              barcodeOutput_toRealDiagram X.raw.coefficients
                (generatorHeights X.raw z) (relationHeights X.raw z)
    _ = (M.regradeLabels (fun j => (generatorHeights X.raw z j : ℝ))
          (fun i => (relationHeights X.raw z i : ℝ)) hsupport).ordinaryBarcode :=
        PresentationBarcode.barcodeOutputDiagram_eq_ordinaryBarcode M
          (generatorHeights X.raw z) (relationHeights X.raw z) hsupportQ
    _ = (compactSliceRegrade M p q).ordinaryBarcode := by rw [hRegrade]

private theorem essentialPart_toRealDiagram_card (D : RationalDiagram) :
    (essentialPart D.toRealDiagram.points).card = D.essentialBirths.length := by
  simp [RationalDiagram.toRealDiagram, RationalDiagram.offDiagonalBars, essentialPart]

/-- The number of executable essential births at any closed chart point is the coefficient
cokernel dimension of the validated presentation. -/
theorem chartDiagram_essentialBirths_length (X : ValidatedPresentation) (z : ℚ × ℚ)
    (hp : 0 ≤ z.1) (hp1 : z.1 ≤ 1) :
    (chartDiagram X.raw z).essentialBirths.length =
      Module.finrank (ZMod 2) X.toMatrixPresentation.coefficientCokernel := by
  calc
    (chartDiagram X.raw z).essentialBirths.length =
        (essentialPart (chartDiagram X.raw z).toRealDiagram.points).card :=
      (essentialPart_toRealDiagram_card (chartDiagram X.raw z)).symm
    _ = (essentialPart
        (compactSliceRegrade X.toMatrixPresentation
          ⟨(z.1 : ℝ), ⟨by exact_mod_cast hp, by exact_mod_cast hp1⟩⟩
          (z.2 : ℝ)).ordinaryBarcode.points).card := by
            rw [chartDiagram_to_ordinaryBarcode X z hp hp1]
    _ = Module.finrank (ZMod 2) X.toMatrixPresentation.coefficientCokernel := by
          let R := compactSliceRegrade X.toMatrixPresentation
            ⟨(z.1 : ℝ), ⟨by exact_mod_cast hp, by exact_mod_cast hp1⟩⟩ (z.2 : ℝ)
          have hmap : R.coefficientMap = X.toMatrixPresentation.coefficientMap := by
            simp [R, compactSliceRegrade, MatrixPresentation.coefficientMap,
              MatrixPresentation.regrade]
          have hbar := MatrixPresentation.ordinaryBarcode_essential_count R
          change (essentialPart R.ordinaryBarcode.points).card =
            Module.finrank (ZMod 2)
              ((Fin X.raw.generatorCount → ZMod 2) ⧸ LinearMap.range R.coefficientMap) at hbar
          change (essentialPart R.ordinaryBarcode.points).card =
            Module.finrank (ZMod 2)
              ((Fin X.raw.generatorCount → ZMod 2) ⧸
                LinearMap.range X.toMatrixPresentation.coefficientMap)
          rw [hmap] at hbar
          exact hbar

/-- Embedding an exact rational value after positive normalization agrees with dividing its
extended real value by the same normalization. -/
theorem embedValue_div {q : WithTop ℚ} {a : ℚ} (ha : 0 < a) :
    RationalBottleneck.embedValue (q.map fun x => x / a) =
      (ENNReal.ofReal (a : ℝ))⁻¹ * RationalBottleneck.embedValue q := by
  cases q using WithTop.recTopCoe with
  | top =>
      simp [RationalBottleneck.embedValue]
  | coe q =>
      have haR : 0 < (a : ℝ) := by exact_mod_cast ha
      change ENNReal.ofReal ((q / a : ℚ) : ℝ) = _
      rw [Rat.cast_div, ENNReal.ofReal_div_of_pos haR]
      simp [RationalBottleneck.embedValue, div_eq_mul_inv, mul_comm]

/-- For any raw input `I` and rational point `z`, compute the exact rational bottleneck divided
by the chart normalization. Agreement with the compact evaluator applies when `I` validates and
`z ∈ candidatePoints I`. -/
def candidateValue (I : RawInput) (z : ℚ × ℚ) : WithTop ℚ :=
  (RationalBottleneck.exactBottleneck (chartDiagram I.left z) (chartDiagram I.right z)).map
    (fun q => q / max z.1 (1 - z.1))

/-- For validated `X` and `z ∈ candidatePoints ⟨X.left.raw, X.right.raw⟩`, the embedded
rational value equals `compactSliceCandidateValue` at the cast real chart point. -/
theorem candidateValue_correct (X : ValidatedInput) (z : ℚ × ℚ)
    (hz : z ∈ RationalSliceMatching.candidatePoints ⟨X.left.raw, X.right.raw⟩) :
    RationalBottleneck.embedValue
        (candidateValue ⟨X.left.raw, X.right.raw⟩ z) =
      compactSliceCandidateValue X.left.toMatrixPresentation X.right.toMatrixPresentation
        ((z.1 : ℝ), (z.2 : ℝ)) := by
  have hcast :
      ((z.1 : ℝ), (z.2 : ℝ)) ∈
        compactSliceCandidatePoints X.left.toMatrixPresentation X.right.toMatrixPresentation :=
    (candidatePoints_cast_iff X ((z.1 : ℝ), (z.2 : ℝ))).2 ⟨z, hz, rfl⟩
  have hbox := (AffineRatioArrangement.mem_candidatePoints_iff
    (compactSliceCandidateBox X.left.toMatrixPresentation X.right.toMatrixPresentation)
    (fun i : {f : AffineRatioArrangement.AffineForm //
      f ∈ compactSliceCandidateForms X.left.toMatrixPresentation
        X.right.toMatrixPresentation} => i.1)).mp hcast |>.1
  have hbox' : 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ 1 := by
    simpa [compactSliceCandidateBox] using And.intro hbox.1 hbox.2.1
  have hp : 0 ≤ z.1 := by exact_mod_cast hbox'.1
  have hp1 : z.1 ≤ 1 := by exact_mod_cast hbox'.2
  have hnorm : 0 < max z.1 (1 - z.1) := by
    have hhalf : (1 / 2 : ℚ) ≤ max z.1 (1 - z.1) := by
      rcases le_total z.1 (1 - z.1) with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h]
        linarith
    exact lt_of_lt_of_le (by norm_num) hhalf
  have hnormCast :
      ((max z.1 (1 - z.1) : ℚ) : ℝ) =
        compactSliceNormalization (z.1 : ℝ) := by
    simp [compactSliceNormalization]
  rw [candidateValue, embedValue_div hnorm]
  rw [RationalBottleneck.exactBottleneck_correct]
  rw [chartDiagram_to_ordinaryBarcode X.left z hp hp1,
    chartDiagram_to_ordinaryBarcode X.right z hp hp1]
  rw [compactSliceCandidateValue_eq_regradedBarcodes]
  simp [hnormCast, compactSliceCandidateParameter,
    max_eq_right hbox'.1, min_eq_right hbox'.2]

end TDA.Persistence.RationalSliceMatching
