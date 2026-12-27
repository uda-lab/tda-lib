import TDA.Persistence.Morse.ReducerDiagram
import TDA.Persistence.MatrixPresentationBarcode
import TDA.Persistence.MatrixPresentationLabelRegrade
import TDA.Persistence.Reduction.PresentationBarcodeEvents
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram

variable {g r : ℕ} {k : Type*} [Field k] [DecidableEq k]

/- A single general square-matrix pivot extraction is shared by the two output lists. -/
private def squareMatrixPivotPairs {m : ℕ} (R : Matrix (Fin m) (Fin m) k) :
    List (Fin m × Fin m) :=
  (List.finRange m).filterMap fun j =>
    (columnPivot (R.col j)).map fun i => (i, j)

private def squareMatrixEssentialIndices {m : ℕ} (R : Matrix (Fin m) (Fin m) k) : List (Fin m) :=
  (List.finRange m).filter fun i =>
    (columnPivot (R.col i)).isNone &&
      !(squareMatrixPivotPairs R).any (fun q => q.1 == i)

private def finiteBarsFromReduced (R : Matrix (Fin (g + r)) (Fin (g + r)) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) : List (ℚ × ℚ) :=
  (squareMatrixPivotPairs R).filterMap fun q =>
    match (eventPositionEquiv hg hr).symm q.1,
        (eventPositionEquiv hg hr).symm q.2 with
    | .inl j, .inr i =>
        if hg j < hr i then some (hg j, hr i) else none
    | _, _ => none

private def essentialBirthsFromReduced (R : Matrix (Fin (g + r)) (Fin (g + r)) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) : List ℚ :=
  (squareMatrixEssentialIndices R).filterMap fun p =>
    match (eventPositionEquiv hg hr).symm p with
    | .inl j => some (hg j)
    | .inr _ => none

/-- The finite bars read from the generic square-matrix reducer. -/
def finiteBars (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) : List (ℚ × ℚ) :=
  finiteBarsFromReduced (reduced (blockDifferential A hg hr)) hg hr

/-- Essential generator births read from the generic square-matrix reducer. -/
def essentialBirths (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) : List ℚ :=
  essentialBirthsFromReduced (reduced (blockDifferential A hg hr)) hg hr

/-- For `A`, `hg` and `hr`, `finiteBars` filters `pivotPairs` of the block differential to
generator-relation pairs with increasing heights. -/
theorem finiteBars_eq_pivotPairs (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    finiteBars A hg hr =
      (pivotPairs (blockDifferential A hg hr)).filterMap fun q =>
        match (eventPositionEquiv hg hr).symm q.1,
            (eventPositionEquiv hg hr).symm q.2 with
        | .inl j, .inr i =>
            if hg j < hr i then some (hg j, hr i) else none
        | _, _ => none := rfl

/-- For `A`, `hg` and `hr`, `essentialBirths` reads generator grades at block-matrix
`essentialIndices`. -/
theorem essentialBirths_eq_essentialIndices (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    essentialBirths A hg hr =
      (essentialIndices (blockDifferential A hg hr)).filterMap fun p =>
        match (eventPositionEquiv hg hr).symm p with
        | .inl j => some (hg j)
        | .inr _ => none := rfl

/-- Compute finite bars and essential births from a coefficient matrix and rational heights.
Agreement with the ordinary barcode holds when each nonzero coefficient has generator height
at most its relation height. -/
def barcodeOutput (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) : List (ℚ × ℚ) × List ℚ :=
  let D := blockDifferential A hg hr
  let R := replay D (matrixReductionTrace D)
  (finiteBarsFromReduced R hg hr, essentialBirthsFromReduced R hg hr)

/-- The first component of `barcodeOutput` is `finiteBars`. -/
theorem barcodeOutput_fst (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (barcodeOutput A hg hr).1 = finiteBars A hg hr := rfl

/-- The second component of `barcodeOutput` is `essentialBirths`. -/
theorem barcodeOutput_snd (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (barcodeOutput A hg hr).2 = essentialBirths A hg hr := rfl

/-- Every finite bar produced from `A`, `hg` and `hr` has birth less than death. -/
theorem finiteBars_birth_lt_death (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (q : ℚ × ℚ) (hq : q ∈ finiteBars A hg hr) : q.1 < q.2 := by
  obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp hq
  cases he₁ : (eventPositionEquiv hg hr).symm p.1 with
  | inl j =>
    cases he₂ : (eventPositionEquiv hg hr).symm p.2 with
    | inl j' => simp [he₁, he₂] at hq
    | inr i =>
      simp only [he₁, he₂] at hq
      split_ifs at hq with hlt
      · cases hq
        exact hlt
  | inr i => simp [he₁] at hq

/-- Every finite bar in `barcodeOutput` has birth less than death. -/
theorem barcodeOutput_birth_lt_death (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (q : ℚ × ℚ) (hq : q ∈ (barcodeOutput A hg hr).1) : q.1 < q.2 := by
  rw [barcodeOutput_fst] at hq
  exact finiteBars_birth_lt_death A hg hr q hq

/-- The real diagram represented by finite bars and essential births whose finite bars
have strictly increasing endpoints. -/
def barcodeOutputListsDiagram (output : List (ℚ × ℚ) × List ℚ)
    (hfinite : ∀ q ∈ output.1, q.1 < q.2) : Diagram ℝ := by
  refine
    { points :=
        ((Multiset.ofList output.1).map
            (fun q => ((q.1 : ℝ), ((q.2 : ℝ) : WithTop ℝ)))) +
          ((Multiset.ofList output.2).map
            (fun b : ℚ => ((b : ℝ), (⊤ : WithTop ℝ))))
      offDiagonal := ?_ }
  · intro p hp
    rcases Multiset.mem_add.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
      have hlt := hfinite q (Multiset.mem_coe.mp hq)
      have hcast : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hlt
      exact ne_of_lt (WithTop.coe_lt_coe.mpr hcast)
    · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hp
      simp

/-- The real diagram represented by the two executable output lists. -/
def barcodeOutputDiagram (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) : Diagram ℝ := by
  let output := barcodeOutput A hg hr
  refine
    { points :=
        ((Multiset.ofList output.1).map
            (fun q => ((q.1 : ℝ), ((q.2 : ℝ) : WithTop ℝ)))) +
          ((Multiset.ofList output.2).map
            (fun b : ℚ => ((b : ℝ), (⊤ : WithTop ℝ))))
      offDiagonal := ?_ }
  · intro p hp
    rcases Multiset.mem_add.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
      have hlt := barcodeOutput_birth_lt_death A hg hr q (Multiset.mem_coe.mp hq)
      have hcast : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hlt
      exact ne_of_lt (WithTop.coe_lt_coe.mpr hcast)
    · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hp
      simp

/-- If a pair of finite-bar and essential-birth lists equals `barcodeOutput`, its real diagram
is the real diagram represented by that executable barcode output. -/
theorem barcodeOutputListsDiagram_eq_of_eq
    (A : Matrix (Fin r) (Fin g) k) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (output : List (ℚ × ℚ) × List ℚ)
    (houtput : output = barcodeOutput A hg hr)
    (hfinite : ∀ q ∈ output.1, q.1 < q.2) :
    barcodeOutputListsDiagram output hfinite = barcodeOutputDiagram A hg hr := by
  subst output
  apply Diagram.ext
  rfl

end TDA.Persistence.Reduction.PresentationBarcode
