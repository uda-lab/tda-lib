import TDA.Persistence.RationalSliceStoredKernel
import TDA.Persistence.RationalBottleneck

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalBottleneck

namespace Stored

/-- Package a rational diagram's finite bars and essential births as stored bars. -/
def bars (D : RationalDiagram) : Stored.Bars := (D.finiteBars, D.essentialBirths)

/-- For scale `N` and rational diagram `D`, `Stored.scale N (bars D)` equals
`integerPresentation N D`. -/
theorem scale_eq (N : ℕ) (D : RationalDiagram) :
    Stored.scale N (bars D) = integerPresentation N D := by
  change IntegerBottleneck.Presentation.mk
      (D.offDiagonalBars.map fun p => (scaledInteger N p.1, scaledInteger N p.2))
      (D.essentialBirths.map (scaledInteger N)) = _
  unfold integerPresentation integerPoints
  generalize D.offDiagonalBars = bs, D.essentialBirths = es
  induction bs with
  | nil =>
    rw [List.map_nil, List.map_nil, List.nil_append]
    induction es with
    | nil => rfl
    | cons b es ih =>
      rw [List.map_cons, List.map_cons, IntegerBottleneck.Presentation.ofPoints_cons_top, ← ih]
  | cons p bs ih =>
    rw [List.map_cons, List.map_cons, List.cons_append,
      IntegerBottleneck.Presentation.ofPoints_cons_coe, ← ih]

/-- For rational diagrams `D` and `E`, stored denominators give `commonDenominator D E`. -/
theorem denom_eq (D E : RationalDiagram) :
    (Stored.denominators (bars D) ++ Stored.denominators (bars E)).foldr (· * ·) 1 =
      commonDenominator D E := by
  change (D.denominators ++ E.denominators).foldr (· * ·) 1 = _
  unfold commonDenominator
  generalize D.denominators ++ E.denominators = l
  induction l with
  | nil => rfl
  | cons d ds ih => rw [List.foldr_cons, denominatorProduct, ih]

/-- For chart point `z` and rational diagrams `D`, `E`, the stored score equals the explicit
common-denominator integer-search score. -/
theorem score_eq (z : Point) (D E : RationalDiagram) :
    score z (bars D) (bars E) =
      let N := commonDenominator D E
      let res := IntegerBottleneck.runStored (integerPresentation N D) (integerPresentation N E)
      let cost := res.twiceDistance.map (fun (q : ℕ) => (q : ℚ) / (2 * (N : ℚ)))
      ⟨cost.map (fun q => q / max z.1 (1 - z.1)), classify z.1, z,
        res.matching.map fun a => (a.finitePairs, a.essentialPairs)⟩ := by
  dsimp only [score]
  rw [denom_eq, scale_eq, scale_eq]

end Stored

end TDA.Persistence.RationalSliceMatching
