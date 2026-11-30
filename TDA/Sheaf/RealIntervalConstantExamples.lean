import TDA.Sheaf.RealIntervalConstant
import TDA.Sheaf.ClientExamples
import Mathlib.Topology.Order.IsLocallyClosed

/-!
# Locally closed interval comparison fixtures

The two breakpoints `0` and `1` give a point, bounded open, half-open and closed
intervals, and the open ray to the right of `1`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory TDA.Persistence
  TDA.Sheaf.AlternatingDiagram TDA.Sheaf.RealStratification TDA.Sheaf.RealConstructible
  TDA.Sheaf.ClientExamples

namespace TDA.Sheaf.RealIntervalConstantExamples

private def point : FiniteInterval 5 := ⟨1, 2, by decide, by decide⟩
private def openInterval : FiniteInterval 5 := ⟨2, 3, by decide, by decide⟩
private def openRay : FiniteInterval 5 := ⟨4, 5, by decide, le_rfl⟩

private def compareLiteral (J : FiniteInterval 5) {I : Set ℝ}
    (h : intervalSet q2 J = I) (hI : IsLocallyClosed I) :
    (extension ℚ q2_strictMono).obj (interval (orient 2) J) ≅
      locallyClosedConstant ℚ I hI := by
  subst I
  exact extensionIntervalIsoLocallyClosedConstant ℚ q2_strictMono J

example : (extension ℚ q2_strictMono).obj (interval (orient 2) point) ≅
    locallyClosedConstant ℚ ({0} : Set ℝ) isClosed_singleton.isLocallyClosed := by
  apply compareLiteral
  rw [intervalSet_eq_singleton q2_strictMono (i := 0) rfl rfl]
  simp [q2]

example : (extension ℚ q2_strictMono).obj (interval (orient 2) openInterval) ≅
    locallyClosedConstant ℚ (Set.Ioo 0 1 : Set ℝ) isLocallyClosed_Ioo := by
  apply compareLiteral
  rw [intervalSet_eq_Ioo q2_strictMono (i := 0) (j := 1) rfl rfl]
  simp [q2]

example : (extension ℚ q2_strictMono).obj (interval (orient 2) Jco) ≅
    locallyClosedConstant ℚ (Set.Ico 0 1 : Set ℝ) isLocallyClosed_Ico := by
  apply compareLiteral
  rw [intervalSet_eq_Ico q2_strictMono (i := 0) (j := 1) rfl rfl]
  simp [q2]

example : (extension ℚ q2_strictMono).obj (interval (orient 2) Jc) ≅
    locallyClosedConstant ℚ (Set.Icc 0 1 : Set ℝ) isLocallyClosed_Icc :=
  compareLiteral Jc intervalSet_q2_Jc isLocallyClosed_Icc

example : (extension ℚ q2_strictMono).obj (interval (orient 2) openRay) ≅
    locallyClosedConstant ℚ (Set.Ioi 1 : Set ℝ) isLocallyClosed_Ioi := by
  apply compareLiteral
  rw [intervalSet_eq_Ioi q2_strictMono (i := 1) rfl rfl]
  simp [q2]

end TDA.Sheaf.RealIntervalConstantExamples
