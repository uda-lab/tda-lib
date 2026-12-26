import TDA.Sheaf.SheafTensor
import TDA.Sheaf.LocallyClosedConstant
import TDA.Sheaf.RealLine

/-! Checks for tensor stalks and exact external products with a fixed first factor. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace

namespace TDA.Sheaf

private abbrev line : TopCat.{0} := realLine

private def closedInterval : TopologicalSheaf (ModuleCat.{0} ℚ) line :=
  locallyClosedConstant ℚ (Set.Icc (0 : ℝ) 1) isClosed_Icc.isLocallyClosed

example (G : TopologicalSheaf (ModuleCat.{0} ℚ) line) :
    ((externalTensor ℚ line line).obj (closedInterval, G)).presheaf.stalk (1, 2) ≅
      closedInterval.presheaf.stalk 1 ⊗ G.presheaf.stalk 2 :=
  stalkExternalTensorIso ℚ closedInterval G 1 2

private local instance closedIntervalExternalTensorAdditive :
    (externalTensorLeft ℚ line closedInterval).Additive :=
  externalTensorLeft_additive ℚ (Y := line) closedInterval

example (S : ShortComplex (TopologicalSheaf (ModuleCat.{0} ℚ) line)) (h : S.Exact) :
    (S.map (externalTensorLeft ℚ line closedInterval)).Exact := by
  have hExact := externalTensorLeft_exact ℚ (Y := line) closedInterval
  letI := hExact.1
  letI := hExact.2
  exact h.map _

example (G : TopologicalSheaf (ModuleCat.{0} ℚ) line) (U : Opens line) (hx : (1 : line) ∈ U)
    (e : closedInterval.presheaf.obj (op U)) (g : G.presheaf.obj (op U)) :
    (stalkSheafTensorIso ℚ closedInterval G (1 : line)).hom
      (((sheafTensor ℚ line).obj (closedInterval, G)).presheaf.germ U (1 : line) hx
        ((toSheafTensor ℚ closedInterval G).app (op U) (TensorProduct.tmul ℚ e g))) =
      TensorProduct.tmul ℚ (closedInterval.presheaf.germ U (1 : line) hx e)
        (G.presheaf.germ U (1 : line) hx g) :=
  stalkSheafTensorIso_germ_tmul ℚ closedInterval G U 1 hx e g

end TDA.Sheaf
