import TDA.Sheaf.RationalGraded

/-!
# Rational graded matching examples
-/

namespace TDA.Sheaf.RationalGraded

private def openBar : QE := .ioo 0 2 (by decide)
private def pointBar : QE := .icc 1 1 le_rfl

example : pair (openBar, 0) (pointBar, 1) = 1 := by decide +kernel

example : best [(openBar, 0)] [(pointBar, 1)] = 1 := by decide +kernel

example : pair (pointBar, 1) (openBar, 0) = 1 := by decide +kernel

example : pair (openBar, 0) (.icc (-3) (-3) le_rfl, 1) = 5 := by decide +kernel

example : pair (openBar, 0) (.icc 5 5 le_rfl, 1) = 5 := by decide +kernel

example : pair (openBar, 1) (pointBar, 0) = ⊤ := by decide +kernel

example : best [(openBar, 1)] [(pointBar, 0)] = ⊤ := by decide +kernel

example (u : ℚ) : dropCost (.icc u u le_rfl) = ⊤ := rfl

example (l r : ℚ) (h : l < r) : dropCost (.ico l r h) = ↑((r - l) / 2) := rfl

example (l r : ℚ) (h : l < r) : dropCost (.ioc l r h) = ↑((r - l) / 2) := rfl

example (l r u v : ℚ) (h : l < r) (g : u < v) (d : ℤ) :
    let c : Cost := ↑(min (max |l - u| |r - v|) (max ((r - l) / 2) ((v - u) / 2)))
    pair (.ico l r h, d) (.ico u v g, d) = c ∧
    pair (.ioc l r h, d) (.ioc u v g, d) = c := by
  simp [pair, same]

example : pair (.ico 0 2 (by decide), 0) (.ico 10 12 (by decide), 0) = 1 := by decide +kernel

example : best [(pointBar, 0), (pointBar, 0)] [(pointBar, 0)] = ⊤ := by decide +kernel

example : best [] [] = 0 := by decide +kernel

example : pair (.ici 0, 0) (.ici 2, 0) = 2 := by decide +kernel

example : pair (.ici 0, 0) (.ici 2, 1) = ⊤ := by decide +kernel

example : pair (.ico 0 2 (by decide), 0) (.ioc 10 12 (by decide), 1) = 1 := by decide +kernel

example : best [] [(pointBar, 0)] = ⊤ := by decide +kernel

end TDA.Sheaf.RationalGraded
