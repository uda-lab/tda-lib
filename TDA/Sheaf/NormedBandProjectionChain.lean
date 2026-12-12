import TDA.Sheaf.NormedBandProjection

/-!
# Projection of two-step closed-band chains

A 1-Lipschitz map to the real line preserves the two successive distance bounds and
commutes with the three pair projections of the chain.
-/

noncomputable section

open CategoryTheory

namespace TDA.Sheaf.NormedBand

section

variable {E : Type} [NormedAddCommGroup E]
  (ℓ : space E ⟶ space ℝ) (h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y)

/-- Apply a 1-Lipschitz map to all three coordinates of a closed-band chain. -/
def projectChain (a b : ℝ) : Z E a b ⟶ Z ℝ a b :=
  graphChain ℝ (pr₁₂ E a b ≫ p E a ≫ ℓ) (pr₁₂ E a b ≫ q E a ≫ ℓ)
    (pr₂₃ E a b ≫ q E b ≫ ℓ)
    (fun w => (h w.1.1 w.1.2.1).trans w.2.1)
    (fun w => (h w.1.2.1 w.1.2.2).trans w.2.2)

/-- The chain map commutes with projection to the first band of radius `a`. -/
lemma projectChain_pr₁₂ (a b : ℝ) :
    projectChain ℓ h a b ≫ pr₁₂ ℝ a b = pr₁₂ E a b ≫ projectBand ℓ h a := rfl

/-- The chain map commutes with projection to the second band of radius `b`. -/
lemma projectChain_pr₂₃ (a b : ℝ) :
    projectChain ℓ h a b ≫ pr₂₃ ℝ a b = pr₂₃ E a b ≫ projectBand ℓ h b := rfl

/-- The chain map commutes with projection to the endpoint band of radius `a + b`. -/
lemma projectChain_pr₁₃ (a b : ℝ) :
    projectChain ℓ h a b ≫ pr₁₃ ℝ a b = pr₁₃ E a b ≫ projectBand ℓ h (a + b) := rfl

end

example :
    let z : Z ℝ 0 1 := ⟨(0, 0, 1), by norm_num [Real.dist_eq], by norm_num [Real.dist_eq]⟩
    let w := projectChain (𝟙 (space ℝ)) (fun _ _ => le_rfl) 0 1 z
    let v := pr₁₃ ℝ 0 1 w
    w.1 = (0, 0, 1) ∧ dist v.1.1 v.1.2 = (0 : ℝ) + 1 := by
  refine ⟨rfl, ?_⟩
  change dist (0 : ℝ) 1 = 0 + 1
  norm_num [Real.dist_eq]

example :
    let z : Z ℝ 1 0 := ⟨(0, 1, 1), by norm_num [Real.dist_eq], by norm_num [Real.dist_eq]⟩
    let w := projectChain (𝟙 (space ℝ)) (fun _ _ => le_rfl) 1 0 z
    let v := pr₁₃ ℝ 1 0 w
    w.1 = (0, 1, 1) ∧ dist v.1.1 v.1.2 = (1 : ℝ) + 0 := by
  refine ⟨rfl, ?_⟩
  change dist (0 : ℝ) 1 = 1 + 0
  norm_num [Real.dist_eq]

example :
    let z : Z ℝ 1 2 := ⟨(0, 1, 3), by norm_num [Real.dist_eq], by norm_num [Real.dist_eq]⟩
    let w := projectChain (𝟙 (space ℝ)) (fun _ _ => le_rfl) 1 2 z
    let v := pr₁₃ ℝ 1 2 w
    w.1 = (0, 1, 3) ∧ dist v.1.1 v.1.2 = (1 : ℝ) + 2 := by
  refine ⟨rfl, ?_⟩
  change dist (0 : ℝ) 3 = 1 + 2
  norm_num [Real.dist_eq]

end TDA.Sheaf.NormedBand
