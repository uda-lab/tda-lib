import TDA.Reeb.FunctionalDistortionBand
import Mathlib.Basic.ENNReal.Real

/-!
# Functional distortion witnesses for height spaces

For continuous heights on topological spaces, a correspondence is the union of the graph of a
continuous map and the coordinate-swapped graph of a continuous map in the other direction. A
finite-radius witness controls both height errors and both path-distance inequalities on every
pair of correspondence points. The ENNReal inequalities retain the convention for absent paths.
-/

open Set
open scoped NNReal ENNReal

universe u

namespace TDA.Reeb

/-- The union of the graph of `φ` and the coordinate-swapped graph of `ψ`. -/
def functionalDistortionCorrespondence {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : C(X, Y)) (ψ : C(Y, X)) : Set (X × Y) :=
  Set.range (fun x : X => (x, φ x)) ∪ Set.range (fun y : Y => (ψ y, y))

/-- The two extended path-distance inequalities on all pairs of a map-pair correspondence. -/
def functionalDistortionConditions {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, ℝ)) (g : C(Y, ℝ)) (φ : C(X, Y)) (ψ : C(Y, X))
    (r : ℝ≥0) : Prop :=
  (∀ p q, p ∈ functionalDistortionCorrespondence φ ψ →
      q ∈ functionalDistortionCorrespondence φ ψ →
      heightPathDistance f p.1 q.1 ≤
        heightPathDistance g p.2 q.2 + ((r + r : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ p q, p ∈ functionalDistortionCorrespondence φ ψ →
      q ∈ functionalDistortionCorrespondence φ ψ →
      heightPathDistance g p.2 q.2 ≤
        heightPathDistance f p.1 q.1 + ((r + r : ℝ≥0) : ℝ≥0∞))

/-- The two radius inequalities on ENNReal distances encode the stated infinite-distance rule:
both distances may be infinite, exactly one may not, and finite distances differ by at most the
radius. -/
theorem ennreal_two_sided_radius_iff (a b : ℝ≥0∞) (ρ : ℝ≥0) :
    (a ≤ b + (ρ : ℝ≥0∞) ∧ b ≤ a + (ρ : ℝ≥0∞)) ↔
      (a = ⊤ ∧ b = ⊤) ∨
        (a ≠ ⊤ ∧ b ≠ ⊤ ∧ |a.toReal - b.toReal| ≤ (ρ : ℝ)) := by
  constructor
  · rintro ⟨hab, hba⟩
    by_cases ha : a = ⊤
    · subst a
      by_cases hb : b = ⊤
      · exact Or.inl ⟨rfl, hb⟩
      · have hsum_ne_top : b + (ρ : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨hb, ENNReal.coe_ne_top⟩
        have hsum_lt_top : b + (ρ : ℝ≥0∞) < ⊤ :=
          lt_top_iff_ne_top.mpr hsum_ne_top
        exact (not_lt_of_ge hab hsum_lt_top).elim
    · by_cases hb : b = ⊤
      · subst b
        have hsum_ne_top : a + (ρ : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨ha, ENNReal.coe_ne_top⟩
        have hsum_lt_top : a + (ρ : ℝ≥0∞) < ⊤ :=
          lt_top_iff_ne_top.mpr hsum_ne_top
        exact (not_lt_of_ge hba hsum_lt_top).elim
      · right
        refine ⟨ha, hb, ?_⟩
        have hρ : (ρ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
        have hsumA : a + (ρ : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ha, hρ⟩
        have hsumB : b + (ρ : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hb, hρ⟩
        have h₁ : a.toReal ≤ b.toReal + (ρ : ℝ) := by
          have h₁' : a.toReal ≤ (b + (ρ : ℝ≥0∞)).toReal :=
            (ENNReal.toReal_le_toReal ha hsumB).2 hab
          rw [ENNReal.toReal_add hb hρ] at h₁'
          exact h₁'
        have h₂ : b.toReal ≤ a.toReal + (ρ : ℝ) := by
          have h₂' : b.toReal ≤ (a + (ρ : ℝ≥0∞)).toReal :=
            (ENNReal.toReal_le_toReal hb hsumA).2 hba
          rw [ENNReal.toReal_add ha hρ] at h₂'
          exact h₂'
        exact abs_le.2 ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨ha, hb, habs⟩)
    · simp
    · have hρ : (ρ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      have hsumA : a + (ρ : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ha, hρ⟩
      have hsumB : b + (ρ : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hb, hρ⟩
      have h₁ : a.toReal ≤ b.toReal + (ρ : ℝ) := by
        have h := (abs_le.mp habs).2
        linarith
      have h₂ : b.toReal ≤ a.toReal + (ρ : ℝ) := by
        have h := (abs_le.mp habs).1
        linarith
      constructor
      · apply (ENNReal.toReal_le_toReal ha hsumB).1
        rw [ENNReal.toReal_add hb hρ]
        exact h₁
      · apply (ENNReal.toReal_le_toReal hb hsumA).1
        rw [ENNReal.toReal_add ha hρ]
        exact h₂

/-- For a fixed pair of continuous maps, the two distortion families are equivalent to the
absolute-difference bound when all path distances occurring in the correspondence are finite. -/
theorem functionalDistortionConditions_iff_abs_difference_of_finite
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, ℝ)) (g : C(Y, ℝ)) (φ : C(X, Y)) (ψ : C(Y, X)) (r : ℝ≥0)
    (hfinite : ∀ p q, p ∈ functionalDistortionCorrespondence φ ψ →
      q ∈ functionalDistortionCorrespondence φ ψ →
      heightPathDistance f p.1 q.1 ≠ ⊤ ∧ heightPathDistance g p.2 q.2 ≠ ⊤) :
    functionalDistortionConditions f g φ ψ r ↔
      ∀ p q, p ∈ functionalDistortionCorrespondence φ ψ →
        q ∈ functionalDistortionCorrespondence φ ψ →
        |(heightPathDistance f p.1 q.1).toReal -
          (heightPathDistance g p.2 q.2).toReal| ≤ 2 * (r : ℝ) := by
  rw [functionalDistortionConditions]
  constructor
  · rintro ⟨hfg, hgf⟩ p q hp hq
    have h := (ennreal_two_sided_radius_iff (heightPathDistance f p.1 q.1)
      (heightPathDistance g p.2 q.2) (r + r)).1
      ⟨hfg p q hp hq, hgf p q hp hq⟩
    rcases h with htop | ⟨_, _, habs⟩
    · exact False.elim ((hfinite p q hp hq).1 htop.1)
    · simpa only [NNReal.coe_add, two_mul] using habs
  · intro h
    refine ⟨?_, ?_⟩
    · intro p q hp hq
      have hpair := (ennreal_two_sided_radius_iff (heightPathDistance f p.1 q.1)
        (heightPathDistance g p.2 q.2) (r + r)).2
        (Or.inr ⟨(hfinite p q hp hq).1, (hfinite p q hp hq).2, by
          simpa only [NNReal.coe_add, two_mul] using h p q hp hq⟩)
      exact hpair.1
    · intro p q hp hq
      have hpair := (ennreal_two_sided_radius_iff (heightPathDistance f p.1 q.1)
        (heightPathDistance g p.2 q.2) (r + r)).2
        (Or.inr ⟨(hfinite p q hp hq).1, (hfinite p q hp hq).2, by
          simpa only [NNReal.coe_add, two_mul, abs_sub_comm] using h p q hp hq⟩)
      exact hpair.2

/-- Continuous maps with pointwise height error at most `r` and both distortion inequalities
on every pair in their union correspondence. -/
structure FunctionalDistortionWitness {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, ℝ)) (g : C(Y, ℝ)) (r : ℝ≥0) where
  /-- The forward map from the `f`-space to the `g`-space. -/
  φ : C(X, Y)
  /-- The reverse map from the `g`-space to the `f`-space. -/
  ψ : C(Y, X)
  /-- The forward map's pointwise height error. -/
  hφ : ∀ x, |g (φ x) - f x| ≤ r
  /-- The reverse map's pointwise height error. -/
  hψ : ∀ y, |f (ψ y) - g y| ≤ r
  /-- Both path-distance inequalities, quantified over all pairs of correspondence points. -/
  distortion : functionalDistortionConditions f g φ ψ r

namespace FunctionalDistortionWitness

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X, ℝ)} {g : C(Y, ℝ)}

private theorem second_eq_of_mem_homeomorph_correspondence
    (e : X ≃ₜ Y) (p : X × Y)
    (hp : p ∈ functionalDistortionCorrespondence ⟨e, e.continuous⟩
      ⟨e.symm, e.symm.continuous⟩) :
    p.2 = e p.1 := by
  change p ∈ Set.range (fun x : X => (x, e x)) ∪
    Set.range (fun y : Y => (e.symm y, y)) at hp
  rcases hp with ⟨x, hx⟩ | ⟨y, hy⟩
  · have hp₁ : x = p.1 := congrArg Prod.fst hx
    have hp₂ : e x = p.2 := congrArg Prod.snd hx
    calc
      p.2 = e x := hp₂.symm
      _ = e p.1 := congrArg e hp₁
  · have hp₁ : e.symm y = p.1 := congrArg Prod.fst hy
    have hp₂ : y = p.2 := congrArg Prod.snd hy
    calc
      p.2 = y := hp₂.symm
      _ = e (e.symm y) := (e.apply_symm_apply y).symm
      _ = e p.1 := congrArg e hp₁

/-- A height-preserving homeomorphism and its inverse give a zero-radius distortion witness. -/
def ofHeightPreservingHomeomorph (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) :
    FunctionalDistortionWitness f g 0 where
  φ := ⟨e, e.continuous⟩
  ψ := ⟨e.symm, e.symm.continuous⟩
  hφ := by
    intro x
    change |g (e x) - f x| ≤ (0 : ℝ)
    rw [he x]
    simp
  hψ := by
    intro y
    change |f (e.symm y) - g y| ≤ (0 : ℝ)
    have h : f (e.symm y) = g y := by
      calc
        f (e.symm y) = g (e (e.symm y)) := (he (e.symm y)).symm
        _ = g y := congrArg g (e.apply_symm_apply y)
    rw [h]
    simp
  distortion := by
    simp only [functionalDistortionConditions, ENNReal.coe_zero, add_zero]
    refine ⟨?_, ?_⟩
    · intro p q hp hq
      have hpmap := second_eq_of_mem_homeomorph_correspondence e p hp
      have hqmap := second_eq_of_mem_homeomorph_correspondence e q hq
      have hdist := heightPathDistance_eq_of_heightPreservingHomeomorph f g e he p.1 q.1
      rw [← hpmap, ← hqmap] at hdist
      exact hdist.le
    · intro p q hp hq
      have hpmap := second_eq_of_mem_homeomorph_correspondence e p hp
      have hqmap := second_eq_of_mem_homeomorph_correspondence e q hq
      have hdist := heightPathDistance_eq_of_heightPreservingHomeomorph f g e he p.1 q.1
      rw [← hpmap, ← hqmap] at hdist
      exact hdist.symm.le

end FunctionalDistortionWitness

end TDA.Reeb
