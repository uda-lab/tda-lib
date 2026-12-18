import TDA.Persistence.AffineRatioArrangementWalk
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace TDA.Persistence.AffineRatioArrangement

private theorem intersectionPoint_eq_of_vanish (f g : AffineForm) (x : Point)
    (hdet : determinant f g ≠ 0) (hf : f.eval x = 0) (hg : g.eval x = 0) :
    intersectionPoint f g = x := by
  rcases f with ⟨a, b, c⟩
  rcases g with ⟨u, v, w⟩
  have hdet' : a * v - b * u ≠ 0 := by
    simpa [determinant] using hdet
  have hf' : a * x.1 + b * x.2 + c = 0 := by
    simpa [AffineForm.eval] using hf
  have hg' : u * x.1 + v * x.2 + w = 0 := by
    simpa [AffineForm.eval] using hg
  have hp : (a * v - b * u) * x.1 = b * w - v * c := by
    linear_combination v * hf' - b * hg'
  have hq : (a * v - b * u) * x.2 = u * c - a * w := by
    linear_combination a * hg' - u * hf'
  apply Prod.ext
  · dsimp [intersectionPoint, determinant]
    rw [div_eq_iff hdet']
    calc
      b * w - v * c = (a * v - b * u) * x.1 := hp.symm
      _ = x.1 * (a * v - b * u) := mul_comm _ _
  · dsimp [intersectionPoint, determinant]
    rw [div_eq_iff hdet']
    calc
      u * c - a * w = (a * v - b * u) * x.2 := hq.symm
      _ = x.2 * (a * v - b * u) := mul_comm _ _

private theorem candidate_mem_of_two_vanishing_forms {ι : Type*}
    [Fintype ι] (B : Box) (forms : ι → AffineForm)
    {x : Point} (hx : x ∈ B.contains) (i j : ι)
    (hdet : determinant (forms i) (forms j) ≠ 0)
    (hi : (forms i).eval x = 0) (hj : (forms j).eval x = 0) :
    x ∈ B.candidatePoints forms := by
  rw [mem_candidatePoints_iff]
  exact ⟨hx, i, j, hdet,
    intersectionPoint_eq_of_vanish (forms i) (forms j) x hdet hi hj⟩

private theorem active_point_dominating {ι : Type*} [Fintype ι]
    (B : Box) (forms : ι → AffineForm) (F : Point → ℝ)
    (hF : ContinuousOn F B.contains)
    (hformula : HasOpenCellFormula B forms F)
    (hsides : B.hasSideForms forms) {x : Point} (hx : x ∈ B.contains)
    (hactive : ∃ i, (forms i).eval x = 0 ∧
      ((forms i).pCoeff ≠ 0 ∨ (forms i).qCoeff ≠ 0)) :
    ∃ y, y ∈ B.candidatePoints forms ∧ F x ≤ F y := by
  classical
  by_cases hxcand : x ∈ B.candidatePoints forms
  · exact ⟨x, hxcand, le_rfl⟩
  · obtain ⟨i, hix, hnonzero⟩ := hactive
    let d : Point := (-(forms i).qCoeff, (forms i).pCoeff)
    have hd : d ≠ 0 := by
      by_cases hp : (forms i).pCoeff ≠ 0
      · intro hz
        have hzq := congrArg Prod.snd hz
        dsimp [d] at hzq
        exact hp hzq
      · have hq : (forms i).qCoeff ≠ 0 := by
          rcases hnonzero with hp' | hq'
          · exact False.elim (hp hp')
          · exact hq'
        intro hz
        have hzq := congrArg Prod.fst hz
        have hzq' : (forms i).qCoeff = 0 := by simpa [d] using hzq
        exact hq hzq'
    have hlinear_eq (j : ι) :
        (forms j).linearEval d = determinant (forms i) (forms j) := by
      simp [d, AffineForm.linearEval, determinant]
      ring
    have htangent : ∀ j, (forms j).eval x = 0 → (forms j).linearEval d = 0 := by
      intro j hj
      have hdet : determinant (forms i) (forms j) = 0 := by
        by_contra hdet
        exact hxcand (candidate_mem_of_two_vanishing_forms B forms hx i j hdet hix hj)
      rw [hlinear_eq j, hdet]
    obtain ⟨t₁, t₂, ht₁, ht₂, _, hbox₁, hbox₂,
      ⟨j₁, hj₁zero, hj₁lin⟩, ⟨j₂, hj₂zero, hj₂lin⟩, hbound⟩ :=
        lineWalk_bound B forms F hF hformula hsides hx hd htangent
    have hi₁zero : (forms i).eval (linePoint x d t₁) = 0 := by
      rw [AffineForm.eval_linePoint, hix, htangent i hix]
      ring
    have hi₂zero : (forms i).eval (linePoint x d t₂) = 0 := by
      rw [AffineForm.eval_linePoint, hix, htangent i hix]
      ring
    have hdet₁ : determinant (forms i) (forms j₁) ≠ 0 := by
      rw [← hlinear_eq j₁]
      exact hj₁lin
    have hdet₂ : determinant (forms i) (forms j₂) ≠ 0 := by
      rw [← hlinear_eq j₂]
      exact hj₂lin
    have hy₁ : linePoint x d t₁ ∈ B.candidatePoints forms :=
      candidate_mem_of_two_vanishing_forms B forms hbox₁ i j₁ hdet₁ hi₁zero hj₁zero
    have hy₂ : linePoint x d t₂ ∈ B.candidatePoints forms :=
      candidate_mem_of_two_vanishing_forms B forms hbox₂ i j₂ hdet₂ hi₂zero hj₂zero
    rcases le_total (F (linePoint x d t₁)) (F (linePoint x d t₂)) with hle | hle
    · refine ⟨linePoint x d t₂, hy₂, ?_⟩
      exact hbound.trans (max_le hle le_rfl)
    · refine ⟨linePoint x d t₁, hy₁, ?_⟩
      exact hbound.trans (max_le le_rfl hle)

/-- Every point of the box is dominated by an explicit intersection candidate. -/
theorem exists_candidate_dominating {ι : Type*} [Fintype ι]
    (B : Box) (forms : ι → AffineForm) (F : Point → ℝ)
    (hF : ContinuousOn F B.contains)
    (hformula : HasOpenCellFormula B forms F)
    (hsides : B.hasSideForms forms) {x : Point} (hx : x ∈ B.contains) :
    ∃ y, y ∈ B.candidatePoints forms ∧ F x ≤ F y := by
  classical
  by_cases hactive : ∃ i, (forms i).eval x = 0 ∧
      ((forms i).pCoeff ≠ 0 ∨ (forms i).qCoeff ≠ 0)
  · exact active_point_dominating B forms F hF hformula hsides hx hactive
  · let d : Point := (1, 0)
    have hd : d ≠ 0 := by simp [d]
    have htangent : ∀ i, (forms i).eval x = 0 → (forms i).linearEval d = 0 := by
      intro i hi
      have hcoeff : (forms i).pCoeff = 0 ∧ (forms i).qCoeff = 0 := by
        constructor
        · by_contra hp
          exact hactive ⟨i, hi, Or.inl hp⟩
        · by_contra hq
          exact hactive ⟨i, hi, Or.inr hq⟩
      simp [d, AffineForm.linearEval, hcoeff.1]
    obtain ⟨t₁, t₂, ht₁, ht₂, _, hbox₁, hbox₂,
      ⟨j₁, hj₁zero, hj₁lin⟩, ⟨j₂, hj₂zero, hj₂lin⟩, hbound⟩ :=
        lineWalk_bound B forms F hF hformula hsides hx hd htangent
    have hactive₁ : ∃ i, (forms i).eval (linePoint x d t₁) = 0 ∧
        ((forms i).pCoeff ≠ 0 ∨ (forms i).qCoeff ≠ 0) := by
      refine ⟨j₁, hj₁zero, Or.inl ?_⟩
      simpa [d, AffineForm.linearEval] using hj₁lin
    have hactive₂ : ∃ i, (forms i).eval (linePoint x d t₂) = 0 ∧
        ((forms i).pCoeff ≠ 0 ∨ (forms i).qCoeff ≠ 0) := by
      refine ⟨j₂, hj₂zero, Or.inl ?_⟩
      simpa [d, AffineForm.linearEval] using hj₂lin
    obtain ⟨z₁, hz₁, hdom₁⟩ :=
      active_point_dominating B forms F hF hformula hsides hbox₁ hactive₁
    obtain ⟨z₂, hz₂, hdom₂⟩ :=
      active_point_dominating B forms F hF hformula hsides hbox₂ hactive₂
    have hmax : max (F (linePoint x d t₁)) (F (linePoint x d t₂)) ≤
        max (F z₁) (F z₂) :=
      max_le (hdom₁.trans (le_max_left _ _)) (hdom₂.trans (le_max_right _ _))
    have hbound' : F x ≤ max (F z₁) (F z₂) := hbound.trans hmax
    rcases le_total (F z₁) (F z₂) with hle | hle
    · exact ⟨z₂, hz₂, hbound'.trans (max_le hle le_rfl)⟩
    · exact ⟨z₁, hz₁, hbound'.trans (max_le le_rfl hle)⟩

/-- The supremum of the function on the closed box equals its maximum on the
finite Cramer intersection set. -/
theorem sSup_on_box_eq_candidate_sup {ι : Type*} [Fintype ι]
    (B : Box) (forms : ι → AffineForm) (F : Point → ℝ)
    (hF : ContinuousOn F B.contains)
    (hformula : HasOpenCellFormula B forms F)
    (hsides : B.hasSideForms forms) :
    sSup (F '' B.contains) =
      (B.candidatePoints forms).sup'
        (candidatePoints_nonempty B forms hsides) F := by
  classical
  let candidates := B.candidatePoints forms
  have hcan : candidates.Nonempty := candidatePoints_nonempty B forms hsides
  let m := candidates.sup' hcan F
  have hsetNonempty : (F '' B.contains).Nonempty := by
    obtain ⟨y, hy⟩ := hcan
    have hybox := (mem_candidatePoints_iff B forms).mp hy |>.1
    exact ⟨F y, ⟨y, hybox, rfl⟩⟩
  have hbounded : BddAbove (F '' B.contains) := by
    refine ⟨m, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := exists_candidate_dominating B forms F hF hformula hsides hx
    exact hxy.trans (Finset.le_sup' (f := F) hy)
  have hsSupLe : sSup (F '' B.contains) ≤ m := by
    apply csSup_le hsetNonempty
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := exists_candidate_dominating B forms F hF hformula hsides hx
    exact hxy.trans (Finset.le_sup' (f := F) hy)
  have hmLe : m ≤ sSup (F '' B.contains) := by
    apply Finset.sup'_le hcan F
    intro y hy
    have hybox := (mem_candidatePoints_iff B forms).mp hy |>.1
    exact le_csSup hbounded ⟨y, hybox, rfl⟩
  exact le_antisymm hsSupLe (by simpa [m, candidates] using hmLe)

end TDA.Persistence.AffineRatioArrangement
