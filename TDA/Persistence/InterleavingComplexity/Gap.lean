import TDA.Persistence.CoordinateInterleavingDistance
import TDA.Persistence.InterleavingComplexity.Expand
import TDA.Persistence.InterleavingComplexity.Slots

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence
open scoped NNReal ENNReal

variable {n : ℕ} (M : Mask n)

/-- A real-coordinate interleaving of the validated staircase presentations at radius `ε`. -/
def AtRadius (ε : ℝ≥0) : Prop :=
  Nonempty (CoordinateInterleaving ε
    (presentation (left M)).presentedModule
    (presentation (right M)).presentedModule)

/-- The coordinate interleaving distance between the two validated staircase presentations. -/
noncomputable def dist : ℝ≥0∞ :=
  coordinateInterleavingDistance
    (presentation (left M)).presentedModule
    (presentation (right M)).presentedModule

private theorem forward_allowed_iff {ε : ℝ≥0} (hone : 1 ≤ ε) (hthree : ε < 3)
    (a : Matrix (Fin n) (Fin n) F) :
    allowed ε (left M) (right M) a ↔
      ∀ j i, M.banF j i = true → a j i = 0 := by
  have hs : 0 < width n := by unfold width; omega
  constructor
  · intro ha j i hban
    by_contra hzero
    have haji : a j i ≠ 0 := hzero
    have hcost : directedFiniteUpsetCost (m := width n) (l := width n) hs hs
        (realBirth (left M) i) (realBirth (right M) j) ≤ ε :=
      (directedFiniteUpsetCost_le_iff hs hs (realBirth (left M) i)
        (realBirth (right M) j) ε).2 (ha j i haji)
    have hcost' : (if M.banF j i then (3 : ℝ≥0) else 1) ≤ ε := by
      simpa only [forward_cost] using hcost
    rw [hban] at hcost'
    exact False.elim ((not_le_of_gt hthree) hcost')
  · intro hmask j i haji t
    have hban : M.banF j i = false := by
      cases hbit : M.banF j i with
      | false => rfl
      | true => exact False.elim (haji (hmask j i hbit))
    have hcost : directedFiniteUpsetCost (m := width n) (l := width n) hs hs
        (realBirth (left M) i) (realBirth (right M) j) ≤ ε := by
      rw [forward_cost M i j]
      simp [hban, hone]
    exact (directedFiniteUpsetCost_le_iff hs hs (realBirth (left M) i)
      (realBirth (right M) j) ε).1 hcost t

private theorem reverse_allowed_iff {ε : ℝ≥0} (hone : 1 ≤ ε) (hthree : ε < 3)
    (b : Matrix (Fin n) (Fin n) F) :
    allowed ε (right M) (left M) b ↔
      ∀ i j, M.banG i j = true → b i j = 0 := by
  have hs : 0 < width n := by unfold width; omega
  constructor
  · intro hb i j hban
    by_contra hzero
    have hbij : b i j ≠ 0 := hzero
    have hcost : directedFiniteUpsetCost (m := width n) (l := width n) hs hs
        (realBirth (right M) j) (realBirth (left M) i) ≤ ε :=
      (directedFiniteUpsetCost_le_iff hs hs (realBirth (right M) j)
        (realBirth (left M) i) ε).2 (hb i j hbij)
    have hcost' : (if M.banG i j then (3 : ℝ≥0) else 1) ≤ ε := by
      simpa only [reverse_cost] using hcost
    rw [hban] at hcost'
    exact False.elim ((not_le_of_gt hthree) hcost')
  · intro hmask i j hbij t
    have hban : M.banG i j = false := by
      cases hbit : M.banG i j with
      | false => rfl
      | true => exact False.elim (hbij (hmask i j hbit))
    have hcost : directedFiniteUpsetCost (m := width n) (l := width n) hs hs
        (realBirth (right M) j) (realBirth (left M) i) ≤ ε := by
      rw [reverse_cost M i j]
      simp [hban, hone]
    exact (directedFiniteUpsetCost_le_iff hs hs (realBirth (right M) j)
      (realBirth (left M) i) ε).1 hcost t

private theorem matrixPair_iff_inverseOK {ε : ℝ≥0} (hone : 1 ≤ ε) (hthree : ε < 3) :
    MatrixPair ε (left M) (right M) ↔ InverseOK M := by
  constructor
  · rintro ⟨a, b, ha, hb, hba, hab⟩
    exact ⟨a, b, hba, hab, (forward_allowed_iff M hone hthree a).1 ha,
      (reverse_allowed_iff M hone hthree b).1 hb⟩
  · rintro ⟨a, b, hba, hab, hbanF, hbanG⟩
    exact ⟨a, b, (forward_allowed_iff M hone hthree a).2 hbanF,
      (reverse_allowed_iff M hone hthree b).2 hbanG, hba, hab⟩

private theorem matrixPair_of_three {ε : ℝ≥0} (hthree : 3 ≤ ε) :
    MatrixPair ε (left M) (right M) := by
  have hs : 0 < width n := by unfold width; omega
  refine ⟨1, 1, ?_, ?_, by simp, by simp⟩
  · intro j i _ t
    have hcost : directedFiniteUpsetCost (m := width n) (l := width n) hs hs
        (realBirth (left M) i) (realBirth (right M) j) ≤ ε := by
      calc
        _ ≤ 3 := by
          rw [forward_cost M i j]
          split_ifs <;> norm_num
        _ ≤ ε := hthree
    exact (directedFiniteUpsetCost_le_iff hs hs (realBirth (left M) i)
      (realBirth (right M) j) ε).1 hcost t
  · intro i j _ t
    have hcost : directedFiniteUpsetCost (m := width n) (l := width n) hs hs
        (realBirth (right M) j) (realBirth (left M) i) ≤ ε := by
      calc
        _ ≤ 3 := by
          rw [reverse_cost M i j]
          split_ifs <;> norm_num
        _ ≤ ε := hthree
    exact (directedFiniteUpsetCost_le_iff hs hs (realBirth (right M) j)
      (realBirth (left M) i) ε).1 hcost t

private theorem forward_allowed_eq_zero_of_lt_one {ε : ℝ≥0} (hlt : ε < 1)
    {a : Matrix (Fin n) (Fin n) F} (ha : allowed ε (left M) (right M) a) : a = 0 := by
  have hs : 0 < width n := by unfold width; omega
  ext j i
  by_contra hzero
  have haji : a j i ≠ 0 := hzero
  have hcost : directedFiniteUpsetCost (m := width n) (l := width n) hs hs
      (realBirth (left M) i) (realBirth (right M) j) ≤ ε :=
    (directedFiniteUpsetCost_le_iff hs hs (realBirth (left M) i)
      (realBirth (right M) j) ε).2 (ha j i haji)
  have hcost' : (if M.banF j i then (3 : ℝ≥0) else 1) ≤ ε := by
    simpa only [forward_cost] using hcost
  have hcost_min : (1 : ℝ≥0) ≤ if M.banF j i then (3 : ℝ≥0) else 1 := by
    cases M.banF j i <;> norm_num
  exact False.elim ((not_le_of_gt hlt) (hcost_min.trans hcost'))

private theorem radius_pair_iff (ε : ℝ≥0) :
    AtRadius M ε ↔ MatrixPair ε (left M) (right M) := by
  unfold AtRadius
  exact family_iff ε (by unfold width; omega)

/-- The exact witnessed interleaving threshold for a nonempty mask. -/
theorem atRadius_iff (hn : 0 < n) (ε : ℝ≥0) :
    AtRadius M ε ↔ (1 ≤ ε ∧ InverseOK M) ∨ 3 ≤ ε := by
  rw [radius_pair_iff M ε]
  constructor
  · intro hpair
    by_cases hone : (1 : ℝ≥0) ≤ ε
    · by_cases hthree : ε < 3
      · exact Or.inl ⟨hone, (matrixPair_iff_inverseOK M hone hthree).1 hpair⟩
      · exact Or.inr (le_of_not_gt hthree)
    · have hlt : ε < 1 := lt_of_not_ge hone
      obtain ⟨a, b, _ha, _hb, hba, _hab⟩ := hpair
      have ha0 : a = 0 := forward_allowed_eq_zero_of_lt_one M hlt _ha
      let i : Fin n := ⟨0, hn⟩
      have hdiag := congrFun (congrFun hba i) i
      have hzero : (b * a) i i = 0 := by simp [ha0]
      have hone_diag : (1 : Matrix (Fin n) (Fin n) F) i i = 1 := by simp
      rw [hzero, hone_diag] at hdiag
      exact False.elim (zero_ne_one hdiag)
  · rintro (⟨hone, hinv⟩ | hthree)
    · by_cases hlt : ε < 3
      · exact (matrixPair_iff_inverseOK M hone hlt).2 hinv
      · exact matrixPair_of_three M (le_of_not_gt hlt)
    · exact matrixPair_of_three M hthree

/-- The exact coordinate interleaving distance is `1` or `3` according to `InverseOK`. -/
theorem gap (hn : 0 < n) :
    (InverseOK M → dist M = 1) ∧ (¬InverseOK M → dist M = 3) := by
  constructor
  · intro hinv
    change coordinateInterleavingDistance
      (presentation (left M)).presentedModule
      (presentation (right M)).presentedModule = 1
    apply le_antisymm
    · have hw : AtRadius M 1 :=
        (atRadius_iff M hn 1).2 (Or.inl ⟨by norm_num, hinv⟩)
      exact_mod_cast
        coordinateInterleavingDistance_le_of_nonempty (ε := (1 : ℝ≥0)) hw
    · apply (le_coordinateInterleavingDistance_iff (r := (1 : ℝ≥0∞))).2
      intro ε hw
      have hthreshold := (atRadius_iff M hn ε).1 hw
      rcases hthreshold with ⟨hone, _⟩ | hthree
      · exact_mod_cast hone
      · exact_mod_cast (le_trans (by norm_num : (1 : ℝ≥0) ≤ 3) hthree)
  · intro hnot
    change coordinateInterleavingDistance
      (presentation (left M)).presentedModule
      (presentation (right M)).presentedModule = 3
    apply le_antisymm
    · have hw : AtRadius M 3 := (atRadius_iff M hn 3).2 (Or.inr le_rfl)
      exact_mod_cast
        coordinateInterleavingDistance_le_of_nonempty (ε := (3 : ℝ≥0)) hw
    · apply (le_coordinateInterleavingDistance_iff (r := (3 : ℝ≥0∞))).2
      intro ε hw
      have hthreshold := (atRadius_iff M hn ε).1 hw
      rcases hthreshold with ⟨_, hinv⟩ | hthree
      · exact False.elim (hnot hinv)
      · exact_mod_cast hthree

/-- The one-sided estimate cutoff distinguishes the two exact distances. -/
theorem estimate_lt_three_iff (hn : 0 < n) (c y : ℝ≥0∞)
    (hc₁ : 1 ≤ c) (hc₃ : c < 3) (hlo : dist M ≤ y)
    (hhi : y ≤ c * dist M) :
    y < 3 ↔ InverseOK M := by
  have hgap := gap M hn
  constructor
  · intro hy
    by_contra hnot
    have hdist : dist M = 3 := hgap.2 hnot
    rw [hdist] at hlo
    exact (not_lt_of_ge hlo) hy
  · intro hinv
    have hdist : dist M = 1 := hgap.1 hinv
    rw [hdist] at hhi
    have hyc : y ≤ c := by simpa using hhi
    exact lt_of_le_of_lt hyc hc₃

end TDA.Persistence.InterleavingComplexity
