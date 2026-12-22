import TDA.Persistence.AffineLineSlopeInterceptEntrance
import TDA.Persistence.AffineSwitchPushOrder
import TDA.Persistence.MatrixPresentationSliceOrderIso
import TDA.Persistence.MatrixPresentationSliceTemplateBase
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

universe u

namespace TDA.Persistence.MatrixPresentation.Internal

private noncomputable def pairGrade (z : ℝ × ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then z.1 else z.2

private noncomputable def lineHeight (p : ℝ × ℝ) (hp : 0 < p.1) (z : ℝ × ℝ) : ℝ :=
  (PositiveAffineLine.slopeIntercept p.1 p.2 hp).val.entrance (pairGrade z)

private theorem pairGrade_of_coordinates (z : Fin 2 → ℝ) :
    pairGrade (z 0, z 1) = z := by
  funext i
  fin_cases i <;> simp [pairGrade]

private theorem lineHeight_of_grade (p : ℝ × ℝ) (hp : 0 < p.1)
    (z : Fin 2 → ℝ) :
    lineHeight p hp (z 0, z 1) =
      (PositiveAffineLine.slopeIntercept p.1 p.2 hp).val.entrance z := by
  unfold lineHeight
  rw [pairGrade_of_coordinates]

private theorem lineHeight_eq_push (p : ℝ × ℝ) (hp : 0 < p.1) (z : ℝ × ℝ) :
    lineHeight p hp z = (max 1 p.1 / p.1) * AffineSwitch.push z p -
      PositiveAffineLine.slopeInterceptConstant p.1 p.2 := by
  simpa [lineHeight, pairGrade, AffineSwitch.push] using
    (PositiveAffineLine.slopeIntercept_entrance p.1 p.2 hp (pairGrade z))

private theorem sign_mul_pos (a x : ℝ) (ha : 0 < a) :
    SignType.sign (a * x) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg (mul_neg_of_pos_of_neg ha hx), sign_neg hx]
  · simp
  · rw [sign_pos (mul_pos ha hx), sign_pos hx]

private theorem lineHeight_sign_sub_eq {S : Finset (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hp : 0 < p.1) (hq : 0 < q.1) (hcell : AffineSwitch.SameCell S p q)
    {u v : ℝ × ℝ} (hu : u ∈ S) (hv : v ∈ S) :
    SignType.sign (lineHeight p hp u - lineHeight p hp v) =
      SignType.sign (lineHeight q hq u - lineHeight q hq v) := by
  have hpush := AffineSwitch.SameCell.sign_push_sub_eq hcell ⟨u, hu⟩ ⟨v, hv⟩
  have hAp : 0 < max 1 p.1 / p.1 := div_pos
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hp
  have hAq : 0 < max 1 q.1 / q.1 := div_pos
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hq
  have hpDiff : lineHeight p hp u - lineHeight p hp v =
      (max 1 p.1 / p.1) * (AffineSwitch.push u p - AffineSwitch.push v p) := by
    rw [lineHeight_eq_push, lineHeight_eq_push]
    ring
  have hqDiff : lineHeight q hq u - lineHeight q hq v =
      (max 1 q.1 / q.1) * (AffineSwitch.push u q - AffineSwitch.push v q) := by
    rw [lineHeight_eq_push, lineHeight_eq_push]
    ring
  rw [hpDiff, hqDiff, sign_mul_pos _ _ hAp, hpush, sign_mul_pos _ _ hAq]

/-- The projected entrance heights of all grades have the same order, including ties,
at any two points in one affine-switch cell. -/
theorem exists_orderIso_affine_grade_heights
    {k : Type u} [Field k] {g r : ℕ}
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) (p q : ℝ × ℝ)
    (hp : 0 < p.1) (hq : 0 < q.1)
    (hcell : AffineSwitch.SameCell X.affineGradeSet p q) :
    ∃ φ : ℝ ≃o ℝ,
      (∀ j, φ ((PositiveAffineLine.slopeIntercept p.1 p.2 hp).val.entrance
          (X.generatorGrade j)) =
        (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
          (X.generatorGrade j)) ∧
      (∀ i, φ ((PositiveAffineLine.slopeIntercept p.1 p.2 hp).val.entrance
          (X.relationGrade i)) =
        (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
          (X.relationGrade i)) := by
  classical
  let S := X.affineGradeSet
  let H₁ : ℝ × ℝ → ℝ := lineHeight p hp
  let H₂ : ℝ × ℝ → ℝ := lineHeight q hq
  let A := S.image H₁
  let B := S.image H₂
  let chooseGrade (x : A) := Classical.choose (Finset.mem_image.mp x.property)
  have chooseGrade_spec (x : A) :
      chooseGrade x ∈ S ∧ H₁ (chooseGrade x) = x.1 :=
    Classical.choose_spec (Finset.mem_image.mp x.property)
  let f (x : A) : B :=
    ⟨H₂ (chooseGrade x), Finset.mem_image.mpr ⟨chooseGrade x,
      (chooseGrade_spec x).1, rfl⟩⟩
  have hf : StrictMono f := by
    intro x y hxy
    change H₂ (chooseGrade x) < H₂ (chooseGrade y)
    have hxy₁ : H₁ (chooseGrade x) < H₁ (chooseGrade y) := by
      rw [(chooseGrade_spec x).2, (chooseGrade_spec y).2]
      exact hxy
    have hs := lineHeight_sign_sub_eq hp hq hcell
      (chooseGrade_spec x).1 (chooseGrade_spec y).1
    have hs₁ : SignType.sign
        (H₁ (chooseGrade x) - H₁ (chooseGrade y)) = -1 :=
      sign_neg (sub_neg.mpr hxy₁)
    have hs₂ : SignType.sign
        (H₂ (chooseGrade x) - H₂ (chooseGrade y)) = -1 := hs.symm.trans hs₁
    exact sub_neg.mp (sign_eq_neg_one_iff.mp hs₂)
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, hzS, hzY⟩ := Finset.mem_image.mp y.property
    let x : A := ⟨H₁ z, Finset.mem_image.mpr ⟨z, hzS, rfl⟩⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change H₂ (chooseGrade x) = y.1
    have htie : H₁ (chooseGrade x) = H₁ z := by
      rw [(chooseGrade_spec x).2]
    have hs := lineHeight_sign_sub_eq hp hq hcell
      (chooseGrade_spec x).1 hzS
    have hzero : SignType.sign
        (H₁ (chooseGrade x) - H₁ z) = 0 := by rw [htie]; simp
    have hzero' : SignType.sign (H₂ (chooseGrade x) - H₂ z) = 0 := hs.symm.trans hzero
    have heq : H₂ (chooseGrade x) = H₂ z :=
      sub_eq_zero.mp (sign_eq_zero_iff.mp hzero')
    exact heq.trans hzY
  let e : A ≃o B := hf.orderIsoOfSurjective f hfsurj
  have e_apply_grade (z : ℝ × ℝ) (hz : z ∈ S) :
      (e ⟨H₁ z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩).1 = H₂ z := by
    let x : A := ⟨H₁ z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
    change H₂ (chooseGrade x) = H₂ z
    have hx : H₁ (chooseGrade x) = H₁ z := (chooseGrade_spec x).2
    have hs := lineHeight_sign_sub_eq hp hq hcell
      (chooseGrade_spec x).1 hz
    have hzero : SignType.sign
        (H₁ (chooseGrade x) - H₁ z) = 0 := by
      rw [hx]
      simp
    have hzero' : SignType.sign
        (H₂ (chooseGrade x) - H₂ z) = 0 :=
      hs.symm.trans hzero
    exact sub_eq_zero.mp (sign_eq_zero_iff.mp hzero')
  let eA := S.image H₁ |>.orderIsoOfFin rfl
  let pseq : Fin A.card → ℝ := fun i => (eA i).1
  let qseq : Fin A.card → ℝ := fun i => (e (eA i)).1
  have hpseq : StrictMono pseq := by
    intro i j hij
    exact eA.strictMono hij
  have hqseq : StrictMono qseq := by
    intro i j hij
    exact e.strictMono (eA.strictMono hij)
  obtain ⟨φ, hφ⟩ := Internal.exists_orderIso_fin A.card pseq qseq hpseq hqseq
  have hφPair : ∀ z ∈ S, φ (H₁ z) = H₂ z := by
    intro z hz
    let x : A := ⟨H₁ z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
    obtain ⟨i, hi⟩ := eA.surjective x
    have hφi : φ (eA i).1 = (e (eA i)).1 := by
      simpa [pseq, qseq] using hφ i
    have hleft : (eA i).1 = H₁ z := by
      simpa [x] using congrArg Subtype.val hi
    calc
      φ (H₁ z) = φ (eA i).1 := congrArg φ hleft.symm
      _ = (e (eA i)).1 := hφi
      _ = H₂ z := by rw [hi]; exact e_apply_grade z hz
  refine ⟨φ, ?_, ?_⟩
  · intro j
    have hz : (X.generatorGrade j 0, X.generatorGrade j 1) ∈ S := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    simpa only [H₁, H₂, lineHeight_of_grade] using
      hφPair (X.generatorGrade j 0, X.generatorGrade j 1) hz
  · intro i
    have hz : (X.relationGrade i 0, X.relationGrade i 1) ∈ S := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simpa only [H₁, H₂, lineHeight_of_grade] using
      hφPair (X.relationGrade i 0, X.relationGrade i 1) hz

end TDA.Persistence.MatrixPresentation.Internal
