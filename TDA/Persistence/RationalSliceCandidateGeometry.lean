import TDA.Persistence.CompactSliceCandidateArrangement
import TDA.Persistence.ExecutableList
import TDA.Persistence.RationalSliceCandidateIntersection
import TDA.Persistence.RationalPresentationInput
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open AffineRatioArrangement

private abbrev RawPresentation := RationalPresentationInput.RawPresentation
private abbrev RawInput := RationalPresentationInput.RawInput
private abbrev ValidatedInput := RationalPresentationInput.ValidatedInput

private instance : Ord (ℚ × ℚ) := lexOrd
private instance : Ord (ℚ × ℚ × ℚ) := lexOrd

private def RationalAffineForm.toSwitch (f : RationalAffineForm) : AffineSwitch.Form :=
  ⟨f.pCoeff, f.qCoeff, f.const⟩

private def RationalAffineForm.add (f g : RationalAffineForm) : RationalAffineForm :=
  ⟨f.pCoeff + g.pCoeff, f.qCoeff + g.qCoeff, f.const + g.const⟩

private def RationalAffineForm.sub (f g : RationalAffineForm) : RationalAffineForm :=
  ⟨f.pCoeff - g.pCoeff, f.qCoeff - g.qCoeff, f.const - g.const⟩

private def RationalAffineForm.scale (a : ℚ) (f : RationalAffineForm) : RationalAffineForm :=
  ⟨a * f.pCoeff, a * f.qCoeff, a * f.const⟩

private def rationalChartForm (f : RationalAffineForm) : RationalAffineForm :=
  ⟨f.pCoeff - f.const, f.qCoeff, f.const⟩

private def rationalPushCut (s : ℚ × ℚ) : RationalAffineForm :=
  ⟨s.1, 1, -s.2⟩

private def rationalBranch (s : ℚ × ℚ) (b : Bool) : RationalAffineForm :=
  if b then ⟨s.1, 0, 0⟩ else ⟨0, -1, s.2⟩

private def rationalDenominator (b : Bool) : ℚ := if b then 2 else 1

private def rationalSwitchForm (u v w x : ℚ × ℚ)
    (bu bv bw bx d e plus : Bool) : RationalAffineForm :=
  let f := ((rationalBranch u bu).sub (rationalBranch v bv)).scale
    (rationalDenominator e)
  let g := ((rationalBranch w bw).sub (rationalBranch x bx)).scale
    (rationalDenominator d)
  if plus then f.add g else f.sub g

private def boolValues : List Bool := [false, true]

private structure SwitchFlags where
  bu : Bool
  bv : Bool
  bw : Bool
  bx : Bool
  d : Bool
  e : Bool
  plus : Bool

private def switchFlags : List SwitchFlags :=
  (((boolValues.product (boolValues.product boolValues)).product
      (boolValues.product (boolValues.product (boolValues.product boolValues)))).map
    fun c => ⟨c.1.1, c.1.2.1, c.1.2.2,
      c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩)

private theorem switchFlags_complete (f : SwitchFlags) : f ∈ switchFlags := by
  unfold switchFlags
  apply List.mem_map.mpr
  refine ⟨((f.bu, (f.bv, f.bw)), (f.bx, (f.d, (f.e, f.plus)))), ?_, rfl⟩
  simp [boolValues]

private def gradeQuadruples (grades : List (ℚ × ℚ)) :=
  grades.product (grades.product (grades.product grades))

/-- The chart switches for all ordered grade quadruples and branch choices. -/
def rationalSwitchForms (grades : List (ℚ × ℚ)) : List RationalAffineForm :=
  (gradeQuadruples grades).flatMap fun uvwx =>
    switchFlags.map fun b =>
      rationalChartForm (rationalSwitchForm uvwx.1 uvwx.2.1 uvwx.2.2.1 uvwx.2.2.2
        b.bu b.bv b.bw b.bx b.d b.e b.plus)

private theorem rationalSwitchForms_mem (grades : List (ℚ × ℚ))
    (u v w x : ℚ × ℚ) (hu : u ∈ grades) (hv : v ∈ grades)
    (hw : w ∈ grades) (hx : x ∈ grades) (b : SwitchFlags) :
    rationalChartForm (rationalSwitchForm u v w x b.bu b.bv b.bw b.bx b.d b.e b.plus)
      ∈ rationalSwitchForms grades := by
  unfold rationalSwitchForms
  apply List.mem_flatMap.mpr
  refine ⟨(u, (v, (w, x))), ?_, ?_⟩
  · simp [gradeQuadruples, hu, hv, hw, hx]
  · exact List.mem_map.mpr ⟨b, switchFlags_complete b, rfl⟩

private theorem rationalSwitchForms_exists {grades : List (ℚ × ℚ)}
    {r : RationalAffineForm} (hr : r ∈ rationalSwitchForms grades) :
    ∃ u v w x, u ∈ grades ∧ v ∈ grades ∧ w ∈ grades ∧ x ∈ grades ∧
      ∃ b ∈ switchFlags,
        rationalChartForm (rationalSwitchForm u v w x
          b.bu b.bv b.bw b.bx b.d b.e b.plus) = r := by
  unfold rationalSwitchForms gradeQuadruples at hr
  rcases List.mem_flatMap.mp hr with ⟨quad, hquad, hflags⟩
  rcases List.mem_map.mp hflags with ⟨b, hb, hform⟩
  have hprod1 := List.mem_product.mp hquad
  have hu : quad.1 ∈ grades := hprod1.1
  have hprod2 := List.mem_product.mp hprod1.2
  have hv : quad.2.1 ∈ grades := hprod2.1
  have hprod3 := List.mem_product.mp hprod2.2
  have hw : quad.2.2.1 ∈ grades := hprod3.1
  have hx : quad.2.2.2 ∈ grades := hprod3.2
  exact ⟨quad.1, quad.2.1, quad.2.2.1, quad.2.2.2,
    hu, hv, hw, hx, b, hb, hform⟩

private def rawPresentationGradePoints (X : RawPresentation) : List (ℚ × ℚ) :=
  (List.finRange X.generatorCount).map
      (fun j => (X.generatorGrade j 0, X.generatorGrade j 1)) ++
    (List.finRange X.relationCount).map
      (fun i => (X.relationGrade i 0, X.relationGrade i 1))

/-- The grade coordinates of all generator and relation occurrences in both inputs. -/
def rawGradePoints (I : RationalPresentationInput.RawInput) : List (ℚ × ℚ) :=
  rawPresentationGradePoints I.left ++ rawPresentationGradePoints I.right

private def castPoint (z : ℚ × ℚ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

private theorem mem_rawPresentationGradePoints_cast_iff
    (X : RationalPresentationInput.ValidatedPresentation) (z : ℝ × ℝ) :
    z ∈ (rawPresentationGradePoints X.raw).map castPoint ↔
      z ∈ X.toMatrixPresentation.affineGradeSet := by
  constructor
  · intro hz
    rcases List.mem_map.mp hz with ⟨q, hq, hcast⟩
    rcases List.mem_append.mp hq with hgen | hrel
    · rcases List.mem_map.mp hgen with ⟨j, hj, hval⟩
      have hcast' : castPoint
          (X.raw.generatorGrade j 0, X.raw.generatorGrade j 1) = z := by
        simpa [hval] using hcast
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_univ _, ?_⟩
      simpa [MatrixPresentation.affineGradeSet,
        RationalPresentationInput.ValidatedPresentation.toMatrixPresentation,
        MatrixPresentation.generatorGrade, castPoint] using hcast'
    · rcases List.mem_map.mp hrel with ⟨i, hi, hval⟩
      have hcast' : castPoint
          (X.raw.relationGrade i 0, X.raw.relationGrade i 1) = z := by
        simpa [hval] using hcast
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      simpa [MatrixPresentation.affineGradeSet,
        RationalPresentationInput.ValidatedPresentation.toMatrixPresentation,
        MatrixPresentation.relationGrade, castPoint] using hcast'
  · intro hz
    rcases Finset.mem_union.mp hz with hgen | hrel
    · rcases Finset.mem_image.mp hgen with ⟨j, _, hval⟩
      rw [rawPresentationGradePoints, List.map_append]
      apply List.mem_append.mpr
      apply Or.inl
      apply List.mem_map.mpr
      refine ⟨(X.raw.generatorGrade j 0, X.raw.generatorGrade j 1),
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      simpa [MatrixPresentation.affineGradeSet,
        RationalPresentationInput.ValidatedPresentation.toMatrixPresentation,
        MatrixPresentation.generatorGrade, castPoint] using hval
    · rcases Finset.mem_image.mp hrel with ⟨i, _, hval⟩
      rw [rawPresentationGradePoints, List.map_append]
      apply List.mem_append.mpr
      apply Or.inr
      change z ∈ ((List.finRange X.raw.relationCount).map
        (fun i => (X.raw.relationGrade i 0, X.raw.relationGrade i 1))).map castPoint
      apply List.mem_map.mpr
      refine ⟨(X.raw.relationGrade i 0, X.raw.relationGrade i 1),
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      simpa [MatrixPresentation.affineGradeSet,
        RationalPresentationInput.ValidatedPresentation.toMatrixPresentation,
        MatrixPresentation.relationGrade, castPoint] using hval

private theorem mem_rawGradePoints_cast_iff (X : ValidatedInput) (z : ℝ × ℝ) :
    z ∈ (rawGradePoints ⟨X.left.raw, X.right.raw⟩).map castPoint ↔
      z ∈ X.left.toMatrixPresentation.affineGradeSet ∪
        X.right.toMatrixPresentation.affineGradeSet := by
  simp only [rawGradePoints, List.map_append, List.mem_append]
  constructor
  · rintro (hz | hz)
    · exact Finset.mem_union_left _
        ((mem_rawPresentationGradePoints_cast_iff X.left z).mp hz)
    · exact Finset.mem_union_right _
        ((mem_rawPresentationGradePoints_cast_iff X.right z).mp hz)
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Or.inl ((mem_rawPresentationGradePoints_cast_iff X.left z).mpr hz)
    · exact Or.inr ((mem_rawPresentationGradePoints_cast_iff X.right z).mpr hz)

private def maxQList : List ℚ → ℚ
  | [] => 0
  | a :: l => max a (maxQList l)

private theorem maxQList_nonneg (l : List ℚ) : 0 ≤ maxQList l := by
  induction l with
  | nil => simp [maxQList]
  | cons a l ih => exact le_trans ih (le_max_right _ _)

private theorem le_maxQList_of_mem {a : ℚ} {l : List ℚ} (ha : a ∈ l) :
    a ≤ maxQList l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_max_left _ _
    · exact le_trans (ih ha) (le_max_right _ _)

private theorem cast_maxQList_le (l : List ℚ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a ∈ l, (a : ℝ) ≤ b) : ((maxQList l : ℚ) : ℝ) ≤ b := by
  induction l with
  | nil => simpa [maxQList] using hb
  | cons a l ih =>
    simp only [maxQList, Rat.cast_max]
    refine max_le (h a (by simp)) (ih ?_)
    intro x hx
    exact h x (by simp [hx])

private theorem maxQList_finRange_cast {n : ℕ} (f : Fin n → ℚ) :
    ((maxQList ((List.finRange n).map f) : ℚ) : ℝ) =
      Finset.univ.fold max 0 (fun i : Fin n => (f i : ℝ)) := by
  apply le_antisymm
  · apply cast_maxQList_le
    · exact (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
    · intro a ha
      rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
      exact (Finset.le_fold_max (f i : ℝ)).mpr
        (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)
  · apply (Finset.fold_max_le ((maxQList ((List.finRange n).map f) : ℚ) : ℝ)).mpr
    refine ⟨by exact_mod_cast maxQList_nonneg ((List.finRange n).map f), ?_⟩
    intro i _
    exact_mod_cast le_maxQList_of_mem
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private def presentationGradeRadiusQ (X : RawPresentation) : ℚ :=
  max
    (maxQList ((List.finRange X.generatorCount).map
      (fun j => max |X.generatorGrade j 0| |X.generatorGrade j 1|)))
    (maxQList ((List.finRange X.relationCount).map
      (fun i => max |X.relationGrade i 0| |X.relationGrade i 1|)))

private theorem presentationGradeRadiusQ_nonneg (X : RawPresentation) :
    0 ≤ presentationGradeRadiusQ X := by
  exact le_trans (maxQList_nonneg _) (le_max_left _ _)

private theorem presentationGradeRadiusQ_cast
    (X : RationalPresentationInput.ValidatedPresentation) :
    ((presentationGradeRadiusQ X.raw : ℚ) : ℝ) =
      compactSlicePresentationGradeRadius X.toMatrixPresentation := by
  simp [presentationGradeRadiusQ, compactSlicePresentationGradeRadius,
    maxQList_finRange_cast,
    RationalPresentationInput.ValidatedPresentation.toMatrixPresentation]

/-- The compact chart shear bound of a raw input. -/
def rationalShearBound (I : RationalPresentationInput.RawInput) : ℚ :=
  1 + max (presentationGradeRadiusQ I.left) (presentationGradeRadiusQ I.right)

private theorem maxQList_eq_foldr (xs : List ℚ) : maxQList xs = xs.foldr max 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [maxQList, List.foldr_cons, ih]

/-- The shear bound computed by folding the four lists of grade radii. -/
theorem rationalShearBound_eq_foldr (I : RationalPresentationInput.RawInput) :
    rationalShearBound I =
      let radius := fun (X : RationalPresentationInput.RawPresentation) =>
        max (((List.finRange X.generatorCount).map fun j =>
            max |X.generatorGrade j 0| |X.generatorGrade j 1|).foldr max 0)
          (((List.finRange X.relationCount).map fun i =>
            max |X.relationGrade i 0| |X.relationGrade i 1|).foldr max 0)
      1 + max (radius I.left) (radius I.right) := by
  simp only [rationalShearBound, presentationGradeRadiusQ, maxQList_eq_foldr]

private theorem rationalShearBound_nonneg (I : RawInput) : 0 ≤ rationalShearBound I := by
  have h := presentationGradeRadiusQ_nonneg I.left
  unfold rationalShearBound
  linarith [le_max_left (presentationGradeRadiusQ I.left) (presentationGradeRadiusQ I.right)]

private theorem rationalShearBound_cast (X : ValidatedInput) :
    ((rationalShearBound ⟨X.left.raw, X.right.raw⟩ : ℚ) : ℝ) =
      compactSliceShearBound X.left.toMatrixPresentation X.right.toMatrixPresentation := by
  simp [rationalShearBound, compactSliceShearBound,
    compactSliceGradeRadius, presentationGradeRadiusQ_cast]

private def rationalBoxContains (I : RawInput) (z : ℚ × ℚ) : Prop :=
  0 ≤ z.1 ∧ z.1 ≤ 1 ∧ -(rationalShearBound I) ≤ z.2 ∧ z.2 ≤ rationalShearBound I

private def rationalBoxContainsBool (I : RawInput) (z : ℚ × ℚ) : Bool :=
  decide (0 ≤ z.1) && (decide (z.1 ≤ 1) &&
    (decide (-(rationalShearBound I) ≤ z.2) && decide (z.2 ≤ rationalShearBound I)))

private theorem rationalBoxContainsBool_eq_true_iff (I : RawInput) (z : ℚ × ℚ) :
    rationalBoxContainsBool I z = true ↔ rationalBoxContains I z := by
  simp [rationalBoxContainsBool, rationalBoxContains]

private theorem rationalBox_cast_iff (X : ValidatedInput) (z : ℚ × ℚ) :
    rationalBoxContains ⟨X.left.raw, X.right.raw⟩ z ↔
      castPoint z ∈ (compactSliceCandidateBox X.left.toMatrixPresentation
        X.right.toMatrixPresentation).contains := by
  change (0 ≤ z.1 ∧ z.1 ≤ 1 ∧
      -(rationalShearBound ⟨X.left.raw, X.right.raw⟩) ≤ z.2 ∧
        z.2 ≤ rationalShearBound ⟨X.left.raw, X.right.raw⟩) ↔
    (0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ 1 ∧
      -(compactSliceShearBound X.left.toMatrixPresentation X.right.toMatrixPresentation) ≤
        (z.2 : ℝ) ∧
        (z.2 : ℝ) ≤ compactSliceShearBound X.left.toMatrixPresentation X.right.toMatrixPresentation)
  have hb : ((rationalShearBound ⟨X.left.raw, X.right.raw⟩ : ℚ) : ℝ) =
      compactSliceShearBound X.left.toMatrixPresentation X.right.toMatrixPresentation :=
    rationalShearBound_cast X
  constructor
  · rintro ⟨hp0, hp1, hq0, hq1⟩
    refine ⟨by exact_mod_cast hp0, by exact_mod_cast hp1, ?_, ?_⟩
    · have hq0' : ((-(rationalShearBound ⟨X.left.raw, X.right.raw⟩) : ℚ) : ℝ) ≤
          (z.2 : ℝ) := by exact_mod_cast hq0
      simpa [Rat.cast_neg, hb] using hq0'
    · have hq1' : (z.2 : ℝ) ≤
          ((rationalShearBound ⟨X.left.raw, X.right.raw⟩ : ℚ) : ℝ) := by exact_mod_cast hq1
      simpa [hb] using hq1'
  · rintro ⟨hp0, hp1, hq0, hq1⟩
    refine ⟨by exact_mod_cast hp0, by exact_mod_cast hp1, ?_, ?_⟩
    · have hq0' : ((-(rationalShearBound ⟨X.left.raw, X.right.raw⟩) : ℚ) : ℝ) ≤
          (z.2 : ℝ) := by
        simpa [Rat.cast_neg, hb] using hq0
      exact_mod_cast hq0'
    · have hq1' : (z.2 : ℝ) ≤
          ((rationalShearBound ⟨X.left.raw, X.right.raw⟩ : ℚ) : ℝ) := by
        simpa [hb] using hq1
      exact_mod_cast hq1'

private def rationalCutForms (I : RawInput) : List RationalAffineForm :=
  [rationalChartForm ⟨1, 0, -1⟩] ++
    (rawGradePoints I).map (fun s => rationalChartForm (rationalPushCut s)) ++
    rationalSwitchForms (rawGradePoints I)

private def rationalBoxSides (I : RawInput) : List RationalAffineForm :=
  [⟨1, 0, 0⟩, ⟨-1, 0, 1⟩, ⟨0, 1, rationalShearBound I⟩,
    ⟨0, -1, rationalShearBound I⟩]

private def candidateFormsRaw (I : RawInput) : List RationalAffineForm :=
  [⟨1, 0, -(1 / 2 : ℚ)⟩] ++ rationalCutForms I ++ rationalBoxSides I

private def RationalAffineForm.toTuple (f : RationalAffineForm) : ℚ × ℚ × ℚ :=
  (f.pCoeff, f.qCoeff, f.const)

private def tupleToRationalAffineForm (t : ℚ × ℚ × ℚ) : RationalAffineForm :=
  ⟨t.1, t.2.1, t.2.2⟩

private theorem RationalAffineForm.toTuple_injective {f g : RationalAffineForm}
    (h : f.toTuple = g.toTuple) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The rational affine cuts and the four sides of the compact chart box. -/
def candidateForms (I : RationalPresentationInput.RawInput) : List RationalAffineForm :=
  (TDA.Persistence.uniqueStable ((candidateFormsRaw I).map RationalAffineForm.toTuple)).map
    tupleToRationalAffineForm

private theorem candidateForms_mem_iff (I : RawInput) (f : RationalAffineForm) :
    f ∈ candidateForms I ↔ f ∈ candidateFormsRaw I := by
  constructor
  · intro hf
    rcases List.mem_map.mp hf with ⟨t, ht, htf⟩
    have htuple : t = f.toTuple := by
      have h := congrArg RationalAffineForm.toTuple htf
      simpa [tupleToRationalAffineForm, RationalAffineForm.toTuple] using h
    rw [htuple] at ht
    have ht' := (TDA.Persistence.mem_uniqueStable f.toTuple
      ((candidateFormsRaw I).map RationalAffineForm.toTuple)).mp ht
    rcases List.mem_map.mp ht' with ⟨r, hr, hrf⟩
    have hrf' : r = f := RationalAffineForm.toTuple_injective hrf
    simpa [hrf'] using hr
  · intro hf
    have hmapped : f.toTuple ∈ (candidateFormsRaw I).map RationalAffineForm.toTuple :=
      List.mem_map.mpr ⟨f, hf, rfl⟩
    have hunique := (TDA.Persistence.mem_uniqueStable f.toTuple
      ((candidateFormsRaw I).map RationalAffineForm.toTuple)).2 hmapped
    exact List.mem_map.mpr ⟨f.toTuple, hunique, by simp [tupleToRationalAffineForm,
      RationalAffineForm.toTuple]⟩

private def candidatePointsRaw (I : RawInput) : List (ℚ × ℚ) :=
  ((candidateForms I).flatMap fun f =>
    (candidateForms I).filterMap fun g =>
      if h : rationalDeterminant f g = 0 then none else some (candidateIntersection f g))
    |>.filter (rationalBoxContainsBool I)

/-- The exact rational intersections in the compact chart box, with each point retained once.
Defined for every raw input; for validated input, their casts are exactly the real candidates. -/
def candidatePoints (I : RationalPresentationInput.RawInput) : List (ℚ × ℚ) :=
  TDA.Persistence.uniqueStable (candidatePointsRaw I)

private theorem candidatePoints_mem_iff (I : RawInput) (z : ℚ × ℚ) :
    z ∈ candidatePoints I ↔
      rationalBoxContains I z ∧
        ∃ f ∈ candidateForms I, ∃ g ∈ candidateForms I,
          rationalDeterminant f g ≠ 0 ∧ candidateIntersection f g = z := by
  have huniq := TDA.Persistence.mem_uniqueStable z (candidatePointsRaw I)
  change z ∈ TDA.Persistence.uniqueStable (candidatePointsRaw I) ↔ _
  rw [huniq]
  simp [candidatePointsRaw, List.mem_filter, List.mem_flatMap, List.mem_filterMap,
    candidateIntersection, rationalBoxContainsBool_eq_true_iff, and_comm]

private theorem rationalSwitchForm_flip (u v w x : ℚ × ℚ)
    (bu bv bw bx d e : Bool) :
    rationalSwitchForm u v w x bu bv bw bx d e false =
      rationalSwitchForm u v x w bu bv bx bw d e true := by
  simp only [rationalSwitchForm, Bool.false_eq_true, ↓reduceIte,
    RationalAffineForm.sub, RationalAffineForm.scale, RationalAffineForm.add]
  congr 1 <;> ring

/-- A switch is a sum of two independently scaled branch differences. -/
theorem mem_rationalSwitchForms_iff (s : List (ℚ × ℚ)) (f : RationalAffineForm) :
    f ∈ rationalSwitchForms s ↔
      let branch := fun (p : ℚ × ℚ) (b : Bool) =>
        if b then (⟨p.1, 0, 0⟩ : RationalAffineForm) else ⟨0, -1, p.2⟩
      let part := fun (a b : RationalAffineForm) (flag : Bool) =>
        let d : ℚ := if flag then 2 else 1
        (⟨d * (a.pCoeff - b.pCoeff), d * (a.qCoeff - b.qCoeff),
          d * (a.const - b.const)⟩ : RationalAffineForm)
      let allowed := fun t => ∃ u ∈ s, ∃ v ∈ s, ∃ bu bv d,
        part (branch u bu) (branch v bv) d = t
      ∃ a b : RationalAffineForm, allowed a ∧ allowed b ∧
        (⟨a.pCoeff + b.pCoeff - (a.const + b.const), a.qCoeff + b.qCoeff,
          a.const + b.const⟩ : RationalAffineForm) = f := by
  constructor
  · intro h
    obtain ⟨u, v, w, x, hu, hv, hw, hx, b, -, rfl⟩ := rationalSwitchForms_exists h
    rcases b with ⟨bu, bv, bw, bx, d, e, plus⟩
    cases plus
    · simp only [rationalSwitchForm_flip]
      exact ⟨_, _, ⟨u, hu, v, hv, bu, bv, e, rfl⟩, ⟨x, hx, w, hw, bx, bw, d, rfl⟩, rfl⟩
    · exact ⟨_, _, ⟨u, hu, v, hv, bu, bv, e, rfl⟩, ⟨w, hw, x, hx, bw, bx, d, rfl⟩, rfl⟩
  · rintro ⟨a, b, ⟨u, hu, v, hv, bu, bv, e, rfl⟩, ⟨w, hw, x, hx, bw, bx, d, rfl⟩, rfl⟩
    exact rationalSwitchForms_mem s u v w x hu hv hw hx ⟨bu, bv, bw, bx, d, e, true⟩

/-- Membership separates the fixed cuts and box sides from grade-dependent cuts. -/
theorem mem_candidateForms_iff (I : RationalPresentationInput.RawInput)
    (f : RationalAffineForm) :
    f ∈ candidateForms I ↔
      f ∈ [⟨1, 0, -(1 / 2)⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩,
        ⟨0, 1, rationalShearBound I⟩, ⟨0, -1, rationalShearBound I⟩] ∨
      (∃ p ∈ rawGradePoints I, (⟨p.1 - -p.2, 1, -p.2⟩ : RationalAffineForm) = f) ∨
      f ∈ rationalSwitchForms (rawGradePoints I) := by
  rw [candidateForms_mem_iff]
  have h : rationalChartForm ⟨1, 0, -1⟩ = ⟨2, 0, -1⟩ := by
    norm_num [rationalChartForm]
  simp only [candidateFormsRaw, rationalCutForms, rationalBoxSides, h,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
  simp only [rationalChartForm, rationalPushCut, or_assoc, or_left_comm, or_comm]

/-- Candidate forms for any raw input contain no repeated affine forms. -/
theorem candidateForms_nodup (I : RationalPresentationInput.RawInput) :
    (candidateForms I).Nodup := by
  apply List.Nodup.map _ (nodup_uniqueStable _)
  intro x y h
  exact congrArg RationalAffineForm.toTuple h

/-- Candidate points for any raw input contain no repeated points. -/
theorem candidatePoints_nodup (I : RationalPresentationInput.RawInput) :
    (candidatePoints I).Nodup :=
  nodup_uniqueStable _

/-- The rational box bounds and a transversal pair of cuts characterize candidate points. -/
theorem mem_candidatePoints_iff (I : RationalPresentationInput.RawInput) (z : ℚ × ℚ) :
    z ∈ candidatePoints I ↔
      (0 ≤ z.1 ∧ z.1 ≤ 1 ∧
        -rationalShearBound I ≤ z.2 ∧ z.2 ≤ rationalShearBound I) ∧
      ∃ f ∈ candidateForms I, ∃ g ∈ candidateForms I,
        rationalDeterminant f g ≠ 0 ∧ candidateIntersection f g = z :=
  candidatePoints_mem_iff I z

private theorem rationalSwitchForm_toSwitch (u v w x : ℚ × ℚ)
    (bu bv bw bx d e plus : Bool) :
    (rationalSwitchForm u v w x bu bv bw bx d e plus).toSwitch =
      AffineSwitch.switchForm (castPoint u) (castPoint v) (castPoint w) (castPoint x)
        bu bv bw bx (AffineSwitch.denominator d) (AffineSwitch.denominator e) plus := by
  cases bu <;> cases bv <;> cases bw <;> cases bx <;> cases d <;> cases e <;>
    cases plus <;> ext <;>
      simp [RationalAffineForm.toSwitch, rationalSwitchForm, rationalBranch,
        rationalDenominator, RationalAffineForm.add, RationalAffineForm.sub,
        RationalAffineForm.scale, AffineSwitch.switchForm, AffineSwitch.branch,
        AffineSwitch.Form.add, AffineSwitch.Form.sub, AffineSwitch.Form.scale,
        AffineSwitch.denominator, castPoint]

private theorem rationalChartForm_toReal (f : RationalAffineForm) :
    (rationalChartForm f).toReal =
      compactSliceSwitchChartForm f.toSwitch := by
  simp [rationalChartForm, RationalAffineForm.toReal, RationalAffineForm.toSwitch,
    compactSliceSwitchChartForm]

private theorem rationalPushCut_toReal (s : ℚ × ℚ) :
    (rationalChartForm (rationalPushCut s)).toReal =
      compactSliceSwitchChartForm (AffineSwitch.pushCut (castPoint s)) := by
  simpa [rationalPushCut, RationalAffineForm.toSwitch, AffineSwitch.pushCut,
    castPoint] using (rationalChartForm_toReal (rationalPushCut s))

private theorem rationalSwitchChart_toReal (u v w x : ℚ × ℚ)
    (bu bv bw bx d e plus : Bool) :
    (rationalChartForm (rationalSwitchForm u v w x bu bv bw bx d e plus)).toReal =
      compactSliceSwitchChartForm
        (AffineSwitch.switchForm (castPoint u) (castPoint v) (castPoint w) (castPoint x)
          bu bv bw bx (AffineSwitch.denominator d) (AffineSwitch.denominator e) plus) := by
  rw [rationalChartForm_toReal, rationalSwitchForm_toSwitch]

private theorem rationalDeterminant_toReal (f g : RationalAffineForm) :
    AffineRatioArrangement.determinant f.toReal g.toReal =
      (rationalDeterminant f g : ℝ) := by
  simp [AffineRatioArrangement.determinant, rationalDeterminant,
    RationalAffineForm.toReal]

private theorem rationalIntersection_toReal (f g : RationalAffineForm)
    (_hdet : rationalDeterminant f g ≠ 0) :
    AffineRatioArrangement.intersectionPoint f.toReal g.toReal =
      castPoint (candidateIntersection f g) := by
  simpa [castPoint] using candidateIntersection_toReal f g

private theorem rationalDeterminant_ne_iff (f g : RationalAffineForm) :
    AffineRatioArrangement.determinant f.toReal g.toReal ≠ 0 ↔
      rationalDeterminant f g ≠ 0 := by
  rw [rationalDeterminant_toReal]
  norm_cast

noncomputable section

local instance : DecidableEq AffineForm := Classical.decEq _

private theorem mem_rationalCutForms_cast_iff (X : ValidatedInput) (f : AffineForm) :
    f ∈ (AffineSwitch.cuts
      (X.left.toMatrixPresentation.affineGradeSet ∪
        X.right.toMatrixPresentation.affineGradeSet)).image compactSliceSwitchChartForm ↔
      ∃ r ∈ rationalCutForms ⟨X.left.raw, X.right.raw⟩, r.toReal = f := by
  classical
  let S := X.left.toMatrixPresentation.affineGradeSet ∪
    X.right.toMatrixPresentation.affineGradeSet
  change f ∈ (AffineSwitch.cuts S).image compactSliceSwitchChartForm ↔ _
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨cut, hcut, hcutf⟩
    have hcut' : cut ∈ AffineSwitch.cuts S := hcut
    simp only [AffineSwitch.cuts, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image] at hcut'
    rcases hcut' with hslope | htail
    · subst cut
      refine ⟨rationalChartForm ⟨1, 0, -1⟩, ?_, ?_⟩
      · change rationalChartForm ⟨1, 0, -1⟩ ∈
          [rationalChartForm ⟨1, 0, -1⟩] ++ _
        simp
      · have hreal : (rationalChartForm ⟨1, 0, -1⟩).toReal =
            compactSliceSwitchChartForm AffineSwitch.slopeCut := by
          simpa [AffineSwitch.slopeCut, RationalAffineForm.toSwitch] using
            (rationalChartForm_toReal ⟨1, 0, -1⟩)
        exact hreal.trans hcutf
    · rcases htail with hpush | hswitch
      · rcases hpush with ⟨s, hs, hpush⟩
        have hs' : s ∈ (rawGradePoints ⟨X.left.raw, X.right.raw⟩).map castPoint :=
          (mem_rawGradePoints_cast_iff X s).mpr hs
        obtain ⟨q, hq, hqs⟩ := List.mem_map.mp hs'
        refine ⟨rationalChartForm (rationalPushCut q), ?_, ?_⟩
        · change rationalChartForm (rationalPushCut q) ∈
            ([rationalChartForm ⟨1, 0, -1⟩] ++
              (rawGradePoints ⟨X.left.raw, X.right.raw⟩).map
                (fun t => rationalChartForm (rationalPushCut t))) ++
              rationalSwitchForms (rawGradePoints ⟨X.left.raw, X.right.raw⟩)
          apply List.mem_append.mpr
          exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
        · have hreal := rationalPushCut_toReal q
          rw [← hpush] at hcutf
          rw [← hqs] at hcutf
          exact hreal.trans hcutf
      · rcases hswitch with ⟨idx, _, hidx⟩
        have hU' : idx.u.val ∈ (rawGradePoints ⟨X.left.raw, X.right.raw⟩).map castPoint :=
          (mem_rawGradePoints_cast_iff X idx.u.val).mpr idx.u.property
        have hV' : idx.v.val ∈ (rawGradePoints ⟨X.left.raw, X.right.raw⟩).map castPoint :=
          (mem_rawGradePoints_cast_iff X idx.v.val).mpr idx.v.property
        have hW' : idx.w.val ∈ (rawGradePoints ⟨X.left.raw, X.right.raw⟩).map castPoint :=
          (mem_rawGradePoints_cast_iff X idx.w.val).mpr idx.w.property
        have hX' : idx.x.val ∈ (rawGradePoints ⟨X.left.raw, X.right.raw⟩).map castPoint :=
          (mem_rawGradePoints_cast_iff X idx.x.val).mpr idx.x.property
        obtain ⟨u, hu, hU⟩ := List.mem_map.mp hU'
        obtain ⟨v, hv, hV⟩ := List.mem_map.mp hV'
        obtain ⟨w, hw, hW⟩ := List.mem_map.mp hW'
        obtain ⟨x, hx, hX⟩ := List.mem_map.mp hX'
        let b : SwitchFlags := ⟨idx.bu, idx.bv, idx.bw, idx.bx, idx.δ, idx.η, idx.plus⟩
        refine ⟨rationalChartForm
          (rationalSwitchForm u v w x b.bu b.bv b.bw b.bx b.d b.e b.plus), ?_, ?_⟩
        · change rationalChartForm
            (rationalSwitchForm u v w x b.bu b.bv b.bw b.bx b.d b.e b.plus) ∈
            ([rationalChartForm ⟨1, 0, -1⟩] ++
              (rawGradePoints ⟨X.left.raw, X.right.raw⟩).map
                (fun t => rationalChartForm (rationalPushCut t))) ++
              rationalSwitchForms (rawGradePoints ⟨X.left.raw, X.right.raw⟩)
          apply List.mem_append.mpr
          exact Or.inr (rationalSwitchForms_mem _ u v w x hu hv hw hx b)
        · rw [rationalSwitchChart_toReal, hU, hV, hW, hX]
          rw [← hidx] at hcutf
          simpa [b, AffineSwitch.SwitchIndex.form] using hcutf
  · rintro ⟨r, hr, hrf⟩
    rw [← hrf]
    change r ∈ ([rationalChartForm ⟨1, 0, -1⟩] ++
      (rawGradePoints ⟨X.left.raw, X.right.raw⟩).map
        (fun q => rationalChartForm (rationalPushCut q))) ++
      rationalSwitchForms (rawGradePoints ⟨X.left.raw, X.right.raw⟩) at hr
    rw [List.mem_append] at hr
    rcases hr with hbase | hswitch
    · rw [List.mem_append] at hbase
      rcases hbase with hslope | hpush
      · simp only [List.mem_cons, List.not_mem_nil] at hslope
        rcases hslope with hslope | hfalse
        · subst r
          apply Finset.mem_image.mpr
          refine ⟨AffineSwitch.slopeCut, ?_, ?_⟩
          · exact AffineSwitch.slopeCut_mem S
          · have hreal : (rationalChartForm ⟨1, 0, -1⟩).toReal =
                compactSliceSwitchChartForm AffineSwitch.slopeCut := by
              simpa [AffineSwitch.slopeCut, RationalAffineForm.toSwitch] using
                (rationalChartForm_toReal ⟨1, 0, -1⟩)
            exact hreal.symm
        · contradiction
      · rcases List.mem_map.mp hpush with ⟨q, hq, hqr⟩
        have hs : castPoint q ∈ S := (mem_rawGradePoints_cast_iff X _).mp
          (List.mem_map.mpr ⟨q, hq, rfl⟩)
        apply Finset.mem_image.mpr
        refine ⟨AffineSwitch.pushCut (castPoint q), ?_, ?_⟩
        · exact AffineSwitch.pushCut_mem hs
        · have hreal : (rationalChartForm (rationalPushCut q)).toReal =
              compactSliceSwitchChartForm (AffineSwitch.pushCut (castPoint q)) :=
            rationalPushCut_toReal q
          exact hreal.symm.trans (congrArg RationalAffineForm.toReal hqr)
    · obtain ⟨u, v, w, x, hu, hv, hw, hx, b, hb, hformEq⟩ :=
        rationalSwitchForms_exists hswitch
      have hU : castPoint u ∈ S := (mem_rawGradePoints_cast_iff X _).mp
        (List.mem_map.mpr ⟨u, hu, rfl⟩)
      have hV : castPoint v ∈ S := (mem_rawGradePoints_cast_iff X _).mp
        (List.mem_map.mpr ⟨v, hv, rfl⟩)
      have hW : castPoint w ∈ S := (mem_rawGradePoints_cast_iff X _).mp
        (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have hX : castPoint x ∈ S := (mem_rawGradePoints_cast_iff X _).mp
        (List.mem_map.mpr ⟨x, hx, rfl⟩)
      let u' : S := ⟨castPoint u, hU⟩
      let v' : S := ⟨castPoint v, hV⟩
      let w' : S := ⟨castPoint w, hW⟩
      let x' : S := ⟨castPoint x, hX⟩
      let idx : AffineSwitch.SwitchIndex S :=
        ⟨u', v', w', x', b.bu, b.bv, b.bw, b.bx, b.d, b.e, b.plus⟩
      apply Finset.mem_image.mpr
      refine ⟨idx.form, ?_, ?_⟩
      · exact AffineSwitch.switchForm_mem idx
      · have hreal := rationalSwitchChart_toReal u v w x
          b.bu b.bv b.bw b.bx b.d b.e b.plus
        have hidx : compactSliceSwitchChartForm idx.form =
            (rationalChartForm
              (rationalSwitchForm u v w x b.bu b.bv b.bw b.bx b.d b.e b.plus)).toReal := by
          simpa [AffineSwitch.SwitchIndex.form, idx, u', v', w', x'] using hreal.symm
        exact hidx.trans (congrArg RationalAffineForm.toReal hformEq)

private theorem rationalBoxSide_toReal (X : ValidatedInput) (i : Fin 4) :
    (rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[i.val]!.toReal =
      (compactSliceCandidateBox X.left.toMatrixPresentation
        X.right.toMatrixPresentation).sideForm i := by
  fin_cases i <;>
    simp [rationalBoxSides, compactSliceCandidateBox, Box.sideForm,
      RationalAffineForm.toReal, rationalShearBound_cast]

private theorem mem_rationalBoxSides_cast_iff (X : ValidatedInput) (f : AffineForm) :
    f ∈ Finset.univ.image (compactSliceCandidateBox X.left.toMatrixPresentation
      X.right.toMatrixPresentation).sideForm ↔
      ∃ r ∈ rationalBoxSides ⟨X.left.raw, X.right.raw⟩, r.toReal = f := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨i, _, hfi⟩
    refine ⟨(rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[i.val]!, ?_, ?_⟩
    · fin_cases i <;> simp [rationalBoxSides]
    · rw [rationalBoxSide_toReal]
      exact hfi
  · rintro ⟨r, hr, hrf⟩
    have hr' : r = (rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[0]! ∨
        r = (rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[1]! ∨
        r = (rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[2]! ∨
        r = (rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[3]! := by
      simpa [rationalBoxSides] using hr
    rcases hr' with h0 | h1 | h2 | h3
    · refine Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩
      calc
        (compactSliceCandidateBox X.left.toMatrixPresentation
          X.right.toMatrixPresentation).sideForm ⟨0, by decide⟩ =
            (rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[0]!.toReal :=
              (rationalBoxSide_toReal X ⟨0, by decide⟩).symm
        _ = f := by rw [← h0]; exact hrf
    · refine Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
      calc
        (compactSliceCandidateBox X.left.toMatrixPresentation
          X.right.toMatrixPresentation).sideForm ⟨1, by decide⟩ =
            (rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[1]!.toReal :=
              (rationalBoxSide_toReal X ⟨1, by decide⟩).symm
        _ = f := by rw [← h1]; exact hrf
    · refine Finset.mem_image.mpr ⟨⟨2, by decide⟩, Finset.mem_univ _, ?_⟩
      calc
        (compactSliceCandidateBox X.left.toMatrixPresentation
          X.right.toMatrixPresentation).sideForm ⟨2, by decide⟩ =
            (rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[2]!.toReal :=
              (rationalBoxSide_toReal X ⟨2, by decide⟩).symm
        _ = f := by rw [← h2]; exact hrf
    · refine Finset.mem_image.mpr ⟨⟨3, by decide⟩, Finset.mem_univ _, ?_⟩
      calc
        (compactSliceCandidateBox X.left.toMatrixPresentation
          X.right.toMatrixPresentation).sideForm ⟨3, by decide⟩ =
            (rationalBoxSides ⟨X.left.raw, X.right.raw⟩)[3]!.toReal :=
              (rationalBoxSide_toReal X ⟨3, by decide⟩).symm
        _ = f := by rw [← h3]; exact hrf

/-- The rational form list casts onto the real compact-slice arrangement. -/
theorem candidateForms_cast_iff (X : RationalPresentationInput.ValidatedInput)
    (f : AffineForm) :
    f ∈ compactSliceCandidateForms X.left.toMatrixPresentation
      X.right.toMatrixPresentation ↔
      ∃ r ∈ candidateForms ⟨X.left.raw, X.right.raw⟩, r.toReal = f := by
  classical
  change f ∈ insert ⟨1, 0, -(1 / 2 : ℝ)⟩
      ((AffineSwitch.cuts
          (X.left.toMatrixPresentation.affineGradeSet ∪
            X.right.toMatrixPresentation.affineGradeSet)).image compactSliceSwitchChartForm ∪
        Finset.univ.image (compactSliceCandidateBox X.left.toMatrixPresentation
          X.right.toMatrixPresentation).sideForm) ↔ _
  constructor
  · intro hf
    rcases Finset.mem_insert.mp hf with hhalf | hrest
    · refine ⟨⟨1, 0, -(1 / 2 : ℚ)⟩, ?_, ?_⟩
      · exact (candidateForms_mem_iff _ _).2 (by simp [candidateFormsRaw])
      · simpa [RationalAffineForm.toReal] using hhalf.symm
    · rcases Finset.mem_union.mp hrest with hcut | hside
      · obtain ⟨r, hr, hrf⟩ := (mem_rationalCutForms_cast_iff X f).mp hcut
        refine ⟨r, ?_, hrf⟩
        exact (candidateForms_mem_iff _ _).2 (by simp [candidateFormsRaw, hr])
      · obtain ⟨r, hr, hrf⟩ := (mem_rationalBoxSides_cast_iff X f).mp hside
        refine ⟨r, ?_, hrf⟩
        exact (candidateForms_mem_iff _ _).2 (by simp [candidateFormsRaw, hr])
  · rintro ⟨r, hr, hrf⟩
    have hrRaw : r ∈ candidateFormsRaw ⟨X.left.raw, X.right.raw⟩ :=
      (candidateForms_mem_iff _ _).mp hr
    have hr' : r = (⟨1, 0, -(1 / 2 : ℚ)⟩ : RationalAffineForm) ∨
        r ∈ rationalCutForms ⟨X.left.raw, X.right.raw⟩ ∨
        r ∈ rationalBoxSides ⟨X.left.raw, X.right.raw⟩ := by
      simpa [candidateFormsRaw] using hrRaw
    rcases hr' with hhalf | hrest
    · apply Finset.mem_insert.mpr
      apply Or.inl
      calc
        f = r.toReal := hrf.symm
        _ = ⟨1, 0, -(1 / 2 : ℝ)⟩ := by
          rw [hhalf]
          norm_num [RationalAffineForm.toReal]
    · rcases hrest with hcut | hside
      · have hcut' := (mem_rationalCutForms_cast_iff X f).mpr ⟨r, hcut, hrf⟩
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ hcut'))
      · have hside' := (mem_rationalBoxSides_cast_iff X f).mpr ⟨r, hside, hrf⟩
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ hside'))

/-- The rational point list has exactly the cast of the real compact candidates. -/
theorem candidatePoints_cast_iff (X : RationalPresentationInput.ValidatedInput)
    (x : ℝ × ℝ) :
    x ∈ compactSliceCandidatePoints X.left.toMatrixPresentation
      X.right.toMatrixPresentation ↔
      ∃ z ∈ candidatePoints ⟨X.left.raw, X.right.raw⟩,
        ((z.1 : ℝ), (z.2 : ℝ)) = x := by
  classical
  change x ∈ compactSliceCandidatePoints X.left.toMatrixPresentation
      X.right.toMatrixPresentation ↔
    ∃ z ∈ candidatePoints ⟨X.left.raw, X.right.raw⟩, castPoint z = x
  constructor
  · intro hx
    have hx' := (AffineRatioArrangement.mem_candidatePoints_iff
      (compactSliceCandidateBox X.left.toMatrixPresentation X.right.toMatrixPresentation)
      (fun i : {f : AffineForm // f ∈ compactSliceCandidateForms
          X.left.toMatrixPresentation X.right.toMatrixPresentation} => i.1)).mp hx
    rcases hx' with ⟨hbox, i, j, hdet, hinter⟩
    obtain ⟨f, hf, hfi⟩ := (candidateForms_cast_iff X i.1).mp i.2
    obtain ⟨g, hg, hgj⟩ := (candidateForms_cast_iff X j.1).mp j.2
    have hdetq : rationalDeterminant f g ≠ 0 :=
      (rationalDeterminant_ne_iff f g).mp (by
        have hdet' := hdet
        rw [← hfi, ← hgj] at hdet'
        exact hdet')
    let z := candidateIntersection f g
    have hcast : castPoint z = x := by
      calc
        castPoint z = AffineRatioArrangement.intersectionPoint f.toReal g.toReal :=
          (rationalIntersection_toReal f g hdetq).symm
        _ = x := by
          rw [← hfi, ← hgj] at hinter
          exact hinter
    have hzbox : rationalBoxContains ⟨X.left.raw, X.right.raw⟩ z := by
      exact (rationalBox_cast_iff X z).2 (by simpa [hcast] using hbox)
    refine ⟨z, (candidatePoints_mem_iff _ _).2 ?_, hcast⟩
    refine ⟨hzbox, f, hf, g, hg, hdetq, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    rcases (candidatePoints_mem_iff _ _).mp hz with ⟨hzbox, f, hf, g, hg, hdet, rfl⟩
    have hfi : f.toReal ∈ compactSliceCandidateForms
        X.left.toMatrixPresentation X.right.toMatrixPresentation :=
      (candidateForms_cast_iff X f.toReal).mpr ⟨f, hf, rfl⟩
    have hgi : g.toReal ∈ compactSliceCandidateForms
        X.left.toMatrixPresentation X.right.toMatrixPresentation :=
      (candidateForms_cast_iff X g.toReal).mpr ⟨g, hg, rfl⟩
    have hdet' : AffineRatioArrangement.determinant f.toReal g.toReal ≠ 0 :=
      (rationalDeterminant_ne_iff f g).mpr hdet
    have hbox : castPoint (candidateIntersection f g) ∈
        (compactSliceCandidateBox X.left.toMatrixPresentation
          X.right.toMatrixPresentation).contains :=
      (rationalBox_cast_iff X _).mp hzbox
    apply (AffineRatioArrangement.mem_candidatePoints_iff
      (compactSliceCandidateBox X.left.toMatrixPresentation X.right.toMatrixPresentation)
      (fun i : {f : AffineForm // f ∈ compactSliceCandidateForms
          X.left.toMatrixPresentation X.right.toMatrixPresentation} => i.1)).mpr
    refine ⟨?_, ⟨f.toReal, hfi⟩, ⟨g.toReal, hgi⟩, hdet', ?_⟩
    · simpa [hzx] using hbox
    · simpa [rationalIntersection_toReal f g hdet] using hzx

/-- Every rational box has a candidate corner, including degenerate grade data. -/
theorem candidatePoints_nonempty (I : RationalPresentationInput.RawInput) :
    candidatePoints I ≠ [] := by
  intro hnil
  let f : RationalAffineForm := ⟨1, 0, 0⟩
  let g : RationalAffineForm := ⟨0, -1, rationalShearBound I⟩
  have hf : f ∈ candidateForms I := by
    apply (candidateForms_mem_iff I f).2
    simp [candidateFormsRaw, rationalBoxSides, f]
  have hg : g ∈ candidateForms I := by
    apply (candidateForms_mem_iff I g).2
    simp [candidateFormsRaw, rationalBoxSides, g]
  have hdet : rationalDeterminant f g ≠ 0 := by
    norm_num [rationalDeterminant, f, g]
  have hinter : candidateIntersection f g = (0, rationalShearBound I) := by
    simpa [f, g] using candidateIntersection_lowerBoxCorner (rationalShearBound I)
  have hbox : rationalBoxContains I (0, rationalShearBound I) := by
    refine ⟨by norm_num, by norm_num, ?_, le_rfl⟩
    have hbound := rationalShearBound_nonneg I
    exact (neg_nonpos.mpr hbound).trans hbound
  have hmem : (0, rationalShearBound I) ∈ candidatePoints I :=
    (candidatePoints_mem_iff I _).2 ⟨hbox, f, hf, g, hg, hdet, hinter⟩
  rw [hnil] at hmem
  simp at hmem

end

end TDA.Persistence.RationalSliceMatching
