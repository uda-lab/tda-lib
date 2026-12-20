import TDA.Persistence.RationalSliceHeightPoints
import TDA.Persistence.Reduction.StoredEvents

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence
open TDA.Persistence.Reduction.PresentationBarcode

private theorem height_pow_mono (H : ℕ) (hH : 2 ≤ H) {a b : ℕ} (hab : a ≤ b) :
    H ^ a ≤ H ^ b :=
  pow_le_pow_right' (by omega) hab

/-- The chart height of every input grade has the stated power bound at a candidate point. -/
theorem storedChartHeight_height_le
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) (z : Stored.Point)
    (hz : rationalPointHeightBound z H 306)
    (a : Stored.Point) (ha : a ∈ Stored.grades I.1 ++ Stored.grades I.2) :
    rationalHeight (max (z.1 * a.1) ((1 - z.1) * a.2 - z.2)) ≤ H ^ 616 := by
  rcases hz with ⟨hzp, hzq⟩
  rcases hI a ha with ⟨hap, haq⟩
  have hone : rationalHeight (1 : ℚ) ≤ H ^ 1 := by
    rw [rationalHeight_one]
    simp only [Nat.pow_one]
    omega
  have hp : rationalHeight (z.1 * a.1) ≤ H ^ 307 := by
    exact rationalHeight_mul_pow_le H 306 1 z.1 a.1 hzp
      (by simpa [Nat.pow_one] using hap)
  have hsub : rationalHeight (1 - z.1) ≤ H ^ 308 :=
    rationalHeight_sub_pow_le H 1 306 hH 1 z.1 hone hzp
  have hprod : rationalHeight ((1 - z.1) * a.2) ≤ H ^ 309 :=
    rationalHeight_mul_pow_le H 308 1 (1 - z.1) a.2 hsub
      (by simpa [Nat.pow_one] using haq)
  have hdiff : rationalHeight ((1 - z.1) * a.2 - z.2) ≤ H ^ 616 :=
    rationalHeight_sub_pow_le H 309 306 hH ((1 - z.1) * a.2) z.2 hprod hzq
  have hp' : rationalHeight (z.1 * a.1) ≤ H ^ 616 := by
    exact hp.trans (height_pow_mono H hH (by omega))
  exact (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨hp', hdiff⟩)

/-- Every finite stored bar endpoint is one of the supplied generator and relation labels. -/
theorem barcodeOutputStored_finiteEndpoints_mem
    {g r : ℕ} (A : Matrix (Fin r) (Fin g) (ZMod 2))
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) (p : ℚ × ℚ)
    (hp : p ∈
      (TDA.Persistence.Reduction.PresentationBarcode.barcodeOutputStored A hg hr).1) :
    (∃ j, p.1 = hg j) ∧ (∃ i, p.2 = hr i) := by
  simp only [TDA.Persistence.Reduction.PresentationBarcode.barcodeOutputStored,
    TDA.Persistence.Reduction.PresentationBarcode.withOrder_eq,
    List.mem_filterMap] at hp
  rcases hp with ⟨q, hq, houtput⟩
  cases hleft : (TDA.Persistence.Reduction.PresentationBarcode.eventVector
      ((TDA.Persistence.Reduction.PresentationBarcode.sortedKeys hg hr).map
        fun q => finSumFinEquiv.symm (ofLex q).2))[q.1] with
  | inl j =>
    cases hright : (TDA.Persistence.Reduction.PresentationBarcode.eventVector
        ((TDA.Persistence.Reduction.PresentationBarcode.sortedKeys hg hr).map
          fun q => finSumFinEquiv.symm (ofLex q).2))[q.2] with
    | inl k => simp [hleft, hright] at houtput
    | inr i =>
      simp only [hleft, hright] at houtput
      split_ifs at houtput with hlt
      · cases Option.some.inj houtput
        exact ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
  | inr k =>
    cases hright : (TDA.Persistence.Reduction.PresentationBarcode.eventVector
        ((TDA.Persistence.Reduction.PresentationBarcode.sortedKeys hg hr).map
          fun q => finSumFinEquiv.symm (ofLex q).2))[q.2] <;>
      simp [hleft, hright] at houtput

/-- Every essential birth in stored barcode data is one of the supplied generator labels. -/
theorem barcodeOutputStored_essentialBirth_mem
    {g r : ℕ} (A : Matrix (Fin r) (Fin g) (ZMod 2))
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) (x : ℚ)
    (hx : x ∈
      (TDA.Persistence.Reduction.PresentationBarcode.barcodeOutputStored A hg hr).2) :
    ∃ j, x = hg j := by
  simp only [TDA.Persistence.Reduction.PresentationBarcode.barcodeOutputStored,
    TDA.Persistence.Reduction.PresentationBarcode.withOrder_eq,
    List.mem_filterMap] at hx
  rcases hx with ⟨p, hp, houtput⟩
  cases hevent : (TDA.Persistence.Reduction.PresentationBarcode.eventVector
      ((TDA.Persistence.Reduction.PresentationBarcode.sortedKeys hg hr).map
        fun q => finSumFinEquiv.symm (ofLex q).2))[p] with
  | inl j =>
    simp only [hevent] at houtput
    cases Option.some.inj houtput
    exact ⟨j, rfl⟩
  | inr i => simp [hevent] at houtput

private theorem storedGeneratorGrade_mem (X : Stored.Presentation) (j : Fin X.g) :
    (X.gen j 0, X.gen j 1) ∈ Stored.grades X := by
  unfold Stored.grades
  apply List.mem_append.mpr
  left
  exact List.mem_map.mpr ⟨j, by simp, rfl⟩

private theorem storedRelationGrade_mem (X : Stored.Presentation) (i : Fin X.r) :
    (X.rel i 0, X.rel i 1) ∈ Stored.grades X := by
  unfold Stored.grades
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr ⟨i, by simp, rfl⟩

private theorem storedDiagram_eq_barcode (X : Stored.Presentation) (z : Stored.Point) :
    Stored.diagram X z =
      TDA.Persistence.Reduction.PresentationBarcode.barcodeOutputStored X.coeff
        (fun j => max (z.1 * (X.gen j 0)) ((1 - z.1) * (X.gen j 1) - z.2))
        (fun i => max (z.1 * (X.rel i 0)) ((1 - z.1) * (X.rel i 1) - z.2)) := by
  simp [Stored.diagram, Vector.getElem_ofFn]

private theorem storedDiagram_height_of_grades
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) (z : Stored.Point)
    (hz : rationalPointHeightBound z H 306) (X : Stored.Presentation)
    (hX : ∀ a ∈ Stored.grades X, a ∈ Stored.grades I.1 ++ Stored.grades I.2) :
    storedBarsHeightBound (Stored.diagram X z) H 616 := by
  rw [storedDiagram_eq_barcode]
  constructor
  · intro p hp
    rcases barcodeOutputStored_finiteEndpoints_mem _ _ _ p hp with ⟨⟨j, hb⟩, ⟨i, hd⟩⟩
    constructor
    · rw [hb]
      exact storedChartHeight_height_le I H hH hI z hz (X.gen j 0, X.gen j 1)
        (hX _ (storedGeneratorGrade_mem X j))
    · rw [hd]
      exact storedChartHeight_height_le I H hH hI z hz (X.rel i 0, X.rel i 1)
        (hX _ (storedRelationGrade_mem X i))
  · intro x hx
    rcases barcodeOutputStored_essentialBirth_mem _ _ _ x hx with ⟨j, rfl⟩
    exact storedChartHeight_height_le I H hH hI z hz (X.gen j 0, X.gen j 1)
      (hX _ (storedGeneratorGrade_mem X j))

/-- Every finite endpoint and essential birth of each stored diagram is a chart height of an
input grade, so all are bounded at the candidate point. -/
theorem storedDiagram_height_le
    (I : Stored.Input) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound I H) (z : Stored.Point)
    (hz : rationalPointHeightBound z H 306) :
    storedBarsHeightBound (Stored.diagram I.1 z) H 616 ∧
      storedBarsHeightBound (Stored.diagram I.2 z) H 616 := by
  constructor
  · exact storedDiagram_height_of_grades I H hH hI z hz I.1
      (fun a ha => List.mem_append.mpr (Or.inl ha))
  · exact storedDiagram_height_of_grades I H hH hI z hz I.2
      (fun a ha => List.mem_append.mpr (Or.inr ha))

end TDA.Persistence.RationalSliceMatching
