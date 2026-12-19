import TDA.Persistence.RationalBottleneck
import TDA.Persistence.ThresholdMatching.EssentialSorted
import TDA.Persistence.ThresholdMatching.Graph

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

open TDA.Persistence.RationalBottleneck

/-- The deletion cost of a finite bar occurrence, including reversed bars. -/
def rationalDeletionCost (D : RationalDiagram)
    (i : Fin D.offDiagonalBars.length) : ℚ :=
  |(D.offDiagonalBars.get i).2 - (D.offDiagonalBars.get i).1| / 2

/-- The max-coordinate pair cost of two off-diagonal finite bar occurrences. -/
def rationalFiniteCostTable (D E : RationalDiagram) :
    CostTable D.offDiagonalBars.length E.offDiagonalBars.length ℚ :=
  { pairCost := fun i j =>
      max |(D.offDiagonalBars.get i).1 - (E.offDiagonalBars.get j).1|
        |(D.offDiagonalBars.get i).2 - (E.offDiagonalBars.get j).2|
    leftDeletionCost := rationalDeletionCost D
    rightDeletionCost := rationalDeletionCost E }

/-- The absolute birth difference of two essential occurrences. -/
def rationalEssentialCost (D E : RationalDiagram)
    (i : Fin D.essentialBirths.length) (j : Fin E.essentialBirths.length) : ℚ :=
  |D.essentialBirths.get i - E.essentialBirths.get j|

private def rationalEssentialCostValues (D E : RationalDiagram) : List ℚ :=
  (List.finRange D.essentialBirths.length).flatMap fun i =>
    (List.finRange E.essentialBirths.length).map (rationalEssentialCost D E i)

/-- All finite and essential costs, together with zero, in nondecreasing order. -/
def rationalThresholdList (D E : RationalDiagram) : List ℚ :=
  List.insertionSort (· ≤ ·)
    ((rationalFiniteCostTable D E).thresholdList ++ rationalEssentialCostValues D E)

/-- A threshold-feasible diagram matching with finite occurrences represented by the dummy graph. -/
def feasibleAt (D E : RationalDiagram) (t : ℚ) : Prop :=
  0 ≤ t ∧ Nonempty (PerfectMatching (rationalFiniteCostTable D E) t) ∧
    ∃ e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length,
      ∀ i, rationalEssentialCost D E i (e i) ≤ t

theorem feasibleAt_mono (D E : RationalDiagram)
    {t t' : ℚ} (h : t ≤ t') : feasibleAt D E t → feasibleAt D E t' := by
  rintro ⟨ht, ⟨M⟩, e, he⟩
  exact ⟨le_trans ht h, ⟨M.mono h⟩, e, fun i => (he i).trans h⟩

theorem not_feasibleAt_of_unequal_essential_lengths
    (D E : RationalDiagram) (t : ℚ)
    (h : D.essentialBirths.length ≠ E.essentialBirths.length) :
    ¬ feasibleAt D E t := by
  rintro ⟨_, _, e, _⟩
  exact no_bijection_of_unequal_lengths h ⟨e⟩

theorem rationalThresholdList_sorted (D E : RationalDiagram) :
    List.Pairwise (· ≤ ·) (rationalThresholdList D E) := by
  classical
  change List.Pairwise (fun a b : ℚ => a ≤ b)
    (List.insertionSort (fun a b : ℚ => a ≤ b)
      ((rationalFiniteCostTable D E).thresholdList ++
        rationalEssentialCostValues D E))
  exact List.pairwise_insertionSort _ _

theorem zero_mem_rationalThresholdList (D E : RationalDiagram) :
    0 ∈ rationalThresholdList D E := by
  classical
  unfold rationalThresholdList
  rw [List.mem_insertionSort]
  exact List.mem_append.mpr (Or.inl (CostTable.zero_mem_thresholdList _))

theorem pairCost_mem_rationalThresholdList (D E : RationalDiagram)
    (i : Fin D.offDiagonalBars.length) (j : Fin E.offDiagonalBars.length) :
    (rationalFiniteCostTable D E).pairCost i j ∈ rationalThresholdList D E := by
  classical
  unfold rationalThresholdList
  rw [List.mem_insertionSort]
  exact List.mem_append.mpr
    (Or.inl (CostTable.pairCost_mem_thresholdList _ i j))

theorem leftDeletionCost_mem_rationalThresholdList (D E : RationalDiagram)
    (i : Fin D.offDiagonalBars.length) :
    (rationalFiniteCostTable D E).leftDeletionCost i ∈ rationalThresholdList D E := by
  classical
  unfold rationalThresholdList
  rw [List.mem_insertionSort]
  exact List.mem_append.mpr
    (Or.inl (CostTable.leftDeletionCost_mem_thresholdList _ i))

theorem rightDeletionCost_mem_rationalThresholdList (D E : RationalDiagram)
    (j : Fin E.offDiagonalBars.length) :
    (rationalFiniteCostTable D E).rightDeletionCost j ∈ rationalThresholdList D E := by
  classical
  unfold rationalThresholdList
  rw [List.mem_insertionSort]
  exact List.mem_append.mpr
    (Or.inl (CostTable.rightDeletionCost_mem_thresholdList _ j))

theorem essentialCost_mem_rationalThresholdList (D E : RationalDiagram)
    (i : Fin D.essentialBirths.length) (j : Fin E.essentialBirths.length) :
    rationalEssentialCost D E i j ∈ rationalThresholdList D E := by
  classical
  unfold rationalThresholdList
  rw [List.mem_insertionSort]
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨i, by simp, ?_⟩
  exact List.mem_map.mpr ⟨j, by simp, rfl⟩

theorem exists_largest_threshold_feasible
    (D E : RationalDiagram)
    (h : D.essentialBirths.length = E.essentialBirths.length) :
    ∃ t ∈ rationalThresholdList D E,
      (∀ u ∈ rationalThresholdList D E, u ≤ t) ∧ feasibleAt D E t := by
  classical
  let candidates := rationalThresholdList D E
  have hargmax : candidates.argmax id ≠ none := by
    intro hnone
    have hnil : candidates = [] := by
      simpa only [List.argmax_eq_none] using hnone
    have hz : (0 : ℚ) ∈ candidates := by
      simpa [candidates] using zero_mem_rationalThresholdList D E
    exact (List.ne_nil_of_mem hz) hnil
  cases hmax : candidates.argmax id with
  | none => exact (hargmax hmax).elim
  | some t =>
      have harg := (List.argmax_eq_some_iff).mp hmax
      have htmem : t ∈ rationalThresholdList D E := by
        simpa [candidates] using harg.1
      have htmax : ∀ u ∈ rationalThresholdList D E, u ≤ t := by
        intro u hu
        exact harg.2.1 u (by simpa [candidates] using hu)
      have hzero : (0 : ℚ) ≤ t :=
        harg.2.1 0 (by simpa [candidates] using zero_mem_rationalThresholdList D E)
      obtain ⟨v, hv, hvmax, ⟨M⟩⟩ :=
        CostTable.exists_largest_threshold_perfect (rationalFiniteCostTable D E)
      have hvCandidates : v ∈ rationalThresholdList D E := by
        classical
        unfold rationalThresholdList
        rw [List.mem_insertionSort]
        exact List.mem_append.mpr (Or.inl hv)
      have hvt : v ≤ t := htmax v hvCandidates
      let M' := M.mono hvt
      let e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length :=
        Equiv.cast (congrArg Fin h)
      refine ⟨t, htmem, htmax, ⟨hzero, ⟨⟨M'⟩, e, ?_⟩⟩⟩
      intro i
      apply htmax
      exact essentialCost_mem_rationalThresholdList D E i (e i)

end TDA.Persistence.ThresholdMatching
