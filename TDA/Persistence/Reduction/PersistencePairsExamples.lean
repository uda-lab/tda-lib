import TDA.Persistence.Reduction.PersistencePairs
import TDA.Persistence.Reduction.DelayedEdgeReduction
import TDA.Persistence.Reduction.FilledTriangleReduction
import TDA.Persistence.Reduction.EmptyComplexReduction

/-!
# Simplex pairs in small filtered complexes

These examples check the effect of reordering tied faces, changing the column reduction,
and perturbing real grades. They also check multiplicities and the behavior at equal grades.
-/

namespace TDA.Persistence.Reduction.Examples

open TDA.Persistence TDA.Simplicial TDA.Filtration

universe u w

variable {V k : Type u} {α : Type w} [LinearOrder V] [Field k] [DecidableEq k] [LinearOrder α]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
variable {f : FilterFunction K α}

private theorem pairs_of_list {m : ℕ} (R : Matrix (Fin m) (Fin m) k)
    (hR : DistinctPivots R) (deg : Fin m → ℕ) (p : ℕ) (L : List (Fin m × Fin m))
    (hL : L.Nodup) (hmem : ∀ i j, (i, j) ∈ L ↔ deg i = p ∧ columnPivot ((R).col j) = some i) :
    pivotIndexPairs deg R p = (L : Multiset (Fin m × Fin m)) := by
  apply (Multiset.Nodup.ext (pivotIndexPairs_nodup _ _ _) (Multiset.coe_nodup.mpr hL)).mpr
  rintro ⟨i, j⟩
  exact (mem_pivotIndexPairs_iff deg R hR p i j).trans (hmem i j).symm

private theorem pair_of_pivot (e : CompatibleOrder f) {p : ℕ} {i j : Fin (faceCount K)}
    (hi : faceDegree e i = p) (hj : faceDegree e j = p + 1)
    (hp : columnPivot ((reducedFaceBoundary k e).col j) = some i) :
    IsPersistencePair k e (indexedFace e i p hi) (indexedFace e j (p + 1) hj) := by
  simpa only [isPersistencePair_iff_columnPivot, degreewiseFaceIndex_indexedFace] using hp

variable (k) in
private theorem finitePart_eq_pivotValues (e : CompatibleOrder f) (p : ℕ) :
    finitePart (dgm k f p).points =
      ((pivotIndexPairs (faceDegree e) (reducedFaceBoundary k e) p).map
        (pairValues f e)).filter (fun q => q.1 ≠ q.2) := by
  have htop (s : Multiset α) :
      finitePart (s.map fun b => (b, (⊤ : WithTop α))) = 0 := by
    rw [finitePart, Multiset.filterMap_map]
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons b s ih => rwa [Multiset.filterMap_cons_none b s rfl]
  have hcoe (s : Multiset (α × α)) :
      finitePart (s.map fun q => (q.1, (q.2 : WithTop α))) = s := by
    rw [finitePart, Multiset.filterMap_map]
    exact Multiset.filterMap_some s
  rw [← evaluatePivotTemplate_eq_dgm k e f e.monotone p]
  unfold evaluatePivotTemplate
  rw [Internal.finitePart_add, htop, hcoe, add_zero]

local notation "Z₂" => ZMod 2
local notation "DE" => DelayedEdge.C.toPre
local notation "DEI" => Fin (faceCount DE)
local notation "FT" => FilledTriangle.C.toPre
local notation "FTI" => Fin (faceCount FT)

private local instance : NeZero (faceCount DE) := ⟨by decide⟩
private local instance : NeZero (faceCount FT) := ⟨by decide⟩

section DelayedEdge

private theorem delayedPivots (j : DEI) :
    columnPivot ((reducedFaceBoundary Z₂ DelayedEdge.e).col j) =
      (![none, none, some (1 : DEI)] : DEI → Option DEI) j := by
  have h : List.ofFn (fun i : DEI => columnPivot ((reducedFaceBoundary Z₂ DelayedEdge.e).col i)) =
      List.ofFn ![none, none, some (1 : DEI)] := DelayedEdge.delayed_edge_pivots
  exact congrFun (List.ofFn_injective h) j

private theorem delayedPairs :
    pivotIndexPairs (faceDegree DelayedEdge.e) (reducedFaceBoundary Z₂ DelayedEdge.e) 0 =
      ([(1, 2)] : List (DEI × DEI)) := by
  apply pairs_of_list _ (faceReduction_normalForm Z₂ DelayedEdge.e).2.2.2.2.1
  · decide
  · simp only [delayedPivots]
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

private theorem delayedPair {g : FilterFunction DE ℕ} (e : CompatibleOrder g)
    (h₀ : faceDegree e (0 : DEI) = 0) (h₁ : faceDegree e (1 : DEI) = 0)
    (h₂ : faceDegree e (2 : DEI) = 1)
    (hp : columnPivot ((reducedFaceBoundary Z₂ e).col (2 : DEI)) = some (1 : DEI)) :
    IsPersistencePair Z₂ e (indexedFace e 1 0 h₁) (indexedFace e 2 1 h₂) ∧
      ¬ IsPersistencePair Z₂ e (indexedFace e 0 0 h₀) (indexedFace e 2 1 h₂) := by
  have h := pair_of_pivot e h₁ h₂ hp
  refine ⟨h, fun h' => ?_⟩
  have he := congrArg (degreewiseFaceIndex e 0) (h.birth_unique h')
  simp only [degreewiseFaceIndex_indexedFace] at he
  exact (by decide : (1 : DEI) ≠ 0) he

-- The edge has birth vertex {1} in the first order and {0} in the second.
example :
    let e := DelayedEdge.e
    let b := indexedFace e (1 : DEI) 0 (by decide)
    let b' := indexedFace e (0 : DEI) 0 (by decide)
    let d := indexedFace e (2 : DEI) 1 (by decide)
    b.1 = {1} ∧ b'.1 = {0} ∧ d.1 = {0, 1} ∧
      IsPersistencePair Z₂ e b d ∧ ¬ IsPersistencePair Z₂ e b' d :=
  ⟨by decide, by decide, by decide,
    delayedPair DelayedEdge.e (by decide) (by decide) (by decide) (delayedPivots 2)⟩

example :
    let e := DelayedEdge.swappedOrder
    let b := indexedFace e (1 : DEI) 0 (by decide)
    let b' := indexedFace e (0 : DEI) 0 (by decide)
    let d := indexedFace e (2 : DEI) 1 (by decide)
    b.1 = {0} ∧ b'.1 = {1} ∧ d.1 = {0, 1} ∧
      IsPersistencePair Z₂ e b d ∧ ¬ IsPersistencePair Z₂ e b' d := by
  have hp : columnPivot ((reducedFaceBoundary Z₂ DelayedEdge.swappedOrder).col (2 : DEI)) =
      some (1 : DEI) := by
    rw [DelayedEdge.swapped_reduced_eq]
    exact delayedPivots 2
  exact ⟨by decide, by decide, by decide,
    delayedPair DelayedEdge.swappedOrder (by decide) (by decide) (by decide) hp⟩

private theorem delayedDiagrams_eq :
    persistencePairDiagram Z₂ DelayedEdge.e 0 =
      persistencePairDiagram Z₂ DelayedEdge.swappedOrder 0 := by
  apply Diagram.ext
  rw [persistencePairDiagram_points_eq_finitePart_dgm,
    persistencePairDiagram_points_eq_finitePart_dgm]

private theorem delayedPoints :
    (persistencePairDiagram Z₂ DelayedEdge.e 0).points = {(5, (8 : WithTop ℕ))} := by
  rw [persistencePairDiagram_points_eq_finitePart_dgm, finitePart_eq_pivotValues Z₂ DelayedEdge.e,
    delayedPairs]
  rfl

example : (persistencePairDiagram Z₂ DelayedEdge.swappedOrder 0).points = {(5, (8 : WithTop ℕ))} :=
  (congrArg Diagram.points delayedDiagrams_eq.symm).trans delayedPoints

end DelayedEdge

section FilledTriangle

local notation "R" => reducedFaceBoundary Z₂ FilledTriangle.e
local notation "U" => faceReductionChange Z₂ FilledTriangle.e

private theorem trianglePivots (j : FTI) :
    columnPivot ((R).col j) =
      (![none, none, none, some (1 : FTI), some 2, none, some 5] : FTI → Option FTI) j := by
  have h : List.ofFn (fun i : FTI => columnPivot ((R).col i)) =
      List.ofFn ![none, none, none, some (1 : FTI), some 2, none, some 5] :=
    FilledTriangle.filled_pivots
  exact congrFun (List.ofFn_injective h) j

private def addColumn : Matrix FTI FTI Z₂ := Matrix.transvection (3 : FTI) 4 1

private theorem addColumn_apply_of_ne (M : Matrix FTI FTI Z₂) (i j : FTI) (hj : j ≠ 4) :
    (M * addColumn) i j = M i j :=
  Matrix.mul_transvection_apply_of_ne 3 4 i j hj 1 M

private theorem trianglePivots_after_add (j : FTI) :
    columnPivot ((R * addColumn).col j) = columnPivot ((R).col j) := by
  by_cases hj : j = 4
  · subst j
    have h₃ := (columnPivot_some_iff _ (1 : FTI)).mp (trianglePivots 3)
    have h₄ := (columnPivot_some_iff _ (2 : FTI)).mp (trianglePivots 4)
    simp only [Matrix.col_apply] at h₃ h₄
    rw [show columnPivot ((R).col (4 : FTI)) = some 2 from trianglePivots 4]
    apply (columnPivot_some_iff _ _).mpr
    constructor
    · simpa only [Matrix.col_apply, addColumn, Matrix.mul_transvection_apply_same, one_mul,
        h₃.2 2 (by decide), add_zero] using h₄.1
    · intro i hi
      rw [Matrix.col_apply, addColumn, Matrix.mul_transvection_apply_same, one_mul,
        h₄.2 i hi, h₃.2 i (lt_trans (by decide : (1 : FTI) < 2) hi), add_zero]
  · congr 1
    funext i
    exact addColumn_apply_of_ne R i j hj

private theorem triangleReduction_after_add :
    IsColumnReduction (faceBoundaryMatrix Z₂ FilledTriangle.e) (R * addColumn) (U * addColumn) := by
  have h : IsColumnReduction (faceBoundaryMatrix Z₂ FilledTriangle.e) R U :=
    matrixReductionTrace_isColumnReduction (faceBoundaryMatrix Z₂ FilledTriangle.e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]
    exact congrArg (· * addColumn) h.eq_mul
  · intro i j hij
    by_cases hj : j = 4
    · subst j
      rw [addColumn, Matrix.mul_transvection_apply_same, one_mul, h.upper hij,
        h.upper (lt_trans (by decide : (3 : FTI) < 4) hij), add_zero]
    · rw [addColumn_apply_of_ne U i j hj, h.upper hij]
  · intro j
    by_cases hj : j = 4
    · subst j
      rw [addColumn, Matrix.mul_transvection_apply_same, one_mul, h.diag,
        h.upper (by decide : (3 : FTI) < 4), add_zero]
    · rw [addColumn_apply_of_ne U j j hj, h.diag]
  · intro i j r hi hj
    rw [trianglePivots_after_add] at hi hj
    exact h.distinct i j r hi hj

example : R * addColumn ≠ R := by
  have hentry : R (0 : FTI) (3 : FTI) ≠ 0 := by
    rw [reducedFaceBoundary, FilledTriangle.faceBoundaryMatrix_eq_expected]
    decide +kernel
  intro h
  have he := congrArg (fun M : Matrix FTI FTI Z₂ => M 0 4) h
  rw [addColumn, Matrix.mul_transvection_apply_same, one_mul] at he
  exact hentry (add_left_cancel (he.trans (add_zero _).symm))

example {p : ℕ} (b : Face FT p) (d : Face FT (p + 1)) :
    columnPivot ((R * addColumn).col (degreewiseFaceIndex FilledTriangle.e (p + 1) d)) =
        some (degreewiseFaceIndex FilledTriangle.e p b) ↔
      columnPivot ((R).col (degreewiseFaceIndex FilledTriangle.e (p + 1) d)) =
        some (degreewiseFaceIndex FilledTriangle.e p b) :=
  (isPersistencePair_iff_columnPivot_of_isColumnReduction Z₂ FilledTriangle.e
    triangleReduction_after_add b d).symm.trans
      (isPersistencePair_iff_columnPivot Z₂ FilledTriangle.e b d)

example :
    let e := FilledTriangle.e
    let b₁ := indexedFace e (1 : FTI) 0 (by decide)
    let b₂ := indexedFace e (2 : FTI) 0 (by decide)
    let d₃ := indexedFace e (3 : FTI) 1 (by decide)
    let d₄ := indexedFace e (4 : FTI) 1 (by decide)
    b₁.1 = {1} ∧ b₂.1 = {2} ∧ d₃.1 = {0, 1} ∧ d₄.1 = {1, 2} ∧
      IsPersistencePair Z₂ e b₁ d₃ ∧ IsPersistencePair Z₂ e b₂ d₄ ∧
      ¬ IsPersistencePair Z₂ e b₁ d₄ := by
  have h₁ := pair_of_pivot FilledTriangle.e (p := 0) (i := 1) (j := 3)
    (by decide) (by decide) (trianglePivots 3)
  have h₂ : IsPersistencePair Z₂ FilledTriangle.e
      (indexedFace FilledTriangle.e (2 : FTI) 0 (by decide))
      (indexedFace FilledTriangle.e (4 : FTI) 1 (by decide)) := by
    rw [isPersistencePair_iff_columnPivot_of_isColumnReduction Z₂ FilledTriangle.e
      triangleReduction_after_add, degreewiseFaceIndex_indexedFace,
      degreewiseFaceIndex_indexedFace, trianglePivots_after_add]
    exact trianglePivots 4
  refine ⟨by decide, by decide, by decide, by decide, h₁, h₂, fun h => ?_⟩
  have he := congrArg (degreewiseFaceIndex FilledTriangle.e 1) (h₁.death_unique h)
  simp only [degreewiseFaceIndex_indexedFace] at he
  exact (by decide : (3 : FTI) ≠ 4) he

private theorem tiedPivots (j : FTI) :
    columnPivot ((reducedFaceBoundary Z₂ FilledTriangle.tiedOrder).col j) =
      (![none, none, none, some (1 : FTI), some 2, none, some 5] : FTI → Option FTI) j := by
  rw [FilledTriangle.tied_reduced_eq]
  exact trianglePivots j

private theorem tiedPairsZero :
    pivotIndexPairs (faceDegree FilledTriangle.tiedOrder)
      (reducedFaceBoundary Z₂ FilledTriangle.tiedOrder) 0 = ([(1, 3), (2, 4)] : List (FTI × FTI)) := by
  apply pairs_of_list _ (faceReduction_normalForm Z₂ FilledTriangle.tiedOrder).2.2.2.2.1
  · decide
  · simp only [tiedPivots]
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

private theorem tiedPairsOne :
    pivotIndexPairs (faceDegree FilledTriangle.tiedOrder)
      (reducedFaceBoundary Z₂ FilledTriangle.tiedOrder) 1 = ([(5, 6)] : List (FTI × FTI)) := by
  apply pairs_of_list _ (faceReduction_normalForm Z₂ FilledTriangle.tiedOrder).2.2.2.2.1
  · decide
  · simp only [tiedPivots]
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

example :
    let e := FilledTriangle.tiedOrder
    let b := indexedFace e (5 : FTI) 1 (by decide)
    let d := indexedFace e (6 : FTI) 2 (by decide)
    let d₀ := indexedFace e (3 : FTI) 1 (by decide)
    b.1 = {0, 2} ∧ d.1 = {0, 1, 2} ∧
      FilledTriangle.tiedFilter.value ⟨b.1, b.2.1⟩ = 1 ∧
      FilledTriangle.tiedFilter.value ⟨d.1, d.2.1⟩ = 1 ∧
      IsPersistencePair Z₂ e b d ∧
      degreewiseFaceIndex e 1 b < degreewiseFaceIndex e 2 d ∧
      FilledTriangle.tiedFilter.value ⟨b.1, b.2.1⟩ ≤
        FilledTriangle.tiedFilter.value ⟨d.1, d.2.1⟩ ∧
      b.1 ≠ d₀.1 ∧
      ∀ v : Face FT 0, degreewiseFaceIndex e 1 b ≠ degreewiseFaceIndex e 0 v := by
  have hp := pair_of_pivot FilledTriangle.tiedOrder (p := 1) (i := 5) (j := 6)
    (by decide) (by decide) (tiedPivots 6)
  have hp₀ := pair_of_pivot FilledTriangle.tiedOrder (p := 0) (i := 1) (j := 3)
    (by decide) (by decide) (tiedPivots 3)
  refine ⟨by decide, by decide, by decide, by decide,
    hp, hp.index_lt, hp.value_le, hp.birth_ne_death hp₀, ?_⟩
  intro v h
  have hc := congrArg Finset.card ((degreewiseFaceIndex_eq_iff _ _ _).mp h)
  change 2 = v.1.card at hc
  have hv := v.2.2
  omega

private theorem tiedFinitePoints :
    finitePart (dgm Z₂ FilledTriangle.tiedFilter 0).points = {(0, 1), (0, 1)} := by
  rw [finitePart_eq_pivotValues Z₂ FilledTriangle.tiedOrder, tiedPairsZero]
  rfl

example : (0, 1) ∈ finitePart (dgm Z₂ FilledTriangle.tiedFilter 0).points := by
  have h : (0, 1) ∈ finitePart (dgm Z₂ FilledTriangle.tiedFilter 0).points := by
    rw [tiedFinitePoints]
    exact Multiset.mem_cons_self _ _
  let hmem := mem_finitePart_dgm_iff_exists_isPersistencePair Z₂ FilledTriangle.tiedOrder 0 0 1
  obtain ⟨b, d, hp, hlt, hb, hd⟩ := hmem.mp h
  exact hmem.mpr ⟨b, d, hp, hlt, hb, hd⟩

example : (persistencePairDiagram Z₂ FilledTriangle.tiedOrder 0).points =
    {(0, (1 : WithTop ℕ)), (0, (1 : WithTop ℕ))} := by
  rw [persistencePairDiagram_points_eq_finitePart_dgm, tiedFinitePoints]
  rfl

example : (persistencePairDiagram Z₂ FilledTriangle.tiedOrder 1).points = 0 := by
  rw [persistencePairDiagram_points_eq_finitePart_dgm,
    finitePart_eq_pivotValues Z₂ FilledTriangle.tiedOrder, tiedPairsOne]
  rfl

end FilledTriangle

example (p : ℕ) : (persistencePairDiagram Z₂ Empty.e p).points = 0 := by
  rw [persistencePairDiagram_points_eq_finitePart_dgm, Empty.empty_diagram]
  rfl

section RealGrades

private def realGrade (t : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 5 then 5 else t

private theorem realGrade_mono (t : ℝ) (ht : 5 ≤ t) : Monotone (realGrade t) := by
  intro m n h
  unfold realGrade
  split_ifs
  · exact le_rfl
  · exact ht
  · omega
  · exact le_rfl

private def realFilter (t : ℝ) (ht : 5 ≤ t) : FilterFunction DE ℝ where
  value s := realGrade t (DelayedEdge.f.value s)
  mono := fun h => realGrade_mono t ht (DelayedEdge.f.mono h)

private noncomputable def realOrder (t : ℝ) (ht : 5 ≤ t) : CompatibleOrder (realFilter t ht) where
  enum := DelayedEdge.e.enum
  face_lt := DelayedEdge.e.face_lt
  monotone := (realGrade_mono t ht).comp DelayedEdge.e.monotone

private noncomputable def orderEight := realOrder 8 (by norm_num)
private noncomputable def orderNine := realOrder 9 (by norm_num)

private theorem realDiagrams (t : ℝ) (ht : 5 < t) :
    (persistencePairDiagram Z₂ (realOrder t ht.le) 0).points =
      {(5, (t : WithTop ℝ))} := by
  let e := realOrder t ht.le
  have hPairs : pivotIndexPairs (faceDegree e) (reducedFaceBoundary Z₂ e) 0 =
      ([(1, 2)] : List (DEI × DEI)) := delayedPairs
  change (persistencePairDiagram Z₂ e 0).points = _
  rw [persistencePairDiagram_points_eq_finitePart_dgm, finitePart_eq_pivotValues Z₂ e, hPairs]
  change (({(5, t)} : Multiset (ℝ × ℝ)).filter (fun q => q.1 ≠ q.2)).map
    (fun q => (q.1, (q.2 : WithTop ℝ))) = _
  rw [Multiset.filter_singleton, ite_eq_left ht.ne]
  rfl

example : (persistencePairDiagram Z₂ orderEight 0).points = {(5, (8 : WithTop ℝ))} :=
  realDiagrams 8 (by norm_num)

example : (persistencePairDiagram Z₂ orderNine 0).points = {(5, (9 : WithTop ℝ))} :=
  realDiagrams 9 (by norm_num)

example : bottleneck (persistencePairDiagram Z₂ orderEight 0) (persistencePairDiagram Z₂ orderNine 0) ≤
    ENNReal.ofReal 1 := by
  apply bottleneck_persistencePairDiagram_le_of_abs_sub_le Z₂ orderEight orderNine (by norm_num)
  intro s
  change |realGrade 8 (DelayedEdge.f.value s) - realGrade 9 (DelayedEdge.f.value s)| ≤ 1
  unfold realGrade
  split_ifs <;> norm_num

end RealGrades

end TDA.Persistence.Reduction.Examples
