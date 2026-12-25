import TDA.Persistence.Reduction.SimplicialReductionBasis
import TDA.Persistence.Reduction.EmptyComplexReduction
import TDA.Persistence.Reduction.FilledTriangleReduction
import TDA.Persistence.Reduction.HollowTriangleReduction
import TDA.Persistence.Reduction.FiniteInputExamples
import TDA.Persistence.Reduction.FiniteInputSublevelBasis
import TDA.Persistence.Reduction.SimplicialReductionBasisSignedFixtures
import Batteries.Tactic.OpenPrivate

/-!
# Examples of simplicial homology bases from reductions

Empty and saturated prefixes, ties at real grades, signed representatives from
mixed-degree reductions, and actual classes from an executable basis.
-/

namespace TDA.Persistence.Reduction.Examples

open TDA.Simplicial TDA.Filtration

section

universe w

open private labelBirth labelEquiv from TDA.Persistence.Reduction.SimplicialReductionBasis

variable (k : Type*) [Field k] [DecidableEq k]

private theorem live_iff {m : ℕ} (degree : Fin m → ℕ)
    (R : Matrix (Fin m) (Fin m) k) (h : DistinctPivots R) (p t : ℕ) (i : Fin m) :
    AliveCoordinate degree R p t i ↔ degree i = p ∧
      ((∃ j, columnPivot (R.col j) = some i ∧ i.val < t ∧ t ≤ j.val) ∨
        IsEssential R i ∧ i.val < t) := by
  apply and_congr_right
  intro _
  apply or_congr_left
  constructor
  · rintro ⟨hi, ht, hj⟩
    exact ⟨deathOfPivot R i hi, deathOfPivot_spec R i hi, ht, hj⟩
  · rintro ⟨j, hj, ht, hd⟩
    have hi : IsPivot R i := ⟨j, hj⟩
    exact ⟨hi, ht, (deathOfPivot_unique R h i j hi hj).symm ▸ hd⟩

private theorem cardOfPred {n : ℕ} (P Q : Fin n → Prop) [DecidablePred Q]
    (h : ∀ i, P i ↔ Q i) :
    Nat.card {i // P i} = (Finset.univ.filter Q).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem reducer {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] {α : Type w} [LinearOrder α] {f : FilterFunction K α}
    (e : CompatibleOrder f) : IsColumnReduction (faceBoundaryMatrix (ZMod 2) e)
      (reducedFaceBoundary (ZMod 2) e) (faceReductionChange (ZMod 2) e) :=
  matrixReductionTrace_isColumnReduction (faceBoundaryMatrix (ZMod 2) e)

private theorem zeroPrefix (p : ℕ) :
    Module.finrank (ZMod 2) (simplicialHomology (FilledTriangle.e.prefixComplex 0) (ZMod 2) p)
      = 0 := by
  rw [finrank_prefixHomology_of_isColumnReduction _ _ (reducer FilledTriangle.e)]
  have : IsEmpty (AliveFaceIndex (ZMod 2) FilledTriangle.e
      (reducedFaceBoundary (ZMod 2) FilledTriangle.e) p 0) :=
    ⟨fun i => i.elim (fun q => Nat.not_lt_zero _ q.2.2.1) (fun b => Nat.not_lt_zero _ b.2.2)⟩
  exact Nat.card_of_isEmpty

private theorem emptyLabels (p t : ℕ) :
    IsEmpty (AliveFaceIndex (ZMod 2) Empty.e (reducedFaceBoundary (ZMod 2) Empty.e) p t) :=
  ⟨fun i => i.elim (fun q => isEmptyElim (degreewiseFaceIndex Empty.e p q.1.1))
    (fun b => isEmptyElim (degreewiseFaceIndex Empty.e p b.1))⟩

private theorem emptyHomology (p t a : ℕ) :
    Module.finrank (ZMod 2) (simplicialHomology (Empty.e.prefixComplex t) (ZMod 2) p) = 0 ∧
    Module.finrank (ZMod 2) (simplicialHomology (Empty.f.sublevel a) (ZMod 2) p) = 0 := by
  constructor
  · rw [finrank_prefixHomology_of_isColumnReduction _ _ (reducer Empty.e)]
    exact @Nat.card_of_isEmpty _ (emptyLabels p t)
  · rw [finrank_sublevelHomology_of_isColumnReduction _ _ (reducer Empty.e)]
    exact @Nat.card_of_isEmpty _ (emptyLabels p (Empty.e.sublevelCount a))

private abbrev FilledIndex := Fin (faceCount FilledTriangle.C.toPre)

private def filledPivots : FilledIndex → Option FilledIndex :=
  ![none, none, none, some ⟨1, by decide⟩, some ⟨2, by decide⟩, none, some ⟨5, by decide⟩]

private theorem filledPivot (j : FilledIndex) :
    columnPivot ((reducedFaceBoundary (ZMod 2) FilledTriangle.e).col j) = filledPivots j := by
  have hp := congrArg (fun l : List (Option FilledIndex) => l[j.val]?) FilledTriangle.filled_pivots
  have hv : List.ofFn filledPivots =
      [none, none, none, some ⟨1, by decide⟩, some ⟨2, by decide⟩, none, some ⟨5, by decide⟩] := by
    decide +kernel
  rw [← hv, List.getElem?_ofFn, List.getElem?_ofFn] at hp
  simpa only [j.isLt, dite_true, Fin.eta, Option.some.injEq] using hp

private def filledLive (p t : ℕ) (i : FilledIndex) : Prop :=
  (![0, 0, 0, 1, 1, 1, 2] : FilledIndex → ℕ) i = p ∧
    ((∃ j : FilledIndex, filledPivots j = some i ∧ i.val < t ∧ t ≤ j.val) ∨
      i.val = 0 ∧ i.val < t)

private instance (p t : ℕ) : DecidablePred (filledLive p t) :=
  fun i => by unfold filledLive; infer_instance

private theorem filledLive_iff (p t : ℕ) (i : FilledIndex) :
    AliveCoordinate (faceDegree FilledTriangle.e) (reducedFaceBoundary (ZMod 2) FilledTriangle.e)
      p t i ↔ filledLive p t i := by
  rw [live_iff _ _ _ (reducer FilledTriangle.e).distinct, filledLive, FilledTriangle.filled_essential]
  have hd : faceDegree FilledTriangle.e i = (![0, 0, 0, 1, 1, 1, 2] : FilledIndex → ℕ) i := by
    fin_cases i <;> decide +kernel
  simp only [hd, filledPivot]

private theorem filledCard (p t : ℕ) :
    Nat.card (AliveFaceIndex (ZMod 2) FilledTriangle.e
      (reducedFaceBoundary (ZMod 2) FilledTriangle.e) p t) =
      (Finset.univ.filter (filledLive p t)).card :=
  (Nat.card_congr (labelEquiv _ _ (reducer FilledTriangle.e) p t)).trans
    (cardOfPred _ _ (filledLive_iff p t))

private theorem triangleBirths :
    ∀ i : FilledIndex, (filledLive 0 3 i ↔ i.val ≤ 2) ∧
      (filledLive 0 7 i ↔ i.val = 0) ∧ (filledLive 0 8 i ↔ i.val = 0) ∧
      (filledLive 1 6 i ↔ i.val = 5) := by
  decide +kernel

private theorem filledH0 (t : ℕ) (ht : t = 3 ∨ t = 7 ∨ t = 8) :
    (∃ B : Module.Basis (AliveFaceIndex (ZMod 2) FilledTriangle.e
        (reducedFaceBoundary (ZMod 2) FilledTriangle.e) 0 t) (ZMod 2)
        (simplicialHomology (FilledTriangle.e.prefixComplex t) (ZMod 2) 0),
      ⇑B = prefixReductionClass _ _ (reducer FilledTriangle.e) 0 t) ∧
    Module.finrank (ZMod 2) (simplicialHomology (FilledTriangle.e.prefixComplex t) (ZMod 2) 0) =
      if t = 3 then 3 else 1 := by
  refine ⟨exists_prefixHomologyBasis_of_isColumnReduction _ _ (reducer FilledTriangle.e) _ _, ?_⟩
  rw [finrank_prefixHomology_of_isColumnReduction _ _ (reducer FilledTriangle.e), filledCard]
  rcases ht with rfl | rfl | rfl <;> decide +kernel

private theorem filledFullPositive (p : ℕ) (hp : p = 1 ∨ p = 2) :
    Module.finrank (ZMod 2) (simplicialHomology
      (FilledTriangle.e.prefixComplex (faceCount FilledTriangle.C.toPre)) (ZMod 2) p) = 0 := by
  rw [finrank_prefixHomology_of_isColumnReduction _ _ (reducer FilledTriangle.e), filledCard]
  rcases hp with rfl | rfl <;> decide +kernel

private def realFilter : FilterFunction FilledTriangle.C.toPre ℝ where
  value s := FilledTriangle.tiedFilter.value s
  mono h := Nat.cast_le.mpr (FilledTriangle.tiedFilter.mono h)

private noncomputable def realOrder : CompatibleOrder realFilter where
  enum := FilledTriangle.tiedOrder.enum
  face_lt := FilledTriangle.tiedOrder.face_lt
  monotone := by
    intro i j hij
    exact Nat.cast_le.mpr (FilledTriangle.tiedOrder.monotone hij)

private theorem realCounts :
    realOrder.sublevelCount (1 / 2) = 3 ∧ realOrder.sublevelCount 1 = 7 := by
  have grade (i : FilledIndex) : realFilter.value (realOrder.enum i) =
      (if i.val < 3 then 0 else 1 : ℝ) := by
    have hn : FilledTriangle.tiedFilter.value (FilledTriangle.tiedOrder.enum i) =
        if i.val < 3 then 0 else 1 := by fin_cases i <;> decide +kernel
    change (↑(FilledTriangle.tiedFilter.value (FilledTriangle.tiedOrder.enum i)) : ℝ) = _
    rw [hn]
    split <;> norm_num
  have ha : 2 < realOrder.sublevelCount (1 / 2) :=
    (realOrder.value_le_iff_index_lt_sublevelCount (1 / 2) ⟨2, by decide⟩).mp (by rw [grade]; norm_num)
  have hb : ¬ 3 < realOrder.sublevelCount (1 / 2) :=
    mt (realOrder.value_le_iff_index_lt_sublevelCount (1 / 2) ⟨3, by decide⟩).mpr (by rw [grade]; norm_num)
  have hc : 6 < realOrder.sublevelCount 1 :=
    (realOrder.value_le_iff_index_lt_sublevelCount 1 ⟨6, by decide⟩).mp (by rw [grade]; norm_num)
  have hd : realOrder.sublevelCount 1 ≤ 7 := realOrder.sublevelCount_le_card 1
  exact ⟨by omega, by omega⟩

private theorem realCard (p t : ℕ) :
    Nat.card (AliveFaceIndex (ZMod 2) realOrder (reducedFaceBoundary (ZMod 2) realOrder) p t) =
      (Finset.univ.filter (filledLive p t)).card :=
  (Nat.card_congr (labelEquiv _ _ (reducer realOrder) p t)).trans
    (cardOfPred _ _ (filledLive_iff p t))

private theorem tiedPrefix :
    Module.finrank (ZMod 2) (simplicialHomology (realOrder.prefixComplex 6) (ZMod 2) 1) = 1 := by
  rw [finrank_prefixHomology_of_isColumnReduction _ _ (reducer realOrder), realCard]
  decide +kernel

private theorem tiedSublevels :
    Module.finrank (ZMod 2) (simplicialHomology (realFilter.sublevel (1 / 2)) (ZMod 2) 1) = 0 ∧
    Module.finrank (ZMod 2) (simplicialHomology (realFilter.sublevel 1) (ZMod 2) 1) = 0 ∧
    Module.finrank (ZMod 2) (simplicialHomology (realFilter.sublevel 1) (ZMod 2) 0) = 1 := by
  constructor
  · rw [finrank_sublevelHomology_of_isColumnReduction _ _ (reducer realOrder), realCard, realCounts.1]
    decide +kernel
  constructor <;>
    rw [finrank_sublevelHomology_of_isColumnReduction _ _ (reducer realOrder), realCard, realCounts.2] <;>
    decide +kernel

open private filledTriangle filledR filledColumn filledReduction mixedPair
  hollowCycle hollowR hollowU hollowChangeColumn hollowReduction mixedEssential
  from TDA.Persistence.Reduction.SimplicialReductionBasisSignedFixtures

private theorem mixedPairClass :
    ∃ B : Module.Basis (AliveFaceIndex ℚ FilledTriangle.e filledR 1 6) ℚ
        (simplicialHomology (FilledTriangle.e.prefixComplex 6) ℚ 1),
      B mixedPair = simplicialHomologyClass ℚ _ _ (prefixReductionCycle ℚ _ filledReduction 1 6 mixedPair) ∧
      (prefixChainEquiv ℚ FilledTriangle.e 6 1
        (prefixReductionCycle ℚ _ filledReduction 1 6 mixedPair).1).1 = ![0, 0, 0, 1, 1, -1, 0] := by
  obtain ⟨B, hB⟩ := exists_prefixHomologyBasis_of_isColumnReduction ℚ _ filledReduction 1 6
  refine ⟨B, congrFun hB mixedPair, ?_⟩
  refine (prefixReductionCycle_coordinates ℚ FilledTriangle.e filledReduction 1 6 mixedPair).trans ?_
  have hd := degreewiseFaceIndex_indexedFace FilledTriangle.e filledTriangle 2 rfl
  change faceDegreeComponent FilledTriangle.e 1
    (filledR.col (degreewiseFaceIndex FilledTriangle.e 2 (indexedFace FilledTriangle.e filledTriangle 2 rfl))) = _
  have hc := (congrArg filledR.col hd).trans filledColumn
  refine (congrArg (faceDegreeComponent FilledTriangle.e 1) hc).trans ?_
  funext i
  change Fin 7 at i
  fin_cases i <;> decide +kernel

private theorem mixedEssentialClass :
    ∃ B : Module.Basis (AliveFaceIndex ℚ HollowTriangle.e hollowR 1 6) ℚ
        (simplicialHomology (HollowTriangle.e.prefixComplex 6) ℚ 1),
      B mixedEssential = simplicialHomologyClass ℚ _ _ (prefixReductionCycle ℚ _ hollowReduction 1 6 mixedEssential) ∧
      (prefixChainEquiv ℚ HollowTriangle.e 6 1
        (prefixReductionCycle ℚ _ hollowReduction 1 6 mixedEssential).1).1 = ![0, 0, 0, -1, -1, 1] := by
  obtain ⟨B, hB⟩ := exists_prefixHomologyBasis_of_isColumnReduction ℚ _ hollowReduction 1 6
  refine ⟨B, congrFun hB mixedEssential, ?_⟩
  refine (prefixReductionCycle_coordinates ℚ HollowTriangle.e hollowReduction 1 6 mixedEssential).trans ?_
  have hd := degreewiseFaceIndex_indexedFace HollowTriangle.e hollowCycle 1 rfl
  change faceDegreeComponent HollowTriangle.e 1
    (hollowU.col (degreewiseFaceIndex HollowTriangle.e 1 (indexedFace HollowTriangle.e hollowCycle 1 rfl))) = _
  have hc := (congrArg hollowU.col hd).trans hollowChangeColumn
  refine (congrArg (faceDegreeComponent HollowTriangle.e 1) hc).trans ?_
  funext i
  change Fin 6 at i
  fin_cases i <;> decide +kernel

private theorem labelNormal {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] {α : Type w} [LinearOrder α] {f : FilterFunction K α}
    (e : CompatibleOrder f) {p t : ℕ}
    (i : AliveFaceIndex (ZMod 2) e (reducedFaceBoundary (ZMod 2) e) p t) :
    normalColumn (reducedFaceBoundary (ZMod 2) e) (faceReductionChange (ZMod 2) e)
        (labelBirth _ e i) =
      reductionCycleVector (ZMod 2) e (reducedFaceBoundary (ZMod 2) e)
        (faceReductionChange (ZMod 2) e) p t i := by
  let R := reducedFaceBoundary (ZMod 2) e
  let U := faceReductionChange (ZMod 2) e
  have h := faceReduction_normalForm (ZMod 2) e
  cases i with
  | inl q =>
    let b := degreewiseFaceIndex e p q.1.1
    let d := degreewiseFaceIndex e (p + 1) q.1.2
    have hp : columnPivot (R.col d) = some b := (isPersistencePair_iff_columnPivot _ _ _ _).mp q.2.1
    have hb : IsPivot R b := ⟨d, hp⟩
    have h1 : R b d = 1 :=
      (show ∀ c : ZMod 2, c ≠ 0 → c = 1 from by decide) _ ((columnPivot_some_iff _ _).mp hp).1
    change normalColumn R U b = faceDegreeComponent e p (R.col d)
    rw [normalColumn_pivot R U b hb, deathOfPivot_unique R h.2.2.2.2.1 b d hb hp, h1, inv_one, one_smul]
    funext j
    by_cases hd : faceDegree e j = p
    · simp [faceDegreeComponent, hd]
    · have hz : R j d = 0 := by
        by_contra hn
        exact hd (Nat.add_right_cancel ((h.2.2.1 j d hn).symm.trans
          (degreewiseFaceIndex_degree e (p + 1) q.1.2)))
      simp [faceDegreeComponent, hd, hz]
  | inr b =>
    let j := degreewiseFaceIndex e p b.1
    change normalColumn R U j = faceDegreeComponent e p (U.col j)
    rw [normalColumn_nonpivot R U j b.2.1.2]
    funext l
    by_cases hl : faceDegree e l = p
    · simp [faceDegreeComponent, hl]
    · rw [faceDegreeComponent, ite_eq_right hl]
      exact h.2.1.degree_support l j (by simpa only [j, degreewiseFaceIndex_degree] using hl)

section Computed

open FiniteInput

private theorem castAlive {m n : ℕ} (h : m = n)
    (degree : Fin m → ℕ) (R : Matrix (Fin m) (Fin m) (ZMod 2)) (p t : ℕ) (i : Fin m) :
    AliveCoordinate (degree ∘ (finCongr h).symm)
      (Matrix.reindex (finCongr h) (finCongr h) R) p t (finCongr h i) ↔
      AliveCoordinate degree R p t i := by
  cases h
  rfl

private noncomputable def listToFaces (xs : Input) (h : Valid xs) (p t : ℕ) :
    letI := faceFintype xs h
    {i // AliveCoordinate (degree xs) (reduced xs) p t i} ≃
      {j // AliveCoordinate (faceDegree (compatibleOrder xs h))
        (reducedFaceBoundary (ZMod 2) (compatibleOrder xs h)) p t j} := by
  letI := faceFintype xs h
  let E := finCongr (faceCount_eq_length xs h)
  refine Equiv.subtypeEquiv E.symm (fun i => ?_)
  have hd : degree xs = faceDegree (compatibleOrder xs h) ∘ E.symm :=
    funext (degree_eq_faceDegree xs h)
  rw [hd, reduced_reindex xs h]
  simpa only [← show finCongr (faceCount_eq_length xs h) = E from rfl, Equiv.apply_symm_apply] using
    castAlive (faceCount_eq_length xs h) _ _ p t (E.symm i)

private def sphereBirth : Fin 14 := ⟨13, by decide⟩

private abbrev sphereBoundary : Matrix (Fin 14) (Fin 14) (ZMod 2) := Examples.tetrahedralBoundary

private theorem sphereLive (j : Fin Examples.sphere.length) :
    AliveCoordinate (degree Examples.sphere) (reduced Examples.sphere) 2 14 j ↔ j = sphereBirth := by
  have h := (matrixReductionTrace_isColumnReduction (boundary Examples.sphere)).distinct
  change DistinctPivots (reduced Examples.sphere) at h
  rw [live_iff _ _ _ h]
  have hdead : ¬ ∃ d : Fin Examples.sphere.length,
      columnPivot ((reduced Examples.sphere).col d) = some j ∧ j.val < 14 ∧ 14 ≤ d.val :=
    fun ⟨d, _, _, hd⟩ => Nat.not_lt_of_ge hd d.isLt
  have hj : j.val < 14 := j.isLt
  rw [or_iff_right hdead]
  simp only [hj, and_true]
  rw [reduced, trace, Examples.sphere_boundary]
  unfold IsEssential IsPivot
  suffices ∀ i : Fin 14, (degree Examples.sphere i = 2 ∧
      (columnPivot ((replay sphereBoundary (matrixReductionTrace sphereBoundary)).col i) = none ∧
        ¬ ∃ d : Fin 14, columnPivot ((replay sphereBoundary
          (matrixReductionTrace sphereBoundary)).col d) = some i)) ↔ i = sphereBirth by
    exact this j
  intro i
  fin_cases i <;> decide +kernel

private theorem sphereColumn (j : Fin Examples.sphere.length) :
    normalColumn (reduced Examples.sphere) (change Examples.sphere) sphereBirth j =
      if 10 ≤ j.val then 1 else 0 := by
  have hn : ¬ IsPivot (reduced Examples.sphere) sphereBirth := by
    unfold IsPivot reduced trace
    rw [Examples.sphere_boundary]
    decide +kernel
  rw [normalColumn_nonpivot _ _ _ hn, change, trace, Examples.sphere_boundary]
  suffices ∀ i : Fin 14, (traceChange (matrixReductionTrace sphereBoundary)).col sphereBirth i =
      if 10 ≤ i.val then 1 else 0 by exact this j
  decide +kernel

private def singleBasisWith (xs : Input) (h : Valid xs) (p t : ℕ)
    (v : Fin xs.length → ZMod 2) : Prop :=
  letI := faceFintype xs h
  let e := compatibleOrder xs h
  ∃ B : Module.Basis (AliveFaceIndex (ZMod 2) e (reducedFaceBoundary (ZMod 2) e) p t)
      (ZMod 2) (simplicialHomology (e.prefixComplex t) (ZMod 2) p),
    Nat.card (AliveFaceIndex (ZMod 2) e (reducedFaceBoundary (ZMod 2) e) p t) = 1 ∧
    ∃ i, B i = prefixReductionClass _ e (reducer e) p t i ∧
      ∀ j : Fin xs.length, (prefixChainEquiv (ZMod 2) e t p
        (prefixReductionCycle _ e (reducer e) p t i).1).1
          ((finCongr (faceCount_eq_length xs h)).symm j) = v j

private theorem singleBasis (xs : Input) (h : Valid xs) (p t : ℕ) (b : Fin xs.length)
    (hb : ∀ j, AliveCoordinate (degree xs) (reduced xs) p t j ↔ j = b)
    (v : Fin xs.length → ZMod 2) (hv : normalColumn (reduced xs) (change xs) b = v) :
    singleBasisWith xs h p t v := by
  let := faceFintype xs h
  let e := compatibleOrder xs h
  let E := (listToFaces xs h p t).trans (labelEquiv _ e (reducer e) p t).symm
  let q := E ⟨b, (hb b).mpr rfl⟩
  have hq : labelBirth _ e q = (finCongr (faceCount_eq_length xs h)).symm b :=
    congrArg Subtype.val ((labelEquiv _ e (reducer e) p t).apply_symm_apply _)
  obtain ⟨B, hB⟩ := exists_prefixHomologyBasis_of_isColumnReduction _ e (reducer e) p t
  refine ⟨B, ?_, q, congrFun hB q, fun j => ?_⟩
  · rw [← Nat.card_congr E, Nat.card_congr (Equiv.subtypeEquivRight hb)]
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_eq b
  have hz := (prefixReductionCycle_coordinates _ e (reducer e) p t q).trans (labelNormal e q).symm
  rw [hq, ← normalColumn_faceVector xs h, hv] at hz
  let F := finCongr (faceCount_eq_length xs h)
  have hj := congrFun hz (F.symm j)
  change _ = v (F (F.symm j)) at hj
  rw [F.apply_symm_apply] at hj
  exact hj

private theorem sphereTop :
    singleBasisWith Examples.sphere Examples.sphere_valid 2 14 (fun j => if 10 ≤ j.val then 1 else 0) :=
  singleBasis Examples.sphere Examples.sphere_valid 2 14 sphereBirth sphereLive _ (funext sphereColumn)

private noncomputable def recordLabels (xs : Input) (h : Valid xs) (p : ℕ) (a : ℤ) :
    letI := faceFintype xs h
    BasisIndex xs p a ≃ AliveFaceIndex (ZMod 2) (compatibleOrder xs h)
      (reducedFaceBoundary (ZMod 2) (compatibleOrder xs h)) p ((compatibleOrder xs h).sublevelCount a) := by
  let := faceFintype xs h
  let e := compatibleOrder xs h
  let E := Equiv.ofBijective _ (basisRecord_birth_bijective xs h p a)
  exact E.trans ((listToFaces xs h p (sublevelStage xs a)).trans
    ((Equiv.subtypeEquivRight (fun i => by
      change AliveCoordinate _ _ p (sublevelStage xs a) i ↔ AliveCoordinate _ _ p (e.sublevelCount a) i
      rw [sublevelStage_eq_count xs h a])).trans
      (labelEquiv _ e (reducer e) p _).symm))

private theorem includedClass {K L : PreAbstractSimplicialComplex ℕ} (h : K ≤ L) (p : ℕ)
    (z : simplicialCycles K (ZMod 2) p) :
    (simplicialHomologyIncl (ZMod 2) h p).hom (simplicialHomologyClass (ZMod 2) K p z) =
      simplicialHomologyClass (ZMod 2) L p (simplicialCycleIncl (ZMod 2) h p z) := by
  let Q := homologyKernelQuotient (ZMod 2) (simplicialChainComplex L (ZMod 2)) p
  apply Q.toLinearEquiv.injective
  change Q.hom.hom _ = Q.hom.hom _
  rw [simplicialHomologyClass_quotient]
  have he := congrArg (fun m => ModuleCat.Hom.hom m (simplicialHomologyClass (ZMod 2) K p z))
    (simplicialHomologyIncl_quotient_naturality (ZMod 2) h p)
  change Q.hom.hom _ = simplicialQuotientIncl (ZMod 2) h p
    ((homologyKernelQuotient (ZMod 2) (simplicialChainComplex K (ZMod 2)) p).hom.hom _) at he
  rwa [simplicialHomologyClass_quotient, simplicialQuotientIncl_mkQ] at he

private theorem compareClass (xs : Input) (h : Valid xs) (a : ℤ) (p : ℕ)
    (r : Representative xs.length) (hr : r ∈ representedOccurrences xs)
    (hp : r.occurrence.degree = p) (ha : r.occurrence.birth ≤ a) :
    letI := faceFintype xs h
    let e := compatibleOrder xs h
    ∀ i : AliveFaceIndex (ZMod 2) e (reducedFaceBoundary (ZMod 2) e) p (e.sublevelCount a),
      labelBirth _ e i = (finCongr (faceCount_eq_length xs h)).symm r.birthIndex →
      sublevelReductionClass _ e (reducer e) p a i = hp ▸ sublevelClass xs h r hr a ha := by
  subst p
  let := faceFintype xs h
  let e := compatibleOrder xs h
  let p := r.occurrence.degree
  let he := e.sublevel_eq_prefixComplex a
  change ∀ i : AliveFaceIndex (ZMod 2) e _ p (e.sublevelCount a),
    labelBirth _ e i = _ → _
  intro i hb
  let z := prefixReductionCycle _ e (reducer e) p (e.sublevelCount a) i
  have hc := sublevelCycle_coordinates xs h r hr a ha
  have ht := sublevelStage_eq_count xs h a
  have hc' : (prefixChainEquiv (ZMod 2) e (e.sublevelCount a) p
      (simplicialCycleIncl (ZMod 2) he.le p (sublevelCycle xs h r hr a ha)).1).1 =
        faceVector xs h (chainVector r.cycle) := by
    have transport (s t : ℕ) (hst : s = t)
        (hs : (gradeFilter xs h).sublevel a ≤ e.prefixComplex s)
        (ht : (gradeFilter xs h).sublevel a ≤ e.prefixComplex t) :
        (prefixChainEquiv (ZMod 2) e s p
          (simplicialCycleIncl (ZMod 2) hs p (sublevelCycle xs h r hr a ha)).1).1 =
        (prefixChainEquiv (ZMod 2) e t p
          (simplicialCycleIncl (ZMod 2) ht p (sublevelCycle xs h r hr a ha)).1).1 := by
      subst t
      rfl
    exact (transport _ _ ht (sublevel_eq_prefix xs h a).le he.le).symm.trans hc
  have hz : simplicialCycleIncl (ZMod 2) he.le p (sublevelCycle xs h r hr a ha) = z := by
    apply (prefixCycleCoordinateEquiv (ZMod 2) e (e.sublevelCount a) p).injective
    apply Subtype.ext
    change (prefixChainEquiv (ZMod 2) e (e.sublevelCount a) p
      (simplicialCycleIncl (ZMod 2) he.le p (sublevelCycle xs h r hr a ha)).1).1 =
        (prefixChainEquiv (ZMod 2) e (e.sublevelCount a) p z.1).1
    rw [hc', returned_normalColumn xs r hr, normalColumn_faceVector, ← hb,
      labelNormal, prefixReductionCycle_coordinates]
  change (simplicialHomologyIncl _ he.symm.le p).hom (simplicialHomologyClass _ _ _ z) =
    simplicialHomologyClass _ _ _ (sublevelCycle xs h r hr a ha)
  rw [includedClass, ← hz, ← LinearMap.comp_apply, ← simplicialCycleIncl_comp, simplicialCycleIncl_id]
  rfl

private theorem computedAgreement (xs : Input) (h : Valid xs) (p : ℕ) (a : ℤ) :
    letI := faceFintype xs h
    let e := compatibleOrder xs h
    ∃ B : Module.Basis (AliveFaceIndex (ZMod 2) e (reducedFaceBoundary (ZMod 2) e) p (e.sublevelCount a))
        (ZMod 2) (simplicialHomology ((gradeFilter xs h).sublevel a) (ZMod 2) p),
      ∀ i, B (recordLabels xs h p a i) = sublevelBasis xs h p a i := by
  let := faceFintype xs h
  let e := compatibleOrder xs h
  obtain ⟨B, hB⟩ := exists_sublevelHomologyBasis_of_isColumnReduction _ e (reducer e) p a
  refine ⟨B, fun i => ?_⟩
  rw [congrFun hB (recordLabels xs h p a i), sublevelBasis_apply, basisClass_eq_sublevelClass]
  apply compareClass
  exact congrArg Subtype.val ((labelEquiv _ e (reducer e) p _).apply_symm_apply _)

private theorem computedCuts :
    let xs := Examples.filled
    let h := Examples.filled_valid
    letI := faceFintype xs h
    let e := compatibleOrder xs h
    let agreeAt := fun p a =>
      ∃ B : Module.Basis (AliveFaceIndex (ZMod 2) e (reducedFaceBoundary (ZMod 2) e) p
          (e.sublevelCount a)) (ZMod 2) (simplicialHomology ((gradeFilter xs h).sublevel a) (ZMod 2) p),
        ∀ i, B (recordLabels xs h p a i) = sublevelBasis xs h p a i
    agreeAt 0 0 ∧ agreeAt 1 1 :=
  ⟨computedAgreement Examples.filled Examples.filled_valid 0 0,
    computedAgreement Examples.filled Examples.filled_valid 1 1⟩

end Computed
end
end TDA.Persistence.Reduction.Examples
