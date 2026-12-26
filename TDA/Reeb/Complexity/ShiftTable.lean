import TDA.Reeb.Complexity.Cells
import TDA.Reeb.Complexity.TokenEquiv

open TDA.Reeb OpenInterval CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

variable {n m : ℕ}

/-- The target grid contains the source levels and the levels shifted by the radius. -/
structure Adequate (S : CriticalValues n) (T : CriticalValues m) (ε : ℝ≥0) : Prop where
  /-- Every source level occurs in the target grid. -/
  base : Set.range S.value ⊆ Set.range T.value
  /-- Every shifted source level occurs in the target grid. -/
  shift : Set.range (S.shifted ε).value ⊆ Set.range T.value

/-- The expanded grid `around g r` contains the levels of `g` and their shifts by `±r`. -/
theorem adequate_around (g : Grid n) (r : Radius) :
    Adequate g.real (around g r).2.real (eps r) where
  base := by rw [around_range]; exact Set.subset_union_left
  shift := by rw [around_range]; exact Set.subset_union_right

/-- A natural table assigns component maps to target cells and commutes with every inclusion. -/
structure Table (S : CriticalValues n) (T : CriticalValues m)
    (L N : Layers n) (ε : ℝ≥0) where
  /-- The component map at each cell. -/
  run : ∀ c : Cell m, Parts S L (view T c) → Parts S N (thicken ε (view T c))
  /-- The component maps commute with inclusions of cells. -/
  natural : ∀ (c d : Cell m) (h : view T c ≤ view T d) (x : Parts S L (view T c)),
    push S N (thicken_mono h) (run c x) = run d (push S L h x)

private noncomputable def envelopeCell (T : CriticalValues m) (I : OpenInterval) : Cell m :=
  Classical.choose (envelope_cell (S := T) I)

private theorem envelopeCell_spec (T : CriticalValues m) (I : OpenInterval) :
    view T (envelopeCell T I) = T.envelope I :=
  Classical.choose_spec (envelope_cell (S := T) I)

private theorem sourceEnvelopeEq {S : CriticalValues n} {T : CriticalValues m} {ε : ℝ≥0}
    (h : Adequate S T ε) (I : OpenInterval) (c : Cell m)
    (hc : view T c = T.envelope I) : S.envelope I = S.envelope (view T c) := by
  calc
    S.envelope I = S.envelope (T.envelope I) := (envelope_refine h.base I).symm
    _ = S.envelope (view T c) := congrArg S.envelope hc.symm

private theorem targetEnvelopeEq {S : CriticalValues n} {T : CriticalValues m} {ε : ℝ≥0}
    (h : Adequate S T ε) (I : OpenInterval) (c : Cell m)
    (hc : view T c = T.envelope I) :
    S.envelope (thicken ε I) = S.envelope (thicken ε (view T c)) := by
  calc
    S.envelope (thicken ε I) = S.envelope (thicken ε (T.envelope I)) :=
      (envelope_shift h.shift I).symm
    _ = S.envelope (thicken ε (view T c)) := congrArg (fun J => S.envelope (thicken ε J)) hc.symm

/-- Extend a cell map to an arbitrary interval by normalizing it on the target grid. -/
noncomputable def applyAt {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε)
    (I : OpenInterval) : Parts S L I → Parts S N (thicken ε I) := fun x =>
  let c := envelopeCell T I
  let hc := envelopeCell_spec T I
  ((moveEq S N (targetEnvelopeEq h I c hc)).symm)
    (a.run c (moveEq S L (sourceEnvelopeEq h I c hc) x))

private theorem moveEq_self {S : CriticalValues n} {L : Layers n} (I : OpenInterval)
    (h : S.envelope I = S.envelope I) : moveEq S L h = Equiv.refl _ := by
  ext x
  induction x using Quot.ind
  rfl

private theorem applyAt_cell {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε)
    (I : OpenInterval) (c : Cell m) (hc : view T c = T.envelope I)
    (x : Parts S L I) :
    applyAt h a I x =
      (moveEq S N (targetEnvelopeEq h I c hc)).symm
        (a.run c (moveEq S L (sourceEnvelopeEq h I c hc) x)) := by
  have hc' : c = envelopeCell T I := by
    apply (view_injective T)
    rw [hc, envelopeCell_spec]
  subst c
  have heq : hc = envelopeCell_spec T I := Subsingleton.elim _ _
  rw [heq]
  rfl

/-- Extension commutes with every inclusion of open intervals. -/
theorem applyAt_natural {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε)
    {I J : OpenInterval} (hIJ : I ≤ J) (x : Parts S L I) :
    push S N (thicken_mono hIJ) (applyAt h a I x) =
      applyAt h a J (push S L hIJ x) := by
  let c := envelopeCell T I
  let d := envelopeCell T J
  have hc : view T c = T.envelope I := envelopeCell_spec T I
  have hd : view T d = T.envelope J := envelopeCell_spec T J
  have hI : I ≤ view T c := by rw [hc]; exact T.le_envelope I
  have hJ : J ≤ view T d := by rw [hd]; exact T.le_envelope J
  have hcd : view T c ≤ view T d := by rw [hc, hd]; exact T.envelope_mono hIJ
  let eI := moveEq S L (sourceEnvelopeEq h I c hc)
  let eJ := moveEq S L (sourceEnvelopeEq h J d hd)
  let fI := moveEq S N (targetEnvelopeEq h I c hc)
  let fJ := moveEq S N (targetEnvelopeEq h J d hd)
  have heI : ∀ y, eI y = push S L hI y := fun y => moveEq_eq_push S L _ hI y
  have heJ : ∀ y, eJ y = push S L hJ y := fun y => moveEq_eq_push S L _ hJ y
  have hfI : ∀ y, fI y = push S N (thicken_mono (ε := ε) hI) y :=
    fun y => moveEq_eq_push S N _ (thicken_mono (ε := ε) hI) y
  have hfJ : ∀ y, fJ y = push S N (thicken_mono (ε := ε) hJ) y :=
    fun y => moveEq_eq_push S N _ (thicken_mono (ε := ε) hJ) y
  rw [applyAt_cell h a I c hc, applyAt_cell h a J d hd]
  change push S N (thicken_mono hIJ) (fI.symm (a.run c (eI x))) =
    fJ.symm (a.run d (eJ (push S L hIJ x)))
  apply fJ.injective
  rw [Equiv.apply_symm_apply]
  have hpaths : (thicken_mono (ε := ε) hIJ).trans (thicken_mono (ε := ε) hJ) =
      (thicken_mono (ε := ε) hI).trans (thicken_mono (ε := ε) hcd) := Subsingleton.elim _ _
  have hinput : eJ (push S L hIJ x) = push S L hcd (eI x) := by
    rw [heJ, heI]
    calc
      push S L hJ (push S L hIJ x) = push S L (hIJ.trans hJ) x :=
        push_comp S L hIJ hJ x
      _ = push S L (hI.trans hcd) x := by
        congr 1
      _ = push S L hcd (push S L hI x) := (push_comp S L hI hcd x).symm
  calc
    fJ (push S N (thicken_mono hIJ) (fI.symm (a.run c (eI x)))) =
        push S N (thicken_mono hJ)
          (push S N (thicken_mono hIJ) (fI.symm (a.run c (eI x)))) := hfJ _
    _ = push S N (thicken_mono hcd)
          (push S N (thicken_mono hI) (fI.symm (a.run c (eI x)))) := by
        rw [push_comp, hpaths, ← push_comp]
    _ = push S N (thicken_mono hcd) (a.run c (eI x)) := by
        congr 1
        calc
          push S N (thicken_mono hI) (fI.symm (a.run c (eI x))) =
              fI (fI.symm (a.run c (eI x))) := (hfI _).symm
          _ = a.run c (eI x) := Equiv.apply_symm_apply _ _
    _ = a.run d (push S L hcd (eI x)) := a.natural c d hcd (eI x)
    _ = a.run d (eJ (push S L hIJ x)) := by rw [hinput]

/-- On a target cell, the extension is the prescribed component map. -/
theorem applyAt_view {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε)
    (c : Cell m) (x : Parts S L (view T c)) :
    applyAt h a (view T c) x = a.run c x := by
  have hc : view T c = T.envelope (view T c) := (view_normal (S := T) c).symm
  rw [applyAt_cell h a (view T c) c hc]
  have hsrc : sourceEnvelopeEq h (view T c) c hc = rfl := Subsingleton.elim _ _
  have htgt : targetEnvelopeEq h (view T c) c hc = rfl := Subsingleton.elim _ _
  rw [hsrc, htgt]
  rw [moveEq_self, moveEq_self]
  rfl

/-- For an interval `I` inside a target cell, the extension at `I` followed by the inclusion is
the table entry of the cell on the included class. -/
theorem push_applyAt {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε)
    {I : OpenInterval} {c : Cell m} (hI : I ≤ view T c) (x : Parts S L I) :
    push S N (thicken_mono hI) (applyAt h a I x) = a.run c (push S L hI x) := by
  rw [applyAt_natural, applyAt_view]

/-- When a target cell represents the envelope of `I`, the extension at `I` takes the value `y`
exactly when the table entry of the cell takes the included value. -/
theorem applyAt_eq_iff {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε)
    {I : OpenInterval} {c : Cell m} (hc : view T c = T.envelope I)
    (x : Parts S L I) (y : Parts S N (thicken ε I)) :
    applyAt h a I x = y ↔
      a.run c (push S L ((T.le_envelope I).trans hc.ge) x) =
        push S N (thicken_mono ((T.le_envelope I).trans hc.ge)) y := by
  have hE := targetEnvelopeEq h I c hc
  rw [← push_applyAt h, ← moveEq_eq_push S N hE, ← moveEq_eq_push S N hE,
    (moveEq S N hE).injective.eq_iff]

private noncomputable def tableForward {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε) :
    L.data.toCosheaf S ⟶ (smoothing ε).obj (N.data.toCosheaf S) where
  app I := TypeCat.ofHom (fun y =>
    partsEquiv S N (thicken ε I)
      (applyAt h a I ((partsEquiv S L I).symm y)))
  naturality I J f := by
    ext y
    let k : I ≤ J := leOfHom f
    let x := (partsEquiv S L I).symm y
    have hy : partsEquiv S L I x = y := Equiv.apply_symm_apply _ _
    have hF : (L.data.toCosheaf S).map f y =
        partsEquiv S L J (push S L k x) := by
      calc
        (L.data.toCosheaf S).map f y =
            (L.data.toCosheaf S).map f (partsEquiv S L I x) := by rw [hy]
        _ = (L.data.toCosheaf S).map (homOfLE k) (partsEquiv S L I x) := by
          exact types_congr_hom
            (map_eq_map_of_interval (L.data.toCosheaf S) f (homOfLE k))
            (partsEquiv S L I x)
        _ = partsEquiv S L J (push S L k x) :=
          (partsEquiv_natural S L k x).symm
    have hG :
        (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) k)) =
          ((smoothing ε).obj (N.data.toCosheaf S)).map f := by
      change (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) k)) =
        (N.data.toCosheaf S).map ((thickenFunctor ε).map f)
      apply congrArg
      exact Subsingleton.elim _ _
    calc
      partsEquiv S N (thicken ε J)
          (applyAt h a J ((partsEquiv S L J).symm
            ((L.data.toCosheaf S).map f y))) =
        partsEquiv S N (thicken ε J) (applyAt h a J (push S L k x)) := by
          rw [hF, Equiv.symm_apply_apply]
      _ = partsEquiv S N (thicken ε J)
          (push S N (thicken_mono (ε := ε) k) (applyAt h a I x)) := by
        rw [applyAt_natural]
      _ = (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) k))
          (partsEquiv S N (thicken ε I) (applyAt h a I x)) :=
        partsEquiv_natural S N (thicken_mono (ε := ε) k) _
      _ = ((smoothing ε).obj (N.data.toCosheaf S)).map f
          (partsEquiv S N (thicken ε I) (applyAt h a I x)) := by rw [hG]

private noncomputable def tableBackward {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0}
    (α : L.data.toCosheaf S ⟶ (smoothing ε).obj (N.data.toCosheaf S)) :
    Table S T L N ε where
  run c x := (partsEquiv S N (thicken ε (view T c))).symm
    (α.app (view T c) (partsEquiv S L (view T c) x))
  natural c d hcd x := by
    apply (partsEquiv S N (thicken ε (view T d))).injective
    calc
      partsEquiv S N (thicken ε (view T d))
          (push S N (thicken_mono (ε := ε) hcd)
            ((partsEquiv S N (thicken ε (view T c))).symm
              (α.app (view T c) (partsEquiv S L (view T c) x)))) =
        (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) hcd))
          (α.app (view T c) (partsEquiv S L (view T c) x)) := by
            rw [partsEquiv_natural, Equiv.apply_symm_apply]
      _ = α.app (view T d) (partsEquiv S L (view T d) (push S L hcd x)) := by
        have hmap : (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) hcd)) =
            ((smoothing ε).obj (N.data.toCosheaf S)).map (homOfLE hcd) := by
          change (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) hcd)) =
            (N.data.toCosheaf S).map ((thickenFunctor ε).map (homOfLE hcd))
          apply congrArg
          exact Subsingleton.elim _ _
        rw [hmap]
        rw [partsEquiv_natural S L hcd x]
        exact (types_congr_hom (α.naturality (homOfLE hcd))
          (partsEquiv S L (view T c) x)).symm
      _ = partsEquiv S N (thicken ε (view T d))
          ((partsEquiv S N (thicken ε (view T d))).symm
            (α.app (view T d) (partsEquiv S L (view T d) (push S L hcd x)))) := by
        rw [Equiv.apply_symm_apply]

private theorem tableBackward_eval {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε)
    (α : L.data.toCosheaf S ⟶ (smoothing ε).obj (N.data.toCosheaf S))
    (I : OpenInterval) (x : Parts S L I) :
    partsEquiv S N (thicken ε I) (applyAt h (tableBackward α) I x) =
      α.app I (partsEquiv S L I x) := by
  let c := envelopeCell T I
  have hc : view T c = T.envelope I := envelopeCell_spec T I
  have hI : I ≤ view T c := by rw [hc]; exact T.le_envelope I
  let e := moveEq S L (sourceEnvelopeEq h I c hc)
  let f := moveEq S N (targetEnvelopeEq h I c hc)
  let q := (partsEquiv S N (thicken ε I)).symm.trans
    (f.trans (partsEquiv S N (thicken ε (view T c))))
  have hq (z : (N.data.toCosheaf S).obj (thicken ε I)) :
      q z = (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) hI)) z := by
    change partsEquiv S N (thicken ε (view T c)) (f ((partsEquiv S N (thicken ε I)).symm z)) = _
    calc
      partsEquiv S N (thicken ε (view T c)) (f ((partsEquiv S N (thicken ε I)).symm z)) =
          partsEquiv S N (thicken ε (view T c))
            (push S N (thicken_mono (ε := ε) hI) ((partsEquiv S N (thicken ε I)).symm z)) := by
              congr 1
      _ = (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) hI)) z := by
        rw [partsEquiv_natural, Equiv.apply_symm_apply]
  have hmap : (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) hI)) =
      ((smoothing ε).obj (N.data.toCosheaf S)).map (homOfLE hI) := by
    change (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) hI)) =
      (N.data.toCosheaf S).map ((thickenFunctor ε).map (homOfLE hI))
    apply congrArg
    exact Subsingleton.elim _ _
  have hnat : α.app (view T c)
        ((L.data.toCosheaf S).map (homOfLE hI) (partsEquiv S L I x)) =
      (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) hI))
        (α.app I (partsEquiv S L I x)) := by
    calc
      α.app (view T c) ((L.data.toCosheaf S).map (homOfLE hI) (partsEquiv S L I x)) =
          ((smoothing ε).obj (N.data.toCosheaf S)).map (homOfLE hI)
            (α.app I (partsEquiv S L I x)) :=
        types_congr_hom (α.naturality (homOfLE hI)) _
      _ = _ := by rw [hmap]
  apply q.injective
  calc
    q (partsEquiv S N (thicken ε I) (applyAt h (tableBackward α) I x)) =
        α.app (view T c) (partsEquiv S L (view T c) (e x)) := by
          rw [applyAt_cell h (tableBackward α) I c hc]
          simp [q, f, tableBackward]
          all_goals rfl
    _ = α.app (view T c)
          ((L.data.toCosheaf S).map (homOfLE hI) (partsEquiv S L I x)) := by
            apply congrArg
            calc
              partsEquiv S L (view T c) (e x) =
                  partsEquiv S L (view T c) (push S L hI x) :=
                congrArg (partsEquiv S L (view T c)) (moveEq_eq_push S L _ hI x)
              _ = (L.data.toCosheaf S).map (homOfLE hI) (partsEquiv S L I x) :=
                partsEquiv_natural S L hI x
    _ = (N.data.toCosheaf S).map (homOfLE (thicken_mono (ε := ε) hI))
          (α.app I (partsEquiv S L I x)) := hnat
    _ = q (α.app I (partsEquiv S L I x)) := (hq _).symm

/-- A natural table gives a natural transformation from components to smoothed components. -/
noncomputable def tableEquiv {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) :
    Table S T L N ε ≃
      (L.data.toCosheaf S ⟶ (smoothing ε).obj (N.data.toCosheaf S)) := by
  refine
    { toFun := tableForward h
      invFun := tableBackward
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    cases a with
    | mk run natural =>
      cases hb : tableBackward (tableForward h ⟨run, natural⟩) with
      | mk run' natural' =>
        have hback : (tableBackward (tableForward h ⟨run, natural⟩)).run = run := by
          funext c x
          simp [tableBackward, tableForward, applyAt_view]
        have hr : run = run' := by
          calc
            run = (tableBackward (tableForward h ⟨run, natural⟩)).run := hback.symm
            _ = run' := congrArg Table.run hb
        cases hr
        rfl
  · intro α
    ext I y
    exact (tableBackward_eval h α I ((partsEquiv S L I).symm y)).trans
      (congrArg (α.app I) (Equiv.apply_symm_apply _ _))

/-- The natural transformation associated to a table evaluates through the interval extension. -/
theorem tableEquiv_app {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε)
    (I : OpenInterval) (x : Parts S L I) :
    (tableEquiv h a).app I (partsEquiv S L I x) =
      partsEquiv S N (thicken ε I) (applyAt h a I x) := by
  change partsEquiv S N (thicken ε I)
      (applyAt h a I ((partsEquiv S L I).symm (partsEquiv S L I x))) = _
  rw [Equiv.symm_apply_apply]

/-- The table of a natural transformation extends to the given component map at every open
interval. -/
theorem applyAt_tableEquiv_symm {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε)
    (α : L.data.toCosheaf S ⟶ (smoothing ε).obj (N.data.toCosheaf S))
    (I : OpenInterval) (x : Parts S L I) :
    partsEquiv S N (thicken ε I) (applyAt h ((tableEquiv h).symm α) I x) =
      α.app I (partsEquiv S L I x) := by
  rw [← tableEquiv_app, Equiv.apply_symm_apply]

end TDA.Reeb.Complexity
