import TDA.Reeb.Complexity.RoundTrip
import TDA.Reeb.Complexity.LayersExamples

open TDA.Reeb OpenInterval
open scoped NNReal

namespace TDA.Reeb.Complexity

private def zeroRadius : Radius := ⟨0, by decide⟩
private def unitRadius : Radius := ⟨1, by decide⟩

private theorem eps_unitRadius : eps unitRadius = 1 := by
  apply NNReal.eq
  change ((1 : ℚ) : ℝ) = 1
  norm_num [eps, unitRadius]

private def singletonLayers : Layers 0 where
  verts _ := 1
  arcs := Fin.elim0
  left e := Fin.elim0 e
  right e := Fin.elim0 e

private def pairLayers : Layers 0 where
  verts _ := 2
  arcs := Fin.elim0
  left e := Fin.elim0 e
  right e := Fin.elim0 e

example : (around Examples.oneLevelGrid zeroRadius).1 = 0 := by decide +kernel

example : (around (around Examples.oneLevelGrid zeroRadius).2 zeroRadius).1 = 0 := by
  decide +kernel

private theorem singleton_class_count :
    Nat.card (Parts Examples.oneLevelGrid.real singletonLayers ⊤) = 1 := by
  rw [← Examples.oneLevelGrid.real.J_eq_top_of_zero,
    Nat.card_congr ((partsEquiv Examples.oneLevelGrid.real singletonLayers
      (Examples.oneLevelGrid.real.J 0)).trans
        (singletonLayers.data.vertexLabel Examples.oneLevelGrid.real 0).symm)]
  simp [singletonLayers]

private theorem pair_class_count :
    Nat.card (Parts Examples.oneLevelGrid.real pairLayers ⊤) = 2 := by
  rw [← Examples.oneLevelGrid.real.J_eq_top_of_zero,
    Nat.card_congr ((partsEquiv Examples.oneLevelGrid.real pairLayers
      (Examples.oneLevelGrid.real.J 0)).trans
        (pairLayers.data.vertexLabel Examples.oneLevelGrid.real 0).symm)]
  simp [pairLayers]

private def singletonToPair :
    singletonLayers.data.Hom pairLayers.data where
  v i _ := by
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact (0 : Fin 2)
  e i := Fin.elim0 i
  left_comm i _ := Fin.elim0 i
  right_comm i _ := Fin.elim0 i

private def pairToSingleton :
    pairLayers.data.Hom singletonLayers.data where
  v i _ := by
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact (0 : Fin 1)
  e i := Fin.elim0 i
  left_comm i _ := Fin.elim0 i
  right_comm i _ := Fin.elim0 i

private theorem zeroRadius_eps : eps zeroRadius = 0 := by
  apply NNReal.eq
  change ((0 : ℚ) : ℝ) = 0
  norm_num [eps, zeroRadius]

private theorem oneLevelAdequate :
    Adequate Examples.oneLevelGrid.real Examples.oneLevelGrid.real (eps zeroRadius) := by
  constructor
  · exact Set.Subset.rfl
  · rw [zeroRadius_eps, Examples.oneLevelGrid.real.range_shifted_zero]

private theorem singleton_active_zero {I : OpenInterval}
    (x : Active Examples.oneLevelGrid.real singletonLayers I) :
    Examples.oneLevelGrid.real.J 0 ≤ Examples.oneLevelGrid.real.envelope I := by
  rcases x with ⟨tok, hx⟩
  cases tok with
  | inl v =>
    rcases v with ⟨i, z⟩
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    change Examples.oneLevelGrid.real.J 0 ≤ _ at hx
    exact hx
  | inr e => exact Fin.elim0 e.1

private theorem pair_active_zero {I : OpenInterval}
    (x : Active Examples.oneLevelGrid.real pairLayers I) :
    Examples.oneLevelGrid.real.J 0 ≤ Examples.oneLevelGrid.real.envelope I := by
  rcases x with ⟨tok, hx⟩
  cases tok with
  | inl v =>
    rcases v with ⟨i, z⟩
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    change Examples.oneLevelGrid.real.J 0 ≤ _ at hx
    exact hx
  | inr e => exact Fin.elim0 e.1

private def singletonToPairSelect (c : Cell 0)
    (x : Active Examples.oneLevelGrid.real singletonLayers
      (view Examples.oneLevelGrid.real c)) :
    Active Examples.oneLevelGrid.real pairLayers
      (thicken (eps zeroRadius) (view Examples.oneLevelGrid.real c)) :=
  ⟨.inl ⟨(0 : Fin 1), (0 : Fin 2)⟩,
    (singleton_active_zero x).trans
      (Examples.oneLevelGrid.real.envelope_mono
        (le_thicken (eps zeroRadius) (view Examples.oneLevelGrid.real c)))⟩

private def pairToSingletonSelect (c : Cell 0)
    (x : Active Examples.oneLevelGrid.real pairLayers
      (view Examples.oneLevelGrid.real c)) :
    Active Examples.oneLevelGrid.real singletonLayers
      (thicken (eps zeroRadius) (view Examples.oneLevelGrid.real c)) :=
  ⟨.inl ⟨(0 : Fin 1), (0 : Fin 1)⟩,
    (pair_active_zero x).trans
      (Examples.oneLevelGrid.real.envelope_mono
        (le_thicken (eps zeroRadius) (view Examples.oneLevelGrid.real c)))⟩

private noncomputable def singletonToPairRun (c : Cell 0)
    (x : Parts Examples.oneLevelGrid.real singletonLayers
      (view Examples.oneLevelGrid.real c)) :
    Parts Examples.oneLevelGrid.real pairLayers
      (thicken (eps zeroRadius) (view Examples.oneLevelGrid.real c)) := by
  let I := view Examples.oneLevelGrid.real c
  refine Quot.lift (fun a => Quot.mk link
    (⟨.inl ⟨(0 : Fin 1), (0 : Fin 2)⟩,
      (singleton_active_zero a).trans
        (Examples.oneLevelGrid.real.envelope_mono
          (le_thicken (eps zeroRadius) I))⟩)) ?_ x
  intro a b _
  rfl

private noncomputable def pairToSingletonRun (c : Cell 0)
    (x : Parts Examples.oneLevelGrid.real pairLayers
      (view Examples.oneLevelGrid.real c)) :
    Parts Examples.oneLevelGrid.real singletonLayers
      (thicken (eps zeroRadius) (view Examples.oneLevelGrid.real c)) := by
  let I := view Examples.oneLevelGrid.real c
  refine Quot.lift (fun a => Quot.mk link
    (⟨.inl ⟨(0 : Fin 1), (0 : Fin 1)⟩,
      (pair_active_zero a).trans
        (Examples.oneLevelGrid.real.envelope_mono
          (le_thicken (eps zeroRadius) I))⟩)) ?_ x
  intro a b _
  rfl

private noncomputable def singletonToPairTable :
    Table Examples.oneLevelGrid.real Examples.oneLevelGrid.real
      singletonLayers pairLayers (eps zeroRadius) where
  run := singletonToPairRun
  natural c d h x := by
    induction x using Quot.ind with
    | _ a =>
      simp only [singletonToPairRun]
      rw [push_mk]
      rfl

private noncomputable def pairToSingletonTable :
    Table Examples.oneLevelGrid.real Examples.oneLevelGrid.real
      pairLayers singletonLayers (eps zeroRadius) where
  run := pairToSingletonRun
  natural c d h x := by
    induction x using Quot.ind with
    | _ a =>
      simp only [pairToSingletonRun]
      rw [push_mk]
      rfl

private theorem singletonToPair_selectsRun (c : Cell 0)
    (x : Active Examples.oneLevelGrid.real singletonLayers
      (view Examples.oneLevelGrid.real c)) :
    singletonToPairTable.run c (Quot.mk link x) =
      Quot.mk link (singletonToPairSelect c x) := by
  rfl

private theorem pairToSingleton_selectsRun (c : Cell 0)
    (x : Active Examples.oneLevelGrid.real pairLayers
      (view Examples.oneLevelGrid.real c)) :
    pairToSingletonTable.run c (Quot.mk link x) =
      Quot.mk link (pairToSingletonSelect c x) := by
  rfl

private def oneLevelTopCell : Cell 0 :=
  some ⟨(0, Fin.last 2), by decide⟩

private theorem oneLevelTopCell_view :
    view Examples.oneLevelGrid.real oneLevelTopCell = ⊤ := by
  change ofEReal (cellEndpoint Examples.oneLevelGrid.real 0)
      (cellEndpoint Examples.oneLevelGrid.real (Fin.last 2)) = ⊤
  rw [cellEndpoint_zero, cellEndpoint_last]
  ext x
  simp [mem_ofEReal]
  exact Set.mem_univ x

private theorem oneLevelTopActive :
    Examples.oneLevelGrid.real.J 0 ≤ Examples.oneLevelGrid.real.envelope ⊤ := by
  calc
    Examples.oneLevelGrid.real.J 0 = Examples.oneLevelGrid.real.envelope
        (Examples.oneLevelGrid.real.J 0) :=
      (Examples.oneLevelGrid.real.envelope_J 0).symm
    _ ≤ Examples.oneLevelGrid.real.envelope ⊤ :=
      Examples.oneLevelGrid.real.envelope_mono le_top

private theorem pair_no_link {I : OpenInterval}
    (x y : Active Examples.oneLevelGrid.real pairLayers I) : ¬ link x y := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  cases x with
  | inl x => cases y with
    | inl y => simp [link, incident]
    | inr y => rcases y with ⟨e, z⟩; exact Fin.elim0 e
  | inr x => rcases x with ⟨e, z⟩; exact Fin.elim0 e

private theorem pair_path_tokens_eq {I : OpenInterval}
    {x y : Active Examples.oneLevelGrid.real pairLayers I}
    (hxy : Relation.ReflTransGen link x y) : x.val = y.val := by
  induction hxy with
  | refl => rfl
  | tail hpath hlink ih => exact (pair_no_link _ _ hlink).elim

private theorem pair_classes_distinct {I : OpenInterval}
    (h0 h1 : Examples.oneLevelGrid.real.J 0 ≤ Examples.oneLevelGrid.real.envelope I) :
    Quot.mk link (⟨.inl ⟨(0 : Fin 1), (0 : Fin 2)⟩, h0⟩ :
      Active Examples.oneLevelGrid.real pairLayers I) ≠
    Quot.mk link (⟨.inl ⟨(0 : Fin 1), (1 : Fin 2)⟩, h1⟩ :
      Active Examples.oneLevelGrid.real pairLayers I) := by
  intro heq
  have hpath := (mk_eq_mk_iff _ _).1 heq
  have htok := pair_path_tokens_eq hpath
  have hz := congrArg (fun t : Token pairLayers =>
    (match t with
    | .inl ⟨_, z⟩ => z
    | .inr e => Fin.elim0 e.1 : Fin 2)) htok
  exact Fin.zero_ne_one hz

private theorem singleton_tables_round :
    Round oneLevelAdequate Examples.oneLevelGrid.real
      singletonToPairTable pairToSingletonTable := by
  exact (round_iff_selectedRunTokens Examples.oneLevelGrid Examples.oneLevelGrid
    Examples.oneLevelGrid zeroRadius oneLevelAdequate singletonToPairTable
    pairToSingletonTable singletonToPairSelect pairToSingletonSelect
    singletonToPair_selectsRun pairToSingleton_selectsRun).2 (by
      intro c x
      rcases x with ⟨tok, hx⟩
      cases tok with
      | inl v =>
        rcases v with ⟨i, z⟩
        fin_cases i
        fin_cases z
        simp [singletonLayers, pairToSingletonSelect]
      | inr e => exact Fin.elim0 e.1)

private theorem pair_tables_round_fails :
    ¬ Round oneLevelAdequate Examples.oneLevelGrid.real
      pairToSingletonTable singletonToPairTable := by
  intro hround
  have htest := (round_iff_selectedRunTokens Examples.oneLevelGrid Examples.oneLevelGrid
    Examples.oneLevelGrid zeroRadius oneLevelAdequate pairToSingletonTable
    singletonToPairTable pairToSingletonSelect singletonToPairSelect
    pairToSingleton_selectsRun singletonToPair_selectsRun).1 hround
      oneLevelTopCell
      (⟨.inl ⟨(0 : Fin 1), (1 : Fin 2)⟩, by
        rw [oneLevelTopCell_view]
        exact oneLevelTopActive⟩ :
          Active Examples.oneLevelGrid.real pairLayers
            (view Examples.oneLevelGrid.real oneLevelTopCell))
  have htest' := by
    simpa only [pairToSingletonSelect, singletonToPairSelect] using htest
  exact (pair_classes_distinct _ _) htest'

private theorem singleton_round_trip_is_identity :
    singletonToPair.comp pairToSingleton =
      FiniteReebData.Hom.id singletonLayers.data := by
  apply FiniteReebData.Hom.ext
  · funext i x
    fin_cases i
    fin_cases x
    simp [singletonToPair, pairToSingleton, FiniteReebData.Hom.comp,
      FiniteReebData.Hom.id, singletonLayers, pairLayers]
  · funext e x
    exact Fin.elim0 e

private theorem pair_round_trip_is_constant :
    (pairToSingleton.comp singletonToPair).v 0 = fun _ => (0 : Fin 2) := by
  funext x
  fin_cases x <;> simp [pairToSingleton, singletonToPair, FiniteReebData.Hom.comp,
    singletonLayers, pairLayers]

private theorem singleton_pair_rejected_at_zero :
    ¬ ReebAt Examples.oneLevelGrid singletonLayers pairLayers 0 := by
  intro h
  have h' : ReebAt Examples.oneLevelGrid (Examples.oneLevelLayers 1)
      (Examples.oneLevelLayers 2) 0 := by
    simpa [singletonLayers, pairLayers, Examples.oneLevelLayers] using h
  have hEq := (Examples.oneLevel_reebAt_zero_iff_eq 1 2).1 h'
  exact (by decide : (1 : Fin 3) ≠ 2) hEq

private theorem no_zero_radius_table_pair :
    ¬ ∃ a : Table Examples.oneLevelGrid.real Examples.oneLevelGrid.real
        singletonLayers pairLayers (eps zeroRadius),
      ∃ b : Table Examples.oneLevelGrid.real Examples.oneLevelGrid.real
          pairLayers singletonLayers (eps zeroRadius),
        Round oneLevelAdequate Examples.oneLevelGrid.real a b ∧
          Round oneLevelAdequate Examples.oneLevelGrid.real b a := by
  intro h
  apply singleton_pair_rejected_at_zero
  change Nonempty (Interleaving 0 (singletonLayers.data.toCosheaf Examples.oneLevelGrid.real)
    (pairLayers.data.toCosheaf Examples.oneLevelGrid.real))
  exact zeroRadius_eps ▸ (tables_iff oneLevelAdequate oneLevelAdequate).2 h

private def mergeGrid : Grid 1 where
  q i := 2 * (i.val : ℚ)
  increasing := by
    intro i j hij
    have hval : (i.val : ℚ) < (j.val : ℚ) := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_left hval (by norm_num)

private def mergeTestInterval : OpenInterval := ioo (-1) 1

private def mergeVertexCount (i : Fin 2) : ℕ := if i.val = 0 then 2 else 1

private def mergeLayers : Layers 1 where
  verts := mergeVertexCount
  arcs _ := 2
  left e z := by
    have he : e = 0 := Subsingleton.elim _ _
    subst e
    simpa [mergeVertexCount] using z
  right e _ := by
    have he : e = 0 := Subsingleton.elim _ _
    subst e
    simpa [mergeVertexCount] using (0 : Fin 1)

private def mergeT : Grid (around mergeGrid unitRadius).1 :=
  (around mergeGrid unitRadius).2

private def mergeU : Grid (around mergeT unitRadius).1 :=
  (around mergeT unitRadius).2

private theorem mergeT_minusOne_mem :
    (-1 : ℝ) ∈ Set.range mergeT.real.value := by
  change (-1 : ℝ) ∈ Set.range (around mergeGrid unitRadius).2.real.value
  rw [around_range]
  right
  have hval : mergeGrid.real.value 0 = 0 := by
    change (mergeGrid.q 0 : ℝ) = 0
    norm_num [mergeGrid]
  exact (mergeGrid.real.mem_range_shifted_iff (eps unitRadius)).2
    ⟨0, Or.inl (by rw [hval, eps_unitRadius]; norm_num)⟩

private theorem mergeT_plusOne_mem :
    (1 : ℝ) ∈ Set.range mergeT.real.value := by
  change (1 : ℝ) ∈ Set.range (around mergeGrid unitRadius).2.real.value
  rw [around_range]
  right
  have hval : mergeGrid.real.value 0 = 0 := by
    change (mergeGrid.q 0 : ℝ) = 0
    norm_num [mergeGrid]
  exact (mergeGrid.real.mem_range_shifted_iff (eps unitRadius)).2
    ⟨0, Or.inr (by rw [hval, eps_unitRadius]; norm_num)⟩

private theorem mergeTestMinusOne_mem_U :
    (-1 : ℝ) ∈ Set.range mergeU.real.value := by
  change (-1 : ℝ) ∈ Set.range (around mergeT unitRadius).2.real.value
  rw [around_range]
  exact Or.inl mergeT_minusOne_mem

private theorem mergeTestPlusOne_mem_U :
    (1 : ℝ) ∈ Set.range mergeU.real.value := by
  change (1 : ℝ) ∈ Set.range (around mergeT unitRadius).2.real.value
  rw [around_range]
  exact Or.inl mergeT_plusOne_mem

private theorem mergeTestInterval_U_normal :
    mergeU.real.envelope mergeTestInterval = mergeTestInterval := by
  apply le_antisymm
  · intro x hx
    rw [mergeU.real.mem_envelope] at hx
    obtain ⟨i, hi⟩ := mergeTestMinusOne_mem_U
    obtain ⟨j, hj⟩ := mergeTestPlusOne_mem_U
    have hleft : mergeU.real.value i < x := hx.1 i (by
      intro y hy
      rw [hi]
      exact (mem_ioo.1 hy).1)
    have hright : x < mergeU.real.value j := hx.2 j (by
      intro y hy
      rw [hj]
      exact (mem_ioo.1 hy).2)
    rw [hi] at hleft
    rw [hj] at hright
    exact mem_ioo.mpr ⟨hleft, hright⟩
  · exact mergeU.real.le_envelope mergeTestInterval

private noncomputable def mergeTestCell : Cell (around mergeT unitRadius).1 :=
  Classical.choose (envelope_cell (S := mergeU.real) mergeTestInterval)

private theorem mergeTestCell_view :
    view mergeU.real mergeTestCell = mergeTestInterval := by
  change view mergeU.real (Classical.choose
    (envelope_cell (S := mergeU.real) mergeTestInterval)) = _
  exact (Classical.choose_spec (envelope_cell (S := mergeU.real) mergeTestInterval)).trans
    mergeTestInterval_U_normal

variable {n m : ℕ}

private theorem aroundAdequate (g : Grid n) (r : Radius) :
    Adequate g.real (around g r).2.real (eps r) where
  base := by
    rw [around_range]
    exact Set.subset_union_left
  shift := by
    rw [around_range]
    exact Set.subset_union_right

private theorem mergeAdequate : Adequate mergeGrid.real mergeT.real (eps unitRadius) :=
  aroundAdequate mergeGrid unitRadius

private theorem mergeSecondAdequate :
    Adequate mergeT.real mergeU.real (eps unitRadius) := aroundAdequate mergeT unitRadius

private def emptyLayers : Layers 1 where
  verts _ := 0
  arcs _ := 0
  left _ z := Fin.elim0 z
  right _ z := Fin.elim0 z

private theorem emptyParts (I : OpenInterval) : IsEmpty (Parts mergeGrid.real emptyLayers I) := by
  refine ⟨fun q => ?_⟩
  induction q using Quot.ind with
  | mk x =>
    cases x.val with
    | inl v => exact Fin.elim0 v.2
    | inr e => exact Fin.elim0 e.2

private noncomputable def emptyTable :
    Table mergeGrid.real mergeT.real emptyLayers emptyLayers (eps unitRadius) where
  run c x := False.elim ((emptyParts (view mergeT.real c)).false x)
  natural c _d _h x := False.elim ((emptyParts (view mergeT.real c)).false x)

private theorem emptyRound : Round mergeAdequate mergeU.real emptyTable emptyTable := by
  intro c x
  exact False.elim ((emptyParts (view mergeU.real c)).false x)

private theorem empty_diagrams_interleave :
    Nonempty (Interleaving (eps unitRadius)
      (emptyLayers.data.toCosheaf mergeGrid.real)
      (emptyLayers.data.toCosheaf mergeGrid.real)) :=
  (tables_iff mergeAdequate mergeSecondAdequate).2
    ⟨emptyTable, emptyTable, emptyRound, emptyRound⟩

private noncomputable def inclusionTable (T : CriticalValues m) (r : Radius) :
    Table mergeGrid.real T mergeLayers mergeLayers (eps r) where
  run c := push mergeGrid.real mergeLayers (le_thicken (eps r) (view T c))
  natural c d h x := by rw [push_comp, push_comp]

private theorem inclusionApplyAt (T : CriticalValues m) (r : Radius)
    (h : Adequate mergeGrid.real T (eps r)) (I : OpenInterval)
    (x : Parts mergeGrid.real mergeLayers I) :
    applyAt h (inclusionTable T r) I x =
      push mergeGrid.real mergeLayers (le_thicken (eps r) I) x := by
  let p := envelope_cell (S := T) I
  let c : Cell m := Classical.choose p
  have hc : view T c = T.envelope I := Classical.choose_spec p
  have hI : I ≤ view T c := by rw [hc]; exact T.le_envelope I
  have hsrc : mergeGrid.real.envelope I = mergeGrid.real.envelope (view T c) := by
    calc
      mergeGrid.real.envelope I = mergeGrid.real.envelope (T.envelope I) :=
        (envelope_refine h.base I).symm
      _ = mergeGrid.real.envelope (view T c) := congrArg mergeGrid.real.envelope hc.symm
  have htgt : mergeGrid.real.envelope (thicken (eps r) I) =
      mergeGrid.real.envelope (thicken (eps r) (view T c)) := by
    calc
      mergeGrid.real.envelope (thicken (eps r) I) =
          mergeGrid.real.envelope (thicken (eps r) (T.envelope I)) :=
        (envelope_shift h.shift I).symm
      _ = mergeGrid.real.envelope (thicken (eps r) (view T c)) :=
        congrArg (fun J => mergeGrid.real.envelope (thicken (eps r) J)) hc.symm
  let e := moveEq mergeGrid.real mergeLayers hsrc
  let f := moveEq mergeGrid.real mergeLayers htgt
  unfold applyAt
  change f.symm
      (push mergeGrid.real mergeLayers (le_thicken (eps r) (view T c)) (e x)) = _
  have he : e x = push mergeGrid.real mergeLayers hI x :=
    moveEq_eq_push mergeGrid.real mergeLayers hsrc hI x
  have hf : ∀ y, f y = push mergeGrid.real mergeLayers (thicken_mono hI) y :=
    fun y => moveEq_eq_push mergeGrid.real mergeLayers htgt (thicken_mono hI) y
  apply f.injective
  rw [Equiv.apply_symm_apply, he, hf, push_comp, push_comp]

private theorem inclusionRound :
    Round mergeAdequate mergeU.real (inclusionTable mergeT.real unitRadius)
      (inclusionTable mergeT.real unitRadius) := by
  intro c x
  let I := view mergeU.real c
  rw [inclusionApplyAt mergeT.real unitRadius mergeAdequate (thicken (eps unitRadius) I),
    inclusionApplyAt mergeT.real unitRadius mergeAdequate I]
  exact push_comp mergeGrid.real mergeLayers (le_thicken (eps unitRadius) I)
    (le_thicken (eps unitRadius) (thicken (eps unitRadius) I)) x

private theorem merge_diagrams_interleave :
    Nonempty (Interleaving (eps unitRadius)
      (mergeLayers.data.toCosheaf mergeGrid.real)
      (mergeLayers.data.toCosheaf mergeGrid.real)) :=
  (tables_iff mergeAdequate mergeSecondAdequate).2
    ⟨inclusionTable mergeT.real unitRadius, inclusionTable mergeT.real unitRadius,
      inclusionRound, inclusionRound⟩

private noncomputable def mergeFirstInterval : OpenInterval :=
  thicken (eps unitRadius) mergeTestInterval

private noncomputable def mergeFinalInterval : OpenInterval :=
  thicken (eps unitRadius) mergeFirstInterval

private theorem mergeFirstInterval_eq : mergeFirstInterval = ioo (-2) 2 := by
  unfold mergeFirstInterval mergeTestInterval
  rw [eps_unitRadius, thicken_ioo (by norm_num : (-1 : ℝ) < 1) (1 : ℝ≥0)]
  norm_num [mergeTestInterval]

private theorem mergeFinalInterval_eq : mergeFinalInterval = ioo (-3) 3 := by
  unfold mergeFinalInterval
  rw [eps_unitRadius, mergeFirstInterval_eq,
    thicken_ioo (by norm_num : (-2 : ℝ) < 2) (1 : ℝ≥0)]
  norm_num

private theorem mergeTestInterval_le_star : mergeTestInterval ≤ mergeGrid.real.J 0 := by
  intro x hx
  have hx' : -1 < x ∧ x < 1 := by
    simpa [mergeTestInterval, mem_ioo] using hx
  apply mergeGrid.real.mem_J.2
  constructor
  · rw [mergeGrid.real.lowerCut_zero]
    exact EReal.bot_lt_coe x
  · rw [show (0 : Fin 2) = (0 : Fin 1).castSucc by rfl,
    mergeGrid.real.upperCut_castSucc]
    apply EReal.coe_lt_coe_iff.mpr
    have hval : mergeGrid.real.value (Fin.succ (0 : Fin 1)) = 2 := by
      change (mergeGrid.q (Fin.succ (0 : Fin 1)) : ℝ) = 2
      norm_num [mergeGrid]
    rw [hval]
    linarith

private theorem mergeFirstInterval_le_star : mergeFirstInterval ≤ mergeGrid.real.J 0 := by
  intro x hx
  rw [mergeFirstInterval_eq] at hx
  have hx' : -2 < x ∧ x < 2 := by
    simpa only [mem_ioo] using hx
  apply mergeGrid.real.mem_J.2
  constructor
  · rw [mergeGrid.real.lowerCut_zero]
    exact EReal.bot_lt_coe x
  · rw [show (0 : Fin 2) = (0 : Fin 1).castSucc by rfl,
    mergeGrid.real.upperCut_castSucc]
    apply EReal.coe_lt_coe_iff.mpr
    have hval : mergeGrid.real.value (Fin.succ (0 : Fin 1)) = 2 := by
      change (mergeGrid.q (Fin.succ (0 : Fin 1)) : ℝ) = 2
      norm_num [mergeGrid]
    rw [hval]
    exact hx'.2

private theorem mergeTestEnvelope :
    mergeGrid.real.envelope mergeTestInterval = mergeGrid.real.J 0 := by
  apply mergeGrid.real.envelope_eq_J mergeTestInterval_le_star
  have hval : mergeGrid.real.value 0 = 0 := by
    change (mergeGrid.q 0 : ℝ) = 0
    norm_num [mergeGrid]
  rw [hval]
  norm_num [mergeTestInterval, mem_ioo]

private theorem mergeFirstEnvelope :
    mergeGrid.real.envelope mergeFirstInterval = mergeGrid.real.J 0 := by
  apply mergeGrid.real.envelope_eq_J mergeFirstInterval_le_star
  rw [mergeFirstInterval_eq]
  have hval : mergeGrid.real.value 0 = 0 := by
    change (mergeGrid.q 0 : ℝ) = 0
    norm_num [mergeGrid]
  rw [hval]
  norm_num [mem_ioo]

private theorem mergeFinalEnvelope :
    mergeGrid.real.envelope mergeFinalInterval = ⊤ := by
  apply le_antisymm le_top
  intro x _
  rw [mergeGrid.real.mem_envelope]
  constructor <;> intro i hi
  · have hmem : mergeGrid.real.value i ∈ mergeFinalInterval := by
      rw [mergeFinalInterval_eq]
      fin_cases i <;> norm_num [mergeGrid, Grid.real, mem_ioo]
    exact False.elim (lt_irrefl _ (hi _ hmem))
  · have hmem : mergeGrid.real.value i ∈ mergeFinalInterval := by
      rw [mergeFinalInterval_eq]
      fin_cases i <;> norm_num [mergeGrid, Grid.real, mem_ioo]
    exact False.elim (lt_irrefl _ (hi _ hmem))

private theorem card_of_cover {α : Type*} {k : ℕ} (f : Fin k → α)
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) : Nat.card α = k := by
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_fin]

private theorem merge_card_at_star (I : OpenInterval)
    (hI : mergeGrid.real.envelope I = mergeGrid.real.J 0) :
    Nat.card (Parts mergeGrid.real mergeLayers I) = 2 := by
  rw [Nat.card_congr (moveEq mergeGrid.real mergeLayers
    (hI.trans (mergeGrid.real.envelope_J 0).symm))]
  rw [Nat.card_congr ((partsEquiv mergeGrid.real mergeLayers (mergeGrid.real.J 0)).trans
    (mergeLayers.data.vertexLabel mergeGrid.real 0).symm)]
  simp [mergeLayers, mergeVertexCount]

private theorem mergeFinalParts_card :
    Nat.card (Parts mergeGrid.real mergeLayers mergeFinalInterval) = 1 := by
  let act : ∀ tok : Token mergeLayers, Active mergeGrid.real mergeLayers mergeFinalInterval :=
    fun tok => ⟨tok, by rw [mergeFinalEnvelope]; exact le_top⟩
  let low0 := act (.inl ⟨(0 : Fin 2), (0 : Fin 2)⟩)
  let low1 := act (.inl ⟨(0 : Fin 2), (1 : Fin 2)⟩)
  let upper := act (.inl ⟨(1 : Fin 2), (0 : Fin 1)⟩)
  let arc0 := act (.inr ⟨(0 : Fin 1), (0 : Fin 2)⟩)
  let arc1 := act (.inr ⟨(0 : Fin 1), (1 : Fin 2)⟩)
  have hLow0Arc0 : link low0 arc0 := by
    change incident mergeLayers
      (.inl ⟨(0 : Fin 2), (0 : Fin 2)⟩) (.inr ⟨(0 : Fin 1), (0 : Fin 2)⟩) = true
    decide +kernel
  have hArc0Upper : link arc0 upper := by
    change incident mergeLayers
      (.inr ⟨(0 : Fin 1), (0 : Fin 2)⟩) (.inl ⟨(1 : Fin 2), (0 : Fin 1)⟩) = true
    decide +kernel
  have hArc1Upper : link arc1 upper := by
    change incident mergeLayers
      (.inr ⟨(0 : Fin 1), (1 : Fin 2)⟩) (.inl ⟨(1 : Fin 2), (0 : Fin 1)⟩) = true
    decide +kernel
  have hArc1Low1 : link arc1 low1 := by
    change incident mergeLayers
      (.inr ⟨(0 : Fin 1), (1 : Fin 2)⟩) (.inl ⟨(0 : Fin 2), (1 : Fin 2)⟩) = true
    decide +kernel
  let base : Parts mergeGrid.real mergeLayers mergeFinalInterval := Quot.mk link low0
  refine card_of_cover (fun _ : Fin 1 => base) (fun _ _ _ => Subsingleton.elim _ _) ?_
  intro p
  induction p using Quot.ind with
  | mk x =>
    rcases x with ⟨tok, hx⟩
    cases tok with
    | inl v =>
      rcases v with ⟨i, z⟩
      fin_cases i
      · fin_cases z
        · exact ⟨0, rfl⟩
        · let target : Active mergeGrid.real mergeLayers mergeFinalInterval :=
            ⟨.inl ⟨(0 : Fin 2), (1 : Fin 2)⟩, hx⟩
          have hArc1Target : link arc1 target := by
            change incident mergeLayers
              (.inr ⟨(0 : Fin 1), (1 : Fin 2)⟩)
              (.inl ⟨(0 : Fin 2), (1 : Fin 2)⟩) = true
            decide +kernel
          refine ⟨0, (mk_eq_mk_iff low0
            (⟨.inl ⟨(0 : Fin 2), (1 : Fin 2)⟩, hx⟩ :
              Active mergeGrid.real mergeLayers mergeFinalInterval)).2 ?_⟩
          exact .head hLow0Arc0 (.head hArc0Upper
            (.head (link_symm hArc1Upper) (.single hArc1Target)))
      · fin_cases z
        let target : Active mergeGrid.real mergeLayers mergeFinalInterval :=
          ⟨.inl ⟨(1 : Fin 2), (0 : Fin 1)⟩, hx⟩
        have hArc0Target : link arc0 target := by
          change incident mergeLayers
            (.inr ⟨(0 : Fin 1), (0 : Fin 2)⟩)
            (.inl ⟨(1 : Fin 2), (0 : Fin 1)⟩) = true
          decide +kernel
        refine ⟨0, (mk_eq_mk_iff low0
          (⟨.inl ⟨(1 : Fin 2), (0 : Fin 1)⟩, hx⟩ :
            Active mergeGrid.real mergeLayers mergeFinalInterval)).2 ?_⟩
        exact .head hLow0Arc0 (.single hArc0Target)
    | inr e =>
      rcases e with ⟨i, z⟩
      fin_cases i
      · fin_cases z
        · let target : Active mergeGrid.real mergeLayers mergeFinalInterval :=
            ⟨.inr ⟨(0 : Fin 1), (0 : Fin 2)⟩, hx⟩
          have hLow0Target : link low0 target := by
            change incident mergeLayers
              (.inl ⟨(0 : Fin 2), (0 : Fin 2)⟩)
              (.inr ⟨(0 : Fin 1), (0 : Fin 2)⟩) = true
            decide +kernel
          refine ⟨0, (mk_eq_mk_iff low0
            (⟨.inr ⟨(0 : Fin 1), (0 : Fin 2)⟩, hx⟩ :
              Active mergeGrid.real mergeLayers mergeFinalInterval)).2 ?_⟩
          exact .single hLow0Target
        · let target : Active mergeGrid.real mergeLayers mergeFinalInterval :=
            ⟨.inr ⟨(0 : Fin 1), (1 : Fin 2)⟩, hx⟩
          have htarget : arc1 = target := by apply Subtype.ext; rfl
          have hpath : Relation.ReflTransGen link low0 arc1 :=
            .head hLow0Arc0 (.head hArc0Upper (.single (link_symm hArc1Upper)))
          have hpath' : Relation.ReflTransGen link low0 target := by
            rw [← htarget]
            exact hpath
          refine ⟨0, (mk_eq_mk_iff low0
            (⟨.inr ⟨(0 : Fin 1), (1 : Fin 2)⟩, hx⟩ :
              Active mergeGrid.real mergeLayers mergeFinalInterval)).2 ?_⟩
          exact hpath'

private theorem merge_class_counts :
    Nat.card (Parts mergeGrid.real mergeLayers mergeTestInterval) = 2 ∧
      Nat.card (Parts mergeGrid.real mergeLayers mergeFirstInterval) = 2 ∧
      Nat.card (Parts mergeGrid.real mergeLayers mergeFinalInterval) = 1 := by
  exact ⟨merge_card_at_star mergeTestInterval mergeTestEnvelope,
    merge_card_at_star mergeFirstInterval mergeFirstEnvelope, mergeFinalParts_card⟩

private theorem merge_double_thickening_contains_levels :
    (0 : ℝ) ∈ thicken (eps unitRadius)
        (thicken (eps unitRadius) mergeTestInterval) ∧
      (2 : ℝ) ∈ thicken (eps unitRadius)
        (thicken (eps unitRadius) mergeTestInterval) := by
  rw [eps_unitRadius]
  constructor
  · apply mem_thicken.2
    exact ⟨0, mem_thicken.2 ⟨0, by norm_num [mergeTestInterval, mem_ioo], by norm_num⟩,
      by norm_num⟩
  · apply mem_thicken.2
    have h1 : (1 : ℝ) ∈ thicken 1 mergeTestInterval := by
      apply mem_thicken.2
      exact ⟨0, by norm_num [mergeTestInterval, mem_ioo], by norm_num⟩
    exact ⟨1, h1, by norm_num⟩

private theorem lowerLevel_mem_double_thickening :
    mergeGrid.real.value 0 ∈ thicken (eps unitRadius)
      (thicken (eps unitRadius) mergeTestInterval) := by
  have hval : mergeGrid.real.value 0 = (0 : ℝ) := by
    change (mergeGrid.q 0 : ℝ) = 0
    norm_num [mergeGrid]
  rw [hval]
  exact merge_double_thickening_contains_levels.1

private theorem upperLevel_mem_double_thickening :
    mergeGrid.real.value 1 ∈ thicken (eps unitRadius)
      (thicken (eps unitRadius) mergeTestInterval) := by
  have hval : mergeGrid.real.value 1 = (2 : ℝ) := by
    change (mergeGrid.q 1 : ℝ) = 2
    norm_num [mergeGrid]
  rw [hval]
  exact merge_double_thickening_contains_levels.2

private def arcAt (I : OpenInterval)
    (hI : mergeGrid.real.K 0 ≤ mergeGrid.real.envelope I) (z : Fin 2) :
    Active mergeGrid.real mergeLayers I :=
  ⟨.inr ⟨(0 : Fin 1), z⟩, hI⟩

private theorem merged_arc_classes :
    Quot.mk link (arcAt
      (thicken (eps unitRadius) (thicken (eps unitRadius) mergeTestInterval))
      ((mergeGrid.real.K_le_J_castSucc 0).trans
        (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)) 0) =
      Quot.mk link (arcAt
        (thicken (eps unitRadius) (thicken (eps unitRadius) mergeTestInterval))
        ((mergeGrid.real.K_le_J_castSucc 0).trans
          (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)) 1) := by
  apply (mk_eq_mk_iff _ _).2
  let I := thicken (eps unitRadius) (thicken (eps unitRadius) mergeTestInterval)
  let hK : mergeGrid.real.K 0 ≤ mergeGrid.real.envelope I :=
    (mergeGrid.real.K_le_J_castSucc 0).trans
      (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)
  let upper : Active mergeGrid.real mergeLayers I :=
    ⟨.inl ⟨(1 : Fin 2), (0 : Fin 1)⟩,
      mergeGrid.real.J_le_envelope upperLevel_mem_double_thickening⟩
  have h0 : link (arcAt I hK 0) upper := by
    change incident mergeLayers (.inr ⟨(0 : Fin 1), (0 : Fin 2)⟩)
      (.inl ⟨(1 : Fin 2), (0 : Fin 1)⟩) = true
    decide +kernel
  have h1 : link (arcAt I hK 1) upper := by
    change incident mergeLayers (.inr ⟨(0 : Fin 1), (1 : Fin 2)⟩)
      (.inl ⟨(1 : Fin 2), (0 : Fin 1)⟩) = true
    decide +kernel
  exact .tail (.single h0) (link_symm h1)

private theorem merge_test_gap_active :
    mergeGrid.real.K 0 ≤ mergeGrid.real.envelope mergeTestInterval := by
  have h0 : mergeGrid.real.value 0 ∈ mergeTestInterval := by
    change (mergeGrid.q 0 : ℝ) ∈ ioo (-1) 1
    norm_num [mergeGrid, mem_ioo]
  exact (mergeGrid.real.K_le_J_castSucc 0).trans
    (mergeGrid.real.J_le_envelope h0)

private theorem mergeTestCell_gap_active :
    mergeGrid.real.K 0 ≤ mergeGrid.real.envelope (view mergeU.real mergeTestCell) := by
  rw [mergeTestCell_view]
  exact merge_test_gap_active

private theorem mergeTestCell_final_gap_active :
    mergeGrid.real.K 0 ≤ mergeGrid.real.envelope
      (thicken (eps unitRadius) (thicken (eps unitRadius) (view mergeU.real mergeTestCell))) := by
  rw [mergeTestCell_view]
  exact (mergeGrid.real.K_le_J_castSucc 0).trans
    (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)

private theorem inclusion_composite_has_different_final_representative :
    ∀ (I : OpenInterval) (_hI : I = mergeTestInterval)
      (hK : mergeGrid.real.K 0 ≤ mergeGrid.real.envelope I)
      (hFinal : mergeGrid.real.K 0 ≤ mergeGrid.real.envelope
        (thicken (eps unitRadius) (thicken (eps unitRadius) I))),
    applyAt mergeAdequate (inclusionTable mergeT.real unitRadius)
        (thicken (eps unitRadius) I)
        (applyAt mergeAdequate (inclusionTable mergeT.real unitRadius) I
          (Quot.mk link (arcAt I hK 0))) =
      Quot.mk link (arcAt
        (thicken (eps unitRadius) (thicken (eps unitRadius) I)) hFinal 1) := by
  intro I _hI hK hFinal
  have hIeq := _hI
  cases hIeq
  calc
    _ = push mergeGrid.real mergeLayers
          ((le_thicken (eps unitRadius) mergeTestInterval).trans
            (le_thicken (eps unitRadius)
              (thicken (eps unitRadius) mergeTestInterval)))
          (Quot.mk link (arcAt mergeTestInterval merge_test_gap_active 0)) := by
            rw [inclusionApplyAt mergeT.real unitRadius mergeAdequate,
              inclusionApplyAt mergeT.real unitRadius mergeAdequate, push_comp]
    _ = Quot.mk link (arcAt
          (thicken (eps unitRadius) (thicken (eps unitRadius) mergeTestInterval))
          ((mergeGrid.real.K_le_J_castSucc 0).trans
            (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)) 0) := by
          rw [push_mk]
          rfl
    _ = Quot.mk link (arcAt
          (thicken (eps unitRadius) (thicken (eps unitRadius) mergeTestInterval))
          ((mergeGrid.real.K_le_J_castSucc 0).trans
            (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)) 1) :=
          merged_arc_classes

private theorem merge_test_cell_composite_has_different_final_representative :
    applyAt mergeAdequate (inclusionTable mergeT.real unitRadius)
        (thicken (eps unitRadius) (view mergeU.real mergeTestCell))
        (applyAt mergeAdequate (inclusionTable mergeT.real unitRadius)
          (view mergeU.real mergeTestCell)
          (Quot.mk link
            (arcAt (view mergeU.real mergeTestCell) mergeTestCell_gap_active 0))) =
      Quot.mk link (arcAt
        (thicken (eps unitRadius)
          (thicken (eps unitRadius) (view mergeU.real mergeTestCell)))
        mergeTestCell_final_gap_active 1) := by
  exact inclusion_composite_has_different_final_representative
    (view mergeU.real mergeTestCell) mergeTestCell_view
    mergeTestCell_gap_active mergeTestCell_final_gap_active

private theorem merge_arc_tokens_differ :
    (arcAt (thicken (eps unitRadius)
      (thicken (eps unitRadius) mergeTestInterval))
      ((mergeGrid.real.K_le_J_castSucc 0).trans
        (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)) 0).val ≠
    (arcAt (thicken (eps unitRadius)
      (thicken (eps unitRadius) mergeTestInterval))
      ((mergeGrid.real.K_le_J_castSucc 0).trans
        (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)) 1).val := by
  intro h
  have hz := congrArg (fun token : Token mergeLayers =>
    match token with
    | .inl _ => (0 : Fin 2)
    | .inr p => p.2) h
  change (0 : Fin 2) = 1 at hz
  exact Fin.zero_ne_one hz

private noncomputable def mergeSelectedRow : Cell (around mergeGrid unitRadius).1 :=
  roundCell mergeT mergeU unitRadius mergeTestCell

private theorem mergeEpsZero : eps ⟨0, le_rfl⟩ = 0 := by
  apply NNReal.eq
  change ((0 : ℚ) : ℝ) = 0
  norm_num [eps]

private theorem mergeSelectedTargetEnvelope :
    mergeGrid.real.envelope
        (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow)) =
      mergeGrid.real.envelope
        (thicken (eps unitRadius)
          (thicken (eps unitRadius) (view mergeU.real mergeTestCell))) := by
  calc
    mergeGrid.real.envelope
        (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow)) =
      mergeGrid.real.envelope
        (thicken (eps unitRadius)
          (mergeT.real.envelope
            (thicken (eps unitRadius) (view mergeU.real mergeTestCell)))) :=
      congrArg (fun I => mergeGrid.real.envelope (thicken (eps unitRadius) I))
        (roundCell_spec mergeT mergeU unitRadius mergeTestCell)
    _ = mergeGrid.real.envelope
        (thicken (eps unitRadius)
          (thicken (eps unitRadius) (view mergeU.real mergeTestCell))) :=
      envelope_shift mergeAdequate.shift
        (thicken (eps unitRadius) (view mergeU.real mergeTestCell))

private theorem mergeSelectedFinalGapActive :
    mergeGrid.real.K 0 ≤ mergeGrid.real.envelope
      (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow)) := by
  rw [mergeSelectedTargetEnvelope]
  exact mergeTestCell_final_gap_active

private theorem mergeSelectedArcClasses :
    Quot.mk link (arcAt
      (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow))
      mergeSelectedFinalGapActive 0) =
    Quot.mk link (arcAt
      (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow))
      mergeSelectedFinalGapActive 1) := by
  let hE : mergeGrid.real.envelope
      (thicken (eps unitRadius) (thicken (eps unitRadius) mergeTestInterval)) =
      mergeGrid.real.envelope
        (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow)) := by
    calc
      mergeGrid.real.envelope
          (thicken (eps unitRadius) (thicken (eps unitRadius) mergeTestInterval)) =
        mergeGrid.real.envelope
          (thicken (eps unitRadius)
            (thicken (eps unitRadius) (view mergeU.real mergeTestCell))) := by
              rw [mergeTestCell_view]
      _ = mergeGrid.real.envelope
          (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow)) :=
        mergeSelectedTargetEnvelope.symm
  have h := congrArg (moveEq mergeGrid.real mergeLayers hE) merged_arc_classes
  have h0 : moveEq mergeGrid.real mergeLayers hE
      (Quot.mk link (arcAt
        (thicken (eps unitRadius) (thicken (eps unitRadius) mergeTestInterval))
        ((mergeGrid.real.K_le_J_castSucc 0).trans
          (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)) 0)) =
      Quot.mk link (arcAt
        (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow))
        mergeSelectedFinalGapActive 0) := by
    rw [moveEq_mk]
    congr 1
  have h1 : moveEq mergeGrid.real mergeLayers hE
      (Quot.mk link (arcAt
        (thicken (eps unitRadius) (thicken (eps unitRadius) mergeTestInterval))
        ((mergeGrid.real.K_le_J_castSucc 0).trans
          (mergeGrid.real.J_le_envelope lowerLevel_mem_double_thickening)) 1)) =
      Quot.mk link (arcAt
        (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow))
        mergeSelectedFinalGapActive 1) := by
    rw [moveEq_mk]
    congr 1
  exact h0.symm.trans (h.trans h1)

private def mergeInclusionSelect (d : Cell (around mergeGrid unitRadius).1)
    (x : Active mergeGrid.real mergeLayers (view mergeT.real d)) :
    Active mergeGrid.real mergeLayers
      (thicken (eps unitRadius) (view mergeT.real d)) :=
  ⟨x.val, x.property.trans
    (mergeGrid.real.envelope_mono (le_thicken (eps unitRadius) (view mergeT.real d)))⟩

private noncomputable def mergeSelectB (d : Cell (around mergeGrid unitRadius).1)
    (x : Active mergeGrid.real mergeLayers (view mergeT.real d)) :
    Active mergeGrid.real mergeLayers
      (thicken (eps unitRadius) (view mergeT.real d)) := by
  classical
  exact if hd : d = mergeSelectedRow then
    hd.symm ▸ if hx : (hd ▸ x).val = .inr ⟨(0 : Fin 1), (0 : Fin 2)⟩ then
      arcAt (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow))
        mergeSelectedFinalGapActive 1
    else mergeInclusionSelect mergeSelectedRow (hd ▸ x)
  else mergeInclusionSelect d x

private theorem merge_inclusion_run (d : Cell (around mergeGrid unitRadius).1)
    (x : Active mergeGrid.real mergeLayers (view mergeT.real d)) :
    (inclusionTable mergeT.real unitRadius).run d (Quot.mk link x) =
      Quot.mk link (mergeInclusionSelect d x) := by
  change push mergeGrid.real mergeLayers (le_thicken (eps unitRadius) (view mergeT.real d))
    (Quot.mk link x) = Quot.mk link (mergeInclusionSelect d x)
  rw [push_mk]
  rfl

private theorem merge_inclusion_selector_represents_run
    (d : Cell (around mergeGrid unitRadius).1)
    (x : Active mergeGrid.real mergeLayers (view mergeT.real d)) :
    (inclusionTable mergeT.real unitRadius).run d (Quot.mk link x) =
      Quot.mk link (mergeSelectB d x) := by
  by_cases hd : d = mergeSelectedRow
  · by_cases hx : x.val = .inr ⟨(0 : Fin 1), (0 : Fin 2)⟩
    · subst d
      have hin : mergeInclusionSelect mergeSelectedRow x =
          arcAt (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow))
            mergeSelectedFinalGapActive 0 := by
        apply Subtype.ext
        exact hx
      calc
        (inclusionTable mergeT.real unitRadius).run mergeSelectedRow (Quot.mk link x) =
            Quot.mk link (mergeInclusionSelect mergeSelectedRow x) :=
          merge_inclusion_run mergeSelectedRow x
        _ = Quot.mk link (arcAt
              (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow))
              mergeSelectedFinalGapActive 0) := congrArg (Quot.mk link) hin
        _ = Quot.mk link (arcAt
              (thicken (eps unitRadius) (view mergeT.real mergeSelectedRow))
              mergeSelectedFinalGapActive 1) := mergeSelectedArcClasses
        _ = Quot.mk link (mergeSelectB mergeSelectedRow x) := by
              simp [mergeSelectB, hx]
    · subst d
      simpa [mergeSelectB, hx] using merge_inclusion_run mergeSelectedRow x
  · simpa [mergeSelectB, hd] using merge_inclusion_run d x

private theorem merge_round_from_all_selectedTokens :
    Round mergeAdequate mergeU.real (inclusionTable mergeT.real unitRadius)
      (inclusionTable mergeT.real unitRadius) := by
  exact (round_iff_selectedRunTokens mergeGrid mergeT mergeU unitRadius mergeAdequate
    (inclusionTable mergeT.real unitRadius) (inclusionTable mergeT.real unitRadius)
    mergeInclusionSelect mergeSelectB merge_inclusion_run
    merge_inclusion_selector_represents_run).2
      ((round_iff_selectedRunTokens mergeGrid mergeT mergeU unitRadius mergeAdequate
        (inclusionTable mergeT.real unitRadius) (inclusionTable mergeT.real unitRadius)
        mergeInclusionSelect mergeSelectB merge_inclusion_run
        merge_inclusion_selector_represents_run).1 inclusionRound)

private theorem merge_test_selected_final_token_differs :
    let c := mergeTestCell
    let x : Active mergeGrid.real mergeLayers (view mergeU.real c) :=
      arcAt (view mergeU.real c) mergeTestCell_gap_active 0
    let I := view mergeU.real c
    let c₀ := roundCell mergeT mergeU ⟨0, le_rfl⟩ c
    let c₁ := roundCell mergeT mergeU unitRadius c
    let c₂ := roundCell mergeGrid mergeU
      ⟨unitRadius.val + unitRadius.val,
        add_nonneg unitRadius.property unitRadius.property⟩ c
    let h₀ : mergeGrid.real.envelope I = mergeGrid.real.envelope (view mergeT.real c₀) := by
      rw [roundCell_spec, mergeEpsZero, thicken_zero]
      exact (envelope_refine mergeAdequate.base I).symm
    let h₁ : mergeGrid.real.envelope (thicken (eps unitRadius) (view mergeT.real c₀)) =
        mergeGrid.real.envelope (view mergeT.real c₁) := by
      calc
        mergeGrid.real.envelope (thicken (eps unitRadius) (view mergeT.real c₀)) =
            mergeGrid.real.envelope (thicken (eps unitRadius) I) := by
              rw [roundCell_spec, mergeEpsZero, thicken_zero]
              exact envelope_shift mergeAdequate.shift I
        _ = mergeGrid.real.envelope (view mergeT.real c₁) := by
              rw [roundCell_spec]
              exact (envelope_refine mergeAdequate.base
                (thicken (eps unitRadius) I)).symm
    let h₂ : mergeGrid.real.envelope
        (thicken (eps unitRadius) (view mergeT.real c₁)) =
          mergeGrid.real.envelope (view mergeGrid.real c₂) := by
      have hdouble : thicken (eps unitRadius) (thicken (eps unitRadius) I) =
          thicken (eps (doubleRadius unitRadius)) I := by
        calc
          thicken (eps unitRadius) (thicken (eps unitRadius) I) =
              thicken (eps unitRadius + eps unitRadius) I := thicken_thicken' _ _ _
          _ = thicken (eps (doubleRadius unitRadius)) I := by rw [← eps_doubleRadius]
      calc
        mergeGrid.real.envelope (thicken (eps unitRadius) (view mergeT.real c₁)) =
            mergeGrid.real.envelope (thicken (eps unitRadius) (thicken (eps unitRadius) I)) := by
              rw [roundCell_spec]
              exact envelope_shift mergeAdequate.shift (thicken (eps unitRadius) I)
        _ = mergeGrid.real.envelope (view mergeGrid.real c₂) := by
              rw [roundCell_spec, hdouble, mergeGrid.real.envelope_envelope]
              rfl
    let x₀ : Active mergeGrid.real mergeLayers (view mergeT.real c₀) :=
      ⟨x.val, x.property.trans h₀.le⟩
    let y₀ := mergeInclusionSelect c₀ x₀
    let y₁ : Active mergeGrid.real mergeLayers (view mergeT.real c₁) :=
      ⟨y₀.val, y₀.property.trans h₁.le⟩
    let z₀ := mergeSelectB c₁ y₁
    let z₁ : Active mergeGrid.real mergeLayers (view mergeGrid.real c₂) :=
      ⟨z₀.val, z₀.property.trans h₂.le⟩
    let hI₂ : view mergeU.real c ≤
        thicken (eps unitRadius) (thicken (eps unitRadius) (view mergeU.real c)) :=
      (le_thicken (eps unitRadius) (view mergeU.real c)).trans
        (le_thicken (eps unitRadius)
          (thicken (eps unitRadius) (view mergeU.real c)))
    let hF : view mergeU.real c ≤ view mergeGrid.real c₂ := by
      have hdouble : thicken (eps unitRadius) (thicken (eps unitRadius) I) =
          thicken (eps (doubleRadius unitRadius)) I := by
        calc
          thicken (eps unitRadius) (thicken (eps unitRadius) I) =
              thicken (eps unitRadius + eps unitRadius) I := thicken_thicken' _ _ _
          _ = thicken (eps (doubleRadius unitRadius)) I := by rw [← eps_doubleRadius]
      calc
        I ≤ thicken (eps unitRadius) (thicken (eps unitRadius) I) := hI₂
        _ ≤ mergeGrid.real.envelope
            (thicken (eps unitRadius) (thicken (eps unitRadius) I)) :=
          mergeGrid.real.le_envelope _
        _ = view mergeGrid.real c₂ := by rw [roundCell_spec, hdouble]; rfl
    let x₂ : Active mergeGrid.real mergeLayers (view mergeGrid.real c₂) :=
      ⟨x.val, x.property.trans (mergeGrid.real.envelope_mono hF)⟩
    z₁.val ≠ x₂.val ∧ Quot.mk link z₁ = Quot.mk link x₂ := by
  have htest := (round_iff_selectedRunTokens mergeGrid mergeT mergeU unitRadius mergeAdequate
    (inclusionTable mergeT.real unitRadius) (inclusionTable mergeT.real unitRadius)
    mergeInclusionSelect mergeSelectB merge_inclusion_run
    merge_inclusion_selector_represents_run).1 inclusionRound mergeTestCell
      (arcAt (view mergeU.real mergeTestCell) mergeTestCell_gap_active 0)
  refine ⟨?_, htest⟩
  simp [mergeSelectB, mergeSelectedRow, mergeInclusionSelect, arcAt]
  intro heq
  have hz : (1 : Fin 2) = 0 :=
    congrArg (fun p : Σ e : Fin 1, Fin 2 => p.2) heq
  exact Fin.zero_ne_one hz.symm

end TDA.Reeb.Complexity
