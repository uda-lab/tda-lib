import TDA.Reeb.Complexity.ShiftTable

open TDA.Reeb OpenInterval
open scoped NNReal

namespace TDA.Reeb.Complexity

private noncomputable def sourceGrid : CriticalValues 2 where
  value i := 2 * (i.val : ℝ)
  strictMono := fun i j hij => by
    change 2 * (i.val : ℝ) < 2 * (j.val : ℝ)
    have hval : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    nlinarith

private noncomputable def expandedGrid : CriticalValues 6 where
  value i := (i.val : ℝ) - 1
  strictMono := fun i j hij => by
    change (i.val : ℝ) - 1 < (j.val : ℝ) - 1
    have hval : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith

private abbrev vertexCount (i : Fin 3) : ℕ := if i.val = 1 then 2 else 1

private abbrev twoTracks : Layers 2 where
  verts := vertexCount
  arcs _ := 2
  left e z := Fin.cases (motive := fun e => Fin (vertexCount e.castSucc))
    (0 : Fin (vertexCount (0 : Fin 2).castSucc))
    (fun i => by
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      exact z) e
  right e z := Fin.cases (motive := fun e => Fin (vertexCount e.succ)) z
    (fun i => by
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      exact 0) e

private def parallelArc (z : Fin (twoTracks.arcs (0 : Fin 2))) : Token twoTracks := .inr ⟨0, z⟩

private theorem source_vertex_active {I : OpenInterval} (i : Fin 3) (v : Fin (twoTracks.verts i)) :
    support sourceGrid twoTracks (.inl ⟨i, v⟩) ≤ sourceGrid.envelope I ↔
      2 * (i.val : ℝ) ∈ I :=
  support_inl_le_envelope_iff sourceGrid twoTracks i v

private theorem source_arc_active {I : OpenInterval} (e : Fin 2) (z : Fin (twoTracks.arcs e)) :
    support sourceGrid twoTracks (.inr ⟨e, z⟩) ≤ sourceGrid.envelope I ↔
      ∃ t ∈ I, t ∈ sourceGrid.K e :=
  support_inr_le_envelope_iff sourceGrid twoTracks e z

private def gapClass (z : Fin (twoTracks.arcs (0 : Fin 2))) : Parts sourceGrid twoTracks (ioo 0 2) :=
  Quot.mk link ⟨parallelArc z, (source_arc_active 0 z).2
    ⟨1, by norm_num [mem_ioo], by norm_num [sourceGrid, CriticalValues.mem_K]⟩⟩

private theorem no_link_gap {x y : Active sourceGrid twoTracks (ioo 0 2)} : ¬ link x y := by
  obtain ⟨⟨i, v⟩ | ⟨e, z⟩, hx⟩ := x
  · exact absurd ((source_vertex_active i v).1 hx) (by
      fin_cases i <;> norm_num [mem_ioo])
  obtain ⟨⟨j, w⟩ | ⟨d, u⟩, hy⟩ := y
  · exact absurd ((source_vertex_active j w).1 hy) (by
      fin_cases j <;> norm_num [mem_ioo])
  · simp [link_iff, incident]

private theorem eq_of_path_gap {x y : Active sourceGrid twoTracks (ioo 0 2)}
    (hp : Relation.ReflTransGen link x y) : x = y := by
  induction hp with
  | refl => rfl
  | tail _ hxy _ => exact (no_link_gap hxy).elim

private theorem gap_classes_distinct : gapClass 0 ≠ gapClass 1 := by
  intro heq
  have hpath := (mk_eq_mk_iff _ _).1 heq
  have htoken :
      (⟨parallelArc 0, (source_arc_active 0 0).2
        ⟨1, by norm_num [mem_ioo], by norm_num [sourceGrid, CriticalValues.mem_K]⟩⟩ :
        Active sourceGrid twoTracks (ioo 0 2)) =
      ⟨parallelArc 1, (source_arc_active 0 1).2
        ⟨1, by norm_num [mem_ioo], by norm_num [sourceGrid, CriticalValues.mem_K]⟩⟩ := by
    exact eq_of_path_gap hpath
  have hz : (parallelArc 0 : Token twoTracks) = parallelArc 1 := congrArg Subtype.val htoken
  have hpair := Sum.inr.inj hz
  have hzFin : (0 : Fin 2) = 1 := congrArg (fun p : Σ e : Fin 2, Fin 2 => p.2) hpair
  exact Fin.zero_ne_one hzFin

private theorem zeroAdequate : Adequate sourceGrid sourceGrid 0 where
  base := Set.Subset.rfl
  shift := by
    rw [CriticalValues.range_shifted_zero sourceGrid]

private theorem oneAdequate : Adequate sourceGrid expandedGrid 1 where
  base := by
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    refine ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
    norm_num [sourceGrid, expandedGrid]
  shift := by
    intro x hx
    obtain ⟨i, h | h⟩ := (sourceGrid.mem_range_shifted_iff 1).1 hx
    · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
      rw [h]
      norm_num [sourceGrid, expandedGrid]
    · refine ⟨⟨2 * i.val + 2, by omega⟩, ?_⟩
      rw [h]
      norm_num [sourceGrid, expandedGrid]
      ring

private noncomputable def inclusionTable {m : ℕ} (T : CriticalValues m) {ε : ℝ≥0} :
    Table sourceGrid T twoTracks twoTracks ε where
  run c := push sourceGrid twoTracks (le_thicken ε (view T c))
  natural c d h x := by
    rw [push_comp, push_comp]

private def sourceCell02 : Cell 2 := some ⟨(1, 2), by decide⟩
private def cell02 : Cell 6 := some ⟨(2, 4), by decide⟩
private def cell13 : Cell 6 := some ⟨(3, 5), by decide⟩
private def cell01 : Cell 6 := some ⟨(2, 3), by decide⟩

private theorem source_view02 : view sourceGrid sourceCell02 = ioo 0 2 := by
  change ofEReal (cellEndpoint sourceGrid 1) (cellEndpoint sourceGrid 2) = _
  have h1 : (1 : Fin 5) = (0 : Fin 3).castSucc.succ := by decide
  have h2 : (2 : Fin 5) = (1 : Fin 3).castSucc.succ := by decide
  rw [h1, h2, cellEndpoint_level, cellEndpoint_level]
  ext x
  norm_num [mem_ioo, mem_ofEReal, sourceGrid]

private theorem expanded_view02 : view expandedGrid cell02 = ioo 0 2 := by
  change ofEReal (cellEndpoint expandedGrid 2) (cellEndpoint expandedGrid 4) = _
  have h2 : (2 : Fin 9) = (1 : Fin 7).castSucc.succ := by decide
  have h4 : (4 : Fin 9) = (3 : Fin 7).castSucc.succ := by decide
  rw [h2, h4, cellEndpoint_level, cellEndpoint_level]
  ext x
  simp only [mem_ofEReal, mem_ioo]
  norm_cast
  norm_num [expandedGrid]

private theorem expanded_view13 : view expandedGrid cell13 = ioo 1 3 := by
  change ofEReal (cellEndpoint expandedGrid 3) (cellEndpoint expandedGrid 5) = _
  have h3 : (3 : Fin 9) = (2 : Fin 7).castSucc.succ := by decide
  have h5 : (5 : Fin 9) = (4 : Fin 7).castSucc.succ := by decide
  rw [h3, h5, cellEndpoint_level, cellEndpoint_level]
  ext x
  simp only [mem_ofEReal, mem_ioo]
  norm_cast
  norm_num [expandedGrid]

private theorem expanded_view01 : view expandedGrid cell01 = ioo 0 1 := by
  change ofEReal (cellEndpoint expandedGrid 2) (cellEndpoint expandedGrid 3) = _
  have h2 : (2 : Fin 9) = (1 : Fin 7).castSucc.succ := by decide
  have h3 : (3 : Fin 9) = (2 : Fin 7).castSucc.succ := by decide
  rw [h2, h3, cellEndpoint_level, cellEndpoint_level]
  ext x
  simp only [mem_ofEReal, mem_ioo]
  norm_cast
  norm_num [expandedGrid]

private noncomputable def sourceGapAtCell (z : Fin (twoTracks.arcs (0 : Fin 2))) :
    Parts sourceGrid twoTracks (view sourceGrid sourceCell02) :=
  Eq.mp (congrArg (Parts sourceGrid twoTracks) source_view02.symm) (gapClass z)

private theorem zero_radius_cell_identity (z : Fin 2) :
    applyAt zeroAdequate (inclusionTable sourceGrid (ε := 0))
      (view sourceGrid sourceCell02) (sourceGapAtCell z) =
      moveEq sourceGrid twoTracks (by simp [thicken_zero]) (sourceGapAtCell z) := by
  rw [applyAt_view]
  change push sourceGrid twoTracks (le_thicken 0 (view sourceGrid sourceCell02)) _ = _
  rw [← moveEq_eq_push sourceGrid twoTracks (by simp [thicken_zero])
    (le_thicken 0 (view sourceGrid sourceCell02)) (sourceGapAtCell z)]

private theorem active_arc_to_v0 {I : OpenInterval} (h0 : (0 : ℝ) ∈ I)
    (z : Fin (twoTracks.arcs (0 : Fin 2)))
    (hz : support sourceGrid twoTracks (parallelArc z) ≤ sourceGrid.envelope I) :
    Quot.mk link ⟨parallelArc z, hz⟩ =
      Quot.mk link ⟨.inl ⟨(0 : Fin 3), (0 : Fin 1)⟩,
        (source_vertex_active (0 : Fin 3) (0 : Fin 1)).2 (by simpa using h0)⟩ :=
  (mk_eq_mk_iff _ _).2 (.single (by
    change incident twoTracks (.inl ⟨(0 : Fin 3), (0 : Fin 1)⟩) (parallelArc z) = true
    simp [incident, parallelArc, twoTracks]))

private theorem cell02_evaluation (x : Parts sourceGrid twoTracks (view expandedGrid cell02)) :
    applyAt oneAdequate (inclusionTable expandedGrid (ε := 1))
        (view expandedGrid cell02) x =
      push sourceGrid twoTracks (le_thicken 1 (view expandedGrid cell02)) x := by
  rw [applyAt_view]
  rfl

private theorem inclusionTable_applyAt (I : OpenInterval)
    (x : Parts sourceGrid twoTracks I) :
    applyAt oneAdequate (inclusionTable expandedGrid (ε := 1)) I x =
      push sourceGrid twoTracks (le_thicken 1 I) x := by
  let p := envelope_cell (S := expandedGrid) I
  let c : Cell 6 := Classical.choose p
  have hc : view expandedGrid c = expandedGrid.envelope I := Classical.choose_spec p
  have hI : I ≤ view expandedGrid c := by rw [hc]; exact expandedGrid.le_envelope I
  have hsrc : sourceGrid.envelope I = sourceGrid.envelope (view expandedGrid c) := by
    calc
      sourceGrid.envelope I = sourceGrid.envelope (expandedGrid.envelope I) :=
        (envelope_refine oneAdequate.base I).symm
      _ = sourceGrid.envelope (view expandedGrid c) := congrArg sourceGrid.envelope hc.symm
  have htgt : sourceGrid.envelope (thicken 1 I) =
      sourceGrid.envelope (thicken 1 (view expandedGrid c)) := by
    calc
      sourceGrid.envelope (thicken 1 I) =
          sourceGrid.envelope (thicken 1 (expandedGrid.envelope I)) :=
        (envelope_shift oneAdequate.shift I).symm
      _ = sourceGrid.envelope (thicken 1 (view expandedGrid c)) :=
        congrArg (fun J => sourceGrid.envelope (thicken 1 J)) hc.symm
  let e := moveEq sourceGrid twoTracks hsrc
  let f := moveEq sourceGrid twoTracks htgt
  unfold applyAt
  change f.symm (push sourceGrid twoTracks (le_thicken 1 (view expandedGrid c)) (e x)) = _
  have he : e x = push sourceGrid twoTracks hI x :=
    moveEq_eq_push sourceGrid twoTracks _ hI x
  have hf : ∀ y, f y = push sourceGrid twoTracks (thicken_mono hI) y :=
    fun y => moveEq_eq_push sourceGrid twoTracks _ (thicken_mono hI) y
  apply f.injective
  rw [Equiv.apply_symm_apply, he, hf, push_comp, push_comp]

private theorem radius_one_cell_merges :
    applyAt oneAdequate (inclusionTable expandedGrid (ε := 1)) (ioo 0 2) (gapClass 0) =
      applyAt oneAdequate (inclusionTable expandedGrid (ε := 1)) (ioo 0 2) (gapClass 1) := by
  rw [inclusionTable_applyAt, inclusionTable_applyAt]
  simp only [gapClass, push_mk]
  have h0 : (0 : ℝ) ∈ thicken 1 (ioo 0 2) :=
    mem_thicken.2 ⟨1, by norm_num [mem_ioo], by norm_num⟩
  have h1 : (1 : ℝ) ∈ thicken 1 (ioo 0 2) := le_thicken 1 _ (by norm_num [mem_ioo])
  exact (active_arc_to_v0 h0 0 ((source_arc_active (I := thicken 1 (ioo 0 2)) 0 0).2
      ⟨1, h1, by norm_num [sourceGrid, CriticalValues.mem_K]⟩)).trans
    (active_arc_to_v0 h0 1 ((source_arc_active (I := thicken 1 (ioo 0 2)) 0 1).2
      ⟨1, h1, by norm_num [sourceGrid, CriticalValues.mem_K]⟩)).symm

private theorem radius_one_noncell_merges :
    applyAt oneAdequate (inclusionTable expandedGrid (ε := 1)) (ioo (1 / 4) (3 / 4))
      (Quot.mk link ⟨parallelArc 0, (source_arc_active 0 0).2
        ⟨1 / 2, by norm_num [mem_ioo], by norm_num [sourceGrid, CriticalValues.mem_K]⟩⟩) =
    applyAt oneAdequate (inclusionTable expandedGrid (ε := 1)) (ioo (1 / 4) (3 / 4))
      (Quot.mk link ⟨parallelArc 1, (source_arc_active 0 1).2
        ⟨1 / 2, by norm_num [mem_ioo], by norm_num [sourceGrid, CriticalValues.mem_K]⟩⟩) := by
  rw [inclusionTable_applyAt, inclusionTable_applyAt]
  simp only [push_mk]
  have h0 : (0 : ℝ) ∈ thicken 1 (ioo (1 / 4) (3 / 4)) :=
    mem_thicken.2 ⟨1 / 2, by norm_num [mem_ioo], by norm_num⟩
  have h1 : (1 : ℝ) ∈ thicken 1 (ioo (1 / 4) (3 / 4)) :=
    mem_thicken.2 ⟨1 / 2, by norm_num [mem_ioo], by norm_num⟩
  exact (active_arc_to_v0 h0 0 ((source_arc_active
      (I := thicken 1 (ioo (1 / 4) (3 / 4))) 0 0).2
      ⟨1, h1, by norm_num [sourceGrid, CriticalValues.mem_K]⟩)).trans
    (active_arc_to_v0 h0 1 ((source_arc_active
      (I := thicken 1 (ioo (1 / 4) (3 / 4))) 0 1).2
      ⟨1, h1, by norm_num [sourceGrid, CriticalValues.mem_K]⟩)).symm

private def thickenedClass (z : Fin (twoTracks.arcs (0 : Fin 2))) : Parts sourceGrid twoTracks (ioo 0 4) :=
  Quot.mk link ⟨parallelArc z, (source_arc_active 0 z).2
    ⟨1, by norm_num [mem_ioo], by norm_num [sourceGrid, CriticalValues.mem_K]⟩⟩

private def track : Token twoTracks → ℕ
  | .inl ⟨i, v⟩ => if i.val = 1 then v.val else 0
  | .inr ⟨_, z⟩ => z.val

private theorem active_middle_vertex {i : Fin 3} {v : Fin (twoTracks.verts i)}
    (h : support sourceGrid twoTracks (.inl ⟨i, v⟩) ≤
      sourceGrid.envelope (ioo 0 4)) : i.val = 1 := by
  have hi := (source_vertex_active i v).1 h
  fin_cases i
  · norm_num [sourceGrid, mem_ioo] at hi
  · rfl
  · norm_num [sourceGrid, mem_ioo] at hi

private theorem link_preserves_track {x y : Active sourceGrid twoTracks (ioo 0 4)}
    (hxy : link x y) : track x.val = track y.val := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  cases x with
  | inl xv =>
    have hxv := active_middle_vertex hx
    cases y with
    | inl yv => simp [link_iff, incident] at hxy
    | inr ya =>
      rcases ya with ⟨e, z⟩
      change incident twoTracks (.inl xv) (.inr ⟨e, z⟩) = true at hxy
      change track (.inl xv) = track (.inr ⟨e, z⟩)
      fin_cases e
      · simp only [incident, twoTracks, decide_eq_true_eq,
          Bool.or_eq_true] at hxy
        rcases hxy with hleft | hright
        · have heq : xv = ⟨(0 : Fin 3), (0 : Fin 1)⟩ := hleft
          have hi := congrArg (fun p : Σ i : Fin 3, Fin (vertexCount i) => p.1.val) heq
          simp at hi
          omega
        · have heq : xv = ⟨(1 : Fin 3), z⟩ := hright
          simpa [track, hxv] using
            congrArg (fun p : Σ i : Fin 3, Fin (vertexCount i) => p.2.val) heq
      · simp only [incident, twoTracks, decide_eq_true_eq,
          Bool.or_eq_true] at hxy
        rcases hxy with hleft | hright
        · have heq : xv = ⟨(1 : Fin 3), z⟩ := hleft
          simpa [track, hxv] using
            congrArg (fun p : Σ i : Fin 3, Fin (vertexCount i) => p.2.val) heq
        · have heq : xv = ⟨(2 : Fin 3), (0 : Fin 1)⟩ := hright
          have hi := congrArg (fun p : Σ i : Fin 3, Fin (vertexCount i) => p.1.val) heq
          simp at hi
          omega
  | inr xa =>
    rcases xa with ⟨e, z⟩
    cases y with
    | inl yv =>
      have hyv := active_middle_vertex hy
      change incident twoTracks (.inr ⟨e, z⟩) (.inl yv) = true at hxy
      change track (.inr ⟨e, z⟩) = track (.inl yv)
      fin_cases e
      · simp only [incident, twoTracks, decide_eq_true_eq,
          Bool.or_eq_true] at hxy
        rcases hxy with hleft | hright
        · have heq : yv = ⟨(0 : Fin 3), (0 : Fin 1)⟩ := hleft
          have hi := congrArg (fun p : Σ i : Fin 3, Fin (vertexCount i) => p.1.val) heq
          simp at hi
          omega
        · have heq : yv = ⟨(1 : Fin 3), z⟩ := hright
          simpa [track, hyv] using
            (congrArg (fun p : Σ i : Fin 3, Fin (vertexCount i) => p.2.val) heq).symm
      · simp only [incident, twoTracks, decide_eq_true_eq,
          Bool.or_eq_true] at hxy
        rcases hxy with hleft | hright
        · have heq : yv = ⟨(1 : Fin 3), z⟩ := hleft
          simpa [track, hyv] using
            (congrArg (fun p : Σ i : Fin 3, Fin (vertexCount i) => p.2.val) heq).symm
        · have heq : yv = ⟨(2 : Fin 3), (0 : Fin 1)⟩ := hright
          have hi := congrArg (fun p : Σ i : Fin 3, Fin (vertexCount i) => p.1.val) heq
          simp at hi
          omega
    | inr ya => simp [link_iff, incident] at hxy

private theorem path_preserves_track {x y : Active sourceGrid twoTracks (ioo 0 4)}
    (hp : Relation.ReflTransGen link x y) : track x.val = track y.val := by
  induction hp with
  | refl => rfl
  | tail hp hxy ih => exact ih.trans (link_preserves_track hxy)

private theorem thickened_classes_distinct : thickenedClass 0 ≠ thickenedClass 1 := by
  intro heq
  have hp := (mk_eq_mk_iff _ _).1 heq
  exact (by simpa [parallelArc, track, twoTracks] using path_preserves_track hp)

private theorem radius_one_cell_preserves :
    applyAt oneAdequate (inclusionTable expandedGrid (ε := 1)) (ioo 1 3)
      (Quot.mk link ⟨parallelArc 0, (source_arc_active 0 0).2
        ⟨3 / 2, by norm_num [mem_ioo], by norm_num [sourceGrid, CriticalValues.mem_K]⟩⟩) ≠
    applyAt oneAdequate (inclusionTable expandedGrid (ε := 1)) (ioo 1 3)
      (Quot.mk link ⟨parallelArc 1, (source_arc_active 0 1).2
        ⟨3 / 2, by norm_num [mem_ioo], by norm_num [sourceGrid, CriticalValues.mem_K]⟩⟩) := by
  rw [inclusionTable_applyAt, inclusionTable_applyAt]
  have hthick : thicken 1 (ioo 1 3) = ioo 0 4 := by
    rw [thicken_ioo (by norm_num : (1 : ℝ) < 3) 1]
    norm_num
  intro heq
  have hwindow : sourceGrid.envelope (thicken 1 (ioo 1 3)) =
      sourceGrid.envelope (ioo 0 4) := congrArg sourceGrid.envelope hthick
  have hmove := congrArg (moveEq sourceGrid twoTracks hwindow) heq
  have hclasses : thickenedClass 0 = thickenedClass 1 := by
    simpa only [gapClass, push_mk, moveEq_mk, thickenedClass] using hmove
  exact thickened_classes_distinct hclasses

private theorem bottom_zero_empty :
    IsEmpty (Parts sourceGrid twoTracks ⊥) ∧
      IsEmpty (Parts sourceGrid twoTracks (thicken 0 ⊥)) := by
  constructor
  · exact isEmpty_parts sourceGrid twoTracks (by simp)
  · simpa only [thicken_bot] using
      (isEmpty_parts sourceGrid twoTracks (I := ⊥) (by simp))

private theorem bottom_one_empty :
    IsEmpty (Parts sourceGrid twoTracks ⊥) ∧
      IsEmpty (Parts sourceGrid twoTracks (thicken 1 ⊥)) := by
  constructor
  · exact isEmpty_parts sourceGrid twoTracks (by simp)
  · simpa only [thicken_bot] using
      (isEmpty_parts sourceGrid twoTracks (I := ⊥) (by simp))

private theorem noncell_extension_natural
    (x : Parts sourceGrid twoTracks (ioo (1 / 4) (3 / 4))) :
    push sourceGrid twoTracks
        (thicken_mono (show ioo (1 / 4) (3 / 4) ≤ ioo 0 1 from by
          intro x hx
          rw [mem_ioo] at hx ⊢
          constructor <;> linarith))
        (applyAt oneAdequate (inclusionTable expandedGrid (ε := 1))
          (ioo (1 / 4) (3 / 4)) x) =
      applyAt oneAdequate (inclusionTable expandedGrid (ε := 1)) (ioo 0 1)
        (push sourceGrid twoTracks
          (show ioo (1 / 4) (3 / 4) ≤ ioo 0 1 from by
            intro x hx
            rw [mem_ioo] at hx ⊢
            constructor <;> linarith) x) := by
  exact applyAt_natural oneAdequate (inclusionTable expandedGrid (ε := 1)) _ x

private theorem noncell_table_evaluation
    (x : Parts sourceGrid twoTracks (ioo (1 / 4) (3 / 4))) :
    (tableEquiv oneAdequate (inclusionTable expandedGrid (ε := 1))).app
        (ioo (1 / 4) (3 / 4)) (partsEquiv sourceGrid twoTracks (ioo (1 / 4) (3 / 4)) x) =
      partsEquiv sourceGrid twoTracks (thicken 1 (ioo (1 / 4) (3 / 4)))
        (applyAt oneAdequate (inclusionTable expandedGrid (ε := 1))
          (ioo (1 / 4) (3 / 4)) x) :=
  tableEquiv_app oneAdequate (inclusionTable expandedGrid (ε := 1))
    (ioo (1 / 4) (3 / 4)) x

private noncomputable def singleGrid : CriticalValues 0 where
  value _ := 0
  strictMono := fun _ _ hij => by omega

private def singleLayers : Layers 0 where
  verts _ := 0
  arcs _ := 0
  left _ z := Fin.elim0 z
  right _ z := Fin.elim0 z

private theorem single_parts_empty (I : OpenInterval) :
    IsEmpty (Parts singleGrid singleLayers I) := by
  refine ⟨fun q => ?_⟩
  induction q using Quot.ind with
  | mk x =>
    rcases x with ⟨t, ht⟩
    cases t with
    | inl v => exact Fin.elim0 v.2
    | inr e => exact Fin.elim0 e.2

private theorem singleAdequate : Adequate singleGrid singleGrid 0 where
  base := Set.Subset.rfl
  shift := by rw [CriticalValues.range_shifted_zero singleGrid]

private def singleTable : Table singleGrid singleGrid singleLayers singleLayers 0 where
  run c x := False.elim ((single_parts_empty (view singleGrid c)).false x)
  natural c _d _h x := False.elim ((single_parts_empty (view singleGrid c)).false x)

private theorem single_table_unique
    (a : Table singleGrid singleGrid singleLayers singleLayers 0) : a = singleTable := by
  cases a with
  | mk run natural =>
    have hr : run = singleTable.run := by
      funext c x
      exact False.elim ((single_parts_empty (view singleGrid c)).false x)
    cases hr
    rfl

end TDA.Reeb.Complexity
