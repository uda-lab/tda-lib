import TDA.Simplicial.Localization.Transfer
import TDA.Simplicial.Patch.Emit
import TDA.Simplicial.Localization.Wire.Stream
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

open TDA.Simplicial.Localization
open scoped BigOperators Matrix

namespace TDA.Simplicial.Localization

open private wireRecords wireRecords_eq packRecords wireRecords_faces wireEdges wireRecords_edges
  wirePlan wirePlan_eq findRow findRow_matches segmentBit meshID meshID_injective
  wireVertexID_lt vertexCount emitted_faces edgeRecords triangleRecords
  edgeRecords_length_each triangleRecords_length_each edgeRecords_nodup triangleRecords_nodup
  faceRecord faceRecord_image wireEdgeLabels mem_wireEdgeLabels
  from TDA.Simplicial.Localization.Wire.Stream

/-- A finite system of binary equations, its target vector, and a residual threshold. -/
abbrev EquationWire := ℕ × List (List ℕ) × List Bool × ℕ

/-- A list encoded finite simplicial complex, an edge cycle, and a support threshold. -/
abbrev CycleWire := List (List ℕ) × List Bool × ℕ

private def equationValidBits (s : EquationWire) : Bool :=
  (s.2.2.1.length == s.1) &&
    (s.2.1.all fun col => col.all fun row => row < s.1)

/-- An equation wire has one target bit per row and every occurrence names a row in range. -/
def equationValid (s : EquationWire) : Prop := equationValidBits s = true

private theorem equationRowLt (s : EquationWire) (hs : equationValid s)
    (col : List ℕ) (hcol : col ∈ s.2.1) (row : ℕ) (hrow : row ∈ col) : row < s.1 := by
  have hbits : (s.2.2.1.length == s.1) = true ∧
      (s.2.1.all fun col => col.all fun row => row < s.1) = true := by
    simpa [equationValid, equationValidBits, Bool.and_eq_true] using hs
  have hcols := List.all_eq_true.mp hbits.2
  have hrows := List.all_eq_true.mp (hcols col hcol)
  exact of_decide_eq_true (hrows row hrow)

private def sparseColumns (s : EquationWire) (hs : equationValid s) :
    List (List (Fin s.1)) :=
  s.2.1.attach.map fun col =>
    col.1.attach.map fun row => ⟨row.1, equationRowLt s hs col.1 col.2 row.1 row.2⟩

private theorem sparseColumns_length (s : EquationWire) (hs : equationValid s) :
    (sparseColumns s hs).length = s.2.1.length := by simp [sparseColumns]

/-- Decode every column occurrence to its corresponding row in `Fin r`. -/
def decodePorts (s : EquationWire) (hs : equationValid s) :
    Patch.Ports s.1 s.2.1.length :=
  ⟨fun j => (sparseColumns s hs).get (j.cast (sparseColumns_length s hs).symm)⟩

/-- Decode the target bits as a binary vector, with `false` represented by zero. -/
def decodeTarget (s : EquationWire) (_hs : equationValid s) :
    Fin s.1 → ZMod 2 := fun i => if s.2.2.1.getD i.val false then 1 else 0

/-- A valid source belongs to `equationYes` when its decoded residual has the stated weight. -/
def equationYes : Set EquationWire :=
  {s | ∃ hs : equationValid s,
    residualLE (decodePorts s hs) (decodeTarget s hs) s.2.2.2}

/-- Serialize the subdivision of a valid binary equation system to its explicit simplex stream.
Invalid dimensions or row indices produce the empty-face sentinel. -/
def emitUnit (s : EquationWire) : CycleWire :=
  haveI : Decidable (equationValid s) := inferInstanceAs (Decidable (equationValidBits s = true))
  if hs : equationValid s then
    wireRecords ⟨s.1, sparseColumns s hs⟩ s.2.2.1 s.2.2.2
  else ([[]], [], 0)

private def wireSize (faces : List (List ℕ)) : ℕ :=
  if faces.flatten = [] then 0 else faces.flatten.foldr max 0 + 1

private theorem mem_foldr_max_le {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.mem_cons] at hx
    rw [List.foldr]
    rcases hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact le_trans (ih hx) (Nat.le_max_right _ _)

private def wireFin (w : CycleWire) (i : ℕ) (hi : i ∈ w.1.flatten) :
    Fin (wireSize w.1) := by
  have hne : w.1.flatten ≠ [] := by
    intro h
    simp [h] at hi
  refine ⟨i, ?_⟩
  unfold wireSize
  split_ifs with hempty
  · exact False.elim (hne hempty)
  · exact Nat.lt_succ_of_le (mem_foldr_max_le hi)

private def wireSyntax (w : CycleWire) : Prop :=
  (∀ q ∈ w.1, (q.length = 1 ∨ q.length = 2 ∨ q.length = 3) ∧ q.Pairwise (· < ·)) ∧
    w.1.Nodup ∧
    (∀ q ∈ w.1, ∀ u ∈ q.toFinset.powerset.erase ∅,
      ∃ q' ∈ w.1, q'.toFinset = u) ∧
    w.2.1.length = (wireEdges w).length

private def wireSelectedDegree (w : CycleWire) (v : ℕ) : ℕ :=
  ∑ i : Fin (wireEdges w).length,
    if w.2.1.getD i.val false && v ∈ (wireEdges w).get i then 1 else 0

/-- A cycle wire has sorted nonempty faces of dimensions zero through two, includes every
nonempty subface, assigns one bit to each edge in encounter order, and has even selected-edge
incidence at every listed vertex. -/
def cycleValid (w : CycleWire) : Prop :=
  wireSyntax w ∧ ∀ v ∈ w.1.flatten, wireSelectedDegree w v % 2 = 0

private def wireFace (w : CycleWire) (q : List ℕ) (hq : q ∈ w.1) :
    Finset (Fin (wireSize w.1)) :=
  (q.attach.map fun x => wireFin w x.1 (List.mem_flatten.mpr ⟨q, hq, x.2⟩)).toFinset

private theorem wireFace_image (w : CycleWire) (q : List ℕ) (hq : q ∈ w.1) :
    (wireFace w q hq).image Fin.val = q.toFinset := by
  ext i
  simp [wireFace, wireFin]

private def wireFaceSet (w : CycleWire) : Finset (Finset (Fin (wireSize w.1))) :=
  (w.1.attach.map fun q => wireFace w q.1 q.2).toFinset

private theorem mem_wireFaceSet (w : CycleWire) (u : Finset (Fin (wireSize w.1))) :
    u ∈ wireFaceSet w ↔ ∃ q ∈ w.1, q.toFinset = u.image Fin.val := by
  simp only [wireFaceSet, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, (wireFace_image w q hq).symm⟩
  · rintro ⟨q, hq, he⟩
    exact ⟨q, hq, Finset.image_injective Fin.val_injective ((wireFace_image w q hq).trans he)⟩

private def wireComplex (w : CycleWire) (hw : wireSyntax w) :
    FiniteComplex (wireSize w.1) where
  faces := wireFaceSet w
  nonempty := by
    intro f hf
    obtain ⟨q, hq, he⟩ := (mem_wireFaceSet w f).mp hf
    have hqne : q ≠ [] := by
      intro h
      subst q
      simpa using (hw.1 [] hq).1
    apply (Finset.image_nonempty (f := Fin.val)).mp
    rw [← he]
    simpa using hqne
  downClosed := by
    intro f g hf hg hgf
    obtain ⟨q, hq, he⟩ := (mem_wireFaceSet w f).mp hf
    have hm : g.image Fin.val ∈ q.toFinset.powerset.erase ∅ := by
      rw [he, Finset.mem_erase, Finset.mem_powerset]
      exact ⟨(hg.image Fin.val).ne_empty, Finset.image_subset_image hgf⟩
    exact (mem_wireFaceSet w g).mpr (hw.2.2.1 q hq _ hm)

private def bitValue (b : Bool) : F := if b then 1 else 0

private def wireChain (w : CycleWire) (hw : wireSyntax w) :
    Chain1 (wireComplex w hw) := fun e =>
  bitValue (w.2.1.getD ((wireEdges w).idxOf (e.1.image Fin.val).sort) false)

private theorem sortedRecord_eq {a b : List ℕ} (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (he : a.toFinset = b.toFinset) : a = b :=
  (List.perm_of_nodup_nodup_toFinset_eq ha.nodup hb.nodup he).eq_of_pairwise' ha hb

private theorem wireEdge_mem_faces (w : CycleWire) {q : List ℕ} (hq : q ∈ wireEdges w) :
    q ∈ w.1 := List.mem_of_mem_filter hq

private def wireEdgeAt (w : CycleWire) (hw : wireSyntax w) (i : Fin (wireEdges w).length) :
    EdgeOf (wireComplex w hw) := by
  let q := (wireEdges w).get i
  have hq : q ∈ wireEdges w := List.get_mem _ _
  have hf := wireEdge_mem_faces w hq
  refine ⟨wireFace w q hf, (FiniteComplex.mem_toPre _ _).mpr
    ((mem_wireFaceSet _ _).mpr ⟨q, hf, (wireFace_image w q hf).symm⟩), ?_⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, wireFace_image,
    List.toFinset_card_of_nodup (hw.1 q hf).2.nodup]
  exact beq_iff_eq.mp (List.mem_filter.mp hq).2

private theorem wireEdgeAt_sort (w : CycleWire) (hw : wireSyntax w)
    (i : Fin (wireEdges w).length) :
    ((wireEdgeAt w hw i).1.image Fin.val).sort = (wireEdges w).get i := by
  apply sortedRecord_eq (Finset.sortedLT_sort _).pairwise
    (hw.1 _ (wireEdge_mem_faces w (List.get_mem _ _))).2
  rw [Finset.sort_toFinset]
  exact wireFace_image w _ (wireEdge_mem_faces w (List.get_mem _ _))

private noncomputable def wireEdgeEquiv (w : CycleWire) (hw : wireSyntax w) :
    Fin (wireEdges w).length ≃ EdgeOf (wireComplex w hw) := by
  apply Equiv.ofBijective (wireEdgeAt w hw)
  have hn : (wireEdges w).Nodup := hw.2.1.filter _
  constructor
  · intro i j h
    have he := congrArg (fun e : EdgeOf (wireComplex w hw) => (e.1.image Fin.val).sort) h
    rw [wireEdgeAt_sort, wireEdgeAt_sort] at he
    apply Fin.ext
    simpa only [List.get_eq_getElem, hn.idxOf_getElem] using congrArg (wireEdges w).idxOf he
  · intro e
    obtain ⟨q, hq, he⟩ := (mem_wireFaceSet _ _).mp
      ((FiniteComplex.mem_toPre _ _).mp e.2.1)
    have hlen : q.length = 2 := by
      rw [← List.toFinset_card_of_nodup (hw.1 q hq).2.nodup, he,
        Finset.card_image_of_injective _ Fin.val_injective, e.2.2]
    have hm : q ∈ wireEdges w := List.mem_filter.mpr ⟨hq, beq_iff_eq.mpr hlen⟩
    refine ⟨⟨(wireEdges w).idxOf q, List.idxOf_lt_length_of_mem hm⟩, ?_⟩
    apply Subtype.ext
    apply Finset.image_injective Fin.val_injective
    have hs := congrArg List.toFinset (wireEdgeAt_sort w hw
      ⟨(wireEdges w).idxOf q, List.idxOf_lt_length_of_mem hm⟩)
    rw [Finset.sort_toFinset] at hs
    rw [hs]
    simpa only [List.get_eq_getElem, List.getElem_idxOf] using he

private theorem wireChain_at (w : CycleWire) (hw : wireSyntax w)
    (i : Fin (wireEdges w).length) :
    wireChain w hw (wireEdgeEquiv w hw i) = bitValue (w.2.1.getD i.val false) := by
  have hn : (wireEdges w).Nodup := hw.2.1.filter _
  change bitValue (w.2.1.getD ((wireEdges w).idxOf
    ((wireEdgeAt w hw i).1.image Fin.val).sort) false) = _
  simp only [wireEdgeAt_sort, List.get_eq_getElem, hn.idxOf_getElem]

private theorem wireBoundary (w : CycleWire) (hw : wireSyntax w)
    (v : Face (wireComplex w hw).toPre 0) {x : Fin (wireSize w.1)}
    (hx : v.1 = {x}) :
    (coordinateBoundaryToCycles (wireComplex w hw).toPre F 0 (wireChain w hw) :
      Face (wireComplex w hw).toPre 0 → F) v = (wireSelectedDegree w x.val : F) := by
  classical
  rw [boundary_apply_binary, ← (wireEdgeEquiv w hw).sum_comp]
  unfold wireSelectedDegree
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hmem : x ∈ (wireEdgeEquiv w hw i).1 ↔ x.val ∈ (wireEdges w).get i := by
    rw [← wireEdgeAt_sort w hw i, Finset.mem_sort]
    change x ∈ (wireEdgeAt w hw i).1 ↔ x.val ∈ ((wireEdgeAt w hw i).1.image Fin.val)
    simp only [Finset.mem_image]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨u, hu, he⟩ => Fin.val_injective he ▸ hu⟩
  simp only [hx, Finset.singleton_subset_iff, wireChain_at, hmem]
  cases hb : w.2.1.getD i.val false <;>
    by_cases hi : x.val ∈ (wireEdges w).get i <;> simp [bitValue, *]

private theorem wireCycle_iff (w : CycleWire) (hw : wireSyntax w) :
    wireChain w hw ∈ coordinateCycles (wireComplex w hw).toPre F 1 ↔
      ∀ v ∈ w.1.flatten, wireSelectedDegree w v % 2 = 0 := by
  classical
  rw [coordinateCycles_succ (wireComplex w hw).toPre F 0, LinearMap.mem_ker]
  change (coordinateBoundaryToCycles (wireComplex w hw).toPre F 0 (wireChain w hw) :
    Face (wireComplex w hw).toPre 0 → F) = 0 ↔ _
  constructor
  · intro h v hv
    let x := wireFin w v hv
    obtain ⟨q, hq, hmem⟩ := List.mem_flatten.mp hv
    have hsub : ({v} : Finset ℕ) ∈ q.toFinset.powerset.erase ∅ := by
      simp [hmem]
    obtain ⟨p, hp, he⟩ := hw.2.2.1 q hq {v} hsub
    have hm : {x} ∈ wireFaceSet w := (mem_wireFaceSet _ _).mpr ⟨p, hp, by simpa [x, wireFin]⟩
    let u : Face (wireComplex w hw).toPre 0 :=
      ⟨{x}, (FiniteComplex.mem_toPre _ _).mpr hm, Finset.card_singleton _⟩
    have hzero := congrFun h u
    rw [wireBoundary w hw u (x := x) rfl] at hzero
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  · intro h
    funext u
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp u.2.2
    obtain ⟨q, hq, he⟩ := (mem_wireFaceSet _ _).mp ((FiniteComplex.mem_toPre _ _).mp u.2.1)
    have hmem : x.val ∈ q := by rw [← List.mem_toFinset, he, hx]; simp
    have hmod := h x.val (List.mem_flatten.mpr ⟨q, hq, hmem⟩)
    rw [wireBoundary w hw u hx]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hmod)

/-- A valid cycle wire belongs to `cycleYes` when its unit-weight homology class has a
representative with support at most its stored threshold. -/
def cycleYes : Set CycleWire :=
  {w | ∃ hw : cycleValid w,
    attainable (wireComplex w hw.1) (fun _ => 1)
      ⟨wireChain w hw.1, (wireCycle_iff w hw.1).mpr hw.2⟩ w.2.2}

private theorem attainable_rename {n m : ℕ} {C : FiniteComplex n} {D : FiniteComplex m}
    (edges : EdgeOf C ≃ EdgeOf D) (triangles : Face C.toPre 2 ≃ Face D.toPre 2)
    (hsub : ∀ e t, (edges e).1 ⊆ (triangles t).1 ↔ e.1 ⊆ t.1)
    (z : Cycle1 C) (y : Cycle1 D) (href : ∀ e, y.val (edges e) = z.val e) (k : ℕ) :
    attainable C (fun _ => 1) z k ↔ attainable D (fun _ => 1) y k := by
  classical
  have hcost (x : Face D.toPre 2 → F) :
      cost D (fun _ => 1) (y.val + boundaryMatrix D.toPre F 1 *ᵥ x) =
        cost C (fun _ => 1) (z.val + boundaryMatrix C.toPre F 1 *ᵥ (x ∘ triangles)) := by
    unfold cost
    rw [← edges.sum_comp]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Pi.add_apply, href]
    congr 2
    rw [← coordinateBoundaryToCycles_coe, ← coordinateBoundaryToCycles_coe,
      boundary_apply_binary, boundary_apply_binary, ← triangles.sum_comp]
    simp [hsub]
  rw [attainable_iff_filling, attainable_iff_filling]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ triangles.symm, ?_⟩
    simpa [hcost, Function.comp_def] using hx
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ triangles, (hcost x) ▸ hx⟩

private theorem wireRecords_syntax (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    wireSyntax (wireRecords P target k) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wireRecords_faces]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
        simp
      · refine ⟨Or.inr (Or.inl (edgeRecords_length_each P q hq)), ?_⟩
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
        exact (Finset.sortedLT_sort _).pairwise
    · refine ⟨Or.inr (Or.inr (triangleRecords_length_each P q hq)), ?_⟩
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
      exact (Finset.sortedLT_sort _).pairwise
  · rw [wireRecords_faces, List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_range.map (by intro a b h; simpa using h), edgeRecords_nodup P, ?_⟩,
      triangleRecords_nodup P, ?_⟩
    · rintro q hq _ he rfl
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
      have := edgeRecords_length_each P _ he
      simp at this
    · rintro q hq _ ht rfl
      have hthree := triangleRecords_length_each P q ht
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
        simp at hthree
      · have := edgeRecords_length_each P q hq
        omega
  · intro q hq u hu
    obtain ⟨v, hv, he⟩ := (emitted_faces P target k q.toFinset).mp ⟨q, hq, rfl⟩
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hu
    have hsub := Finset.mem_powerset.mp hs
    rw [← he] at hsub
    let g := v.filter fun x => meshID P x ∈ u
    have hg : g.image (meshID P) = u := by
      ext i
      constructor
      · rintro h
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hx).2
      · intro hi
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hi)
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hi⟩, rfl⟩
    have hgne : g.Nonempty := Finset.image_nonempty.mp (hg ▸ Finset.nonempty_iff_ne_empty.mpr hne)
    exact (emitted_faces P target k u).mpr
      ⟨g, (mesh (wirePlan P)).downClosed hv hgne (Finset.filter_subset _ _), hg⟩
  · rw [wireRecords_edges]
    simp [wireRecords, packRecords, edgeRecords]

private noncomputable def meshToWireVertex (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    Fin (vertices (wirePlan P)) ↪ Fin (wireSize (wireRecords P target k).1) where
  toFun v := wireFin (wireRecords P target k) (meshID P v) (by
    rw [wireRecords_faces]
    apply List.mem_flatten.mpr
    exact ⟨[meshID P v], List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.mem_range.mpr (wireVertexID_lt P _), rfl⟩)), by simp⟩)
  inj' := by
    intro a b h
    exact meshID_injective P (congrArg Fin.val h)

private theorem meshToWire_image (P : Patch.Sparse) (target : List Bool) (k : ℕ)
    (u : Finset (Fin (vertices (wirePlan P)))) :
    (u.map (meshToWireVertex P target k)).image Fin.val = u.image (meshID P) := by
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

private noncomputable def emittedFaceEquiv (P : Patch.Sparse) (target : List Bool) (k d : ℕ) :
    Face (mesh (wirePlan P)).toPre d ≃
      Face (wireComplex (wireRecords P target k) (wireRecords_syntax P target k)).toPre d := by
  let w := wireRecords P target k
  let f := meshToWireVertex P target k
  let renameFace (u : Face (mesh (wirePlan P)).toPre d) :
      Face (wireComplex w (wireRecords_syntax P target k)).toPre d :=
    ⟨u.1.map f, (FiniteComplex.mem_toPre _ _).mpr ((mem_wireFaceSet _ _).mpr (by
      rw [meshToWire_image]
      exact (emitted_faces P target k _).mpr ⟨u.1, (FiniteComplex.mem_toPre _ _).mp u.2.1, rfl⟩)),
      (Finset.card_map _).trans u.2.2⟩
  refine Equiv.ofBijective renameFace ⟨?_, ?_⟩
  · intro u v h
    exact Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))
  · intro u
    obtain ⟨v, hv, he⟩ := (emitted_faces P target k _).mp
      ((mem_wireFaceSet _ _).mp ((FiniteComplex.mem_toPre _ _).mp u.2.1))
    have heq : v.map f = u.1 := Finset.image_injective Fin.val_injective
      ((meshToWire_image P target k v).trans he)
    refine ⟨⟨v, (FiniteComplex.mem_toPre _ _).mpr hv, ?_⟩, Subtype.ext heq⟩
    rw [← Finset.card_map (f := f), heq, u.2.2]

private theorem emittedFaceEquiv_val (P : Patch.Sparse) (target : List Bool) (k d : ℕ)
    (u : Face (mesh (wirePlan P)).toPre d) :
    (emittedFaceEquiv P target k d u).1 = u.1.map (meshToWireVertex P target k) := rfl

private noncomputable def wireLifted (P : Patch.Sparse) (target : List Bool) :
    Cycle1 (mesh (wirePlan P)) :=
  liftCycle (wirePlan P) (reference P.ports (fun i => bitValue (target.getD i.val false)))

private theorem baseBit_matches (P : Patch.Sparse) (target : List Bool)
    (e : EdgeOf (wirePlan P).base) :
    bitValue (((findRow P e).map fun q => target.getD q.1.val false).getD false) =
      (reference P.ports (fun i => bitValue (target.getD i.val false))).val e := by
  obtain ⟨q, rfl⟩ := (Patch.edgeEquiv P.ports).surjective e
  rw [findRow_matches, reference_val]
  rcases q with _ | (_ | _) <;> rfl

private theorem segmentBit_matches (P : Patch.Sparse) (target : List Bool)
    (e : EdgeLabel (wirePlan P)) :
    bitValue (segmentBit P target e) =
      (wireLifted P target).val (edgeEquiv (wirePlan P) e) := by
  rw [wireLifted, liftCycle_val]
  rcases e with ⟨e, j⟩ | ⟨t, e⟩
  · exact (baseBit_matches P target e).trans (liftChain_segment _ e j).symm
  · rw [liftChain_private]
    rfl

private theorem wireChain_matches (P : Patch.Sparse) (target : List Bool) (k : ℕ)
    (e : EdgeOf (mesh (wirePlan P))) :
    wireChain (wireRecords P target k) (wireRecords_syntax P target k)
        (emittedFaceEquiv P target k 1 e) = (wireLifted P target).val e := by
  obtain ⟨label, rfl⟩ := (edgeEquiv (wirePlan P)).surjective e
  let record := faceRecord P (edgeTags (wirePlan P) label)
  have he : (((emittedFaceEquiv P target k 1 (edgeEquiv (wirePlan P) label)).1.image Fin.val).sort :
      List ℕ) = record := by
    rw [emittedFaceEquiv_val, meshToWire_image, edgeEquiv_val, ← faceRecord_image]
    apply sortedRecord_eq (Finset.sortedLT_sort _).pairwise (Finset.sortedLT_sort _).pairwise
    rw [Finset.sort_toFinset]
    rfl
  rw [← segmentBit_matches]
  unfold wireChain
  rw [he, wireRecords_edges]
  have hmem := mem_wireEdgeLabels P label
  have hi := List.idxOf_lt_length_of_mem hmem
  have hj : (wireEdgeLabels P).idxOf label < (edgeRecords P).length := by
    simpa [edgeRecords] using hi
  have he' : (edgeRecords P)[(wireEdgeLabels P).idxOf label]'hj = record := by
    simp [edgeRecords, List.getElem_idxOf, record]
  have hidx : (edgeRecords P).idxOf record = (wireEdgeLabels P).idxOf label :=
    (congrArg (edgeRecords P).idxOf he').symm.trans ((edgeRecords_nodup P).idxOf_getElem _ hj)
  rw [hidx]
  congr 1
  rw [wireRecords_eq]
  change (((wireEdgeLabels P).map (fun e =>
    (faceRecord P (edgeTags (wirePlan P) e), segmentBit P target e))).map Prod.snd).getD _ _ = _
  rw [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem_idxOf]
  rfl

private theorem wireRecords_valid (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    cycleValid (wireRecords P target k) := by
  classical
  let w := wireRecords P target k
  let C := mesh (wirePlan P)
  let D := wireComplex w (wireRecords_syntax P target k)
  let z := wireLifted P target
  let edges := emittedFaceEquiv P target k 1
  let verts := emittedFaceEquiv P target k 0
  have hzero : (coordinateBoundaryToCycles C.toPre F 0 z.val : Face C.toPre 0 → F) = 0 := by
    have hz : z.val ∈ coordinateCycles C.toPre F (0 + 1) := z.property
    rw [coordinateCycles_succ C.toPre F 0, LinearMap.mem_ker] at hz
    exact hz
  refine ⟨wireRecords_syntax P target k, (wireCycle_iff w (wireRecords_syntax P target k)).mp ?_⟩
  rw [coordinateCycles_succ D.toPre F 0, LinearMap.mem_ker]
  change (coordinateBoundaryToCycles D.toPre F 0 (wireChain w _) : Face D.toPre 0 → F) = 0
  funext v
  obtain ⟨u, rfl⟩ := verts.surjective v
  have hsub (e : EdgeOf C) : (verts u).1 ⊆ (edges e).1 ↔ u.1 ⊆ e.1 := by
    change (emittedFaceEquiv P target k 0 u).1 ⊆ (emittedFaceEquiv P target k 1 e).1 ↔ _
    rw [emittedFaceEquiv_val, emittedFaceEquiv_val, Finset.map_subset_map]
  calc
    _ = ∑ e : EdgeOf D, if (verts u).1 ⊆ e.1 then wireChain w (wireRecords_syntax P target k) e
        else 0 := boundary_apply_binary D.toPre 0 _ _
    _ = ∑ e : EdgeOf C, if (verts u).1 ⊆ (edges e).1 then
        wireChain w (wireRecords_syntax P target k) (edges e) else 0 :=
      (edges.sum_comp (fun e => if (verts u).1 ⊆ e.1 then
        wireChain w (wireRecords_syntax P target k) e else 0)).symm
    _ = ∑ e : EdgeOf C, if u.1 ⊆ e.1 then z.val e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : u.1 ⊆ e.1
      · rw [ite_eq_left h, ite_eq_left ((hsub e).mpr h)]
        exact wireChain_matches P target k e
      · rw [ite_eq_right h, ite_eq_right (fun he => h ((hsub e).mp he))]
    _ = _ := (boundary_apply_binary C.toPre 0 z.val u).symm.trans (congrFun hzero u)

private theorem attainable_plan_congr {n : ℕ} {L L' : Plan n} (h : L = L')
    (z : Cycle1 L.base) (z' : Cycle1 L'.base) (hz : HEq z z') (t : ℕ) :
    attainable (mesh L) (fun _ => 1) (liftCycle L z) t ↔
      attainable (mesh L') (fun _ => 1) (liftCycle L' z') t := by
  subst L'
  exact (eq_of_heq hz) ▸ Iff.rfl

private theorem wireRecords_yes (P : Patch.Sparse) (target : List Bool) (k t : ℕ) :
    ((wireRecords P target k).1, (wireRecords P target k).2.1, t) ∈ cycleYes ↔
      unitLE P.ports (fun i => bitValue (target.getD i.val false)) t := by
  have hv := wireRecords_valid P target k
  change (∃ hw : cycleValid (wireRecords P target k),
    attainable (wireComplex (wireRecords P target k) hw.1) (fun _ => 1)
      ⟨wireChain (wireRecords P target k) hw.1, (wireCycle_iff _ _).mpr hw.2⟩ t) ↔ _
  rw [show (∃ hw : cycleValid (wireRecords P target k),
      attainable (wireComplex (wireRecords P target k) hw.1) (fun _ => 1)
        ⟨wireChain (wireRecords P target k) hw.1, (wireCycle_iff _ _).mpr hw.2⟩ t) ↔
      attainable (wireComplex (wireRecords P target k) hv.1) (fun _ => 1)
        ⟨wireChain (wireRecords P target k) hv.1, (wireCycle_iff _ _).mpr hv.2⟩ t
    from ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv, h⟩⟩]
  rw [← attainable_rename (emittedFaceEquiv P target k 1) (emittedFaceEquiv P target k 2)
    (fun e a => by rw [emittedFaceEquiv_val, emittedFaceEquiv_val, Finset.map_subset_map])
    (wireLifted P target) _ (wireChain_matches P target k)]
  unfold unitLE wireLifted
  exact attainable_plan_congr (wirePlan_eq P) _ _ HEq.rfl t

private theorem unitLE_reindex {r c c' : ℕ} (h : c = c') (P : Patch.Ports r c)
    (b : Fin r → F) (t : ℕ) :
    unitLE P b t ↔ unitLE (⟨fun j => P.rows (j.cast h.symm)⟩ : Patch.Ports r c') b t := by
  subst c'
  cases P
  rfl

/-- The emitted complex carries the subdivided reference cycle and triples the stored
threshold. At any replacement threshold, unit-weight attainability agrees with that of the
subdivided reference class. -/
theorem emitUnit_decode (s : EquationWire) (hs : equationValid s) :
    let out := emitUnit s
    cycleValid out ∧ out.2.2 = 3 * s.2.2.2 ∧
      ∀ t : ℕ, (out.1, out.2.1, t) ∈ cycleYes ↔
        unitLE (decodePorts s hs) (decodeTarget s hs) t := by
  simp only [emitUnit, dite_eq_left hs]
  let P : Patch.Sparse := ⟨s.1, sparseColumns s hs⟩
  refine ⟨wireRecords_valid P _ _, rfl, fun t => (wireRecords_yes P _ _ t).trans ?_⟩
  exact unitLE_reindex (sparseColumns_length s hs) P.ports (decodeTarget s hs) t

/-- A binary equation wire has a residual within its threshold exactly when its emitted cycle
wire has a homologous cycle with unit support within the emitted threshold. -/
theorem emitUnit_iff (s : EquationWire) :
    s ∈ equationYes ↔ emitUnit s ∈ cycleYes := by
  by_cases hs : equationValid s
  · have h := emitUnit_decode s hs
    change (∃ hs : equationValid s, residualLE (decodePorts s hs) (decodeTarget s hs) s.2.2.2) ↔ _
    obtain ⟨_, hk, ht⟩ := h
    have he := ht (emitUnit s).2.2
    have hη : ((emitUnit s).1, (emitUnit s).2.1, (emitUnit s).2.2) = emitUnit s := by
      cases emitUnit s with
      | mk a b => cases b; rfl
    rw [hη] at he
    have ht' := threshold_iff (decodePorts s hs) (decodeTarget s hs) s.2.2.2
    rw [← hk] at ht'
    have he := he.trans ht'
    exact ⟨fun ⟨_, hy⟩ => he.mpr hy, fun hy => ⟨hs, he.mp hy⟩⟩
  · rw [emitUnit, dite_eq_right hs]
    constructor
    · rintro ⟨hv, _⟩
      exact (hs hv).elim
    · rintro ⟨hv, _⟩
      have h := hv.1.1 [] (by simp)
      simp at h

private theorem sparseColumns_mass (s : EquationWire) (hs : equationValid s) :
    Patch.mass (⟨s.1, sparseColumns s hs⟩ : Patch.Sparse).ports =
      (s.2.1.map List.length).sum := by
  have hm (P : Patch.Sparse) : Patch.mass P.ports = (P.cols.map List.length).sum := by
    cases P
    simp [Patch.mass, Patch.Sparse.ports]
  rw [hm]
  simp [sparseColumns, List.map_map, Function.comp_def]

private theorem wireRecords_count (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    (wireRecords P target k).1.length = (mesh (wirePlan P)).faces.card := by
  let q := (wireRecords P target k).1
  have hn : (q.map List.toFinset).Nodup := by
    have hs := (wireRecords_syntax P target k).1
    exact (wireRecords_syntax P target k).2.1.map_on
      (fun a ha b hb he => sortedRecord_eq (hs a ha).2 (hs b hb).2 he)
  have he : (q.map List.toFinset).toFinset =
      (mesh (wirePlan P)).faces.image (Finset.image (meshID P)) := by
    ext u
    simpa only [List.mem_toFinset, List.mem_map, Finset.mem_image] using emitted_faces P target k u
  have hc := List.toFinset_card_of_nodup hn
  rw [he, Finset.card_image_of_injective _ (Finset.image_injective (meshID_injective P)),
    List.length_map] at hc
  exact hc.symm

private theorem vertexCount_le_records (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    vertexCount P ≤ (wireRecords P target k).1.length := by
  rw [wireRecords_faces]
  simp only [List.length_append, List.length_map, List.length_range]
  omega

private theorem emitUnit_record_bound (s : EquationWire) (hs : equationValid s) :
    (emitUnit s).1.length ≤ 2500 * (1 + s.1 + s.2.1.length + (s.2.1.map List.length).sum) ^ 3 := by
  simp only [emitUnit, dite_eq_left hs]
  let P : Patch.Sparse := ⟨s.1, sparseColumns s hs⟩
  change (wireRecords P _ _).1.length ≤ _
  rw [wireRecords_count, wirePlan_eq]
  convert mesh_faces_card_le P.ports using 3
  change 1 + s.1 + s.2.1.length + (s.2.1.map List.length).sum =
    s.1 + (sparseColumns s hs).length + Patch.mass P.ports + 1
  rw [show Patch.mass P.ports = _ from sparseColumns_mass s hs]
  rw [sparseColumns_length]
  omega

private theorem emitUnit_id_bound (s : EquationWire) (hs : equationValid s)
    (i : ℕ) (hi : i ∈ (emitUnit s).1.flatten) :
    i < 2500 * (1 + s.1 + s.2.1.length + (s.2.1.map List.length).sum) ^ 3 := by
  let P : Patch.Sparse := ⟨s.1, sparseColumns s hs⟩
  have he : emitUnit s = wireRecords P s.2.2.1 s.2.2.2 := by simp [emitUnit, hs, P]
  rw [he] at hi
  obtain ⟨q, hq, hiq⟩ := List.mem_flatten.mp hi
  obtain ⟨v, _, hv⟩ := (emitted_faces P _ _ q.toFinset).mp ⟨q, hq, rfl⟩
  have hm : i ∈ v.image (meshID P) := hv.symm ▸ List.mem_toFinset.mpr hiq
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
  have hlt : meshID P u < vertexCount P := wireVertexID_lt P _
  exact hlt.trans_le ((vertexCount_le_records P _ _).trans (he ▸ emitUnit_record_bound s hs))

end TDA.Simplicial.Localization
