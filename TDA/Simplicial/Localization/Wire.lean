import TDA.Simplicial.Localization.Transfer
import TDA.Simplicial.Patch.Emit

set_option autoImplicit false

open TDA.Simplicial.Localization
open scoped BigOperators

namespace TDA.Simplicial.Localization

/-! ### The emitted stream

The stream numbers old vertices first, then path interiors in base-edge encounter order,
then each triangle's rings and centre in base-triangle encounter order. Edge records carry
their coefficients before the face and bit lists are projected.
-/

private def recordVertices (P : Patch.Sparse) (q : Patch.Record)
    (hq : q ∈ Patch.emit P) : Finset (Fin (Patch.size P.ports)) :=
  (q.ids.attach.map fun i => (⟨i.1, (Patch.emit_ids P hq).2 i.1 i.2⟩ :
    Fin (Patch.size P.ports))).toFinset

private theorem recordVertices_image (P : Patch.Sparse) (q : Patch.Record)
    (hq : q ∈ Patch.emit P) :
    (recordVertices P q hq).image Fin.val = q.ids.toFinset := by
  ext i
  simp [recordVertices]

private theorem recordVertices_mem (P : Patch.Sparse) (q : Patch.Record)
    (hq : q ∈ Patch.emit P) : recordVertices P q hq ∈ Patch.K P.ports := by
  have h : Patch.vertices q ∈ (Patch.decoded P).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)
  rw [Patch.decoded_faces] at h
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
  rw [FiniteComplex.mem_toPre]
  have heq : u = recordVertices P q hq :=
    Finset.image_injective Fin.val_injective (he.trans (recordVertices_image P q hq).symm)
  rwa [← heq]

private theorem recordVertices_card (P : Patch.Sparse) (q : Patch.Record)
    (hq : q ∈ Patch.emit P) : (recordVertices P q hq).card = q.ids.length := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective, recordVertices_image,
    List.toFinset_card_of_nodup ((Patch.emit_ids P hq).1.imp Nat.ne_of_lt)]

private def baseFaces (P : Patch.Sparse) (d : ℕ) : List (Face (Patch.K P.ports) d) :=
  (Patch.emit P).attach.filterMap fun q =>
    if h : q.1.ids.length = d + 1 then
      some ⟨recordVertices P q.1 q.2, recordVertices_mem P q.1 q.2,
        (recordVertices_card P q.1 q.2).trans h⟩
    else none

private theorem mem_baseFaces (P : Patch.Sparse) (d : ℕ) (f : Face (Patch.K P.ports) d) :
    f ∈ baseFaces P d := by
  have hm : f.1.image Fin.val ∈ (Patch.complex P.ports).faces.image
      (fun u => u.image Fin.val) :=
    Finset.mem_image.mpr ⟨f.1, (FiniteComplex.mem_toPre _ _).mp f.2.1, rfl⟩
  rw [← Patch.decoded_faces P] at hm
  obtain ⟨q, hq, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hface : recordVertices P q hq = f.1 :=
    Finset.image_injective Fin.val_injective ((recordVertices_image P q hq).trans he)
  have hcard : q.ids.length = d + 1 := by
    rw [← recordVertices_card P q hq, hface, f.2.2]
  exact List.mem_filterMap.mpr ⟨⟨q, hq⟩, List.mem_attach _ _, by
    rw [dite_eq_left hcard]
    exact congrArg some (Subtype.ext hface)⟩

private theorem baseFaces_nodup (P : Patch.Sparse) (d : ℕ) : (baseFaces P d).Nodup := by
  have hdecoded : ((Patch.emit P).attach.map (fun q => Patch.vertices q.1)).Nodup := by
    simpa [Patch.decoded, List.map_subtype] using Patch.decoded_nodup P
  unfold baseFaces
  apply List.Nodup.filterMap _ hdecoded.of_map
  intro q p f hq hp
  split at hq <;> split at hp
  all_goals simp only [Option.mem_some_iff, Option.not_mem_none] at hq hp
  have he : Patch.vertices q.1 = Patch.vertices p.1 := by
    change q.1.ids.toFinset = p.1.ids.toFinset
    rw [← recordVertices_image P q.1 q.2, ← recordVertices_image P p.1 p.2]
    exact congrArg (fun t : Face (Patch.K P.ports) d => t.1.image Fin.val) (hq.trans hp.symm)
  exact List.inj_on_of_nodup_map hdecoded (List.mem_attach _ _) (List.mem_attach _ _) he

private def rowTags (r : ℕ) : List (Fin r × Fin 3) :=
  (List.finRange r).flatMap fun i => (List.finRange 3).map fun j => (i, j)

private def findRow (P : Patch.Sparse) (e : EdgeOf (Patch.complex P.ports)) :
    Option (Fin P.r × Fin 3) :=
  (rowTags P.r).find? fun q => Patch.rowEdge P.ports q.1 q.2 == e.1

private theorem findRow_matches (P : Patch.Sparse) (e : Patch.Edge P.ports) :
    findRow P (Patch.edgeEquiv P.ports e) =
      match e with
      | .inl q => some q
      | .inr _ => none := by
  classical
  have htest (q : Fin P.r × Fin 3) :
      (Patch.rowEdge P.ports q.1 q.2 == (Patch.edgeEquiv P.ports e).1) = true ↔
        Sum.inl q = e := by
    rw [beq_iff_eq]
    change (Patch.edgeEquiv P.ports (Sum.inl q)).1 = (Patch.edgeEquiv P.ports e).1 ↔ _
    exact ⟨fun h => (Patch.edgeEquiv P.ports).injective (Subtype.ext h), fun h => by rw [h]⟩
  unfold findRow
  cases e with
  | inl q =>
    generalize h : List.find? _ (rowTags P.r) = x
    cases x with
    | some a =>
      have ha := List.find?_some h
      have he : a = q := Sum.inl.inj ((htest a).mp ha)
      rw [he]
    | none =>
      have hm : q ∈ rowTags P.r := by cases q; simp [rowTags]
      exact (List.find?_eq_none.mp h q hm ((htest q).mpr rfl)).elim
  | inr q =>
    apply List.find?_eq_none.mpr
    intro x hx h
    cases (htest x).mp h

private abbrev wirePlan (P : Patch.Sparse) : Plan (Patch.size P.ports) where
  base := Patch.complex P.ports
  dim := fun f hf => Patch.card_le_three_of_mem P.ports
    ((FiniteComplex.mem_toPre _ _).mpr hf)
  weight := fun e => if (findRow P e).isSome then 1 else 3 * P.r + 1
  positive := by intro e; split <;> omega
  depth := 3 * P.r + 1
  depth_pos := by omega

private theorem wirePlan_eq (P : Patch.Sparse) : wirePlan P = plan P.ports := by
  suffices (wirePlan P).weight = (plan P.ports).weight by
    unfold wirePlan plan at this ⊢
    congr
  funext e
  obtain ⟨q, rfl⟩ := (Patch.edgeEquiv P.ports).surjective e
  change (if (findRow P (Patch.edgeEquiv P.ports q)).isSome then 1 else 3 * P.r + 1) = _
  rw [findRow_matches]
  cases q <;> simp [plan, weights]

private def blockPrefix {A : Type} [DecidableEq A] (xs : List A) (width : A → ℕ) (x : A) : ℕ :=
  ((xs.take (xs.idxOf x)).map width).sum

private theorem blockPrefix_head {A : Type} [DecidableEq A]
    (xs : List A) (width : A → ℕ) (x : A) :
    blockPrefix (x :: xs) width x = 0 := by
  simp [blockPrefix]

private theorem blockPrefix_tail {A : Type} [DecidableEq A]
    (xs : List A) (width : A → ℕ) {a x : A} (h : x ≠ a) :
    blockPrefix (a :: xs) width x = width a + blockPrefix xs width x := by
  simp [blockPrefix, Ne.symm h]

private theorem blockPrefix_bound {A : Type} [DecidableEq A]
    (xs : List A) (width : A → ℕ) {x : A} (hx : x ∈ xs) {i : ℕ} (hi : i < width x) :
    blockPrefix xs width x + i < (xs.map width).sum := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases h : x = a
    · subst a
      simp only [blockPrefix_head, Nat.zero_add, List.map_cons, List.sum_cons]
      omega
    · rw [blockPrefix_tail xs width h]
      have hlt := ih ((List.mem_cons.mp hx).resolve_left h)
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem blockPrefix_injective {A : Type} [DecidableEq A]
    (xs : List A) (width : A → ℕ) (hn : xs.Nodup)
    {x y : A} (hx : x ∈ xs) (hy : y ∈ xs) {i j : ℕ}
    (hi : i < width x) (hj : j < width y)
    (he : blockPrefix xs width x + i = blockPrefix xs width y + j) :
    x = y ∧ i = j := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · subst y
        simp_all
      · rw [blockPrefix_head, blockPrefix_tail xs width hya] at he
        omega
    · by_cases hya : y = a
      · subst y
        rw [blockPrefix_tail xs width hxa, blockPrefix_head] at he
        omega
      · rw [blockPrefix_tail xs width hxa, blockPrefix_tail xs width hya] at he
        exact ih (List.nodup_cons.mp hn).2 ((List.mem_cons.mp hx).resolve_left hxa)
          ((List.mem_cons.mp hy).resolve_left hya) (by omega)

-- The base faces have at most three vertices, so insertion sort suffices for their enumeration.
private def orderedList {A : Type} [LinearOrder A] (s : Finset A) : List A :=
  Quot.liftOn s.val (List.insertionSort (· ≤ ·)) fun l m h => by
    calc
      l.insertionSort (· ≤ ·) = l.mergeSort (· ≤ ·) := (List.mergeSort_eq_insertionSort _ l).symm
      _ = m.mergeSort (· ≤ ·) :=
        ((List.mergeSort_perm l _).trans (h.trans (List.mergeSort_perm m _).symm)).eq_of_pairwise'
          (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)
      _ = m.insertionSort (· ≤ ·) := List.mergeSort_eq_insertionSort _ m

private theorem orderedList_eq {A : Type} [LinearOrder A] (s : Finset A) :
    orderedList s = s.sort := by
  rcases s with ⟨u, hu⟩
  induction u using Quotient.inductionOn with
  | _ l => exact (List.mergeSort_eq_insertionSort _ l).symm

private def orderedVertex {n d : ℕ} (s : Finset (Fin n)) (hc : s.card = d) (i : Fin d) : Fin n :=
  (orderedList s).get (i.cast (by rw [orderedList_eq, Finset.length_sort, hc]))

private theorem orderedVertex_eq {n d : ℕ} (s : Finset (Fin n)) (hc : s.card = d) (i : Fin d) :
    orderedVertex s hc i = s.orderEmbOfFin hc i := by
  unfold orderedVertex
  rw [Finset.orderEmbOfFin_apply]
  have hg (a b : List (Fin n)) (he : a = b) (ha : a.length = d) (hb : b.length = d) :
      a.get (i.cast ha.symm) = b.get (i.cast hb.symm) := by
    subst b
    rfl
  exact hg _ _ (orderedList_eq s) (by rw [orderedList_eq, Finset.length_sort, hc])
    (by rw [Finset.length_sort, hc])

private def wireSide {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2) (s : Fin 3) : EdgeOf L.base := by
  let f := t.1.erase (orderedVertex t.1 t.2.2 (sideDeleted s))
  have h : f = (side L t s).1 := by
    unfold f
    rw [orderedVertex_eq]
    rfl
  exact ⟨f, h.symm ▸ (side L t s).2.1, h.symm ▸ (side L t s).2.2⟩

private theorem wireSide_eq {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2) (s : Fin 3) :
    wireSide L t s = side L t s := by
  apply Subtype.ext
  change t.1.erase (orderedVertex t.1 t.2.2 (sideDeleted s)) = _
  rw [orderedVertex_eq]
  rfl

private def wirePerimeter {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2) : ℕ :=
  L.weight (wireSide L t 0) + L.weight (wireSide L t 1) + L.weight (wireSide L t 2)

private theorem wirePerimeter_eq {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2) :
    wirePerimeter L t = perimeter L t := by simp [wirePerimeter, perimeter, wireSide_eq]

private def wireCollarSize {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2) : ℕ :=
  L.depth * wirePerimeter L t + 1

private theorem wireCollarSize_eq {n : ℕ} (L : Plan n) :
    wireCollarSize L = collarSize L := by funext t; simp [wireCollarSize, collarSize, wirePerimeter_eq]

private def wirePositions {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2) :
    List (Fin (perimeter L t)) :=
  (List.finRange (wirePerimeter L t)).map fun i => i.cast (wirePerimeter_eq L t)

private theorem wirePositions_eq {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2) :
    wirePositions L t = List.finRange (perimeter L t) := by
  have h (a b : ℕ) (he : a = b) : (List.finRange a).map (Fin.cast he) = List.finRange b := by
    subst b
    simp
  exact h _ _ _

private def pathWidth (P : Patch.Sparse) (e : EdgeOf (wirePlan P).base) : ℕ :=
  (wirePlan P).weight e - 1

private def pathsEnd (P : Patch.Sparse) : ℕ :=
  Patch.size P.ports + ((baseFaces P 1).map (pathWidth P)).sum

private def wireVertexID (P : Patch.Sparse) : Tag (wirePlan P) → ℕ
  | .old v => v
  | .path e j => Patch.size P.ports + blockPrefix (baseFaces P 1) (pathWidth P) e + j
  | .ring t k i => pathsEnd P + blockPrefix (baseFaces P 2) (collarSize (wirePlan P)) t +
      (k.val * perimeter (wirePlan P) t + i)
  | .center t => pathsEnd P + blockPrefix (baseFaces P 2) (collarSize (wirePlan P)) t +
      (wirePlan P).depth * perimeter (wirePlan P) t

private def vertexCount (P : Patch.Sparse) : ℕ :=
  pathsEnd P + ((baseFaces P 2).map (wireCollarSize (wirePlan P))).sum

private theorem wireVertexID_path_lt (P : Patch.Sparse) (e : EdgeOf (wirePlan P).base)
    (j : Fin (pathWidth P e)) : wireVertexID P (.path e j) < pathsEnd P := by
  have h := blockPrefix_bound (baseFaces P 1) (pathWidth P) (mem_baseFaces P 1 e) j.isLt
  simp only [wireVertexID, pathsEnd]
  omega

private theorem ringOffset_lt (P : Patch.Sparse) (t : Face (wirePlan P).base.toPre 2)
    (k : Fin (wirePlan P).depth) (i : Fin (perimeter (wirePlan P) t)) :
    k.val * perimeter (wirePlan P) t + i < (wirePlan P).depth * perimeter (wirePlan P) t := by
  have h := Nat.mul_le_mul_right (perimeter (wirePlan P) t) (Nat.succ_le_of_lt k.isLt)
  rw [Nat.succ_mul] at h
  have := i.isLt
  omega

private theorem wireVertexID_lt (P : Patch.Sparse) (a : Tag (wirePlan P)) :
    wireVertexID P a < vertexCount P := by
  cases a with
  | old v =>
    have := v.isLt
    simp only [wireVertexID, vertexCount, pathsEnd]
    omega
  | path e j =>
    have := wireVertexID_path_lt P e j
    unfold vertexCount
    omega
  | ring t k i =>
    have hi := ringOffset_lt P t k i
    have h := blockPrefix_bound (baseFaces P 2) (collarSize (wirePlan P))
      (mem_baseFaces P 2 t) (i := k.val * perimeter (wirePlan P) t + i)
      (show _ < collarSize (wirePlan P) t from Nat.lt_succ_of_lt hi)
    simp only [wireVertexID, vertexCount, wireCollarSize_eq]
    omega
  | center t =>
    have h := blockPrefix_bound (baseFaces P 2) (collarSize (wirePlan P))
      (mem_baseFaces P 2 t) (i := (wirePlan P).depth * perimeter (wirePlan P) t)
      (Nat.lt_succ_self _)
    simpa only [wireVertexID, vertexCount, wireCollarSize_eq, Nat.add_assoc] using Nat.add_lt_add_left h (pathsEnd P)

private theorem ringOffset_injective {D m : ℕ} {k l : Fin D} {i j : Fin m}
    (h : k.val * m + i = l.val * m + j) : k = l ∧ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  have he : k.val = l.val := by
    rcases lt_trichotomy k.val l.val with hlt | heq | hgt
    · have hle := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hle
      omega
    · exact heq
    · have hle := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at hle
      omega
  exact ⟨Fin.ext he, Fin.ext (by rw [he] at h; omega)⟩

private theorem wireVertexID_injective (P : Patch.Sparse) : Function.Injective (wireVertexID P) := by
  have hpath (e : EdgeOf (wirePlan P).base) (i : Fin (pathWidth P e)) :=
    wireVertexID_path_lt P e i
  have hcollar {x y : Face (wirePlan P).base.toPre 2} {i j : ℕ}
      (hi : i < collarSize (wirePlan P) x) (hj : j < collarSize (wirePlan P) y)
      (h : blockPrefix (baseFaces P 2) (collarSize (wirePlan P)) x + i =
        blockPrefix (baseFaces P 2) (collarSize (wirePlan P)) y + j) :=
    blockPrefix_injective (baseFaces P 2) _ (baseFaces_nodup P 2)
      (mem_baseFaces P 2 x) (mem_baseFaces P 2 y) hi hj h
  intro a b hab
  cases a <;> cases b
  case old.old => exact congrArg Tag.old (Fin.ext hab)
  case old.path v _ _ | old.ring v _ _ _ | old.center v _ =>
    have := v.isLt
    simp only [wireVertexID, pathsEnd] at hab
    omega
  case path.old _ _ v | ring.old _ _ _ v | center.old _ v =>
    have := v.isLt
    simp only [wireVertexID, pathsEnd] at hab
    omega
  case path.ring e i _ _ _ | path.center e i _ =>
    have hlt := hpath e i
    rw [hab] at hlt
    simp only [wireVertexID] at hlt
    omega
  case ring.path _ _ _ e i | center.path _ e i =>
    have hlt := hpath e i
    rw [← hab] at hlt
    simp only [wireVertexID] at hlt
    omega
  · rename_i e i f j
    obtain ⟨rfl, hij⟩ := blockPrefix_injective (baseFaces P 1) (pathWidth P)
      (baseFaces_nodup P 1) (mem_baseFaces P 1 e) (mem_baseFaces P 1 f) i.isLt j.isLt
      (by simpa only [wireVertexID, Nat.add_assoc, Nat.add_left_cancel_iff] using hab)
    rw [show i = j from Fin.ext hij]
  · rename_i t k i u l j
    have hi := ringOffset_lt P t k i
    have hj := ringOffset_lt P u l j
    obtain ⟨rfl, he⟩ := hcollar (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
      (by simpa only [wireVertexID, Nat.add_assoc, Nat.add_left_cancel_iff] using hab)
    obtain ⟨rfl, rfl⟩ := ringOffset_injective he
    rfl
  · rename_i t k i u
    have hi := ringOffset_lt P t k i
    obtain ⟨rfl, he⟩ := hcollar (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _)
      (by simpa only [wireVertexID, Nat.add_assoc, Nat.add_left_cancel_iff] using hab)
    omega
  · rename_i u t k i
    have hi := ringOffset_lt P t k i
    obtain ⟨rfl, he⟩ := hcollar (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _)
      (by simpa only [wireVertexID, Nat.add_assoc, Nat.add_left_cancel_iff] using hab.symm)
    omega
  · rename_i t u
    obtain ⟨rfl, _⟩ := hcollar (Nat.lt_succ_self _) (Nat.lt_succ_self _)
      (by simpa only [wireVertexID, Nat.add_assoc, Nat.add_left_cancel_iff] using hab)
    rfl

private def collarEdgeLabels (D m : ℕ) (positions : List (Fin m)) : List (CollarEdge D m) :=
  (List.finRange D).flatMap (fun j =>
    positions.map (CollarEdge.ring j) ++
    positions.map (CollarEdge.radial j) ++
    positions.map (CollarEdge.diagonal j)) ++
    positions.map CollarEdge.spoke

private def wireEdgeLabels (P : Patch.Sparse) : List (EdgeLabel (wirePlan P)) :=
  (baseFaces P 1).flatMap (fun e =>
    (List.finRange ((wirePlan P).weight e)).map fun j => .inl ⟨e, j⟩) ++
  (baseFaces P 2).flatMap (fun t =>
    (collarEdgeLabels (wirePlan P).depth (perimeter (wirePlan P) t) (wirePositions (wirePlan P) t)).map
      fun q => .inr ⟨t, q⟩)

private def collarTriLabels (D m : ℕ) (positions : List (Fin m)) : List (CollarTri D m) :=
  (List.finRange D).flatMap (fun j =>
    positions.flatMap fun i => [.band j false i, .band j true i]) ++
    positions.map CollarTri.cap

private def wireTriLabels (P : Patch.Sparse) : List (TriLabel (wirePlan P)) :=
  (baseFaces P 2).flatMap fun t =>
    (collarTriLabels (wirePlan P).depth (perimeter (wirePlan P) t) (wirePositions (wirePlan P) t)).map fun q => ⟨t, q⟩

private def segmentBit (P : Patch.Sparse) (target : List Bool) :
    EdgeLabel (wirePlan P) → Bool
  | .inl ⟨e, _⟩ => ((findRow P e).map fun q => target.getD q.1.val false).getD false
  | .inr _ => false

private def sortedImage {A : Type} (f : A → ℕ) (u : Finset A) : List ℕ :=
  (u.image f).sort

private def faceRecord (P : Patch.Sparse) (u : Finset (Tag (wirePlan P))) : List ℕ :=
  sortedImage (wireVertexID P) u

private def prefixTable {A : Type} (xs : List A) (width : A → ℕ) : Array ℕ :=
  ((xs.map width).scanl (· + ·) 0).toArray

private def tableAt {A : Type} [DecidableEq A]
    (ts : Array ℕ) (xs : List A) (x : A) : ℕ :=
  ts[xs.idxOf x]?.getD 0

private theorem prefixTable_get {A : Type} [DecidableEq A]
    (xs : List A) (width : A → ℕ) (x : A) :
    tableAt (prefixTable xs width) xs x = blockPrefix xs width x := by
  unfold tableAt prefixTable blockPrefix
  simp only [List.getElem?_toArray, List.getElem?_scanl, List.length_map,
    List.idxOf_le_length, ↓reduceIte, Option.getD_some,
    ← List.sum_eq_foldl_nat, ← List.map_take]

private theorem tableAt_map {A : Type} [DecidableEq A] (xs : List A) (f : A → ℕ)
    (x : A) (hx : x ∈ xs) : tableAt (xs.map f).toArray xs x = f x := by
  simp [tableAt, List.getElem?_map, List.getElem?_idxOf hx]

private structure VertexLayout (P : Patch.Sparse) where
  edges : List (EdgeOf (wirePlan P).base)
  triangles : List (Face (wirePlan P).base.toPre 2)
  edgeStarts : Array ℕ
  triangleStarts : Array ℕ
  perimeters : Array ℕ
  oldCount : ℕ
  pathEnd : ℕ

private def vertexLayout (P : Patch.Sparse) : VertexLayout P :=
  let edges := baseFaces P 1
  let triangles := baseFaces P 2
  let oldCount := Patch.size P.ports
  ⟨edges, triangles, prefixTable edges (pathWidth P),
    prefixTable triangles (wireCollarSize (wirePlan P)),
    (triangles.map (wirePerimeter (wirePlan P))).toArray, oldCount, pathsEnd P⟩

private def cachedVertexID (P : Patch.Sparse) (layout : VertexLayout P) : Tag (wirePlan P) → ℕ
  | .old v => v
  | .path e j => layout.oldCount + tableAt layout.edgeStarts layout.edges e + j
  | .ring t k i => layout.pathEnd + tableAt layout.triangleStarts layout.triangles t +
      (k.val * tableAt layout.perimeters layout.triangles t + i)
  | .center t => layout.pathEnd + tableAt layout.triangleStarts layout.triangles t +
      (wirePlan P).depth * tableAt layout.perimeters layout.triangles t

private theorem cachedVertexID_eq (P : Patch.Sparse) :
    cachedVertexID P (vertexLayout P) = wireVertexID P := by
  funext a
  cases a <;> simp [cachedVertexID, vertexLayout, wireVertexID, prefixTable_get,
    tableAt_map, mem_baseFaces, wireCollarSize_eq, wirePerimeter_eq]

private def wirePathTag {n : ℕ} (L : Plan n) (e : EdgeOf L.base) (i : ℕ) : Tag L :=
  if hi : i = 0 then .old (orderedVertex e.1 e.2.2 0)
  else if h : i < L.weight e then .path e ⟨i - 1, by omega⟩
  else .old (orderedVertex e.1 e.2.2 1)

private theorem wirePathTag_eq {n : ℕ} (L : Plan n) (e : EdgeOf L.base) (i : ℕ) :
    wirePathTag L e i = pathTag L e i := by
  simp [wirePathTag, pathTag, orderedVertex_eq, edgeLo, edgeHi]

private def wireRingTag {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2) (k : Fin (L.depth + 1))
    (i : Fin (perimeter L t)) : Tag L :=
  if hk : k.val = 0 then
    let a := wireSide L t 0
    let b := wireSide L t 1
    if i.val < L.weight a then wirePathTag L a i
    else if i.val < L.weight a + L.weight b then wirePathTag L b (i.val - L.weight a)
    else wirePathTag L (wireSide L t 2) (wirePerimeter L t - i.val)
  else .ring t ⟨k.val - 1, by have := k.isLt; omega⟩ i

private theorem wireRingTag_eq {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2)
    (k : Fin (L.depth + 1)) (i : Fin (perimeter L t)) :
    wireRingTag L t k i = ringTag L t k i := by
  simp [wireRingTag, ringTag, perimTag, wireSide_eq, wirePathTag_eq, wirePerimeter_eq]

private def edgeTagList {n : ℕ} (L : Plan n) : EdgeLabel L → List (Tag L)
  | .inl ⟨e, j⟩ => [wirePathTag L e j, wirePathTag L e (j.val + 1)]
  | .inr ⟨t, .ring k i⟩ => [.ring t k i, .ring t k (Patch.cycNext i)]
  | .inr ⟨t, .radial j i⟩ => [wireRingTag L t j.castSucc i, wireRingTag L t j.succ i]
  | .inr ⟨t, .diagonal j i⟩ => [wireRingTag L t j.castSucc i, wireRingTag L t j.succ (Patch.cycNext i)]
  | .inr ⟨t, .spoke i⟩ => [.ring t (lastBand L) i, .center t]

private def triTagList {n : ℕ} (L : Plan n) : TriLabel L → List (Tag L)
  | ⟨t, .band j false i⟩ =>
    [wireRingTag L t j.castSucc i, wireRingTag L t j.castSucc (Patch.cycNext i),
      wireRingTag L t j.succ (Patch.cycNext i)]
  | ⟨t, .band j true i⟩ =>
    [wireRingTag L t j.castSucc i, wireRingTag L t j.succ i, wireRingTag L t j.succ (Patch.cycNext i)]
  | ⟨t, .cap i⟩ => [.center t, .ring t (lastBand L) i, .ring t (lastBand L) (Patch.cycNext i)]

private theorem edgeTagList_toFinset {n : ℕ} (L : Plan n) (e : EdgeLabel L) :
    (edgeTagList L e).toFinset = edgeTags L e := by
  rcases e with ⟨e, j⟩ | ⟨t, q⟩
  · simp [edgeTagList, edgeTags, segTags, wirePathTag_eq]
  · cases q <;> simp [edgeTagList, edgeTags, Patch.stripEdge, wireRingTag_eq]

private theorem triTagList_toFinset {n : ℕ} (L : Plan n) (t : TriLabel L) :
    (triTagList L t).toFinset = triTags L t := by
  rcases t with ⟨t, ⟨j, b, i⟩ | i⟩
  · cases b <;> simp [triTagList, triTags, Patch.stripTri, Patch.inner, Patch.outer, wireRingTag_eq]
  · simp [triTagList, triTags]

private def sortedTagList {A : Type} (f : A → ℕ) (l : List A) : List ℕ :=
  (l.map f).insertionSort (· ≤ ·)

private theorem sortedTagList_eq {A : Type} [DecidableEq A]
    (f : A → ℕ) (hf : Function.Injective f) (l : List A)
    (hl : l.toFinset.card = l.length) :
    sortedTagList f l = sortedImage f l.toFinset := by
  have hn : l.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset A))).mp hl
  have he : (l.map f).toFinset = l.toFinset.image f := by
    ext a
    simp
  unfold sortedTagList sortedImage
  rw [← List.mergeSort_eq_insertionSort]
  rw [← he, ← List.toFinset_eq_of_perm _ _ (List.mergeSort_perm (l.map f) (fun a b => a ≤ b))]
  exact ((List.toFinset_sort (fun a b : ℕ => a ≤ b) ((hn.map hf).mergeSort)).mpr
    (List.pairwise_mergeSort' _ _)).symm

private def packRecords (P : Patch.Sparse) (target : List Bool) (k : ℕ)
    (edge : EdgeLabel (wirePlan P) → List ℕ) (tri : TriLabel (wirePlan P) → List ℕ) :
    List (List ℕ) × List Bool × ℕ :=
  let vertices := (List.range (vertexCount P)).map fun v => [v]
  let edges := (wireEdgeLabels P).map fun e => (edge e, segmentBit P target e)
  let triangles := (wireTriLabels P).map tri
  (vertices ++ edges.map Prod.fst ++ triangles, edges.map Prod.snd, 3 * k)

private def wireRecords (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    List (List ℕ) × List Bool × ℕ :=
  let id := cachedVertexID P (vertexLayout P)
  packRecords P target k (sortedTagList id ∘ edgeTagList (wirePlan P))
    (sortedTagList id ∘ triTagList (wirePlan P))

private theorem edgeRecord_tagList (P : Patch.Sparse) (e : EdgeLabel (wirePlan P)) :
    faceRecord P (edgeTags (wirePlan P) e) =
      sortedTagList (wireVertexID P) (edgeTagList (wirePlan P) e) := by
  unfold faceRecord
  rw [sortedTagList_eq _ (wireVertexID_injective P), edgeTagList_toFinset]
  rw [edgeTagList_toFinset, edgeTags_card]
  rcases e with ⟨e, j⟩ | ⟨t, q⟩
  · rfl
  · cases q <;> rfl

private theorem triRecord_tagList (P : Patch.Sparse) (t : TriLabel (wirePlan P)) :
    faceRecord P (triTags (wirePlan P) t) =
      sortedTagList (wireVertexID P) (triTagList (wirePlan P) t) := by
  unfold faceRecord
  rw [sortedTagList_eq _ (wireVertexID_injective P), triTagList_toFinset]
  have hc := (triEquiv (wirePlan P) t).2.2
  rw [triEquiv_val, Finset.card_map] at hc
  rw [triTagList_toFinset, hc]
  rcases t with ⟨t, ⟨j, b, i⟩ | i⟩
  · cases b <;> rfl
  · rfl

private theorem wireRecords_eq (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    wireRecords P target k = packRecords P target k (faceRecord P ∘ edgeTags (wirePlan P))
      (faceRecord P ∘ triTags (wirePlan P)) := by
  unfold wireRecords
  rw [cachedVertexID_eq]
  dsimp only
  congr 1
  · funext e
    exact (edgeRecord_tagList P e).symm
  · funext t
    exact (triRecord_tagList P t).symm

private def pathBits (P : Patch.Sparse) (target : List Bool) : List Bool :=
  (baseFaces P 1).flatMap fun e => List.replicate ((wirePlan P).weight e)
    (((findRow P e).map fun q => target.getD q.1.val false).getD false)

private def collarEdgeCount (P : Patch.Sparse) : ℕ :=
  ((baseFaces P 2).map fun t => (3 * (wirePlan P).depth + 1) * wirePerimeter (wirePlan P) t).sum

private theorem wireRecords_bits (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    (wireRecords P target k).2.1 = pathBits P target ++ List.replicate (collarEdgeCount P) false := by
  unfold pathBits collarEdgeCount
  simp only [wirePerimeter_eq]
  simp only [wireRecords, packRecords, wireEdgeLabels, List.map_map, Function.comp_def, List.map_append,
    List.map_flatMap, segmentBit, List.map_const', List.length_finRange, wirePositions_eq]
  congr 1
  have h (D m : ℕ) : (collarEdgeLabels D m (List.finRange m)).length = (3 * D + 1) * m := by
    simp [collarEdgeLabels, List.length_flatMap, List.map_const', List.sum_replicate]
    ring
  simp only [← h]
  generalize baseFaces P 2 = ts
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.replicate_add, ih]

private def wireEdges (w : List (List ℕ) × List Bool × ℕ) : List (List ℕ) :=
  w.1.filter fun q => q.length == 2

private theorem baseFaces_sum {M : Type} [AddCommMonoid M] (P : Patch.Sparse) (d : ℕ)
    (f : Face (Patch.K P.ports) d → M) :
    ((baseFaces P d).map f).sum = ∑ x, f x := by
  classical
  have huniv : (baseFaces P d).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (mem_baseFaces P d x)
  rw [← huniv, List.sum_toFinset f (baseFaces_nodup P d)]

private theorem vertexCount_eq (P : Patch.Sparse) : vertexCount P = vertices (wirePlan P) := by
  rw [vertexCount, wireCollarSize_eq, pathsEnd, baseFaces_sum, baseFaces_sum, vertices_eq]
  rfl

private theorem wireVertexID_surjective (P : Patch.Sparse) (i : ℕ) (hi : i < vertexCount P) :
    ∃ a : Tag (wirePlan P), wireVertexID P a = i := by
  let f : Tag (wirePlan P) → Fin (vertexCount P) :=
    fun a => ⟨wireVertexID P a, wireVertexID_lt P a⟩
  have hc : Fintype.card (Tag (wirePlan P)) = Fintype.card (Fin (vertexCount P)) := by
    rw [Fintype.card_congr (numEquiv (wirePlan P)), vertexCount_eq]
  exact ⟨_, congrArg Fin.val (((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun a b h => wireVertexID_injective P (congrArg Fin.val h), hc⟩).2 ⟨i, hi⟩).choose_spec⟩

private theorem mem_wireEdgeLabels (P : Patch.Sparse) (e : EdgeLabel (wirePlan P)) :
    e ∈ wireEdgeLabels P := by
  rcases e with ⟨e, j⟩ | ⟨t, q⟩
  · exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨e, mem_baseFaces P 1 e, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
  · apply List.mem_append_right _
    apply List.mem_flatMap.mpr
    refine ⟨t, mem_baseFaces P 2 t, List.mem_map.mpr ⟨q, ?_, rfl⟩⟩
    cases q <;> simp [collarEdgeLabels, wirePositions_eq]

private theorem mem_wireTriLabels (P : Patch.Sparse) (t : TriLabel (wirePlan P)) :
    t ∈ wireTriLabels P := by
  rcases t with ⟨t, q⟩
  apply List.mem_flatMap.mpr
  refine ⟨t, mem_baseFaces P 2 t, List.mem_map.mpr ⟨q, ?_, rfl⟩⟩
  cases q with
  | cap i => simp [collarTriLabels, wirePositions_eq]
  | band j b i => cases b <;> simp [collarTriLabels, wirePositions_eq]

private theorem wireEdgeLabels_length (P : Patch.Sparse) :
    (wireEdgeLabels P).length = Fintype.card (EdgeLabel (wirePlan P)) := by
  classical
  rw [wireEdgeLabels, List.length_append, List.length_flatMap, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, baseFaces_sum, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_fin, CollarEdge.card]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp [collarEdgeLabels, wirePositions_eq, List.length_flatMap, List.map_const', List.sum_replicate]
  ring

private theorem wireTriLabels_length (P : Patch.Sparse) :
    (wireTriLabels P).length = Fintype.card (TriLabel (wirePlan P)) := by
  classical
  rw [wireTriLabels, List.length_flatMap]
  simp only [List.length_map, baseFaces_sum, Fintype.card_sigma, CollarTri.card]
  apply Finset.sum_congr rfl
  intro t _
  simp [collarTriLabels, wirePositions_eq, List.length_flatMap, List.map_const', List.sum_replicate]
  ring

private theorem nodup_of_complete {A : Type} [Fintype A] [DecidableEq A] (l : List A)
    (hm : ∀ a, a ∈ l) (hc : l.length = Fintype.card A) : l.Nodup := by
  have hu : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (hm x)
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset A))).mp
  change l.toFinset.card = l.length
  rw [hu, Finset.card_univ, hc]

private noncomputable def meshID (P : Patch.Sparse) (i : Fin (vertices (wirePlan P))) : ℕ :=
  wireVertexID P ((numEquiv (wirePlan P)).symm i)

private theorem meshID_injective (P : Patch.Sparse) : Function.Injective (meshID P) :=
  (wireVertexID_injective P).comp (numEquiv (wirePlan P)).symm.injective

private theorem faceRecord_length (P : Patch.Sparse) (u : Finset (Tag (wirePlan P))) :
    (faceRecord P u).length = u.card := by
  rw [faceRecord, sortedImage, Finset.length_sort, Finset.card_image_of_injective _ (wireVertexID_injective P)]

private theorem faceRecord_image (P : Patch.Sparse) (u : Finset (Tag (wirePlan P))) :
    (faceRecord P u).toFinset = (u.map (numEquiv (wirePlan P)).toEmbedding).image (meshID P) := by
  rw [faceRecord, sortedImage, Finset.sort_toFinset, Finset.map_eq_image, Finset.image_image]
  simp [Function.comp_def, meshID]

private theorem faceRecord_injective (P : Patch.Sparse) : Function.Injective (faceRecord P) := by
  intro u v h
  apply Finset.image_injective (wireVertexID_injective P)
  simpa only [faceRecord, sortedImage, Finset.sort_toFinset] using congrArg List.toFinset h

private def edgeRecords (P : Patch.Sparse) : List (List ℕ) :=
  (wireEdgeLabels P).map (faceRecord P ∘ edgeTags (wirePlan P))

private theorem edgeRecords_asLists (P : Patch.Sparse) :
    edgeRecords P =
      (wireEdgeLabels P).map (sortedTagList (cachedVertexID P (vertexLayout P)) ∘ edgeTagList (wirePlan P)) := by
  rw [cachedVertexID_eq]
  unfold edgeRecords
  apply List.map_congr_left
  intro e _
  exact edgeRecord_tagList P e

private def triangleRecords (P : Patch.Sparse) : List (List ℕ) :=
  (wireTriLabels P).map (faceRecord P ∘ triTags (wirePlan P))

private theorem edgeRecords_length_each (P : Patch.Sparse) (q : List ℕ)
    (hq : q ∈ edgeRecords P) : q.length = 2 := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
  rw [Function.comp_apply, faceRecord_length, edgeTags_card]

private theorem triangleRecords_length_each (P : Patch.Sparse) (q : List ℕ)
    (hq : q ∈ triangleRecords P) : q.length = 3 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
  have h := (triEquiv (wirePlan P) t).2.2
  rw [triEquiv_val, Finset.card_map] at h
  rw [Function.comp_apply, faceRecord_length, h]

private theorem wireRecords_faces (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    (wireRecords P target k).1 =
      (List.range (vertexCount P)).map (fun v => [v]) ++ edgeRecords P ++ triangleRecords P := by
  simp [wireRecords_eq, packRecords, edgeRecords, triangleRecords, faceRecord, List.map_map, Function.comp_def]

private theorem wireRecords_edges (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    wireEdges (wireRecords P target k) = edgeRecords P := by
  rw [wireEdges, wireRecords_faces, List.filter_append, List.filter_append]
  rw [List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  · intro q hq
    simp [triangleRecords_length_each P q hq]
  · intro q hq
    simp [edgeRecords_length_each P q hq]
  · intro q hq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
    simp

private theorem allTags_supported (P : Patch.Sparse) (a : Tag (wirePlan P)) : a.Supported := by
  cases a with
  | old v => exact (FiniteComplex.mem_toPre _ _).mp (Patch.singleton_mem P.ports v)
  | path => trivial
  | ring => trivial
  | center => trivial

private theorem emitted_faces (P : Patch.Sparse) (target : List Bool) (k : ℕ) (u : Finset ℕ) :
    (∃ q ∈ (wireRecords P target k).1, q.toFinset = u) ↔
      ∃ v ∈ (mesh (wirePlan P)).faces, v.image (meshID P) = u := by
  let L := wirePlan P
  let V := mesh L
  rw [wireRecords_faces]
  simp only [List.mem_append, List.mem_map, edgeRecords, triangleRecords]
  constructor
  · rintro ⟨q, (⟨i, hi, rfl⟩ | ⟨x, _, rfl⟩) | ⟨t, _, rfl⟩, rfl⟩
    · obtain ⟨a, rfl⟩ := wireVertexID_surjective P i (List.mem_range.mp hi)
      let v := vertexEquiv L ⟨a, allTags_supported P a⟩
      refine ⟨v.1, (FiniteComplex.mem_toPre _ _).mp v.2.1, ?_⟩
      change (vertexEquiv L _).1.image (meshID P) = _
      simp [vertexEquiv_val, meshID, L]
    · refine ⟨(edgeEquiv L x).1, (FiniteComplex.mem_toPre _ _).mp (edgeEquiv L x).2.1, ?_⟩
      rw [edgeEquiv_val, Function.comp_apply, faceRecord_image]
    · refine ⟨(triEquiv L t).1, (FiniteComplex.mem_toPre _ _).mp (triEquiv L t).2.1, ?_⟩
      rw [triEquiv_val, Function.comp_apply, faceRecord_image]
  · rintro ⟨v, hv, rfl⟩
    have hpos := (V.nonempty v hv).card_pos
    have hle := mesh_card_le L v hv
    have hmem := (FiniteComplex.mem_toPre V v).mpr hv
    have hcard : v.card = 1 ∨ v.card = 2 ∨ v.card = 3 := by omega
    rcases hcard with h | h | h
    · obtain ⟨a, ha⟩ := (vertexEquiv L).surjective ⟨v, hmem, h⟩
      have he := congrArg Subtype.val ha
      rw [vertexEquiv_val] at he
      refine ⟨[wireVertexID P a.1], Or.inl (Or.inl ⟨wireVertexID P a.1,
        List.mem_range.mpr (wireVertexID_lt P _), rfl⟩), ?_⟩
      change {(numEquiv L) a.1} = v at he
      rw [← he]
      simp [meshID, L]
    · obtain ⟨e, he⟩ := (edgeEquiv L).surjective ⟨v, hmem, h⟩
      have he' := congrArg Subtype.val he
      rw [edgeEquiv_val] at he'
      exact ⟨_, Or.inl (Or.inr ⟨e, mem_wireEdgeLabels P e, rfl⟩),
        (faceRecord_image P _).trans (congrArg (Finset.image (meshID P)) he')⟩
    · obtain ⟨t, ht⟩ := (triEquiv L).surjective ⟨v, hmem, h⟩
      have ht' := congrArg Subtype.val ht
      rw [triEquiv_val] at ht'
      exact ⟨_, Or.inr ⟨t, mem_wireTriLabels P t, rfl⟩,
        (faceRecord_image P _).trans (congrArg (Finset.image (meshID P)) ht')⟩

private theorem edgeRecords_nodup (P : Patch.Sparse) : (edgeRecords P).Nodup := by
  classical
  apply (nodup_of_complete _ (mem_wireEdgeLabels P) (wireEdgeLabels_length P)).map
    ((faceRecord_injective P).comp ?_)
  intro x y h
  apply (edgeEquiv (wirePlan P)).injective
  exact Subtype.ext (by rw [edgeEquiv_val, edgeEquiv_val, h])

private theorem triangleRecords_nodup (P : Patch.Sparse) : (triangleRecords P).Nodup := by
  classical
  apply (nodup_of_complete _ (mem_wireTriLabels P) (wireTriLabels_length P)).map
    ((faceRecord_injective P).comp ?_)
  intro x y h
  apply (triEquiv (wirePlan P)).injective
  exact Subtype.ext (by rw [triEquiv_val, triEquiv_val, h])

private def sparseSize (P : Patch.Sparse) : ℕ :=
  1 + P.r + P.cols.length + Patch.mass P.ports

private theorem baseFaces_count (P : Patch.Sparse) (d : ℕ) :
    (baseFaces P d).length = Nat.card (Face (Patch.K P.ports) d) := by
  classical
  simpa [Nat.card_eq_fintype_card] using baseFaces_sum P d (fun _ => (1 : ℕ))

private theorem baseScan_bounds (P : Patch.Sparse) :
    (Patch.emit P).length ≤ 35 * sparseSize P ∧
    (baseFaces P 1).length ≤ 18 * sparseSize P ∧
    (baseFaces P 2).length ≤ 13 * sparseSize P := by
  rw [Patch.emit_length, baseFaces_count, baseFaces_count, Patch.card_face_one, Patch.card_face_two]
  unfold sparseSize
  omega

private theorem subdivisionRanges_bound (P : Patch.Sparse) :
    (wirePlan P).depth ≤ 3 * sparseSize P ∧
      (∀ e, (wirePlan P).weight e ≤ 3 * sparseSize P) ∧
      (∀ t, wirePerimeter (wirePlan P) t ≤ 9 * sparseSize P) ∧
      (∀ e : EdgeOf (wirePlan P).base, (baseFaces P 1).idxOf e < (baseFaces P 1).length) ∧
      (∀ t : Face (wirePlan P).base.toPre 2, (baseFaces P 2).idxOf t < (baseFaces P 2).length) := by
  have hd : (wirePlan P).depth ≤ 3 * sparseSize P := by
    change 3 * P.r + 1 ≤ 3 * sparseSize P
    unfold sparseSize
    omega
  have hw (e : EdgeOf (wirePlan P).base) : (wirePlan P).weight e ≤ (wirePlan P).depth := by
    change (if (findRow P e).isSome then 1 else 3 * P.r + 1) ≤ 3 * P.r + 1
    split <;> omega
  refine ⟨hd, fun e => (hw e).trans hd, ?_,
    fun e => List.idxOf_lt_length_of_mem (mem_baseFaces P 1 e),
    fun t => List.idxOf_lt_length_of_mem (mem_baseFaces P 2 t)⟩
  intro t
  have h₀ := hw (side (wirePlan P) t 0)
  have h₁ := hw (side (wirePlan P) t 1)
  have h₂ := hw (side (wirePlan P) t 2)
  rw [wirePerimeter_eq]
  unfold perimeter
  omega

/-! ### Wire formats and correctness -/

open scoped Matrix

/-- A finite system of binary equations, its target vector, and a residual threshold. -/
abbrev EquationWire := ℕ × List (List ℕ) × List Bool × ℕ

/-- A list encoded finite simplicial complex, an edge cycle, and a support threshold. -/
abbrev CycleWire := List (List ℕ) × List Bool × ℕ

private def equationValidBits (s : EquationWire) : Bool :=
  (s.2.2.1.length == s.1) &&
    (s.2.1.all fun col => col.all fun row => row < s.1)

/-- An equation wire has one target bit per row and every occurrence names a row in range. -/
def equationValid (s : EquationWire) : Prop := equationValidBits s = true

/-- Validity in terms of the wire: as many target bits as rows, and every listed row in range. -/
theorem equationValid_iff (s : EquationWire) :
    equationValid s ↔ s.2.2.1.length = s.1 ∧ ∀ col ∈ s.2.1, ∀ row ∈ col, row < s.1 := by
  simp [equationValid, equationValidBits]

/-- Validity of an equation wire is decided by the Boolean check. -/
instance decidableEquationValid : DecidablePred equationValid := fun s =>
  inferInstanceAs (Decidable (equationValidBits s = true))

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

/-- Decoding preserves each serialized column as a list of its row values. -/
theorem decodePorts_row_values (s : EquationWire) (hs : equationValid s)
    (j : Fin s.2.1.length) :
    ((decodePorts s hs).rows j).map Fin.val = s.2.1.get j := by
  simp [decodePorts, sparseColumns, List.map_map]
  rfl

/-- An entry of the decoded matrix counts the occurrences of the row in the wire column. -/
theorem mat_decodePorts_apply (s : EquationWire) (hs : equationValid s) (i : Fin s.1)
    (j : Fin s.2.1.length) :
    Patch.mat (decodePorts s hs) i j = ((s.2.1.get j).count i.val : ZMod 2) := by
  rw [Patch.mat_apply, ← decodePorts_row_values s hs j,
    List.count_map_of_injective _ _ Fin.val_injective]

/-- Decode the target bits as a binary vector, with `false` represented by zero. -/
def decodeTarget (s : EquationWire) (_hs : equationValid s) :
    Fin s.1 → ZMod 2 := fun i => if s.2.2.1.getD i.val false then 1 else 0

/-- A decoded target bit is the wire bit of its row. -/
theorem decodeTarget_apply (s : EquationWire) (hs : equationValid s) (i : Fin s.1) :
    decodeTarget s hs i = if s.2.2.1.getD i.val false then 1 else 0 :=
  rfl

/-- A valid source belongs to `equationYes` when some binary assignment leaves residual weight
at most the stated bound for its decoded equation system. -/
def equationYes : Set EquationWire :=
  {s | ∃ hs : equationValid s,
    residualLE (decodePorts s hs) (decodeTarget s hs) s.2.2.2}

/-- Membership in `equationYes` is validity together with the decoded residual bound. -/
theorem mem_equationYes_iff (s : EquationWire) :
    s ∈ equationYes ↔ ∃ hs : equationValid s,
      residualLE (decodePorts s hs) (decodeTarget s hs) s.2.2.2 :=
  Iff.rfl

/-- Serialize the subdivision of a valid binary equation system to its explicit simplex stream.
Invalid dimensions or row indices produce the empty-face sentinel. -/
def emitUnit (s : EquationWire) : CycleWire :=
  haveI : Decidable (equationValid s) := inferInstanceAs (Decidable (equationValidBits s = true))
  if hs : equationValid s then
    wireRecords ⟨s.1, sparseColumns s hs⟩ s.2.2.1 s.2.2.2
  else ([[]], [], 0)

/-- An invalid equation wire emits the empty-face sentinel. -/
theorem emitUnit_of_not_valid (s : EquationWire) (hs : ¬ equationValid s) :
    emitUnit s = ([[]], [], 0) :=
  dite_eq_right hs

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

private def wireSelectedDegreeBits (w : CycleWire) (bits : List Bool) (v : ℕ) : ℕ :=
  ∑ i : Fin (wireEdges w).length,
    if bits.getD i.val false && v ∈ (wireEdges w).get i then 1 else 0

private def wireSelectedDegree (w : CycleWire) (v : ℕ) : ℕ :=
  wireSelectedDegreeBits w w.2.1 v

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

private def wireChainBits (w : CycleWire) (bits : List Bool) (hw : wireSyntax w) :
    Chain1 (wireComplex w hw) := fun e =>
  bitValue (bits.getD ((wireEdges w).idxOf (e.1.image Fin.val).sort) false)

private def wireChain (w : CycleWire) (hw : wireSyntax w) :
    Chain1 (wireComplex w hw) :=
  wireChainBits w w.2.1 hw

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

private def wireTriangles (w : CycleWire) : List (List ℕ) :=
  w.1.filter fun q => q.length == 3

private def wireTriangleAt (w : CycleWire) (hw : wireSyntax w)
    (i : Fin (wireTriangles w).length) : Face (wireComplex w hw).toPre 2 := by
  let q := (wireTriangles w).get i
  have hq' : q ∈ wireTriangles w := List.get_mem _ _
  have hq : q ∈ w.1 := List.mem_of_mem_filter hq'
  have hlen : q.length = 3 := of_decide_eq_true (List.mem_filter.mp hq').2
  refine ⟨wireFace w q hq, (FiniteComplex.mem_toPre _ _).mpr
    ((mem_wireFaceSet _ _).mpr ⟨q, hq, (wireFace_image w q hq).symm⟩), ?_⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, wireFace_image,
    List.toFinset_card_of_nodup (hw.1 q hq).2.nodup]
  exact hlen

private theorem wireTriangleAt_sort (w : CycleWire) (hw : wireSyntax w)
    (i : Fin (wireTriangles w).length) :
    ((wireTriangleAt w hw i).1.image Fin.val).sort = (wireTriangles w).get i := by
  apply sortedRecord_eq (Finset.sortedLT_sort _).pairwise
    (hw.1 _ (List.mem_of_mem_filter (List.get_mem _ _))).2
  rw [Finset.sort_toFinset]
  exact wireFace_image w _ (List.mem_of_mem_filter (List.get_mem _ _))

private noncomputable def wireTriangleEquiv (w : CycleWire) (hw : wireSyntax w) :
    Fin (wireTriangles w).length ≃ Face (wireComplex w hw).toPre 2 := by
  apply Equiv.ofBijective (wireTriangleAt w hw)
  have hn : (wireTriangles w).Nodup := hw.2.1.filter _
  constructor
  · intro i j h
    have he := congrArg (fun t : Face (wireComplex w hw).toPre 2 => (t.1.image Fin.val).sort) h
    rw [wireTriangleAt_sort, wireTriangleAt_sort] at he
    apply Fin.ext
    simpa only [List.get_eq_getElem, hn.idxOf_getElem] using
      congrArg (wireTriangles w).idxOf he
  · intro t
    obtain ⟨q, hq, he⟩ := (mem_wireFaceSet _ _).mp
      ((FiniteComplex.mem_toPre _ _).mp t.2.1)
    have hlen : q.length = 3 := by
      rw [← List.toFinset_card_of_nodup (hw.1 q hq).2.nodup, he,
        Finset.card_image_of_injective _ Fin.val_injective, t.2.2]
    have hq' : q ∈ wireTriangles w :=
      List.mem_filter.mpr ⟨hq, beq_iff_eq.mpr hlen⟩
    refine ⟨⟨(wireTriangles w).idxOf q, List.idxOf_lt_length_of_mem hq'⟩, ?_⟩
    apply Subtype.ext
    apply Finset.image_injective Fin.val_injective
    have hs := congrArg List.toFinset (wireTriangleAt_sort w hw
      ⟨(wireTriangles w).idxOf q, List.idxOf_lt_length_of_mem hq'⟩)
    rw [Finset.sort_toFinset] at hs
    rw [hs]
    simpa only [List.get_eq_getElem, List.getElem_idxOf] using he

private theorem wireChainBits_at (w : CycleWire) (bits : List Bool) (hw : wireSyntax w)
    (i : Fin (wireEdges w).length) :
    wireChainBits w bits hw (wireEdgeEquiv w hw i) = bitValue (bits.getD i.val false) := by
  have hn : (wireEdges w).Nodup := hw.2.1.filter _
  change bitValue (bits.getD ((wireEdges w).idxOf
    ((wireEdgeAt w hw i).1.image Fin.val).sort) false) = _
  simp only [wireEdgeAt_sort, List.get_eq_getElem, hn.idxOf_getElem]

private theorem wireChain_at (w : CycleWire) (hw : wireSyntax w)
    (i : Fin (wireEdges w).length) :
    wireChain w hw (wireEdgeEquiv w hw i) = bitValue (w.2.1.getD i.val false) := by
  exact wireChainBits_at w w.2.1 hw i

private theorem wireBoundaryBits (w : CycleWire) (hw : wireSyntax w) (bits : List Bool)
    (v : Face (wireComplex w hw).toPre 0) {x : Fin (wireSize w.1)}
    (hx : v.1 = {x}) :
    (coordinateBoundaryToCycles (wireComplex w hw).toPre F 0
      (wireChainBits w bits hw) : Face (wireComplex w hw).toPre 0 → F) v =
        (wireSelectedDegreeBits w bits x.val : F) := by
  classical
  rw [boundary_apply_binary, ← (wireEdgeEquiv w hw).sum_comp]
  unfold wireSelectedDegreeBits
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hmem : x ∈ (wireEdgeEquiv w hw i).1 ↔ x.val ∈ (wireEdges w).get i := by
    rw [← wireEdgeAt_sort w hw i, Finset.mem_sort]
    change x ∈ (wireEdgeAt w hw i).1 ↔ x.val ∈ ((wireEdgeAt w hw i).1.image Fin.val)
    simp only [Finset.mem_image]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨u, hu, he⟩ => Fin.val_injective he ▸ hu⟩
  simp only [hx, Finset.singleton_subset_iff, wireChainBits_at, hmem]
  cases hb : bits.getD i.val false <;>
    by_cases hi : x.val ∈ (wireEdges w).get i <;> simp [bitValue, *]

private theorem wireCycleBits_iff (w : CycleWire) (hw : wireSyntax w) (bits : List Bool) :
    wireChainBits w bits hw ∈ coordinateCycles (wireComplex w hw).toPre F 1 ↔
      ∀ v ∈ w.1.flatten, wireSelectedDegreeBits w bits v % 2 = 0 := by
  classical
  rw [coordinateCycles_succ (wireComplex w hw).toPre F 0, LinearMap.mem_ker]
  change (coordinateBoundaryToCycles (wireComplex w hw).toPre F 0
    (wireChainBits w bits hw) : Face (wireComplex w hw).toPre 0 → F) = 0 ↔ _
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
    rw [wireBoundaryBits w hw bits u (x := x) rfl] at hzero
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  · intro h
    funext u
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp u.2.2
    obtain ⟨q, hq, he⟩ := (mem_wireFaceSet _ _).mp ((FiniteComplex.mem_toPre _ _).mp u.2.1)
    have hmem : x.val ∈ q := by rw [← List.mem_toFinset, he, hx]; simp
    have hmod := h x.val (List.mem_flatten.mpr ⟨q, hq, hmem⟩)
    rw [wireBoundaryBits w hw bits u hx]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hmod)

private theorem wireCycle_iff (w : CycleWire) (hw : wireSyntax w) :
    wireChain w hw ∈ coordinateCycles (wireComplex w hw).toPre F 1 ↔
      ∀ v ∈ w.1.flatten, wireSelectedDegree w v % 2 = 0 :=
  wireCycleBits_iff w hw w.2.1

private theorem wireSelectedDegreeBits_eq (x y : CycleWire) (v : ℕ)
    (hfaces : x.1 = y.1) :
    wireSelectedDegreeBits x y.2.1 v = wireSelectedDegree y v := by
  cases x with
  | mk xfaces xtail =>
    rcases xtail with ⟨xbits, xthreshold⟩
    cases y with
    | mk yfaces ytail =>
      rcases ytail with ⟨ybits, ythreshold⟩
      change xfaces = yfaces at hfaces
      cases hfaces
      rfl

private theorem wireSelectedDegreeBits_valid (x y : CycleWire) (hy : cycleValid y)
    (hfaces : x.1 = y.1) :
    ∀ v ∈ x.1.flatten, wireSelectedDegreeBits x y.2.1 v % 2 = 0 := by
  intro v hv
  have hv' : v ∈ y.1.flatten := hfaces ▸ hv
  rw [wireSelectedDegreeBits_eq x y v hfaces]
  exact hy.2 v hv'

private theorem bitList_count_true_eq_fin_sum (bits : List Bool) :
    bits.count true =
      ∑ i : Fin bits.length, if bits.getD i.val false then 1 else 0 := by
  induction bits with
  | nil => simp
  | cons b bits ih =>
    calc
      (b :: bits).count true = (if b then 1 else 0) + bits.count true := by
        rw [List.count_cons]
        cases b with
        | false => simp
        | true => simp [Nat.add_comm]
      _ = (if b then 1 else 0) +
          ∑ i : Fin bits.length, if bits.getD i.val false then 1 else 0 := by rw [ih]
      _ = ∑ i : Fin (b :: bits).length, if (b :: bits).getD i.val false then 1 else 0 := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp

private theorem bitList_count_true_eq_fin_sum_of_length (bits : List Bool) (n : ℕ)
    (hlen : bits.length = n) :
    bits.count true =
      ∑ i : Fin n, if bits.getD i.val false then 1 else 0 := by
  cases hlen
  exact bitList_count_true_eq_fin_sum bits

private theorem cycleValid_retarget (w : CycleWire) (t : ℕ) :
    cycleValid (w.1, w.2.1, t) ↔ cycleValid w := by
  cases w with
  | mk faces tail =>
    rcases tail with ⟨bits, threshold⟩
    rfl

private theorem wireChainBits_cost_eq_count (w : CycleWire) (bits : List Bool)
    (hw : wireSyntax w) (hlen : bits.length = (wireEdges w).length) :
    cost (wireComplex w hw) (fun _ => 1) (wireChainBits w bits hw) = bits.count true := by
  classical
  rw [cost_one, Finset.card_filter]
  rw [← (wireEdgeEquiv w hw).sum_comp]
  have hcount := bitList_count_true_eq_fin_sum_of_length bits (wireEdges w).length hlen
  simpa only [wireChainBits_at] using (by simpa [bitValue] using hcount.symm)

private def castCycle {n : ℕ} {C D : FiniteComplex n} (h : C = D)
    (z : Cycle1 C) : Cycle1 D := h ▸ z

private theorem castCycle_boundary_iff {n : ℕ} {C D : FiniteComplex n} (h : C = D)
    (z y : Cycle1 C) :
    castCycle h z - castCycle h y ∈ coordinateBoundaries D.toPre F 1 ↔
      z - y ∈ coordinateBoundaries C.toPre F 1 := by
  cases h
  rfl

private theorem castCycle_cost {n : ℕ} {C D : FiniteComplex n} (h : C = D)
    (z : Cycle1 C) :
    cost D (fun _ => 1) (castCycle h z).val = cost C (fun _ => 1) z.val := by
  cases h
  rfl

private def decodedCycle (w : CycleWire) (hw : cycleValid w) :
    Cycle1 (wireComplex w hw.1) :=
  ⟨wireChain w hw.1, (wireCycle_iff w hw.1).mpr hw.2⟩

private def decodedCycleBits (w : CycleWire) (bits : List Bool) (hw : wireSyntax w)
    (hparity : ∀ v ∈ w.1.flatten, wireSelectedDegreeBits w bits v % 2 = 0) :
    Cycle1 (wireComplex w hw) :=
  ⟨wireChainBits w bits hw, (wireCycleBits_iff w hw bits).mpr hparity⟩

/-- A valid cycle wire belongs to `cycleYes` when its unit-weight homology class has a
representative with support at most its stored threshold. -/
def cycleYes : Set CycleWire :=
  {w | ∃ hw : cycleValid w,
    attainable (wireComplex w hw.1) (fun _ => 1)
      (decodedCycle w hw) w.2.2}

/-- Two valid cycle wires are homologous when their face lists agree and their decoded
selected-edge cycles differ by a boundary in the shared decoded complex. -/
def cycleHomologous (x y : CycleWire) : Prop :=
  ∃ hx : cycleValid x, ∃ hy : cycleValid y, ∃ hfaces : x.1 = y.1,
    decodedCycle x hx -
        decodedCycleBits x y.2.1 hx.1 (wireSelectedDegreeBits_valid x y hy hfaces) ∈
      coordinateBoundaries (wireComplex x hx.1).toPre F 1

/-- A Boolean list with one bit per triangle record in face-list order certifies homology of
valid wires with the same ordered face list when the mod-two sum of its bits on triangles
containing each edge equals the difference of the two edge bits. -/
theorem cycleHomologous_of_triangleFilling (x y : CycleWire)
    (hx : cycleValid x) (hy : cycleValid y) (hfaces : x.1 = y.1)
    (filling : List Bool)
    (hfilling_length : filling.length =
      (x.1.filter (fun q : List ℕ => q.length == 3)).length)
    (hparity : ∀ i : Fin ((x.1.filter (fun q : List ℕ => q.length == 2)).length),
      (if x.2.1.getD i.val false then (1 : F) else 0) -
          (if y.2.1.getD i.val false then (1 : F) else 0) =
        ∑ j : Fin ((x.1.filter (fun q : List ℕ => q.length == 3)).length),
          if ((x.1.filter (fun q : List ℕ => q.length == 2)).get i).toFinset ⊆
              ((x.1.filter (fun q : List ℕ => q.length == 3)).get j).toFinset then
            if filling.get (j.cast hfilling_length.symm) then (1 : F) else 0 else 0) :
    cycleHomologous x y := by
  classical
  rcases hx with ⟨hxSyntax, hxCycle⟩
  let hx' : cycleValid x := ⟨hxSyntax, hxCycle⟩
  refine ⟨hx', hy, hfaces, ?_⟩
  let edgeRows := x.1.filter fun q : List ℕ => q.length == 2
  let triangleRows := x.1.filter fun q : List ℕ => q.length == 3
  have hedgeRows : wireEdges x = edgeRows := rfl
  have htriangleRows : wireTriangles x = triangleRows := rfl
  let edgeIndexCast : Fin edgeRows.length ≃ Fin (wireEdges x).length :=
    finCongr (congrArg List.length hedgeRows).symm
  let triangleIndexCast : Fin triangleRows.length ≃ Fin (wireTriangles x).length :=
    finCongr (congrArg List.length htriangleRows).symm
  let edges : Fin edgeRows.length ≃ EdgeOf (wireComplex x hxSyntax) :=
    edgeIndexCast.trans (wireEdgeEquiv x hxSyntax)
  let triangles : Fin triangleRows.length ≃ Face (wireComplex x hxSyntax).toPre 2 :=
    triangleIndexCast.trans (wireTriangleEquiv x hxSyntax)
  let fillingChain : Face (wireComplex x hxSyntax).toPre 2 → F :=
    fun t => if filling.get ((triangles.symm t).cast hfilling_length.symm) then 1 else 0
  have hEdgeMap (i : Fin edgeRows.length) :
      edges i = wireEdgeAt x hxSyntax (edgeIndexCast i) := by
    rfl
  have hTriangleMap (j : Fin triangleRows.length) :
      triangles j = wireTriangleAt x hxSyntax (triangleIndexCast j) := by
    rfl
  have hEdgeImage (i : Fin edgeRows.length) :
      (edges i).1.image Fin.val = (edgeRows.get i).toFinset := by
    have hs := congrArg List.toFinset (wireEdgeAt_sort x hxSyntax (edgeIndexCast i))
    rw [Finset.sort_toFinset] at hs
    have hi : (edgeIndexCast i).val = i.val := by simp [edgeIndexCast]
    rw [hEdgeMap]
    simpa only [List.get_eq_getElem, hi, hedgeRows] using hs
  have hTriangleImage (j : Fin triangleRows.length) :
      (triangles j).1.image Fin.val = (triangleRows.get j).toFinset := by
    have hs := congrArg List.toFinset (wireTriangleAt_sort x hxSyntax (triangleIndexCast j))
    rw [Finset.sort_toFinset] at hs
    have hj : (triangleIndexCast j).val = j.val := by simp [triangleIndexCast]
    rw [hTriangleMap]
    simpa only [List.get_eq_getElem, hj, htriangleRows] using hs
  have hsubset (i : Fin edgeRows.length) (j : Fin triangleRows.length) :
      (edges i).1 ⊆ (triangles j).1 ↔
        (edgeRows.get i).toFinset ⊆ (triangleRows.get j).toFinset := by
    rw [← hEdgeImage, ← hTriangleImage, Finset.image_subset_image_iff Fin.val_injective]
  have hboundary :
      (coordinateBoundaryToCycles (wireComplex x hxSyntax).toPre F 1 fillingChain).val =
        wireChain x hxSyntax - wireChainBits x y.2.1 hxSyntax := by
    funext e
    obtain ⟨i, rfl⟩ := edges.surjective e
    calc
      (coordinateBoundaryToCycles (wireComplex x hxSyntax).toPre F 1 fillingChain).val (edges i) =
        ∑ j : Fin triangleRows.length,
          if (edges i).1 ⊆ (triangles j).1 then
            if filling.get (j.cast hfilling_length.symm) then (1 : F) else 0 else 0 := by
        rw [boundary_apply_binary, ← triangles.sum_comp]
        simp only [fillingChain, Equiv.symm_apply_apply]
      _ = ∑ j : Fin triangleRows.length,
          if (edgeRows.get i).toFinset ⊆ (triangleRows.get j).toFinset then
            if filling.get (j.cast hfilling_length.symm) then (1 : F) else 0 else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : (edgeRows.get i).toFinset ⊆ (triangleRows.get j).toFinset
        · have h' := (hsubset i j).mpr h
          simp only [ite_eq_left h', ite_eq_left h]
        · have h' : ¬ (edges i).1 ⊆ (triangles j).1 := fun h' =>
            h ((hsubset i j).mp h')
          simp only [ite_eq_right h', ite_eq_right h]
      _ = (if x.2.1.getD i.val false then (1 : F) else 0) -
          (if y.2.1.getD i.val false then (1 : F) else 0) := by
        simpa [edgeRows, triangleRows] using (hparity i).symm
      _ = (wireChain x hxSyntax - wireChainBits x y.2.1 hxSyntax) (edges i) := by
        have heq : edges i = wireEdgeEquiv x hxSyntax (edgeIndexCast i) := by rfl
        rw [heq, Pi.sub_apply, wireChain_at, wireChainBits_at]
        have hi : (edgeIndexCast i).val = i.val := by
          simp [edgeIndexCast]
        simp [bitValue, hi]
  apply (mem_coordinateBoundaries_iff (wireComplex x hxSyntax).toPre F 1 _).mpr
  refine ⟨fillingChain, ?_⟩
  have hboundary' := hboundary
  rw [coordinateBoundaryToCycles_coe] at hboundary'
  simpa [decodedCycle, decodedCycleBits, hx'] using hboundary'

/-- Every valid cycle wire is homologous to itself. -/
theorem cycleHomologous_refl (x : CycleWire) (hx : cycleValid x) :
    cycleHomologous x x := by
  refine ⟨hx, hx, rfl, ?_⟩
  have hcycle : decodedCycle x hx = decodedCycleBits x x.2.1 hx.1
      (wireSelectedDegreeBits_valid x x hx rfl) := by
    apply Subtype.ext
    rfl
  rw [hcycle, sub_self]
  exact (coordinateBoundaries (wireComplex x hx.1).toPre F 1).zero_mem

/-- A homologous output cycle makes its true-bit support a feasible threshold for the input. -/
theorem cycleHomologous_support_feasible (x y : CycleWire)
    (hxy : cycleHomologous x y) :
    (x.1, x.2.1, y.2.1.count true) ∈ cycleYes := by
  rcases hxy with ⟨hx, hy, hfaces, hboundary⟩
  let z : CycleWire := (x.1, x.2.1, y.2.1.count true)
  have hz : cycleValid z := (cycleValid_retarget x (y.2.1.count true)).mpr hx
  let hparity := wireSelectedDegreeBits_valid x y hy hfaces
  let witness := decodedCycleBits x y.2.1 hx.1 hparity
  have hlen : y.2.1.length = (wireEdges x).length := by
    have hylen := hy.1.2.2.2
    simpa [wireEdges, hfaces] using hylen
  have hcost := wireChainBits_cost_eq_count x y.2.1 hx.1 hlen
  have hcomplex : wireComplex x hx.1 = wireComplex z hz.1 := by
    rfl
  let witnessZ := castCycle hcomplex witness
  let inputZ := castCycle hcomplex (decodedCycle x hx)
  have hcycle : decodedCycle z hz = inputZ := by
    apply Subtype.ext
    rfl
  refine ⟨hz, ?_⟩
  refine ⟨witnessZ, ?_, ?_⟩
  · have hboundaryCast := (castCycle_boundary_iff hcomplex (decodedCycle x hx) witness).mpr
      hboundary
    have hneg := (coordinateBoundaries (wireComplex z hz.1).toPre F 1).neg_mem hboundaryCast
    have hdiff : witnessZ - decodedCycle z hz = -(inputZ - witnessZ) := by
      rw [hcycle]
      abel
    rw [hdiff]
    exact hneg
  · have hcostZ := castCycle_cost hcomplex witness
    have hcostFinal :
        cost (wireComplex z hz.1) (fun _ => 1) witnessZ.val = y.2.1.count true :=
      hcostZ.trans hcost
    simpa [z] using hcostFinal.le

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
  unfold wireChain wireChainBits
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

/-- For a valid equation wire, the emitted complex carries the subdivided reference cycle and
triples the stored threshold. At any replacement threshold, unit-weight attainability agrees with
that of the subdivided reference class. -/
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
