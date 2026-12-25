import TDA.Simplicial.Localization.Transfer
import TDA.Simplicial.Patch.Emit

set_option autoImplicit false

/-!
The stream numbers old vertices first, then path interiors in base-edge encounter order,
then each triangle's rings and centre in base-triangle encounter order. Edge records carry
their coefficients before the face and bit lists are projected.
-/

open scoped BigOperators

namespace TDA.Simplicial.Localization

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

end TDA.Simplicial.Localization
