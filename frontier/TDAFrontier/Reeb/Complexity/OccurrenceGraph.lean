import TDA.Reeb.Complexity.Leaves
import TDA.Reeb.Complexity.LeafEnumeration
import TDAFrontier.Reeb.Complexity.Encoding
import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism

/-! # Occurrence graphs of raw diagrams

`emitGraph (x, side)` writes the uncolored occurrence graph `plain` of one diagram of an encoded
pair, on the vertices `0, …, k - 1` numbered in the order of `nodes`. `side` is `false` for the
first diagram and `true` for the second. An invalid pair gives the empty graph.

The emitter scans flat records of the raw code. A token record holds the arc tag, the level or
gap, the position in its block, and the two endpoint positions of an arc (`0, 0` for a vertex).
A node record adds the leaf tag and the leaf position. -/

set_option autoImplicit false

open Cslib.Complexity Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

private abbrev RawToken := Bool × (ℕ × (ℕ × (ℕ × ℕ)))

private abbrev RawNode := RawToken × (Bool × ℕ)

private abbrev encRawToken : RawToken ↪ List Bool :=
  encProd encBool (encProd encUnary (encProd encUnary (encProd encNat encNat)))

private abbrev encRawNode : RawNode ↪ List Bool :=
  encProd encRawToken (encProd encBool encUnary)

private def rawTokens (d : DiagramCode) : List RawToken :=
  (d.1.zipIdx.flatMap fun p => (List.range p.1.length).map fun v => (false, p.2, v, 0, 0)) ++
    d.2.zipIdx.flatMap fun p => p.1.zipIdx.map fun a => (true, p.2, a.2, a.1.1, a.1.2)

private def rawColor (t : RawToken) : ℕ :=
  if t.1 then t.2.1 + t.2.1 + 1 else t.2.1 + t.2.1

private def rawNodes (d : DiagramCode) : List RawNode :=
  ((rawTokens d).map fun t => (t, false, 0)) ++
    (rawTokens d).flatMap fun t => (List.range (rawColor t + 2)).map fun j => (t, true, j)

private def rawEndpoint (v a : RawToken) : Bool :=
  (decide (v.2.1 = a.2.1) && decide (v.2.2.1 = a.2.2.2.1)) ||
    (decide (v.2.1 = a.2.1 + 1) && decide (v.2.2.1 = a.2.2.2.2))

private def rawIncident (s t : RawToken) : Bool :=
  (!s.1 && t.1 && rawEndpoint s t) || (s.1 && !t.1 && rawEndpoint t s)

private def rawPlain (a b : RawNode) : Bool :=
  (!a.2.1 && !b.2.1 && rawIncident a.1 b.1) || ((a.2.1 ^^ b.2.1) && decide (a.1 = b.1))

private def sideNodes (p : IsoCode × Bool) : List RawNode :=
  if validPair p.1 then rawNodes (if p.2 then p.1.2.2 else p.1.2.1) else []

/-- The vertex numbers `0, …, k - 1` of the `k` nodes of the selected diagram, or `[]` for an
invalid pair. -/
def emitNodes (p : IsoCode × Bool) : List ℕ := List.range (sideNodes p).length

/-- Adjacency of two node positions of the selected diagram. It is `false` for an invalid pair
and for a position that is out of range. -/
def nodeAdj (q : IsoCode × (Bool × (ℕ × ℕ))) : Bool :=
  (decide (q.2.2.1 < (sideNodes (q.1, q.2.1)).length) &&
    decide (q.2.2.2 < (sideNodes (q.1, q.2.1)).length)) &&
      rawPlain ((sideNodes (q.1, q.2.1)).getD q.2.2.1 default)
        ((sideNodes (q.1, q.2.1)).getD q.2.2.2 default)

/-- The occurrence graph of the selected diagram: the vertices are `emitNodes`, and the edges are
the pairs `i < j` accepted by `nodeAdj`, in lexicographic order. -/
def emitGraph (p : IsoCode × Bool) : Graph where
  vertices := emitNodes p
  edges := ((emitNodes p).flatMap fun i => (emitNodes p).map fun j => (i, j)).filter
    fun e => decide (e.1 < e.2) && nodeAdj (p.1, (p.2, e))

/-! ## Agreement with the enumerated nodes -/

section Agreement

variable {n : ℕ}

private def tokenCode (L : Layers n) : Token L → RawToken
  | .inl ⟨i, v⟩ => (false, i.val, v.val, 0, 0)
  | .inr ⟨e, a⟩ => (true, e.val, a.val, (L.left e a).val, (L.right e a).val)

private def nodeCode (L : Layers n) : Node L → RawNode
  | .inl t => (tokenCode L t, false, 0)
  | .inr ⟨t, j⟩ => (tokenCode L t, true, j.val)

private theorem zipIdx_ofFn {α : Type} {k : ℕ} (f : Fin k → α) :
    (List.ofFn f).zipIdx = (List.finRange k).map fun i => (f i, i.val) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem map_range_eq {α : Type} (k : ℕ) (f : ℕ → α) :
    (List.range k).map f = (List.finRange k).map fun i => f i.val := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

private theorem rawTokens_write (L : Layers n) :
    rawTokens (WireDiagram.write L) = (tokens L).map (tokenCode L) := by
  simp only [rawTokens, WireDiagram.write, zipIdx_ofFn, tokens, List.sigma, List.map_append,
    List.flatMap_map, List.map_flatMap, List.map_map, List.length_replicate]
  simp only [map_range_eq]
  rfl

private theorem rawColor_tokenCode (L : Layers n) (t : Token L) :
    rawColor (tokenCode L t) = color L t := by
  rcases t with ⟨i, v⟩ | ⟨e, a⟩ <;> simp [rawColor, tokenCode, color] <;> omega

private theorem rawNodes_write (L : Layers n) :
    rawNodes (WireDiagram.write L) = (nodes L).map (nodeCode L) := by
  simp only [rawNodes, rawTokens_write, nodes, List.sigma, List.map_append, List.flatMap_map,
    List.map_flatMap, List.map_map, rawColor_tokenCode]
  simp only [map_range_eq]
  rfl

private theorem sigma_fin_eq_iff {m : ℕ} {f : Fin m → ℕ} {i j : Fin m} {a : Fin (f i)}
    {b : Fin (f j)} :
    (⟨i, a⟩ : Σ i, Fin (f i)) = ⟨j, b⟩ ↔ i.val = j.val ∧ a.val = b.val := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨hi, ha⟩
    obtain rfl := Fin.ext hi
    obtain rfl := Fin.ext ha
    rfl

private theorem tokenCode_injective (L : Layers n) : Function.Injective (tokenCode L) := by
  rintro (⟨i, v⟩ | ⟨e, a⟩) (⟨j, w⟩ | ⟨e', b⟩) h
  · simp only [tokenCode, Prod.mk.injEq] at h
    exact congrArg Sum.inl (sigma_fin_eq_iff.mpr ⟨h.2.1, h.2.2.1⟩)
  · simp [tokenCode] at h
  · simp [tokenCode] at h
  · simp only [tokenCode, Prod.mk.injEq] at h
    exact congrArg Sum.inr (sigma_fin_eq_iff.mpr ⟨h.2.1, h.2.2.1⟩)

private theorem rawEndpoint_tokenCode (L : Layers n) (v : Σ i : Fin (n + 1), Fin (L.verts i))
    (e : Fin n) (a : Fin (L.arcs e)) :
    rawEndpoint (tokenCode L (.inl v)) (tokenCode L (.inr ⟨e, a⟩)) =
      incident L (.inl v) (.inr ⟨e, a⟩) := by
  have key (m : ℕ) (j : Fin (n + 1)) (w : Fin (L.verts j)) (hm : m = j.val) :
      (decide (v.1.val = m) && decide (v.2.val = w.val)) = decide (v = ⟨j, w⟩) := by
    rw [hm, ← Bool.decide_and]
    exact decide_eq_decide.mpr sigma_fin_eq_iff.symm
  exact congrArg₂ or (key e.val e.castSucc (L.left e a) rfl)
    (key (e.val + 1) e.succ (L.right e a) rfl)

private theorem rawIncident_tokenCode (L : Layers n) (s t : Token L) :
    rawIncident (tokenCode L s) (tokenCode L t) = incident L s t := by
  rcases s with v | ⟨e, a⟩ <;> rcases t with w | ⟨e', b⟩
  · rfl
  · simpa [rawIncident, tokenCode] using rawEndpoint_tokenCode L v e' b
  · rw [incident_symm]
    simpa [rawIncident, tokenCode] using rawEndpoint_tokenCode L w e a
  · rfl

private theorem rawPlain_nodeCode (L : Layers n) (x y : Node L) :
    rawPlain (nodeCode L x) (nodeCode L y) = plain L x y := by
  rcases x with s | ⟨s, i⟩ <;> rcases y with t | ⟨t, j⟩ <;>
    simp [rawPlain, nodeCode, plain, rawIncident_tokenCode, (tokenCode_injective L).eq_iff,
      eq_comm]

private theorem sideNodes_eq {x : IsoCode} {g : Grid n} {L N : Layers n}
    (h : readPair x = some ⟨n, g, L, N⟩) (side : Bool) :
    sideNodes (x, side) =
      (nodes (if side then N else L)).map (nodeCode (if side then N else L)) := by
  have hv : validPair x = true := by simp [validPair_eq_readPair_isSome, h]
  obtain ⟨hL, hN⟩ := readPair_layer_reads h
  rw [← rawNodes_write]
  cases side
  · simp [sideNodes, hv, WireDiagram.write_of_read hL]
  · simp [sideNodes, hv, WireDiagram.write_of_read hN]

private theorem mem_emitGraph_edges {p : IsoCode × Bool} {i j : ℕ} :
    (i, j) ∈ (emitGraph p).edges ↔ i < j ∧ nodeAdj (p.1, (p.2, (i, j))) = true := by
  simp only [emitGraph, emitNodes, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    have hr := h.2
    simp only [nodeAdj, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact ⟨⟨i, hr.1.1, j, hr.1.2, rfl⟩, h⟩

private theorem eraseDups_of_nodup {l : List ℕ} (h : l.Nodup) : l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at h
    have hfilter : l.filter (fun b => !b == a) = l :=
      List.filter_eq_self.mpr fun b hb => by
        have : b ≠ a := fun hba => h.1 (hba ▸ hb)
        simpa using this
    rw [List.eraseDups_cons, hfilter, ih h.2]

/-- The distinct vertices of an emitted graph are its numbered nodes in order. -/
theorem emitGraph_distinctVertices (p : IsoCode × Bool) :
    (emitGraph p).distinctVertices = emitNodes p := by
  rw [Graph.distinctVertices, selectDistinct_replicate_eq_eraseDups]
  exact eraseDups_of_nodup List.nodup_range

/-- A valid pair gives one vertex for each node of the selected diagram. -/
theorem emitNodes_length {x : IsoCode} {g : Grid n} {L N : Layers n}
    (h : readPair x = some ⟨n, g, L, N⟩) (side : Bool) :
    (emitNodes (x, side)).length = (nodes (if side then N else L)).length := by
  simp [emitNodes, sideNodes_eq h side]

private theorem nodeAdj_eq_plain {x : IsoCode} {g : Grid n} {L N : Layers n}
    (h : readPair x = some ⟨n, g, L, N⟩) (side : Bool)
    (i j : Fin (nodes (if side then N else L)).length) :
    nodeAdj (x, (side, (i.val, j.val))) =
      plain (if side then N else L) ((nodes (if side then N else L)).get i)
        ((nodes (if side then N else L)).get j) := by
  rw [← rawPlain_nodeCode]
  simp [nodeAdj, sideNodes_eq h side]

/-- On a valid pair, adjacency of two positions of the emitted graph is adjacency of the nodes
that the selected diagram enumerates at these positions. -/
theorem emitGraph_adjIndex_eq_plain (x : IsoCode) (n : ℕ) (g : Grid n) (L N : Layers n)
    (h : readPair x = some ⟨n, g, L, N⟩) (side : Bool)
    (i j : Fin (nodes (if side then N else L)).length) :
    (emitGraph (x, side)).adjIndex i.val j.val =
      plain (if side then N else L) ((nodes (if side then N else L)).get i)
        ((nodes (if side then N else L)).get j) := by
  have hget (k : Fin (nodes (if side then N else L)).length) :
      (emitGraph (x, side)).distinctVertices.getD k.val 0 = k.val := by
    have hk : k.val < (sideNodes (x, side)).length := by simp [sideNodes_eq h side]
    simp [emitGraph_distinctVertices, emitNodes, hk]
  rw [Graph.adjIndex, hget, hget, Bool.eq_iff_iff, Graph.adjBool_eq_true_iff,
    Graph.toSimpleGraph_adj, mem_emitGraph_edges, mem_emitGraph_edges, nodeAdj_eq_plain h,
    nodeAdj_eq_plain h, plain_symm _ ((nodes _).get j)]
  constructor
  · rintro ⟨_, h | h⟩ <;> exact h.2
  · intro hp
    have hne : i.val ≠ j.val := by
      intro hij
      rw [Fin.ext hij, plain_loopless] at hp
      contradiction
    exact ⟨hne, (Nat.lt_or_gt_of_ne hne).imp (⟨·, hp⟩) (⟨·, hp⟩)⟩

end Agreement

/-! ## Machine certificates -/

private theorem rawTokens_poly :
    ComputableInPolyTime rawTokens encDiagram (encList encRawToken) := by
  have hverts : ComputableInPolyTime
      (fun d : DiagramCode => d.1.zipIdx.flatMap fun p =>
        (List.range p.1.length).map fun v => ((false, p.2, v, 0, 0) : RawToken))
      encDiagram (encList encRawToken) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encProd (encList encBool) encUnary)
      (f := fun _ p => (List.range p.1.length).map fun v => (false, p.2, v, 0, 0))
      ((ComputableInPolyTime.zipIdx (encList encBool)).comp
        (ComputableInPolyTime.fst (encList (encList encBool)) _)) ?_
    have hp := ComputableInPolyTime.snd encDiagram (encProd (encList encBool) encUnary)
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (f := fun (q : DiagramCode × (List Bool × ℕ)) v => (false, q.2.2, v, 0, 0))
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list'
        ((ComputableInPolyTime.fst _ _).comp hp))) ?_
    exact (ComputableInPolyTime.const false).prod
      (((ComputableInPolyTime.snd _ _).comp (hp.comp (ComputableInPolyTime.fst _ _))).prod
        ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const (0, 0))))
  have harcs : ComputableInPolyTime
      (fun d : DiagramCode => d.2.zipIdx.flatMap fun p =>
        p.1.zipIdx.map fun a => ((true, p.2, a.2, a.1.1, a.1.2) : RawToken))
      encDiagram (encList encRawToken) := by
    refine ComputableInPolyTime.flatMapWithInput
      (encA := encProd (encList (encProd encNat encNat)) encUnary)
      (f := fun _ p => p.1.zipIdx.map fun a => (true, p.2, a.2, a.1.1, a.1.2))
      ((ComputableInPolyTime.zipIdx (encList (encProd encNat encNat))).comp
        (ComputableInPolyTime.snd _ (encList (encList (encProd encNat encNat))))) ?_
    have hp := ComputableInPolyTime.snd encDiagram
      (encProd (encList (encProd encNat encNat)) encUnary)
    refine ComputableInPolyTime.mapWithInput (encA := encProd (encProd encNat encNat) encUnary)
      (f := fun (q : DiagramCode × (List (ℕ × ℕ) × ℕ)) a => (true, q.2.2, a.2, a.1.1, a.1.2))
      ((ComputableInPolyTime.zipIdx (encProd encNat encNat)).comp
        ((ComputableInPolyTime.fst _ _).comp hp)) ?_
    have ha := ComputableInPolyTime.snd
      (encProd encDiagram (encProd (encList (encProd encNat encNat)) encUnary))
      (encProd (encProd encNat encNat) encUnary)
    exact (ComputableInPolyTime.const true).prod
      (((ComputableInPolyTime.snd _ _).comp (hp.comp (ComputableInPolyTime.fst _ _))).prod
        (((ComputableInPolyTime.snd _ _).comp ha).prod ((ComputableInPolyTime.fst _ _).comp ha)))
  exact (ComputableInPolyTime.listAppend encRawToken).comp (hverts.prod harcs)

private theorem rawLevel_poly :
    ComputableInPolyTime (fun t : RawToken => t.2.1) encRawToken encUnary :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encBool _)

private theorem rawColor_poly : ComputableInPolyTime rawColor encRawToken encUnary := by
  have hdouble := ComputableInPolyTime.unary_add' rawLevel_poly rawLevel_poly
  exact ComputableInPolyTime.ite (ComputableInPolyTime.fst encBool _)
    (ComputableInPolyTime.unary_add' hdouble (ComputableInPolyTime.const 1)) hdouble

private theorem rawNodes_poly :
    ComputableInPolyTime rawNodes encDiagram (encList encRawNode) := by
  have hcenter : ComputableInPolyTime
      (fun q : DiagramCode × RawToken => ((q.2, false, 0) : RawNode))
      (encProd encDiagram encRawToken) encRawNode :=
    (ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const (false, 0))
  have hleaves : ComputableInPolyTime
      (fun q : DiagramCode × RawToken =>
        (List.range (rawColor q.2 + 2)).map fun j => ((q.2, true, j) : RawNode))
      (encProd encDiagram encRawToken) (encList encRawNode) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (f := fun (q : DiagramCode × RawToken) j => (q.2, true, j))
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add'
        (rawColor_poly.comp (ComputableInPolyTime.snd _ _)) (ComputableInPolyTime.const 2))) ?_
    exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.listAppend encRawNode).comp
    ((ComputableInPolyTime.mapWithInput (f := fun _ t => (t, false, 0)) rawTokens_poly
      hcenter).prod
      (ComputableInPolyTime.flatMapWithInput
        (f := fun _ t => (List.range (rawColor t + 2)).map fun j => (t, true, j))
        rawTokens_poly hleaves))

private theorem rawEndpoint_poly :
    ComputableInPolyTime (fun p : RawToken × RawToken => rawEndpoint p.1 p.2)
      (encProd encRawToken encRawToken) encBool := by
  have htail := ComputableInPolyTime.snd encBool
    (encProd encUnary (encProd encUnary (encProd encNat encNat)))
  have hrest := (ComputableInPolyTime.snd encUnary
    (encProd encUnary (encProd encNat encNat))).comp htail
  have hpos := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.fst encUnary (encProd encNat encNat)).comp hrest)
  have hends := (ComputableInPolyTime.snd encUnary (encProd encNat encNat)).comp hrest
  have hv := ComputableInPolyTime.fst encRawToken encRawToken
  have ha := ComputableInPolyTime.snd encRawToken encRawToken
  have hlevel := rawLevel_poly.comp hv
  have hgap := rawLevel_poly.comp ha
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_and' (hlevel.decide_eq' hgap)
      ((hpos.comp hv).decide_eq' ((ComputableInPolyTime.fst _ _).comp (hends.comp ha))))
    (ComputableInPolyTime.bool_and'
      (hlevel.decide_eq'
        (ComputableInPolyTime.unary_add' hgap (ComputableInPolyTime.const 1)))
      ((hpos.comp hv).decide_eq' ((ComputableInPolyTime.snd _ _).comp (hends.comp ha))))

private theorem rawPlain_poly :
    ComputableInPolyTime (fun p : RawNode × RawNode => rawPlain p.1 p.2)
      (encProd encRawNode encRawNode) encBool := by
  have ha := ComputableInPolyTime.fst encRawNode encRawNode
  have hb := ComputableInPolyTime.snd encRawNode encRawNode
  have htoken := ComputableInPolyTime.fst encRawToken (encProd encBool encUnary)
  have hleaf := (ComputableInPolyTime.fst encBool encUnary).comp
    (ComputableInPolyTime.snd encRawToken (encProd encBool encUnary))
  have harc := (ComputableInPolyTime.fst encBool
    (encProd encUnary (encProd encUnary (encProd encNat encNat)))).comp htoken
  have hforward := rawEndpoint_poly.comp ((htoken.comp ha).prod (htoken.comp hb))
  have hbackward := rawEndpoint_poly.comp ((htoken.comp hb).prod (htoken.comp ha))
  have hincident := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp (harc.comp ha))
        (harc.comp hb)) hforward)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (harc.comp ha)
        (ComputableInPolyTime.bool_not.comp (harc.comp hb))) hbackward)
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp (hleaf.comp ha))
        (ComputableInPolyTime.bool_not.comp (hleaf.comp hb))) hincident)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_xor.comp ((hleaf.comp ha).prod (hleaf.comp hb)))
      ((htoken.comp ha).decide_eq' (htoken.comp hb)))

private theorem sideNodes_poly :
    ComputableInPolyTime sideNodes (encProd encIso encBool) (encList encRawNode) := by
  have hx := ComputableInPolyTime.fst encIso encBool
  have hdiagrams := (ComputableInPolyTime.snd (encList encFraction)
    (encProd encDiagram encDiagram)).comp hx
  exact ComputableInPolyTime.ite (validPair_poly.comp hx)
    (rawNodes_poly.comp (ComputableInPolyTime.ite (ComputableInPolyTime.snd encIso encBool)
      ((ComputableInPolyTime.snd encDiagram encDiagram).comp hdiagrams)
      ((ComputableInPolyTime.fst encDiagram encDiagram).comp hdiagrams)))
    (ComputableInPolyTime.const [])

/-- Listing the vertex numbers of a selected diagram is polynomial-time. -/
theorem emitNodes_poly :
    ComputableInPolyTime emitNodes (encProd encIso encBool) (encList encNat) :=
  ComputableInPolyTime.range_binary' (ComputableInPolyTime.length_list' sideNodes_poly)

/-- Adjacency of two binary node positions is polynomial-time on every raw input. -/
theorem nodeAdj_poly :
    ComputableInPolyTime nodeAdj
      (encProd encIso (encProd encBool (encProd encNat encNat))) encBool := by
  have hrest := ComputableInPolyTime.snd encIso (encProd encBool (encProd encNat encNat))
  have hnodes := sideNodes_poly.comp ((ComputableInPolyTime.fst encIso _).prod
    ((ComputableInPolyTime.fst encBool (encProd encNat encNat)).comp hrest))
  have hpair := (ComputableInPolyTime.snd encBool (encProd encNat encNat)).comp hrest
  have hi := (ComputableInPolyTime.fst encNat encNat).comp hpair
  have hj := (ComputableInPolyTime.snd encNat encNat).comp hpair
  have hcount := (ComputableInPolyTime.length_list_binary encRawNode).comp hnodes
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' hi hcount)
      (ComputableInPolyTime.binary_lt' hj hcount))
    (rawPlain_poly.comp
      ((ComputableInPolyTime.listGetD_binary (encA := encRawNode) default hnodes hi).prod
        (ComputableInPolyTime.listGetD_binary (encA := encRawNode) default hnodes hj)))

/-- Emitting the occurrence graph of a selected diagram is polynomial-time. -/
theorem emitGraph_poly :
    ComputableInPolyTime emitGraph (encProd encIso encBool) encGraph := by
  have hpairs : ComputableInPolyTime
      (fun p : IsoCode × Bool => (emitNodes p).flatMap fun i => (emitNodes p).map fun j => (i, j))
      (encProd encIso encBool) (encList (encProd encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput emitNodes_poly ?_
    refine ComputableInPolyTime.mapWithInput
      (emitNodes_poly.comp (ComputableInPolyTime.fst _ encNat)) ?_
    exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hp := ComputableInPolyTime.fst (encProd encIso encBool) (encProd encNat encNat)
  have he := ComputableInPolyTime.snd (encProd encIso encBool) (encProd encNat encNat)
  have hedges := ComputableInPolyTime.filterWithInput hpairs
    (test := fun p e => decide (e.1 < e.2) && nodeAdj (p.1, (p.2, e)))
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' ((ComputableInPolyTime.fst _ _).comp he)
        ((ComputableInPolyTime.snd _ _).comp he))
      (nodeAdj_poly.comp (((ComputableInPolyTime.fst _ _).comp hp).prod
        (((ComputableInPolyTime.snd _ _).comp hp).prod he))))
  exact encGraph_mk_polyTime emitNodes_poly hedges

end TDA.Reeb.Complexity
