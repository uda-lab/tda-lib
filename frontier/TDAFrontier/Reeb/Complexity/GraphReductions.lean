import TDA.Reeb.Complexity.Flags
import TDA.Reeb.Complexity.Leaves
import TDAFrontier.Reeb.Complexity.OccurrenceGraph
import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism

/-! # Graph isomorphism and height-preserving Reeb isomorphism

`ofGI` sends a pair of graphs to the pair of their two-level flag diagrams on the grid `0 < 1`.
The low vertices are the distinct declared vertices in first-occurrence order, the high vertices
are the edges in lexicographic order of positions, and each edge gives one arc to each endpoint.

`toGI` sends an encoded pair of diagrams to the pair of their occurrence graphs, and an invalid
code to a fixed pair of non-isomorphic graphs. -/

set_option autoImplicit false

open Cslib.Complexity Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

/-- The Boolean adjacency of a graph on the positions of its distinct declared vertices. -/
def graphAdj (G : Graph) : Adj G.distinctVertices.length where
  bit i j := G.adjIndex i.val j.val
  symm i j := by
    simp only [Graph.adjIndex, Graph.adjBool, ne_comm, Bool.or_comm]
  loopless i := by simp [Graph.adjIndex, Graph.adjBool]

/-- The position pairs `i < j` of adjacent distinct vertices, in lexicographic order. -/
private def rawEdges (G : Graph) : List (ℕ × ℕ) :=
  ((List.range G.distinctVertices.length).flatMap fun i =>
    (List.range G.distinctVertices.length).map fun j => (i, j)).filter
      fun e => decide (e.1 < e.2) && G.adjIndex e.1 e.2

/-- Write the two-level flag diagram of a graph: one false marker for each distinct vertex and
each edge, and the arcs `(i, k)`, `(j, k)` for the `k`th edge `(i, j)`. -/
def emitFlags (G : Graph) : DiagramCode :=
  ([List.replicate G.distinctVertices.length false, List.replicate (rawEdges G).length false],
    [(rawEdges G).zipIdx.flatMap fun p => [(p.1.1, p.2), (p.1.2, p.2)]])

/-- Write the flag diagrams of both graphs over the common heights `0/1` and `1/1`. -/
def ofGI (x : GraphIsomorphismInstance) : IsoCode :=
  ([(false, 0, 1), (false, 1, 1)], emitFlags x.first, emitFlags x.second)

private theorem rawEdges_eq (G : Graph) :
    rawEdges G = (edgePairs (graphAdj G)).map fun e => (e.1.val, e.2.val) := by
  have hprod : ((List.range G.distinctVertices.length).flatMap fun i =>
      (List.range G.distinctVertices.length).map fun j => (i, j)) =
      (List.finRange G.distinctVertices.length ×ˢ List.finRange G.distinctVertices.length).map
        fun e => (e.1.val, e.2.val) := by
    simp only [← List.map_coe_finRange_eq_range, SProd.sprod, List.product, List.flatMap_map,
      List.map_flatMap, List.map_map, Function.comp_def]
  rw [rawEdges, hprod, List.filter_map]
  rfl

private theorem flag_arcs_eq {n : ℕ} (A : Adj n) :
    List.ofFn (fun a : Fin (2 * (edgePairs A).length) =>
      (((flags A).left 0 a).val, ((flags A).right 0 a).val)) =
      ((edgePairs A).map fun e => (e.1.val, e.2.val)).zipIdx.flatMap
        fun p => [(p.1.1, p.2), (p.1.2, p.2)] := by
  have harc (k : Fin (edgePairs A).length) (s : Fin 2)
      (h : 2 * k.val + s.val < 2 * (edgePairs A).length) :
      (((flags A).left 0 ⟨2 * k.val + s.val, h⟩).val,
        ((flags A).right 0 ⟨2 * k.val + s.val, h⟩).val) =
      ((if s = 0 then ((edgePairs A).get k).1 else ((edgePairs A).get k).2).val, k.val) := by
    have hi : (⟨2 * k.val + s.val, h⟩ : Fin (2 * (edgePairs A).length)) = flagIndex A k s :=
      Fin.ext (flagIndex_val A k s).symm
    exact Prod.ext ((congrArg (fun a => ((flags A).left 0 a).val) hi).trans
      (congrArg Fin.val (flags_left_eq A k s)))
      ((congrArg (fun a => ((flags A).right 0 a).val) hi).trans
        (congrArg Fin.val (flags_right_eq A k s)))
  rw [List.ofFn_mul', List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro k hk _
  have hk' : k < (edgePairs A).length := by simpa using hk
  have h0 := harc ⟨k, hk'⟩ 0 (by simp; omega)
  have h1 := harc ⟨k, hk'⟩ 1 (by simp; omega)
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, List.ofFn_succ,
    List.ofFn_zero, Nat.zero_add]
  exact congrArg₂ (fun a b => [a, b]) h0 h1

/-- The raw emitter writes exactly the core flag diagram of the positional adjacency. -/
theorem emitFlags_eq_write (G : Graph) :
    emitFlags G = WireDiagram.write (flags (graphAdj G)) := by
  have harcs := flag_arcs_eq (graphAdj G)
  rw [← rawEdges_eq] at harcs
  have hm : (rawEdges G).length = (edgePairs (graphAdj G)).length := by simp [rawEdges_eq]
  refine Prod.ext ?_ ?_
  · simp only [emitFlags, WireDiagram.write, hm]
    rfl
  · simp only [emitFlags, ← harcs]
    rfl

/-- The raw map writes the common two-level grid and both core flag diagrams. -/
theorem emitIso_eq_writePair (x : GraphIsomorphismInstance) :
    ofGI x = writePair levels01 (flags (graphAdj x.first)) (flags (graphAdj x.second)) := by
  have hq : List.ofFn (fun i => WireFraction.write (levels01.q i)) =
      [(false, 0, 1), (false, 1, 1)] := by decide
  simp only [ofGI, writePair, emitFlags_eq_write, hq]

/-- Two graphs are isomorphic exactly when their flag diagrams are isomorphic over `0 < 1`. -/
theorem ofGI_mem_iff (x : GraphIsomorphismInstance) :
    x ∈ GraphIsomorphism ↔ ofGI x ∈ isoProblem := by
  rw [mem_isoProblem_iff, emitIso_eq_writePair, readPair_writePair, mem_GraphIsomorphism_iff]
  exact (flags_iff (graphAdj x.first) (graphAdj x.second)).symm

private theorem positionCount_poly :
    ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
  ComputableInPolyTime.length_list' Graph.computableInPolyTime_distinctVertices

private theorem rawEdges_poly :
    ComputableInPolyTime rawEdges encGraph (encList (encProd encUnary encUnary)) := by
  have hrange := ComputableInPolyTime.range.comp positionCount_poly
  have hpairs : ComputableInPolyTime
      (fun G : Graph => (List.range G.distinctVertices.length).flatMap fun i =>
        (List.range G.distinctVertices.length).map fun j => (i, j))
      encGraph (encList (encProd encUnary encUnary)) := by
    refine ComputableInPolyTime.flatMapWithInput hrange ?_
    refine ComputableInPolyTime.mapWithInput
      (hrange.comp (ComputableInPolyTime.fst encGraph encUnary)) ?_
    exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.filterWithInput hpairs ?_
  have hG := ComputableInPolyTime.fst encGraph (encProd encUnary encUnary)
  have hi := (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.snd encGraph (encProd encUnary encUnary))
  have hj := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.snd encGraph (encProd encUnary encUnary))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hi)
      (ComputableInPolyTime.unary_to_binary.comp hj))
    (Graph.computableInPolyTime_adjIndex hG hi hj)

/-- Writing the flag diagram of a graph is polynomial-time. -/
theorem emitFlags_poly : ComputableInPolyTime emitFlags encGraph encDiagram := by
  have hfalse : ComputableInPolyTime (fun _ : Graph => false) encGraph encBool :=
    ComputableInPolyTime.const false
  have hcount := ComputableInPolyTime.length_list' rawEdges_poly
  have hnil : ComputableInPolyTime (fun _ : Graph => ([] : List (List Bool))) encGraph
      (encList (encList encBool)) := ComputableInPolyTime.const []
  have hverts := (ComputableInPolyTime.cons (encList encBool)).comp
    ((ComputableInPolyTime.replicate positionCount_poly hfalse).prod
      ((ComputableInPolyTime.cons (encList encBool)).comp
        ((ComputableInPolyTime.replicate hcount hfalse).prod hnil)))
  have hflags : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => [(p.1.1, p.2), (p.1.2, p.2)])
      (encProd (encProd encUnary encUnary) encUnary) (encList (encProd encNat encNat)) := by
    have hk := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encProd encUnary encUnary) encUnary)
    have hi := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.fst (encProd encUnary encUnary) encUnary))
    have hj := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.fst (encProd encUnary encUnary) encUnary))
    exact (ComputableInPolyTime.cons _).comp ((hi.prod hk).prod
      ((ComputableInPolyTime.cons _).comp ((hj.prod hk).prod (ComputableInPolyTime.const []))))
  have harcs := ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : Graph) (p : (ℕ × ℕ) × ℕ) => [(p.1.1, p.2), (p.1.2, p.2)])
    ((ComputableInPolyTime.zipIdx (encProd encUnary encUnary)).comp rawEdges_poly)
    (hflags.comp (ComputableInPolyTime.snd encGraph (encProd (encProd encUnary encUnary) encUnary)))
  exact hverts.prod ((ComputableInPolyTime.cons _).comp
    (harcs.prod (ComputableInPolyTime.const [])))

/-- The map from graph pairs to common-grid Reeb pairs is polynomial-time. -/
theorem ofGI_poly : ComputableInPolyTime ofGI encGraphIsomorphism encIso :=
  (ComputableInPolyTime.const [(false, 0, 1), (false, 1, 1)]).prod
    ((emitFlags_poly.comp (encGraphIsomorphism_first_polyTime .id')).prod
      (emitFlags_poly.comp (encGraphIsomorphism_second_polyTime .id')))

/-- Graph isomorphism reduces in polynomial time to height-preserving Reeb isomorphism. -/
theorem gi_to_reeb :
    PolyTimeReducible encGraphIsomorphism encIso GraphIsomorphism isoProblem :=
  ⟨ofGI, ofGI_poly, ofGI_mem_iff⟩

/-- The occurrence graphs of both diagrams of a valid pair. An invalid code gives the empty graph
and a graph with one vertex, which are not isomorphic. -/
def toGI (x : IsoCode) : GraphIsomorphismInstance :=
  if validPair x then ⟨emitGraph (x, false), emitGraph (x, true)⟩ else ⟨⟨[], []⟩, ⟨[0], []⟩⟩

/-- A code is a valid pair of isomorphic diagrams exactly when the two graphs of `toGI` are
isomorphic. -/
theorem toGI_mem_iff (x : IsoCode) : x ∈ isoProblem ↔ toGI x ∈ GraphIsomorphism := by
  rw [mem_isoProblem_iff]
  cases h : readPair x with
  | none =>
    have hv : validPair x = false := by simp [validPair_eq_readPair_isSome, h]
    simp only [toGI, hv, false_iff]
    intro hmem
    exact absurd (length_distinctVertices_eq_of_mem_GraphIsomorphism hmem) (by decide)
  | some data =>
    obtain ⟨n, g, L, N⟩ := data
    have hv : validPair x = true := by simp [validPair_eq_readPair_isSome, h]
    have hL : (emitGraph (x, false)).distinctVertices.length = (nodes L).length := by
      rw [emitGraph_distinctVertices, emitNodes_length h]
      rfl
    have hN : (emitGraph (x, true)).distinctVertices.length = (nodes N).length := by
      rw [emitGraph_distinctVertices, emitNodes_length h]
      rfl
    let a := (finCongr hL).trans (nodeEquiv L)
    let b := (finCongr hN).trans (nodeEquiv N)
    have ha (i j) : (emitGraph (x, false)).adjIndex i.val j.val = plain L (a i) (a j) :=
      emitGraph_adjIndex_eq_plain x n g L N h false (i.cast hL) (j.cast hL)
    have hb (i j) : (emitGraph (x, true)).adjIndex i.val j.val = plain N (b i) (b j) :=
      emitGraph_adjIndex_eq_plain x n g L N h true (i.cast hN) (j.cast hN)
    simp only [toGI, hv, ite_true]
    rw [← plain_iff, mem_GraphIsomorphism_iff]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨a.trans (p.trans b.symm), fun i j => ?_⟩
      rw [hb, ha]
      simpa using hp (a i) (a j)
    · rintro ⟨σ, hσ⟩
      refine ⟨a.symm.trans (σ.trans b), fun u v => ?_⟩
      have h := hσ (a.symm u) (a.symm v)
      rw [hb, ha] at h
      simpa using h

/-- The map from common-grid Reeb pairs to graph pairs is polynomial-time. -/
theorem toGI_poly : ComputableInPolyTime toGI encIso encGraphIsomorphism := by
  have hside (side : Bool) :
      ComputableInPolyTime (fun x : IsoCode => emitGraph (x, side)) encIso encGraph :=
    emitGraph_poly.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const side))
  exact ComputableInPolyTime.ite validPair_poly
    (encGraphIsomorphism_mk_polyTime (hside false) (hside true)) (ComputableInPolyTime.const _)

/-- Height-preserving Reeb isomorphism reduces in polynomial time to graph isomorphism. -/
theorem reeb_to_gi :
    PolyTimeReducible encIso encGraphIsomorphism isoProblem GraphIsomorphism :=
  ⟨toGI, toGI_poly, toGI_mem_iff⟩

end TDA.Reeb.Complexity
