import TDAFrontier.Reeb.Complexity.CheckCost
import TDAFrontier.Reeb.Complexity.Encoding
import TDAFrontier.Reeb.Complexity.GraphReductions
import TDAFrontier.Reeb.Complexity.Hardness
import TDAFrontier.Reeb.Complexity.Membership

namespace TDAFrontier.Reeb.Examples

open TDA.Reeb.Complexity Turing.MultiTapeTM

private def twoHeights : List FractionCode := [(true, 2, 4), (false, 3, 2)]
private def descendingHeights : List FractionCode := [(false, 3, 2), (true, 2, 4)]
private def unitRadius : FractionCode := (false, 1, 1)
private def zeroRadius : FractionCode := (false, 0, 1)
private def firstExpansion : List FractionCode :=
  [(true, 6, 4), (true, 2, 4), (false, 1, 2), (false, 3, 2), (false, 5, 2)]
private def secondExpansion : List FractionCode :=
  [(true, 10, 4), (true, 6, 4), (true, 2, 4), (false, 1, 2), (false, 3, 2),
    (false, 5, 2), (false, 7, 2)]

example : aroundCode twoHeights unitRadius = firstExpansion := by decide

example : firstExpansion.map fractionValue =
    [(-3 : ℚ) / 2, (-1 : ℚ) / 2, (1 : ℚ) / 2, (3 : ℚ) / 2, (5 : ℚ) / 2] := by
  norm_num [firstExpansion]

example : aroundCode (aroundCode twoHeights unitRadius) unitRadius = secondExpansion := by decide

example : secondExpansion.map fractionValue =
    [(-5 : ℚ) / 2, (-3 : ℚ) / 2, (-1 : ℚ) / 2, (1 : ℚ) / 2, (3 : ℚ) / 2,
      (5 : ℚ) / 2, (7 : ℚ) / 2] := by
  norm_num [secondExpansion]

example : (aroundCode twoHeights unitRadius).length = 5 := by decide

example : (cellCodes twoHeights).length = 7 := by decide

example : (cellCodes (aroundCode twoHeights unitRadius)).length = 22 := by decide

example : (cellCodes (aroundCode (aroundCode twoHeights unitRadius) unitRadius)).length =
    37 := by decide

example : aroundCode twoHeights zeroRadius = twoHeights := by decide

example : (cellCodes (aroundCode twoHeights zeroRadius)).length = 7 := by decide

example : aroundCode [] unitRadius = [] := by decide

example : cellCodes [] = [] := by decide

example : aroundCode [(false, 1, 0)] unitRadius = [] := by decide

example : cellCodes [(false, 1, 0)] = [] := by decide

example : aroundCode [(true, 0, 1)] unitRadius = [] := by decide

example : cellCodes [(true, 0, 1)] = [] := by decide

example : aroundCode [(false, 1, 2), (false, 2, 4)] unitRadius = [] := by decide

example : cellCodes [(false, 1, 2), (false, 2, 4)] = [] := by decide

example : aroundCode descendingHeights unitRadius = [] := by decide

example : cellCodes descendingHeights = [] := by decide

example : aroundCode twoHeights (false, 0, 0) = [] := by decide

example : aroundCode twoHeights (true, 1, 1) = [] := by decide

example : aroundCode twoHeights (true, 0, 1) = [] := by decide

/-! ## Outward rounding from the first expansion to the original grid -/

example : roundCellCode twoHeights (aroundCode twoHeights unitRadius) unitRadius (some (2, 3)) =
    some (0, 2) := by decide

example : roundCellCode twoHeights (aroundCode twoHeights unitRadius) unitRadius none = none := by
  decide

/-- The lower endpoint meets a target height exactly and the upper one passes the last height. -/
example : roundCellCode twoHeights (aroundCode twoHeights unitRadius) unitRadius (some (3, 4)) =
    some (1, 3) := by decide

example : (cellCodes twoHeights).map (roundCellCode twoHeights twoHeights zeroRadius) =
    cellCodes twoHeights := by decide

example : ∀ c ∈ cellCodes (aroundCode twoHeights unitRadius),
    roundCellCode twoHeights (aroundCode twoHeights unitRadius) unitRadius c ∈
      cellCodes twoHeights := by decide

example : roundCellCode [] twoHeights unitRadius (some (0, 1)) = none := by decide

example : roundCellCode twoHeights descendingHeights unitRadius (some (0, 1)) = none := by decide

example : roundCellCode twoHeights twoHeights (true, 1, 1) (some (0, 1)) = none := by decide

example : roundCellCode twoHeights twoHeights unitRadius (some (2, 2)) = none := by decide

example : roundCellCode twoHeights twoHeights unitRadius (some (1, 4)) = none := by decide

example : roundCellCode twoHeights twoHeights zeroRadius (some (0, 2 ^ 64)) = none := by decide

/-! ## Syntax scans on complete inputs -/

/-- A valid input with two equal diagrams is a yes-instance at every radius. -/
private theorem reeb_yes_of_eq {x : DecisionCode} (hx : validReeb x = true)
    (heq : x.2.2.1 = x.2.2.2) : x ∈ reebProblem := by
  rw [validReeb_eq_readR_isSome] at hx
  obtain ⟨⟨n, g, L, N, r⟩, hread⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hL, hN⟩ := readR_layer_reads hread
  have hLN : L = N := Option.some.inj (hL.symm.trans ((congrArg _ heq).trans hN))
  subst hLN
  rw [mem_reebProblem_iff, hread]
  exact (reebAt_iff g L L (eps r)).2
    ⟨TDA.Reeb.RGraph.GeometricInterleaving.refl (eps r) ((TDA.Reeb.RGraph.toRGraph g.real).obj L.data)⟩

private def twoLevels : List FractionCode := [(false, 0, 1), (false, 1, 1)]
private def oneVertexEach : DiagramCode := ([[false], [false]], [[(0, 0)]])

private def emptyHeights : DecisionCode := (zeroRadius, [], ([], []), ([], []))

example : validReeb emptyHeights = false ∧ validMerge emptyHeights = false := by decide

private def zeroWidth : DecisionCode := (zeroRadius, [(false, 0, 1)], ([[]], []), ([[]], []))

example : zeroWidth ∈ reebProblem := reeb_yes_of_eq (by decide) rfl

example : validMerge zeroWidth = false := by decide

private def parallelArcs : DecisionCode :=
  (zeroRadius, twoLevels, ([[false], [false]], [[(0, 0), (0, 0)]]),
    ([[false], [false]], [[(0, 0), (0, 0)]]))

example : parallelArcs ∈ reebProblem := reeb_yes_of_eq (by decide) rfl

example : validMerge parallelArcs = false := by decide

example : validPair (twoLevels, oneVertexEach, oneVertexEach) = true := by decide

example : validPair ([(false, 0, 1), (false, 1, 0)], oneVertexEach, oneVertexEach) = false := by
  decide

example : validPair ([(true, 0, 1), (false, 1, 1)], oneVertexEach, oneVertexEach) = false := by
  decide

example : validPair ([(false, 1, 2), (false, 2, 4)], oneVertexEach, oneVertexEach) = false := by
  decide

example : validPair (twoLevels, oneVertexEach, ([[false], [false]], [[(0, 2 ^ 64)]])) = false := by
  decide

/-- The rejected endpoint is encoded by `65` binary digits. -/
example : (encNat (2 ^ 64)).length = 65 := by decide

/-! ## Reductions between graph and Reeb isomorphism -/

private def noisyGraph : Cslib.Complexity.Graph :=
  ⟨[7, 7, 2, 9], [(7, 2), (2, 7), (7, 7), (9, 42)]⟩
private def cleanGraph : Cslib.Complexity.Graph := ⟨[5, 0, 1], [(0, 1)]⟩
private def twoIsolates : Cslib.Complexity.Graph := ⟨[3, 8], []⟩
private def emptyGraph : Cslib.Complexity.Graph := ⟨[], []⟩
private def pathGraph : Cslib.Complexity.Graph := ⟨[4, 6, 5], [(5, 6), (4, 6)]⟩
private def crossedPairs : Cslib.Complexity.Graph := ⟨[0, 1, 2, 3], [(1, 2), (0, 3)]⟩

example : noisyGraph.distinctVertices = [7, 2, 9] := by decide

/-- Repeated labels, the loop and the undeclared endpoint leave one edge; position 2 is isolated. -/
example : emitFlags noisyGraph = ([[false, false, false], [false]], [[(0, 0), (1, 0)]]) := by
  decide

example : emitFlags twoIsolates = ([[false, false], []], [[]]) := by decide

example : emitFlags emptyGraph = ([[], []], [[]]) := by decide

/-- Edges are numbered by position pairs, and the endpoint pair is ordered by position. -/
example : emitFlags pathGraph =
    ([[false, false, false], [false, false]], [[(0, 0), (1, 0), (1, 1), (2, 1)]]) := by decide

/-- The edge `(0, 3)` precedes `(1, 2)`: the first position is compared before the second. -/
example : (emitFlags crossedPairs).2 = [[(0, 0), (3, 0), (1, 1), (2, 1)]] := by decide

example : ofGI ⟨twoIsolates, emptyGraph⟩ =
    ([(false, 0, 1), (false, 1, 1)], ([[false, false], []], [[]]), ([[], []], [[]])) := by decide

example : validPair (ofGI ⟨noisyGraph, pathGraph⟩) = true := by decide

/-- The labels differ and the isolated vertex moves from position 2 to position 0. -/
example : ofGI ⟨noisyGraph, cleanGraph⟩ ∈ isoProblem := by
  rw [← ofGI_mem_iff, Cslib.Complexity.mem_GraphIsomorphism_iff]
  exact ⟨(finRotate 3 : Equiv.Perm (Fin 3)), by decide⟩

example : ofGI ⟨noisyGraph, pathGraph⟩ ∉ isoProblem := by
  rw [← ofGI_mem_iff, Cslib.Complexity.mem_GraphIsomorphism_iff]
  rintro ⟨σ, h⟩
  have hno : ∀ a b c : Fin 3, ¬(pathGraph.adjIndex a b = noisyGraph.adjIndex 0 1 ∧
      pathGraph.adjIndex a c = noisyGraph.adjIndex 0 2 ∧
      pathGraph.adjIndex b c = noisyGraph.adjIndex 1 2) := by decide
  exact hno (σ (0 : Fin 3)) (σ (1 : Fin 3)) (σ (2 : Fin 3)) ⟨h _ _, h _ _, h _ _⟩

example : ofGI ⟨twoIsolates, emptyGraph⟩ ∉ isoProblem := by
  rw [← ofGI_mem_iff]
  intro h
  exact absurd (Cslib.Complexity.length_distinctVertices_eq_of_mem_GraphIsomorphism h) (by decide)

private def twoArcs : DiagramCode := ([[false], [false]], [[(0, 0), (0, 0)]])
private def twoBelow : DiagramCode := ([[false, false], [false]], [[(0, 0)]])
private def twoAbove : DiagramCode := ([[false], [false, false]], [[(0, 0)]])
private def repeatedEnds : DiagramCode := ([[false, false], [false, false]], [[(0, 0), (0, 0)]])
private def splitEnds : DiagramCode := ([[false, false], [false, false]], [[(0, 0), (1, 0)]])
private def arcCounts : IsoCode := (twoLevels, twoArcs, oneVertexEach)
private def orientations : IsoCode := (twoLevels, twoBelow, twoAbove)
private def reattachment : IsoCode := (twoLevels, repeatedEnds, splitEnds)
private def noTokens : IsoCode := ([(false, 0, 1)], ([[]], []), ([[]], []))
private def noHeights : IsoCode := ([], oneVertexEach, oneVertexEach)

/-- Without heights the code is invalid, whatever its diagrams, and gives 0 and 1 vertices. -/
example : toGI noHeights = ⟨⟨[], []⟩, ⟨[0], []⟩⟩ := by decide

example : noHeights ∉ isoProblem := by
  rw [toGI_mem_iff]
  intro h
  exact absurd (Cslib.Complexity.length_distinctVertices_eq_of_mem_GraphIsomorphism h) (by decide)

example : emitGraph (noHeights, true) = ⟨[], []⟩ := by decide

/-- One level without vertices is a valid diagram, and its occurrence graph is empty. -/
example : toGI noTokens = ⟨⟨[], []⟩, ⟨[], []⟩⟩ := by decide

example : noTokens ∈ isoProblem := by
  rw [toGI_mem_iff, show toGI noTokens = ⟨⟨[], []⟩, ⟨[], []⟩⟩ by decide]
  exact ⟨.refl⟩

/-- Parallel arcs stay distinct: 4 centers and 12 leaves, against 3 centers and 9 leaves. -/
example : (emitNodes (arcCounts, false), emitNodes (arcCounts, true)) =
    (List.range 16, List.range 12) := by decide

/-- The centers are 0 and 1 for the vertices and 2 and 3 for the arcs; the leaves follow. -/
example : (emitGraph (arcCounts, false)).edges =
    [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (1, 7), (1, 8), (1, 9),
      (2, 10), (2, 11), (2, 12), (3, 13), (3, 14), (3, 15)] := by decide +kernel

example : (emitGraph (arcCounts, true)).edges =
    [(0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 9), (2, 10),
      (2, 11)] := by decide +kernel

example : arcCounts ∉ isoProblem := by
  rw [toGI_mem_iff]
  intro h
  exact absurd (Cslib.Complexity.length_distinctVertices_eq_of_mem_GraphIsomorphism h)
    (by decide +kernel)

/-- Leaf counts depend on the level, so turning a diagram upside down changes the graph. -/
example : (emitNodes (orientations, false), emitNodes (orientations, true)) =
    (List.range 15, List.range 17) := by decide

example : orientations ∉ isoProblem := by
  rw [toGI_mem_iff]
  intro h
  exact absurd (Cslib.Complexity.length_distinctVertices_eq_of_mem_GraphIsomorphism h)
    (by decide +kernel)

/-- Moving one lower endpoint keeps 24 nodes and 22 edges but changes the incidences: the arc
center 5 is adjacent to the vertex 0 or to the vertex 1. -/
example : ([false, true].map fun side =>
    ((emitNodes (reattachment, side)).length, (emitGraph (reattachment, side)).edges.length,
      nodeAdj (reattachment, (side, (0, 5))), nodeAdj (reattachment, (side, (1, 5))))) =
    [(24, 22, true, false), (24, 22, false, true)] := by decide +kernel

/-- A position out of range is adjacent to nothing, also when its binary value is large. -/
example : (nodeAdj (arcCounts, (false, (0, 2))), nodeAdj (arcCounts, (false, (2, 16))),
    nodeAdj (arcCounts, (false, (2 ^ 64, 4)))) = (true, false, false) := by decide +kernel

/-- The composite of both reductions keeps the isomorphism of the relabeled graphs. -/
example : toGI (ofGI ⟨noisyGraph, cleanGraph⟩) ∈ Cslib.Complexity.GraphIsomorphism := by
  rw [← toGI_mem_iff, ← ofGI_mem_iff, Cslib.Complexity.mem_GraphIsomorphism_iff]
  exact ⟨(finRotate 3 : Equiv.Perm (Fin 3)), by decide⟩

/-! ## Reachability on Boolean matrices -/

example : warshall [] = [] := by decide

/-- One row of length zero is not a square matrix. -/
example : warshall [[]] = [] := by decide

example : warshall [[false]] = [[false]] := by decide

/-- A ragged matrix is unchanged before the first pivot, and `warshall` rejects it. -/
example : (warshallPrefix [[true, true]] 0, warshall [[true, true]]) = ([[true, true]], []) := by
  decide

private def chain : BoolSquare :=
  [[true, true, false, false], [true, true, true, false],
    [false, true, true, true], [false, false, true, true]]

/-- The ends of the chain `0 - 1 - 2 - 3` are first joined by the pivot `2`. -/
example : (List.range 5).map (fun k => reachEntry (warshallPrefix chain k) 0 3) =
    [false, false, false, true, true] := by decide

example : warshall chain = List.replicate 4 (List.replicate 4 true) := by decide

/-- Pivots beyond the matrix size do nothing. -/
example : warshallPrefix chain 9 = warshall chain := by decide

/-- The size bound is attained: a square matrix of side 4 has `4 * (6 * 4 + 1)` encoded bits. -/
example : (encSquare (warshall chain)).length = 100 := by decide

/-! ## Witness length -/

private def lowerVertex : DiagramCode := ([[false], []], [[]])
private def shifted : DecisionCode := (unitRadius, twoHeights, lowerVertex, lowerVertex)
private def parallel : DecisionCode := (zeroRadius, twoLevels, twoArcs, twoArcs)

/-- Two blocks over the 22 cells of the expanded grid, with one token per side. -/
example : payload shifted = 44 := by decide +kernel

/-- Two blocks over 7 cells, with four tokens per side: parallel arcs are counted separately. -/
example : payload parallel = 224 := by decide +kernel

/-- The expected length of a valid code is zero if one of its diagrams has no tokens. -/
example : (payload (zeroRadius, noTokens),
    payload (unitRadius, twoHeights, lowerVertex, ([[], []], [[]]))) = (0, 0) := by
  decide +kernel

/-- An invalid code has expected length zero: here the heights are missing, the radius is negative,
or an arc ends at the absent upper vertex 1 of a valid grid. -/
example : (payload (zeroRadius, noHeights),
    payload ((true, 1, 1), twoHeights, lowerVertex, lowerVertex),
    payload (zeroRadius, twoLevels, ([[false], [false]], [[(0, 1)]]), oneVertexEach)) =
      (0, 0, 0) := by decide +kernel

/-- The parallel arcs of `twoArcs` are listed after both vertices, with separate positions. -/
example : tokenCodes twoArcs =
    [(false, 0, 0, 0, 0), (false, 1, 0, 0, 0), (true, 0, 0, 0, 0), (true, 0, 1, 0, 0)] := by
  decide

/-- An arc is incident to its two endpoints and not to a parallel arc. -/
example : (tokenCodes twoArcs).map (incidentCode (true, 0, 0, 0, 0)) =
    [true, true, false, false] := by decide

/-! ## The verifier on raw codes -/

private def bitsAt (length : ℕ) (positions : List ℕ) : List Bool :=
  (List.range length).map fun i => decide (i ∈ positions)

/-- The true positions of the identity witness. In each block of 22 cells of the expanded grid,
these are the cells that contain the lower vertex. -/
private def shiftedPositions : List ℕ :=
  [3, 4, 5, 6, 8, 9, 10, 11, 25, 26, 27, 28, 30, 31, 32, 33]

private theorem shifted_accepted : verifyExact (shifted, bitsAt 44 shiftedPositions) = true := by
  decide +kernel

example : shifted ∈ reebProblem := (verifyExact_iff shifted).1 ⟨_, shifted_accepted⟩

example : Cslib.Complexity.NPComplete encDecision reebProblem := reeb_npComplete

example : Cslib.Complexity.NPComplete encDecision mergeProblem := merge_npComplete

example : Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encGraphIsomorphism encIso
    Cslib.Complexity.GraphIsomorphism isoProblem := gi_to_reeb

example : Cslib.Complexity.PolyTimeReducible encIso Cslib.Complexity.encGraphIsomorphism
    isoProblem Cslib.Complexity.GraphIsomorphism := reeb_to_gi

example : reebProblem ∈ Cslib.Complexity.NP encDecision := reeb_mem_NP

example : mergeProblem ∈ Cslib.Complexity.NP encDecision := merge_mem_NP

example : Cslib.Complexity.NPHard encDecision
    {x : DecisionCode | x ∈ reebProblem ∧ fourHeightUnitRadius x} :=
  reeb_fourHeightUnitRadius_npHard

example : Cslib.Complexity.NPHard encDecision
    {x : DecisionCode | x ∈ mergeProblem ∧ fourHeightUnitRadius x} :=
  merge_fourHeightUnitRadius_npHard

/-- The same bits are rejected at the lengths 43 and 45. -/
example : (verifyExact (shifted, bitsAt 43 shiftedPositions),
    verifyExact (shifted, bitsAt 45 shiftedPositions)) = (false, false) := by decide +kernel

/-- A missing bit of an active source and an extra bit of an inactive source are rejected. -/
example : (verifyExact (shifted, bitsAt 44 (shiftedPositions.erase 3)),
    verifyExact (shifted, bitsAt 44 (0 :: shiftedPositions))) = (false, false) := by
  decide +kernel

private def parallelPositions : List ℕ := [32, 42, 47, 48, 53, 58, 63, 74, 79, 85, 90, 95]

private def parallelWitness : List Bool :=
  bitsAt 224 (parallelPositions ++ parallelPositions.map (112 + ·))

/-- The identity witness on two parallel arcs: a row is zero when its source token is inactive. -/
private theorem parallel_accepted : verifyExact (parallel, parallelWitness) = true := by
  decide +kernel

/-- On the cell `(0, 2)` the parallel arcs 2 and 3 have no direct entry. The pivot 0, their common
lower vertex, links them. -/
example : (match readPair parallel.2 with
    | some ⟨1, g, L, _⟩ => [0, 1].map fun k =>
        reachEntry (warshallPrefix (reachSeed g L (some ⟨(0, 2), by decide⟩)) k) 2 3
    | _ => []) = [false, true] := by decide +kernel

/-- Two diagrams without tokens are accepted with the empty witness. A token on one side only gives
the expected length zero as well, but the empty witness is rejected. So is a code without
heights. -/
example : (verifyExact ((zeroRadius, noTokens), []),
    verifyExact ((unitRadius, twoHeights, lowerVertex, ([[], []], [[]])), []),
    verifyExact ((zeroRadius, [], ([[]], []), ([[]], [])), [])) = (true, false, false) := by
  decide +kernel

/-! ## Padded certificates -/

private def singletonPair : DecisionCode :=
  (zeroRadius, [(false, 0, 1)], ([[false]], []), ([[false]], []))
private def singletonWitness : List Bool :=
  [false, false, true, false, false, false, true, false]

private theorem verifyR_append {x : DecisionCode} {z : List Bool} (s : List Bool)
    (h : verifyExact (x, z) = true) : verifyR (x, z ++ s) = s.all fun b => !b := by
  simp [verifyR, ← verifyExact_length x z h, h]

/-- Without tokens the whole certificate is padding. -/
example : (verifyR (zeroWidth, []), verifyR (zeroWidth, [false, false, false]),
    verifyR (zeroWidth, [true]), verifyR (zeroWidth, [false, false, true])) =
      (true, true, false, false) := by decide +kernel

/-- A merge tree has exactly one vertex at the last height, so the merge verifier rejects diagrams
without tokens. -/
example (w : List Bool) : verifyM (zeroWidth, w) = false := by
  rw [verifyM, show validMerge zeroWidth = false by decide +kernel, Bool.false_and]

/-- An empty height list is rejected with every certificate. -/
example (w : List Bool) :
    verifyR (emptyHeights, w) = false ∧ verifyM (emptyHeights, w) = false := by
  have h : verifyR (emptyHeights, w) = false := by
    rw [verifyR, verifyExact_eq, show readR emptyHeights = none by rfl, Bool.false_and]
  exact ⟨h, by rw [verifyM, h, Bool.and_false]⟩

private theorem singleton_accepted : verifyExact (singletonPair, singletonWitness) = true := by
  decide +kernel

/-- One vertex on each side gives four cells and two blocks of four bits. Both verifiers accept the
witness alone and with false padding. They reject its first seven bits and a true padding bit. -/
example : payload singletonPair = 8 ∧
    ([singletonWitness, singletonWitness ++ [false, false], singletonWitness.take 7,
      singletonWitness ++ [false, true]].map fun w =>
        (verifyR (singletonPair, w), verifyM (singletonPair, w))) =
      [(true, true), (true, true), (false, false), (false, false)] := by decide +kernel

/-- Two parallel arcs pass the Reeb verifier, with false padding only. They are not a merge tree,
because their lower endpoints `[0, 0]` are not the list `[0]` of all lower vertices. -/
example : verifyR (parallel, parallelWitness) = true ∧
    verifyR (parallel, parallelWitness ++ [false, false]) = true ∧
    verifyR (parallel, parallelWitness ++ [false, true]) = false ∧
    ∀ w, verifyM (parallel, w) = false := by
  refine ⟨by simpa using verifyR_append [] parallel_accepted,
    verifyR_append _ parallel_accepted, verifyR_append _ parallel_accepted, fun w => ?_⟩
  rw [verifyM, show validMerge parallel = false by decide +kernel, Bool.false_and]

private theorem exact_certificate {x : DecisionCode} {z : List Bool} {l b : ℕ}
    (hl : (encDecision x).length = l) (hb : 20 * (l + 1) ^ 4 = z.length + b)
    (h : verifyExact (x, z) = true) :
    (z ++ List.replicate b false).length = membershipBound.eval (encDecision x).length ∧
      verifyR (x, z ++ List.replicate b false) = true := by
  refine ⟨?_, ?_⟩
  · simp [membershipBound, hl, hb]
  · simp [verifyR_append _ h]

/-- Without tokens the certificate of the exact length consists of 82012500 false bits. -/
example : (List.replicate 82012500 false).length =
      membershipBound.eval (encDecision zeroWidth).length ∧
    verifyR (zeroWidth, List.replicate 82012500 false) = true := by
  have h := exact_certificate (x := zeroWidth) (z := []) (l := 44) (b := 82012500)
    (by decide +kernel) (by norm_num) (by decide +kernel)
  rwa [List.nil_append] at h

/-- One vertex on each side needs 860934412 false bits after the witness. Both verifiers accept
this certificate. -/
example : (singletonWitness ++ List.replicate 860934412 false).length =
      membershipBound.eval (encDecision singletonPair).length ∧
    verifyR (singletonPair, singletonWitness ++ List.replicate 860934412 false) = true ∧
    verifyM (singletonPair, singletonWitness ++ List.replicate 860934412 false) = true := by
  have h := exact_certificate (x := singletonPair) (z := singletonWitness) (l := 80)
    (b := 860934412) (by decide +kernel) (by norm_num [singletonWitness]) singleton_accepted
  refine ⟨h.1, h.2, ?_⟩
  rw [verifyM, h.2, show validMerge singletonPair = true by decide +kernel, Bool.true_and]

/-! ### The reduction from 3-Partition -/

open Cslib.Complexity

/-- Six items of size two in two groups with target six. -/
private def equalItems : ThreePartitionInstance := ⟨[2, 2, 2, 2, 2, 2], 2, 6⟩

/-- Three items always have the sum twelve or fourteen, and never the target thirteen. -/
private def unsolvable : ThreePartitionInstance := ⟨[4, 4, 4, 4, 4, 6], 2, 13⟩

private theorem equalItems_mem : equalItems ∈ ThreePartition :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, fun i => ⟨i.val / 3, by
    have : i.val < 6 := i.isLt
    change i.val / 3 < 2
    omega⟩, by unfold IsThreePartition; decide⟩

private theorem unsolvable_valid : ThreePartitionInstance.Valid unsolvable :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem unsolvable_size (i : Fin unsolvable.numbers.length) :
    unsolvable.numbers[i] = 4 + if i.val = 5 then 2 else 0 := by
  revert i
  decide

private theorem unsolvable_not_mem : unsolvable ∉ ThreePartition := by
  rintro ⟨h, assign, hassign⟩
  have hsum : _ = 13 := hassign ⟨0, h.numGroups_pos⟩
  have hcard := fiber_card_eq_three h hassign ⟨0, h.numGroups_pos⟩
  simp only [unsolvable_size, Finset.sum_add_distrib, Finset.sum_const, hcard, Finset.sum_ite,
    smul_eq_mul] at hsum
  omega

private theorem toTrees_equalItems :
    toTrees equalItems = writeDecision levels0345 (early (blocks equalItems.numbers)).layers
      (late (bins 2 6)).layers TDA.Reeb.Complexity.unitRadius := rfl

private theorem toTrees_unsolvable :
    toTrees unsolvable = writeDecision levels0345 (early (blocks unsolvable.numbers)).layers
      (late (bins 2 13)).layers TDA.Reeb.Complexity.unitRadius := rfl

/-- The solvable instance gives an accepted pair in both languages. -/
example : toTrees equalItems ∈ reebProblem ∧ toTrees equalItems ∈ mergeProblem :=
  ⟨(toTrees_reeb _).1 equalItems_mem, (toTrees_merge _).1 equalItems_mem⟩

/-- Both readers recover the trees of the items and the bins, the four heights and radius one. -/
example :
    readR (toTrees equalItems) = some ⟨3, levels0345, (early (blocks equalItems.numbers)).layers,
      (late (bins 2 6)).layers, TDA.Reeb.Complexity.unitRadius⟩ ∧
    readM (toTrees equalItems) = some ⟨3, levels0345, early (blocks equalItems.numbers),
      late (bins 2 6), TDA.Reeb.Complexity.unitRadius⟩ ∧
    fourHeightUnitRadius (toTrees equalItems) := by
  rw [toTrees_equalItems]
  exact ⟨readR_writeDecision _ _ _ _, readM_writeDecision _ _ _ _, _, _,
    readR_writeDecision _ _ _ _⟩

/-- The valid instance without a solution gives a rejected pair in both languages. The pair is the
one of its own items and bins. -/
example :
    toTrees unsolvable ∉ reebProblem ∧ toTrees unsolvable ∉ mergeProblem ∧
    readM (toTrees unsolvable) = some ⟨3, levels0345, early (blocks unsolvable.numbers),
      late (bins 2 13), TDA.Reeb.Complexity.unitRadius⟩ :=
  ⟨fun h => unsolvable_not_mem ((toTrees_reeb _).2 h),
    fun h => unsolvable_not_mem ((toTrees_merge _).2 h),
    toTrees_unsolvable ▸ readM_writeDecision _ _ _ _⟩

private theorem fixedNoCode_eq_write :
    fixedNoCode = writeDecision levels0345 (early (blocks [2])).layers (late (bins 2 1)).layers
      TDA.Reeb.Complexity.unitRadius := rfl

/-- Both readers accept the fixed code of the invalid instances. -/
example :
    readR fixedNoCode = some ⟨3, levels0345, (early (blocks [2])).layers,
      (late (bins 2 1)).layers, TDA.Reeb.Complexity.unitRadius⟩ ∧
    readM fixedNoCode = some ⟨3, levels0345, early (blocks [2]), late (bins 2 1),
      TDA.Reeb.Complexity.unitRadius⟩ := by
  rw [fixedNoCode_eq_write]
  exact ⟨readR_writeDecision _ _ _ _, readM_writeDecision _ _ _ _⟩

/-- No items and no groups, an item of size zero, an item at the lower bound, and an item at the
upper bound: each instance is invalid and gives the fixed code, which both languages reject. -/
example : ∀ x ∈ ([⟨[], 0, 0⟩, ⟨[0, 1, 2], 1, 3⟩, ⟨[2, 3, 3], 1, 8⟩, ⟨[3, 3, 3, 3, 3, 5], 2, 10⟩] :
      List ThreePartitionInstance),
    toTrees x = fixedNoCode ∧ toTrees x ∉ reebProblem ∧ toTrees x ∉ mergeProblem := by
  have hmem : (⟨[], 0, 0⟩ : ThreePartitionInstance) ∉ ThreePartition :=
    fun h => absurd h.1.numGroups_pos (by decide)
  have hcode : toTrees ⟨[], 0, 0⟩ = fixedNoCode := rfl
  have hreeb : fixedNoCode ∉ reebProblem := fun h => hmem ((toTrees_reeb _).2 (hcode ▸ h))
  have hmerge : fixedNoCode ∉ mergeProblem := fun h => hmem ((toTrees_merge _).2 (hcode ▸ h))
  have hall {x : ThreePartitionInstance} (h : toTrees x = fixedNoCode) :
      toTrees x = fixedNoCode ∧ toTrees x ∉ reebProblem ∧ toTrees x ∉ mergeProblem :=
    ⟨h, h ▸ hreeb, h ▸ hmerge⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨hall rfl, hall rfl, hall rfl, hall rfl⟩

end TDAFrontier.Reeb.Examples
