# Finite H₀ lifetimes and spanning-tree weight

Let `G` be a finite connected simple graph and let `w : G.edgeSet → ℝ` be
nonnegative. The graph complex contains every vertex as a zero-dimensional face
and each graph edge as a one-dimensional face. `edgeSetWeightFilter` assigns
grade zero to vertices and grade `w e` to each edge `e`. Its sublevel at `t`
contains exactly the edges of weight at most `t`.

The Lean filtration interface takes `V` with a `LinearOrder`, used by the
ordered-face representation of graph edges. Every finite vertex type admits
such an order.

The sorted edge list orders by weight and then by the finite enumeration of
`G.edgeSet`. Kruskal accepts an edge when its endpoints are not already
connected by accepted edges. The resulting graph is a spanning tree when `G` is
connected, and `kruskalGraph_isMinimumSpanningTree` proves its weight is no
greater than that of any spanning tree. A supplied spanning tree entails that
`G` is connected, so the comparison theorem derives this fact from the tree.

For every real threshold `t`, `kruskalThreshold_component_count` states

```text
Nat.card (weightThresholdGraph G w t).ConnectedComponent
  = 1 + ((kruskalAccepted G w).filter (fun e => t < w e)).card.
```

For each positive edge weight `a`, finiteness lets us choose `r < a` with no
edge weight in `(r, a)`. The corollary
`kruskalThreshold_component_count_drop_at_weight` states that the component
count at `r` equals the count at `a` plus the number of accepted edges of weight
`a`. This recovers the multiplicity of each tied positive death grade.

For `t < 0`, the threshold graph retains every vertex and has no edges, while
the filtration sublevel is empty. The barcode proof handles this negative
source-grade case separately.

This count determines the ordinary degree-zero sublevel diagram. It contains
one essential class born at zero, representing `[0, ∞)`, and, with multiplicity,
the diagram point `(0, w e)` for each accepted edge with positive weight. This
point represents the half-open interval `[0, w e)`. An accepted edge of weight
zero contributes no finite interval, and the essential class is excluded from
the finite persistence sum. Thus
`totalPersistence_one_eq_kruskalAccepted_weight` identifies the sum of finite
bar lengths with the sum of accepted edge weights. For any `T ≤ G`,
`spanningTreeWeight_eq_edgeFinset_sum` expresses `spanningTreeWeight G w T` as
the sum of inherited weights over the attached finite edge set of `T`, using the
caller's `[Fintype T.edgeSet]` instance. The theorem
`totalPersistence_one_eq_mst_weight` identifies the finite H₀ bar sum with the
Kruskal minimum spanning-tree weight. The theorem
`totalPersistence_one_le_spanningTreeWeight` compares the finite bar sum with
every spanning tree of `G`, deriving the graph's connectedness from that tree.

The tie fixture uses the complete graph on three vertices with edge weights
`w(01) = 1`, `w(12) = 1`, and `w(02) = 2`. Its ordinary H₀ diagram has one
essential class and two finite bars dying at grade one; its finite persistence
sum and minimum spanning-tree weight are both two. The result does not depend
on which of the two equal-weight edges Kruskal processes first.
The all-zero weighting of the complete graph on two vertices gives only its
essential class, as stated by `zeroWeight_edges_produce_no_finite_bar`.

Issue #1415 cites Hiraoka–Shirai, Theorem 1.1, as background; its bibliographic
record is [HS17-v1](references.md#HS17-v1). This note describes the library
statements and does not claim a comparison with the article. Random-graph
expectations and the ζ(3) limit are outside this Issue.
