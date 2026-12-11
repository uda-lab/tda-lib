# Finite-sample confidence for Rips diagrams

A finite random sample can miss part of the support of its distribution. A finite
cover converts this geometric failure into a union of events with explicit iid
probabilities. Rips stability then bounds the probability that the sample's
persistence diagram is far from the diagram of the support itself.

## Objects and assumptions

Let `K` be a nonempty compact metric space and let `μ` be a Borel probability
measure with support equal to `K`. Fix a field `k` and a homological degree
`q ≥ 0`. Write `D_q(K)` for the canonical locally finite decorated diagram of
the existing Rips persistence module. Rips time is diameter: an edge enters at
its length. The diagram includes essential bars.

Draw an ordered tuple of `n ≥ 1` independent points with law `μ`. Its finite
range `S_n` is the sample metric space. Repeated draws give one vertex in this
range; the sampling law remains the product measure with replacement.

For `r > 0`, choose a finite nonempty set `C ⊆ K` whose open balls of radius
`r/2` cover `K`, and put

\[
  \beta=\min_{c\in C}\mu(B(c,r/2)).
\]

Full support and the positive radius imply `0 < β ≤ 1`. Compactness guarantees
that such a finite cover exists. The cover and its ball masses are fixed inputs,
not estimates computed from the observed tuple.

## Probability bound

The confidence estimate is

\[
 \mathbb P\!\left[d_B(D_q(S_n),D_q(K))>2r\right]
 \le |C|(1-\beta)^n.
\]

The inequality bounds the `iidMeasure μ n` measure of the strict exceedance set by
the missed-cover estimate. The bound is expressed in `ℝ≥0∞`.

The compact-support formulation starts with a Borel probability measure on a
second-countable metric space and assumes its support is compact. Second countability
gives full measure of the support, so almost every tuple lies in it.

## Proof and measurability

For each center `c`, the event that every draw misses `B(c,r/2)` has probability
`(1 − μ(B(c,r/2)))^n`. These events are measurable finite product boxes.
The finite union bound gives the sum of their probabilities, bounded by
`|C|(1 − β)^n`.

If every cover ball is hit, each point of `K` is within `r` of a sampled point:
go first to a cover center and then to a draw in its ball. Since the sample lies
in `K`, its Hausdorff distance from `K` is at most `r`. The existing q-tame Rips
Hausdorff theorem gives the factor-two diagram bound.

For a Borel metric ambient space with second-countable topology, the finite
product σ-algebra is the Borel σ-algebra of the tuple topology.
The sample-diagram map is two-Lipschitz for the tuple maximum metric and the
locally finite diagram's extended bottleneck pseudometric. Distance to a fixed target
diagram is continuous, so its strict exceedance set is measurable on the full
tuple space by `measurableSet_bottleneck_qTameSampleDiagram_gt`.

## Applying the Lean API

Import `TDA.Persistence.RipsSamplingConfidence`; the declarations below are in
`TDA.Persistence.Rips`. All three bounds use `[MetricSpace X] [MeasurableSpace X]
[BorelSpace X]`, a coefficient field and a finite nonempty center index type.
The compact-support inequality and measurability results also use `[SecondCountableTopology X]`.
The ordered theorems and the general measurability theorem also take an auxiliary
`[LinearOrder X]` independent of the metric. The order-free theorems use
`qTameSampleDiagramOrderFree` for the sample. The sample and target diagrams agree with
their ordered counterparts for every supplied order, by `qTameSampleDiagramOrderFree_eq`,
`qTameLocallyFiniteDiagramOrderFree_eq` and `qTameCompactCarrierDiagramOrderFree_eq`.

- For samples whose type `X` is the whole carrier, use
  `measure_bottleneck_qTameSampleDiagram_gt_le`. Supply nonemptiness of `X` and
  `TotallyBounded (Set.univ : Set X)`. The centers have type `c : C → X`.
  The order-free version `measure_bottleneck_qTameSampleDiagramOrderFree_gt_le` uses
  `qTameLocallyFiniteDiagramOrderFree` on `X`.
- For ambient samples compared with a specified carrier, use
  `measure_bottleneck_qTameSampleDiagram_carrier_gt_le`. Supply `[Nonempty K]` and
  `TotallyBounded (Set.univ : Set K)` on the subtype, and supply `MeasurableSet K`
  and `(μ : Measure X) K = 1`. The centers have type `c : C → K`.
  The order-free version `measure_bottleneck_qTameSampleDiagramOrderFree_carrier_gt_le`
  uses `qTameLocallyFiniteDiagramOrderFree` on `K`.
- For ambient samples compared with their compact support, use
  `measure_bottleneck_qTameSampleDiagram_support_gt_le`. Supply compactness of
  `(μ : Measure X).support`; the centers have type
  `c : C → (μ : Measure X).support`. The theorem supplies the support's
  full-measure fact internally. The order-free version
  `measure_bottleneck_qTameSampleDiagramOrderFree_support_gt_le` uses
  `qTameCompactCarrierDiagramOrderFree` on the support.

In all three routes, the caller provides `0 < n`, the degree, `0 < r`, and the
condition that every carrier point is at distance strictly less than `r/2` from some
center. The minimum ball probability
in the bound is `TDA.Probability.finiteCoverMass` for those balls.
See the [theorem headers](../../TDA/Persistence/RipsSamplingConfidence.lean)
for the complete inputs and the standalone
[`unitInterval_confidence` fixture](../../TDA/Persistence/RipsSamplingConfidenceExamples.lean)
for an application on an infinite compact carrier.

## Source relationship

[Fasy et al., Lemma 4 and its proof](https://arxiv.org/html/1303.7117v3)
use finite-cover miss probabilities to control Hausdorff error, then specialize
to manifold covering and mass estimates. The result here retains the explicit
finite cover and minimum mass, and applies diameter-scale Rips stability.
The paper's distance-function/offset diagrams have factor one; the Rips estimate
here has factor two. This result supplies no manifold covering-number estimate,
density estimator, or data-dependent confidence radius.

The implementation is in `Probability/SamplingCoverage`,
`Persistence/LocallyFiniteDiagramBottleneckLaws`, and
`Persistence/RipsSamplingConfidence`. It uses the existing canonical q-tame
diagram directly and does not require a finite-constructible identification.
