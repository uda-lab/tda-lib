# Weak-pair rank erosion

The persistence-module and coordinate-reindexing conventions are stated in
[multiparameter-foundations.md](multiparameter-foundations.md#library-conventions-used-by-the-statement).

Let $M,N$ be persistence modules on $\mathbb R^n$ over a field $k$, with
finite-dimensional fibers. The current API permits every $n\in\mathbb N$,
including $n=0$. Write $r_M(a,b)$ for the dimension of the image of the actual
structure map $M(a)\to M(b)$, where $a\le b$ coordinatewise.

## Choosing a result

This note is the reference for the rank-erosion API. The table routes a task to the
declarations that settle it; the sections that follow state the exact hypotheses.

| Task | Use | Scope |
|---|---|---|
| Compare ranks at a radius | `RankErosion`, `rankErosionDistance` | field-valued `PModule.{u,0,u}` on `Fin n → ℝ`; weak pairs, diagonal included; `Module.finrank` ranks, so finite-dimensional fibers are the intended scope |
| Use only product-strict pairs | `StrictRankErosion`, `strictRankErosionDistance`, `RankErosion.strict`, `StrictRankErosion.rankErosion_add`, `strictRankErosionDistance_eq_rankErosionDistance` | equal distances for $n>0$ and finite-dimensional fibers; with $n=0$ the strict distance is $0$ (`strictRankErosionDistance_fin_zero`) |
| Bound erosion by interleaving | `CoordinateInterleaving.rankErosion`, `rankErosionDistance_le_coordinateInterleavingDistance` | finite-dimensional fibers of both modules (`∀ p, FiniteDimensional k (M.obj p)` and the same for `N`); no attainment assumption |
| Turn a failed test into a lower bound | `le_rankErosionDistance_of_not_rankErosion` (non-strict); `GradedFree.finitelyPresented_lt_rankErosionDistance_of_not_rankErosion`, `GradedFree.finitelyPresented_rankErosion_failure_certificate` (strict, $\varepsilon<d_E\le d_I$) | non-strict: finite-dimensional fibers of both modules; strict: `GradedFree.FinitelyPresented.{u,0,0}` presentations of both modules |
| Attainment, closed radii, distance zero | `GradedFree.finitelyPresented_rankErosionDistance_le_iff_rankErosion`, `GradedFree.finitelyPresented_rankErosion_at_distance`, `GradedFree.finitelyPresented_rankErosion_parameters_eq_Ici`, `GradedFree.finitelyPresented_isClosed_rankErosion_parameters`, `GradedFree.finitelyPresented_rankErosionDistance_eq_zero_iff` | `GradedFree.FinitelyPresented.{u,0,0}`; distance zero is equality of weak-pair ranks, not isomorphism |
| Fixed-radius strict and weak agreement | `GradedFree.finitelyPresented_strictRankErosion_iff_rankErosion` | finitely presented, `[NeZero n]` |
| Infinite-dimensional images | `eRankOfStructureMap`, `ERankErosion`, `eRankErosionDistance`, `eRankErosionDistance_le_coordinateInterleavingDistance` | no finiteness; every infinite cardinal becomes $\top$; `eRankOfStructureMap` is universe-polymorphic, `ERankErosion` takes `PModule.{u,0,u}` |
| q-tame inputs | `PModule.QTame` (one parameter), `PModule.CoordQTame` (several) | strictness in every coordinate; erosion test domains unchanged |
| Decide erosion for concrete data | `F2GridRep.runErosion`, `F2GridRep.runErosion_eq_pass_certificate`, `F2GridRep.runErosion_eq_fail_certificate` | valid F₂ grid representations and a rational radius; certifies their grid Kan extensions |
| Decide erosion for two rationally graded complexes | `RatGradedInput.runErosion`, `RatGradedInput.runErosion_eq_pass_certificate`, `RatGradedInput.runErosion_eq_fail`, `RatGradedInput.runErosion_eq_fail_certificate` | valid inputs, one degree, F₂, a rational radius; certifies the actual homology modules |
| Finite graded homology | [Bounds and exact comparisons][finite-graded-erosion] | Grade errors |

[finite-graded-erosion]: #finite-graded-simplicial-homology

For two uniform scalings of the tetrahedron-boundary module, use
`RankResolutionDegreeTwoSimplicial.eRankErosionDistance_scaledHomology_const`.

[What is not provided](#what-is-not-provided) lists what is not supplied.

## The predicate and distance

For a finite nonnegative radius $\varepsilon$, `RankErosion ε M N` means

$$r_M(a-\varepsilon\mathbf1,b+\varepsilon\mathbf1)\le r_N(a,b),
\qquad
r_N(a-\varepsilon\mathbf1,b+\varepsilon\mathbf1)\le r_M(a,b)
\quad\text{for every }a\le b.$$

These are **weak pairs**: $a=b$ is included, and $r_M(a,a)=\dim_k M(a)$.
The diagonal is significant, not an omitted endpoint convention. When $n=0$,
the grade set has one element and these diagonal tests still compare the fibers;
a convention using only strict pairs would have no tests.

`erosionLower` and `erosionUpper` implement the two shifts.
`rankOfStructureMap_four_point` proves that widening an interval does not
increase its rank. This yields `RankErosion.refl` and `RankErosion.mono`; symmetry and
composition are `RankErosion.symm` and `RankErosion.trans`.

`rankErosionDistance` is the extended infimum of the admissible finite radii:

$$d_E(M,N)=\inf\{\varepsilon\ge0:\operatorname{RankErosion}(\varepsilon,M,N)\}.$$

An empty admissible set gives infinity. `rankErosionDistance_self`,
`rankErosionDistance_comm` and `rankErosionDistance_triangle` give the extended
pseudometric laws; these three statements need no finiteness hypothesis. A supplied predicate
witness gives an upper bound through `rankErosionDistance_le_of_erosion`.
The definition uses `Module.finrank`, which is zero on infinite-dimensional
spaces; it must not be read as a cardinal-rank theory without finiteness. The
[extended image rank](#extended-image-rank) below is the rank that does not
collapse an infinite image to zero.

## Extended image rank

`eRankOfStructureMap M hab` is `Cardinal.toENat` of the cardinal rank of the
structure map at $a\le b$: the dimension of its image when that is finite, and
$\top$ when the image is infinite-dimensional. Every infinite cardinal is
collapsed to $\top$, so distinct infinite dimensions are not distinguished
(`continuumConst_collapse`: constant modules of dimensions $\aleph_0$ and
$\mathfrak c$). The choice of $\mathbb N_\infty$ over cardinals is recorded on
[the extension proposal](https://github.com/uda-lab/tda-lib/issues/865); it
follows Mathlib's `Matrix.eRank`. The definition and its laws are stated for an
arbitrary index preorder and carrier universe; extended ranks of modules in
different universes are compared without lifting (`eRank_infiniteLarge`).

For every module, with no finiteness hypothesis:

- `eRankOfStructureMap_trans_le_left`, `eRankOfStructureMap_trans_le_right`
  and `eRankOfStructureMap_four_point`: composing or widening does not increase
  the rank;
- `eRankOfStructureMap_self` (fiber dimension on the diagonal),
  `eRankOfStructureMap_zero`, `eRankOfStructureMap_eq_top_iff` and
  `eRankOfStructureMap_iso`.

`rankOfStructureMap_eq_toNat_eRankOfStructureMap` states that the `ℕ`-valued
rank is the truncation sending $\top$ to $0$.
`eRankOfStructureMap_eq_rankOfStructureMap_of_finiteDimensional` (finite-dimensional
image) and `eRankOfStructureMap_eq_rankOfStructureMap_of_finiteDimensional_source`
(finite-dimensional source fiber) identify the two ranks, and
`eRankOfStructureMap_le_eRankOfStructureMap_iff` identifies their comparisons
when both source fibers are finite-dimensional, and
`eRankOfStructureMap_le_eRankOfStructureMap_iff_of_finiteDimensional` when both
images are. The examples
(`TDA.Persistence.StructureMapERankExamples`) show that a
countably-infinite-dimensional constant module has the `ℕ`-valued ranks of the
zero module, so `RankErosion 0` holds between them
(`rankErosion_zero_infinite`), while its extended ranks are $\top$
(`infinite_vs_zero`). Erosion on the extended rank is in
[the next section](#erosion-on-extended-ranks).

When to use it. `rankOfStructureMap` is `Module.finrank`, which sends an
infinite-dimensional image to $0$: an infinite constant module against zero passes
the `ℕ`-valued test at radius zero, as above. That example illustrates the
`finrank` truncation, not the collapse to $\top$. The extended rank keeps the
infinite image, and the same comparison has extended distance $\top$
(`ERankErosionExamples.infinite_vs_zero_distance`). The collapse is that distinct
infinite dimensions become equal: constant modules of dimensions $\aleph_0$ and
$\mathfrak c$ have equal extended ranks (`continuumConst_collapse`). The two
theories agree on pointwise finite-dimensional modules
(`eRankErosion_iff_rankErosion`, `eRankErosionDistance_eq_rankErosionDistance`);
without that hypothesis they can differ, as in the comparison just described and in
`ERankErosionExamples.split_line_eRankErosion_not_rankErosion`.

## Erosion on extended ranks

`ERankErosion ε M N` (`TDA.Persistence.ERankErosion`) is `RankErosion ε M N`
with `rankOfStructureMap` replaced by `eRankOfStructureMap`: the same weak
pairs $a\le b$, the same widened pair from $a-\varepsilon$ to $b+\varepsilon$
and both directions. `eRankErosionDistance` is the infimum in
$[0,\infty]$ of its admissible radii. For every number of parameters, every
field and every module, with no finiteness hypothesis:

- `ERankErosion.mono` (larger radii), `ERankErosion.refl`, `ERankErosion.symm`
  and `ERankErosion.trans` (radii add); `eRankErosion_zero_iff` (radius zero is
  equality of all weak-pair extended ranks, diagonal included);
- `eRankErosionDistance_self`, `eRankErosionDistance_comm` and
  `eRankErosionDistance_triangle`, so the distance is an extended pseudometric;
  `eRankErosionDistance_le_of_erosion`,
  `le_eRankErosionDistance_of_not_eRankErosion` and
  `eRankErosionDistance_eq_top_iff`;
- `CoordinateInterleaving.eRankErosion` and
  `eRankErosionDistance_le_coordinateInterleavingDistance`: the extended
  distance is at most the coordinate interleaving distance. The proof reuses the
  factorization `CoordinateInterleaving.factor_structureMap` of the next section
  and Mathlib's `LinearMap.rank_comp_le_left/right`.

`RankErosion.refl`, `RankErosion.mono` and
`le_rankErosionDistance_of_not_rankErosion` assume finite-dimensional fibers;
their extended analogues do not. On pointwise finite-dimensional modules
`eRankErosion_iff_rankErosion` and
`eRankErosionDistance_eq_rankErosionDistance` identify the predicate and the
distance with `RankErosion` and `rankErosionDistance`.

Without finite dimensionality the predicates are incomparable. The examples
(`TDA.Persistence.ERankErosionExamples`) show both failures.
`ephemeralInfinite` has fiber `ℕ →₀ ℚ` at every grade and zero maps between
distinct grades; `RankErosion 0` holds between it and zero
(`ephemeralInfinite_rankErosion_zero`), while `ERankErosion 0` fails on the
diagonal. With at least one coordinate, `ERankErosion` holds against zero at
every positive radius, so the extended distance is $0$ and is not attained
(`ephemeralInfinite_eRankErosionDistance`). With no coordinate it fails at every
radius, and the extended distance is $\top$
(`ephemeralInfinite_eRankErosionDistance_fin_zero`). The infinite constant
module against zero has extended distance $\top$ and `ℕ`-valued distance $0$
(`infinite_vs_zero_distance`). Conversely, `split`, with fiber
$\mathbb Q\times(\mathbb N\to_0\mathbb Q)$, the identity on the diagonal and
`inl ∘ fst` between distinct grades, satisfies `ERankErosion` against the
one-dimensional constant module at every positive radius, while `RankErosion`
fails, because its `ℕ`-valued diagonal rank is $0$
(`split_line_eRankErosion_not_rankErosion`). On pointwise finite-dimensional
inputs the distances agree: `line_vs_zero_distance` (both $\top$) and
`closedBox_eRankErosionDistance` (the finite value $c$ for the closed box).

Distance $0$ does not imply erosion at radius $0$, nor an isomorphism. Since
every infinite cardinal is collapsed to $\top$, constant modules of different
infinite dimensions are at extended distance $0$ although no interleaving
exists; this is not formalized. No strict-pair extended predicate is supplied.

The predicate and distance are stated for `PModule.{u,0,u}`, as `RankErosion`
and `CoordinateInterleaving.factor_structureMap` are. This deliberately departs
from the remark in the
[rank-codomain decision](https://github.com/uda-lab/tda-lib/issues/865#issuecomment-7056569407)
that the general laws need not be universe-restricted, so that the existing
factorization is reused unchanged. Lifting it later only generalizes the
signature of `factor_structureMap`.

### One parameter: q-tame modules and real interleavings

`TDA.Persistence.ERankQTame` connects the one-parameter `PModule.QTame` and
real interleavings with the extended rank. `eRankOfStructureMap_ne_top_iff`
(in `StructureMapERank`) says that the extended rank is finite exactly when the
image is finite-dimensional. A real module is q-tame exactly when every
structure map across a strict inequality has finite extended rank
(`PModule.qTame_iff_eRankOfStructureMap_ne_top`), and exactly when its
one-coordinate module `CoordinateRealBridge.fromReal M` has finite extended
rank on every strict pair of the product order on `Fin 1 → ℝ`
(`PModule.qTame_iff_eRankOfStructureMap_fromReal_ne_top`, with the consumers
`PModule.QTame.eRankOfStructureMap_ne_top` and
`PModule.QTame.eRankOfStructureMap_fromReal_ne_top`). With one coordinate,
strictness in the product order and in every coordinate coincide.

For a real `ε`-interleaving `i` of `M` and `N`,
`RealInterleaving.eRankOfStructureMap_le_toENat_rank` bounds the extended rank
of the structure map of `M` from $a$ to $(a+\varepsilon)+\varepsilon$ by the
extended dimension of the middle fibre `N.obj (a + ε)`, with no finiteness
hypothesis, and `RealInterleaving.eRankOfStructureMap_ne_top` is the local
finite-image bound: that rank is finite when the middle fibre is
finite-dimensional. Its `finrank` sibling
`finrank_range_structureMapLinear_le_of_realInterleaving`
(`RealInterleavingRankObstruction`) states the grade inequality as
`t ≤ t + ((ε + ε : ℝ≥0) : ℝ)`, while the extended statements use
`a ≤ (a + ε) + ε`, as `RealInterleaving.finiteDimensional_range_structureMap`
does. Through `CoordinateRealBridge.toCoordinate`, a real interleaving gives
extended-rank erosion of the one-coordinate modules
(`RealInterleaving.eRankErosion`), and
`eRankErosionDistance_fromReal_le_realInterleavingDistance` bounds their
extended erosion distance by `realInterleavingDistance`. These two are stated
at `PModule.{u,0,u}`, as `ERankErosion` is, while the q-tame and local-bound
statements are at `PModule.{u,0,w}`.

The examples (`TDA.Persistence.ERankQTameExamples`) use `realEphemeral`, the
one-coordinate `ephemeralInfinite` read on the real line: fibre
`ℕ →₀ ℚ` at every grade and zero maps across strict inequalities. It is q-tame
and not pointwise finite-dimensional (`realEphemeral_qTame_not_pfd`). Its
one-coordinate module has extended rank $\top$ on the diagonal
(`eRank_fromReal_realEphemeral_self`), so the strictness hypothesis cannot be
dropped. It is interleaved with zero at every positive radius
(`nonempty_realInterleaving_realEphemeral_zero`), so the local bound applies
through the zero middle fibre although every fibre of `realEphemeral` is
infinite-dimensional.

For two or more parameters "strict" can mean the strict product order
($a\le b$, $a\ne b$) or strictness in every coordinate, and these differ:
$(0,0)$ and $(1,0)$ form a strict pair of the first kind but not of the second.
The next subsection records the owner's choice for q-tameness.

### Several parameters: coordinatewise q-tameness

The owner ruling on the proposal
([#865, comment 7057836908](https://github.com/uda-lab/tda-lib/issues/865#issuecomment-7057836908))
fixes two different strictness conventions for two different purposes:

- **q-tameness uses strictness in every coordinate.** A module is
  coordinatewise q-tame when every structure map from $a$ to $b$ with
  $a_i<b_i$ for every $i$ has finite-dimensional image.
- **Erosion test domains are unchanged.** `RankErosion` and `ERankErosion`
  test every weak pair; `StrictRankErosion` tests the strict pairs of the
  product order.

So an axis-parallel pair such as $(0,0)\le(1,0)$ is still a test pair of strict
erosion, but q-tameness need not make its image finite.

`TDA.Persistence.CoordinateQTame` defines `PModule.CoordQTame` on
`Fin n → ℝ` with the hypothesis `∀ i, a i < b i`, not the Pi order `a < b`,
which is product-strict. It is equivalent to finite extended rank on those pairs
(`PModule.coordQTame_iff_eRankOfStructureMap_ne_top`) and to finite image, or
finite extended rank, of every positive diagonal shift from $a$ to
$a+\delta\cdot\mathbf 1$, $\delta>0$
(`PModule.coordQTame_iff_finiteDimensional_translation`,
`PModule.coordQTame_iff_eRankOfStructureMap_translation_ne_top`): every
coordinatewise-strict pair lies above such a shift
(`CoordinateShift.exists_pos_translation_le`). The consumers are
`PModule.CoordQTame.eRankOfStructureMap_ne_top` and
`PModule.CoordQTame.eRankOfStructureMap_translation_ne_top`; pointwise
finite-dimensional modules qualify (`PModule.coordQTame_of_finiteDimensional`).
With one coordinate the notion is `PModule.QTame` of the real module
(`PModule.qTame_iff_coordQTame_fromReal`).

With no coordinate, `Fin 0 → ℝ` has one point and the condition `∀ i, a i < b i`
holds vacuously, so the diagonal pair is tested and every diagonal shift is the
identity: `PModule.coordQTame_fin_zero_iff` identifies coordinatewise
q-tameness with pointwise finite dimensionality. The strict product order is
empty there, so a product-strict condition would instead be vacuous. The ruling
decides the case of at least one coordinate; the definition is kept for every
`n`, with this reduction recorded rather than excluded.

For a coordinate `ε`-interleaving of `M` and `N`,
`CoordinateInterleaving.eRankOfStructureMap_le_toENat_rank` bounds the extended
rank of the doubled-shift map of `M` (at `CoordinateInterleaving.twice_le ε a`)
by the extended dimension of the middle fibre `N.obj (translation ε a)`, and
`CoordinateInterleaving.eRankOfStructureMap_ne_top` is the local finite-image
bound when that fibre is finite-dimensional. Both are at `PModule.{u,0,w}`.
`CoordinateInterleaving.eRankOfStructureMap_le_of_translation_le` is the
extended-rank form of `CoordinateInterleaving.factor_structureMap`, and
`CoordinateInterleaving.eRankOfStructureMap_ne_top_of_coordQTame` deduces: if
`N` is coordinatewise q-tame, every structure map of `M` whose gap exceeds
$2\varepsilon$ in every coordinate has finite extended rank. The gap must be
strict, since the map factors through the map of `N` from $a+\varepsilon$ to
$b-\varepsilon$, which must be coordinatewise strict; an example in
`CoordinateQTameExamples` (radius `0`, `fromReal realEphemeral` interleaved
with itself, the diagonal pair) shows that the non-strict version is false.
These two are at `PModule.{u,0,u}`, as `factor_structureMap` is. Nothing is
claimed about coordinatewise q-tameness of an interleaved module itself.

The examples (`TDA.Persistence.CoordinateQTameExamples`) use `axisEphemeral`,
`realEphemeral` pulled back along the second coordinate of `Fin 2 → ℝ`: fibre
`ℕ →₀ ℚ` everywhere, the identity when the second coordinates agree, zero when
the second coordinate increases. Every coordinatewise-strict pair increases the
second coordinate, so it is coordinatewise q-tame
(`axisEphemeral_coordQTame`), while no fibre is finite-dimensional. The pair
from the origin to the first unit vector is product-strict
(`axisLow_lt_axisHigh`) but not coordinatewise strict
(`not_forall_axisLow_lt_axisHigh`), and its map is the identity of `ℕ →₀ ℚ`,
of extended rank $\top$ (`eRank_axisEphemeral_axis`), so the product-strict
finiteness condition fails (`axisEphemeral_not_forall_lt_eRank_ne_top`). The
pair is a test pair of `StrictRankErosion`, but that predicate uses the
`ℕ`-valued `finrank`, where this pair's rank collapses to `0`; only
`ERankErosion` sees $\top$. Against zero, the extended test at radius `0` fails
at this pair (`axisEphemeral_axis_not_eRank_le_zero`; the diagonal fails as
well), and extended-rank erosion holds at every positive radius, so the
extended distance is `0` and not attained
(`axisEphemeral_eRankErosionDistance`). With one coordinate
`fromReal realEphemeral` is coordinatewise q-tame; with no coordinate the
infinite ephemeral module is not (`ephemeralInfinite_fin_zero_not_coordQTame`).

The convention choice is the ruling's. The ruling states that it agrees with
[Bauer–Gusel–Scoccola, §2](references.md#BGS26-v1); that agreement was not
verified in the library. Everything in this subsection is a library derivation
attributed to no numbered result.

Two pair sets occur. `RankErosion` and `ERankErosion` test weak pairs $a\le b$, and
`StrictRankErosion` tests product-strict pairs $a\le b$, $a\ne b$. Both sets contain
axis-parallel pairs, such as the pair from $(0,0)$ to $(1,0)$. `PModule.CoordQTame`
constrains only pairs with $a_i<b_i$ in every coordinate, equivalently positive
diagonal shifts (`PModule.coordQTame_iff_eRankOfStructureMap_translation_ne_top`),
so it does not constrain axis-parallel pairs. In
`TDA.Persistence.CoordinateQTameExamples`, `axisEphemeral` is coordinatewise q-tame
(`axisEphemeral_coordQTame`), its axis-parallel map has extended rank $\top$
(`eRank_axisEphemeral_axis`), and its extended erosion distance to zero is $0$
without being attained (`axisEphemeral_eRankErosionDistance`). For one parameter see
`PModule.qTame_iff_coordQTame_fromReal`; with no coordinate,
`PModule.coordQTame_fin_zero_iff`.

## Stability from actual interleavings

An actual coordinate $\varepsilon$-interleaving factors the widened structure
map through the other module's unshifted map:

$$M(a-\varepsilon\mathbf1)\longrightarrow N(a)
\longrightarrow N(b)\longrightarrow M(b+\varepsilon\mathbf1).$$

The outside arrows are interleaving components. Naturality and the double-shift
equations identify the composite with the original structure map, rather than
assuming a rank inequality. The reverse interleaving gives the other inequality.
`CoordinateInterleaving.factor_structureMap` supplies this factorization;
`CoordinateInterleaving.rank_erosion_le` and `CoordinateInterleaving.rankErosion`
extract the rank comparisons for pointwise finite-dimensional modules.
Passing to infima proves

$$d_E(M,N)\le d_I(M,N)$$

as `rankErosionDistance_le_coordinateInterleavingDistance`. This includes zero
radius, $n=0$ and infinite distances; no minimizing interleaving is assumed.

## Using a failed rank test

Choose a weak pair $a\le b$ and prove

$$r_N(a,b)<r_M(a-\varepsilon\mathbf1,b+\varepsilon\mathbf1).$$

- `no_coordinateInterleaving_of_rank_violation` excludes an actual
  $\varepsilon$-interleaving.
- `radius_le_coordinateInterleavingDistance_of_rank_violation` gives
  $\varepsilon\le d_I(M,N)$ without attainment.
- `radius_lt_coordinateInterleavingDistance_of_rank_violation` gives
  $\varepsilon<d_I(M,N)$ when both modules have original finite graded-free
  presentations (`GradedFree.FinitelyPresented`). The presentations supply the
  pointwise finite-dimensional fibers and the attainment of interleaving distance.

Interchange $M,N$ for a violation in the other direction. A failed test alone
does not justify a strict lower bound for arbitrary pointwise finite-dimensional
inputs: an infimum need not be attained. For finitely presented modules a
failed test does give a strict lower bound of the erosion distance
([below](#attainment-for-finitely-presented-modules)), and a second strict
bound of the interleaving distance passes through the erosion distance:
`GradedFree.finitelyPresented_lt_coordinateInterleavingDistance_of_not_rankErosion`
([certificates](#fixed-radius-certificates-and-nonseparation), where the two
strict bounds are compared).

`RankErosionWitness.originHook_diagonal_rank` computes a nonzero diagonal rank
for the principal upset over $\mathbb Q$.
`originHook_no_zero_interleaving` applies it against the zero module, including
$n=0$. `originHook_positive_radius_no_interleaving` uses the genuinely
off-diagonal pair $a=1,b=2$ at radius $1$ in one coordinate. These are actual
hook-module consumers, not an executable finite-test algorithm.

## Finite test grids for grid Kan extensions

Let `G` and `H` be finite coordinate grids, `M` a module on the points of `G`
and `N` a module on the points of `H`, over a field, and consider their left
Kan extensions to `Fin n → ℝ`. The fiber of the extension of `M` at a grade
`a` is the fiber of `M` at the floor of `a`, the coordinatewise greatest grid
point below `a`, and it is zero when no grid point lies below `a`. Structure
maps follow the floors. Hence the rank of the extension from `a` to `b` is the
rank of `M` between the two floors, or zero when `a` has no lower grid point
(`rankOfStructureMap_lan`, `rankOfStructureMap_lan_eq_zero`). This uses only
that ranks are preserved by the fiber isomorphisms, so no finite-dimensionality
is needed.

The two inequalities of `RankErosion ε` at a weak pair `a ≤ b` compare the
extension of `M` from `a − ε` to `b + ε` with the extension of `N` from `a` to
`b`, and conversely. By the previous paragraph they depend only on which grid
values lie below the coordinates of `a − ε`, `b + ε`, `a` and `b`. Since
`g ≤ aᵢ − ε` means `g + ε ≤ aᵢ`, and `g ≤ bᵢ + ε` means `g − ε ≤ bᵢ`, they
depend only on which **breakpoints** lie below `aᵢ` and below `bᵢ`: the values
of both grids in coordinate `i` and their shifts by `±ε`
(`erosionBreakpoints`).

Let `T` be a finite grid containing the breakpoints. If `a` has a lower point
of `T`, so has `b`; their floors in `T` are comparable points of `T`, and a
value of `T` lies below a coordinate of the floor exactly when it lies below
that coordinate of the grade. Replacing the pair by its floors therefore keeps
all four ranks. If `a` has no lower point of `T`, then `a − ε` has no lower
point of `G` or of `H`, because each `g + ε` is a value of `T`; both left-hand
ranks are zero and the inequalities hold. So `RankErosion ε` holds for the two
extensions if and only if its inequalities hold at the comparable pairs of
points of `T` (`rankErosion_lan_iff_of_subset`), including the diagonal pairs.

Testing only the original grid values is not enough. In
`RankErosionGridExamples`, the interval module `[0, 1)`, extended from the
grid `{0, 1}`, and the zero module satisfy both inequalities at radius `1/4`
for every pair of original values `0` and `1`, while the predicate fails at
the shifted breakpoint `1/4 = 0 + 1/4`, where the interval module has rank one
from `0` to `1/2` (`interval_original_values_pass`, `not_rankErosion_quarter`).
The one-parameter modules born at `0` and at `1` behave in the same way at
radius `1/2` (`original_values_pass`, `not_rankErosion_half`); at radius `1`
their predicate is obtained from the criterion by checking the four breakpoint
values (`rankErosion_one`). With no coordinates the predicate is
equality of one rank, and an empty coordinate set in both grids leaves no test
point.

The criterion is a mathematical reduction over the real numbers. It supplies
no executable test, rational arithmetic or matrix computation.

## Executable representations over the two-element field

A grid module over the field with two elements can be given by finite data: a
list of rational grid values in each coordinate, a fiber dimension at each grid
grade, and a matrix for each comparable pair of grid grades. The lists are used
as finite sets, so order and repetitions do not matter. The data define a
module on the real image of the grid when the matrices are identities on the
diagonal and compose along comparable triples of grid grades; this finite
condition is `F2GridRep.Valid`, and it can be decided by computation. (The
condition is also necessary for functoriality; that converse is not
formalised.)
For valid data, `F2GridRep.toModule` is the module with fibers
`Fin (dim a) → ZMod 2` and the stored matrices as structure maps. In Lean the
dimension and matrix functions are total on rational grades; their values off
the grid, and at non-comparable pairs, are not read by `Valid` or `toModule`.

For rational grades `x ≤ y`, the floor of each grade in the rational grid is
computable, and it is the rational grade of the floor of the corresponding
real grade in the real grid. By the rank formula of the previous section, the
rank of the Kan extension between the real grades of `x` and `y` is therefore
the rank of the stored matrix between the two rational floors, or zero when
`x` has no lower grid value. `F2GridRep.rankAt` computes this number with the
enumeration rank of [finite homology-map dimensions](finite-ph-map-dimensions.md),
and `F2GridRep.rankAt_eq` proves the identification with the actual Kan
extension. `rankAt` is defined for every pair of rational grades. For `x ≤ y`
it reads the stored matrices at comparable grid grades only, and this is the
case that `rankAt_eq` and the executed tests use; for other pairs it can read
a value off the grid, and no statement is made.
`F2GridRepExamples` executes the interval module `[0, 1)`, the same
module from an unsorted list with a repeated value, a two-parameter module
with a rank-one map out of a two-dimensional fiber, and two rejected inputs.

Such data can also be generated from a finite simplicial complex with rational
grades. A `RatGradedInput m n` lists faces on the vertices `Fin m`, each with a
grade in `Fin n → ℚ`. `RatGradedInput.Valid` decides that the faces are nonempty
and distinct, closed under nonempty subfaces, listed after their proper faces,
and graded monotonically under inclusion. A valid input defines the actual
module `RatGradedInput.homology`, the existing `finiteSimplicialHomology` over
F₂ in a chosen degree. `RatGradedInput.slice` writes the sublevel at a rational
grade in the one-parameter input format of the reduction pipeline
(`RatGradedInput.mem_sublevel_slice_iff` identifies the two complexes).
`RatGradedInput.toF2GridRep` takes as grid values the distinct listed grades in
each coordinate, as fiber dimensions the lengths of the computed homology bases
of the slices, and as matrices the computed matrices of the identity vertex
map between slices. The caller supplies no matrix, rank or basis.
`RatGradedInput.toF2GridRep_valid` proves the result valid for every valid
input, from the identity and composition laws of the computed matrices,
without evaluating them. The generated representation computes the homology:
`RatGradedInput.toF2GridRep_lanIso` is an isomorphism of persistence modules,
fibres and structure maps at every real grade, from the Kan extension of its
grid module to `RatGradedInput.homology`. The isomorphism is canonical
(`RatGradedInput.kanInclusion_toF2GridRep_lanIso`): below a grade with a lower
grid point it reads the generated fibre at the grid floor in the computed
coordinates of its slice and maps it by the actual inclusion from the floor. In
those coordinates the generated matrices are the matrices of the actual
inclusion-induced maps (`RatGradedInput.sliceCoordinates_structureMap`). So
generated dimensions are actual Betti numbers (`RatGradedInput.toF2GridRep_dim`),
`rankAt` is the rank of the actual structure map
(`RatGradedInput.toF2GridRep_rankAt`), and erosion and its distance between two
generated Kan extensions are those of the actual homology modules
(`RatGradedInput.rankErosion_lan_toF2GridRep_iff`,
`RatGradedInput.rankErosionDistance_lan_toF2GridRep`). The end-to-end test of
two complexes is described in
[testing two rationally graded complexes](#testing-two-rationally-graded-complexes).
For an invalid input `toF2GridRep` is still defined but carries no meaning; the
end-to-end run checks `RatGradedInput.Valid` itself. The parameter count `n` is
arbitrary only because no proof needs `n = 2`; this is a free generalisation,
not a delivered feature for `n > 2`. `F2GridHomologyInputExamples` validates a
triangle whose 2-face enters at `(2, 2)` and its translate by `(1/2, 0)`,
computes the grid values and several slices of each (at the origin the first is
hollow and the second empty, `triangle_slice_origin`,
`shiftedTriangle_slice_origin`), and rejects five malformed lists: a non-monotone
grading, a face listed before a proper face, a missing vertex, a repeated face
and the empty face.

## A certified finite test

For two valid representations, possibly on different rational grids, and a
rational radius `e ≥ 0`, the rational breakpoint grid lists in each coordinate,
without repetitions, the values of both grids and their shifts by `±e`. Its
real image is exactly the breakpoint grid of the two real grids
(`RatGrid.grid_erosionBreakpoints`),
so the finite criterion applies with it as the test grid, and lowering or
raising a rational grade by `e` corresponds to the real operations in the
definition of erosion.

`F2GridRep.runErosion` first decides validity of both representations and
`0 ≤ e`; otherwise it returns `invalid`. It then enumerates the comparable
pairs `p ≤ q` of breakpoint grades and compares the executed rank of one module
from `p − e` to `q + e` with the executed rank of the other from `p` to `q`,
in both directions. It returns `pass` when every comparison holds, and
otherwise `fail` with one violated inequality: its direction, the pair of
grades and the two ranks.

The three outcomes are characterised for the actual Kan extensions of the two
grid modules. The outcome is `invalid` exactly for invalid input
(`runErosion_eq_invalid_iff`). It is `pass` exactly when the input is valid and
`RankErosion` holds at radius `e` (`runErosion_eq_pass_iff`). A reported
failure is a genuine violation: the recorded ranks are the ranks of the widened
structure map of one extension and of the structure map of the other at a
comparable pair of grades of the rational breakpoint grid, the first exceeds
the second, and `RankErosion` fails (`runErosion_eq_fail`). Which violation is
reported depends on the enumeration order.

In `F2GridErosionExamples`, the interval module `[0, 1)` against the zero
module fails at radius `1/4` at the shifted breakpoint `1/4`, although the
pairs of original grid values `0` and `1` show no failure; it passes at radius
`1/2`. Further fixtures cover both directions of failure, two nonzero modules
on different grids, radius zero, negative grid values, no coordinates, two
parameters, and invalid input.

A failure shows that the predicate fails at the tested radius. The Kan
extensions have finite-dimensional fibers, so the tested radius is then a lower
bound of the erosion distance (`le_rankErosionDistance_of_not_rankErosion`,
[below](#strict-pairs)) and hence of the interleaving distance
(`rankErosionDistance_le_coordinateInterleavingDistance`). The Kan extensions
are also finitely presented, so the erosion distance is strictly larger than
the tested radius
([attainment](#attainment-for-finitely-presented-modules)). What a passing or
a failing test implies for both predicates and for the distances is stated for
arbitrary valid input [below](#fixed-radius-certificates-and-nonseparation).
The test neither minimises a radius nor works over other fields. A coordinate has at most three
times as many breakpoints as the two grids have values there, and the
breakpoint grades are the product over the coordinates. The test validates
both representations, which enumerates the comparable triples of their grid
grades, and then evaluates four enumeration ranks at each comparable pair of
breakpoint grades. No polynomial bound is claimed.

Reading the outcome. `invalid` means a representation is not valid or the radius
is negative (`runErosion_eq_invalid_iff`). `pass` gives `RankErosion` and
`StrictRankErosion` of the grid Kan extensions `R.grid.lan.obj (R.toModule hR)`
and `S.grid.lan.obj (S.toModule hS)` at the radius, and both distances at most it
(`runErosion_eq_pass_certificate`); the certificate contains no bound of the
interleaving distance.
`fail w` gives `¬ RankErosion`, the strict lower bound $e<d_E$ and $d_E\le d_I$
for the same Kan extensions (`runErosion_eq_fail_certificate`), and with at least
one coordinate the strict-pair version (`runErosion_eq_fail_strict_certificate`);
`w` records the direction, the pair of grades and the two ranks. The certificates
concern the modules the representations define, not a persistent-homology module.
In `F2GridErosionExamples`, `interval_zero_quarter` fails at radius $1/4$, giving
$1/4<d_E\le d_I$ for the interval module $[0,1)$ against zero, and
`interval_zero_half` passes at radius $1/2$:

```lean
open TDA.Persistence TDA.Persistence.RatGrid TDA.Persistence.F2GridRep
  TDA.Persistence.F2GridRepExamples TDA.Persistence.F2GridErosionExamples

example : runErosion interval zero (1 / 4) = .fail ⟨true, ![1 / 4], ![1 / 4], 1, 0⟩ := by
  decide +kernel
```

### Library conventions used by the statement

These conventions are the library's own definitions and derived results.
They apply in every dimension $n\ge 0$.

For any rational list $L$ and rational number $t$, `RatGrid.floorCoord L t`
filters $L$ to entries at most $t$ and returns their maximum if one exists,
or $t$ if the filtered list is empty. For a grid $V$, `RatGrid.floor V x`
applies `floorCoord` to $V(i)$ and $x_i$ in each coordinate $i$.
For any representation $R$ with grid $V$ and any rational grades $x,y$,
`F2GridRep.rankAt` returns zero if some coordinate of $x$ has no listed value
at or below it. Otherwise it returns `F2Matrix.rank` of the stored matrix
`R.map (V.floor x) (V.floor y)`. The guard checks only the source. For
$x\nleq y$ the source can pass this guard even when a target coordinate falls
back to its input value. In that case the target floor is off-grid and
`rankAt` reads the stored matrix at that target.
The identification with the structure-map rank of the actual Kan extension
(`F2GridRep.rankAt_eq`) is for valid $R$ and pairs $x\le y$, at the real images
of those grades.

`RatGrid.pointList` in dimension zero is the singleton list `[Fin.elim0]`
of the empty grade. In dimension $n+1$, the entries of $V(0)$ are taken in
list order as the outer `flatMap`. For each entry, the recursively enumerated
grades of the tail grid $i\mapsto V(i+1)$ are taken in their list order, with
that entry prepended to each tail grade. A grade occurs once for each choice
of list entries yielding it, including repeated entries.

For any rational $e$, `RatGrid.erosionBreakpoints V W e` concatenates in
each coordinate $i$ the lists $V(i)$, $W(i)$, $V(i)+e$, $V(i)-e$, $W(i)+e$,
and $W(i)-e$, in that order, with the shifts applied entry by entry in list
order. It then applies `List.dedup`, which keeps the last occurrence of each
value in the relative order of those occurrences.

The raw function `F2GridRep.erosionFailureAt R S e p q` applies to arbitrary
representations, rational $e$, and rational grades $p,q$. The functions
`lower e p` and `upper e q` subtract $e$ from each coordinate of $p$ and add
$e$ to each coordinate of $q$, respectively. The first test is
`S.rankAt p q < R.rankAt (lower e p) (upper e q)`. If it holds, the function
returns a witness with `firstWide = true`. Otherwise it tests
`R.rankAt p q < S.rankAt (lower e p) (upper e q)` and returns a witness with
`firstWide = false` if that holds. Each witness has source $p$, target $q$,
and `wideRank` and `narrowRank` equal to the right and left sides of the
selected inequality, respectively. If neither inequality holds, the function
returns `none`.

`F2GridRep.erosionFailure?` takes the `pointList` of
`RatGrid.erosionBreakpoints R.values S.values e`,
scanning its entries as sources $p$ in list order and, for each source,
scanning the same list as targets $q$ in list order. It calls `erosionFailureAt`
only for $p\le q$ and returns the first witness found, or `none` if the scan
finds none. This scan is defined for arbitrary representations and rational
$e$, including negative $e$. `F2GridRep.runErosion` returns `.invalid` unless
both representations are valid and $e\ge 0$. With those conditions it returns
`.fail w` for the first witness $w$ and `.pass` if the scan returns `none`.

## Testing two rationally graded complexes

`RatGradedInput.runErosion xs ys p e` runs the certified test on two rationally
graded complexes. The inputs are two face lists `xs : RatGradedInput m n` and
`ys : RatGradedInput m' n`, each face listed after its proper faces with a grade
in `Fin n → ℚ`. The other arguments are a homological degree `p` and a rational
radius `e`. The run checks `RatGradedInput.Valid xs`, then
`RatGradedInput.Valid ys`, then `0 ≤ e`. It then generates both F₂ grid
representations in degree `p` (`RatGradedInput.toF2GridRep`) and applies to
them `F2GridRep.erosionFailure?`, the search that the previous section describes
for `F2GridRep.runErosion`. On valid
input with `0 ≤ e` this is `F2GridRep.runErosion` of the two generated
representations (`RatGradedInput.runErosion_eq_of_valid`).

The result `RatGradedInput.ErosionResult n` has five outcomes. Through the
isomorphism `RatGradedInput.toF2GridRep_lanIso`, the outcomes `pass` and `fail w`
are statements about the actual homology modules `RatGradedInput.homology xs hx p`
and `RatGradedInput.homology ys hy p`, not only about the generated
representations. The other three outcomes report a rejected input or radius and
say nothing about any module.

- `invalidFirst`: `xs` is not valid, whatever `ys` and `e` are
  (`runErosion_eq_invalidFirst_iff`).
- `invalidSecond`: `xs` is valid and `ys` is not
  (`runErosion_eq_invalidSecond_iff`).
- Together, these two outcomes occur exactly when one of the inputs fails
  validation (`runErosion_eq_invalid_iff`). Nothing is said about any module.
- `negativeRadius`: both inputs are valid and `e < 0`
  (`runErosion_eq_negativeRadius_iff`).
- `pass`: both inputs are valid, `0 ≤ e`, and `RankErosion` holds at radius `e`
  between the actual homology modules (`runErosion_eq_pass_iff`). The converse
  also holds. A pass also gives `StrictRankErosion` and bounds both erosion
  distances by `e` (`runErosion_eq_pass_certificate`). For valid input, a pass
  means exactly that the erosion distance is at most `e`
  (`runErosion_eq_pass_iff_rankErosionDistance_le`). These statements contain
  no bound of the interleaving distance.
- `fail w`: `w` records a direction `w.firstWide` and a pair
  `w.source ≤ w.target` of grades of the rational breakpoint grid. Its
  `w.wideRank` and `w.narrowRank` are the ranks of the actual structure maps:
  - if `w.firstWide`, the widened map of the first homology module from
    `source − e` to `target + e`, and the map of the second from `source` to
    `target`;
  - otherwise, the same with the two modules exchanged.

  The wide rank exceeds the narrow rank, so `RankErosion` fails between the
  actual modules (`runErosion_eq_fail`). The actual modules are finitely
  presented (`finiteSimplicialHomology_finitelyPresented`), so
  $e<d_E\le d_I$ (`runErosion_eq_fail_certificate`). With at least one
  coordinate, strict-pair erosion fails too and $e$ is below the strict-pair
  distance (`runErosion_eq_fail_strict_certificate`). Which violation is
  reported depends on the enumeration order.

For two valid inputs with the same face list whose grades of each face differ
by at most a rational $d\ge0$ in every coordinate, the grade-error bound of
[finite graded simplicial homology](#finite-graded-simplicial-homology) gives
erosion at $d$ in every degree (`rankErosion_homology_of_faces_eq`), so the run
passes at $d$ (`runErosion_eq_pass_of_faces_eq`).

**The worked outcomes below are established by proof. No runtime bound is
claimed.** A failing run can be quick, because the search stops at the first
violating pair. A passing run must examine every comparable pair of breakpoint
grades. For the worked example, a passing run of a compiled executable is
recorded in [Measured native run](#measured-native-run).

`F2GridHomologyErosionExamples` compares degree-one homology of `triangle`
against `shiftedTriangle`. In `triangle`, the vertices and edges enter at the
origin and the 2-face at $(2,2)$. `shiftedTriangle` is the same grading
translated by $(1/2,0)$.

- At the origin the first complex is the hollow triangle and the second is
  empty. Their first Betti numbers are $1$ and $0$
  (`triangle_finrank_origin`, `shiftedTriangle_finrank_origin`). So at radius
  $0$ the diagonal pair at the origin violates erosion with ranks $1$ and $0$
  (`triangle_violation_zero`, `triangle_not_rankErosion_zero`).
- The breakpoint enumeration at radius $0$ begins with that pair. The run
  therefore reports exactly this failure, first input wide
  (`triangle_runErosion_zero`):

  ```lean
  open TDA.Persistence TDA.Persistence.F2GridHomologyInputExamples
    TDA.Persistence.F2GridHomologyErosionExamples

  example : RatGradedInput.runErosion triangle shiftedTriangle 1 0 =
      .fail ⟨true, ![0, 0], ![0, 0], 1, 0⟩ :=
    triangle_runErosion_zero
  ```

- The face lists agree and the grades differ by at most $1/2$
  (`triangle_grade_error`). So the run passes at radius $1/2$
  (`triangle_runErosion_half_pass`, `triangle_rankErosion_half`).
- Together these give $0<d_E\le 1/2$ and $d_E\le d_I$ for the actual modules
  (`triangle_rankErosionDistance_bounds`). The exact erosion distance is not
  formalised.
- Fixtures also report an invalid first input, an invalid second input and a
  negative radius (`nonMonotone_runErosion`,
  `triangle_nonMonotone_runErosion`, `triangle_runErosion_negative`).

### Measured native run

The Lake target `erosion-fixture` (`Bench/ErosionFixture.lean`, not a default
target) compiles `RatGradedInput.runErosion` with the fixture above into a
native executable. `scripts/run-erosion-fixture.sh` builds it and runs radii
$0$, $49/100$ and $1/2$ with a time budget; the first must report the witness of
`triangle_runErosion_zero`, the second a failure, the third a pass. No pair is
pinned for the second. `.lake/build/bin/erosion-fixture phases 1 2` replays the
uncached scan phase by phase, and `split` additionally splits each `rankAt`.
`memo 1 2` replays the scan with a diagnostic memo table kept in an `IO.Ref`. This
measurement is not a theorem and says nothing beyond this fixture and host.

The times in the table below, and the breakdown after it, are those of the library
before Issue #1218, whose scan evaluated every `rankAt` call. The `phases` and
`split` replays still evaluate every call, so they still measure that uncached path.
The scan compiled today is described in [After sharing the ranks](#after-sharing-the-ranks).

Measured on 2026-11-25 (Lean v4.35.0, one process, four vCPUs of an Intel Xeon
at 2.10 GHz, 16 GiB, load average about one from the measured process). The times
are wall times of the `runErosion` call after module initialisation, which takes
about 0.05 s:

| radius | outcome | time |
|---|---|---|
| $0$ | fail, the pinned witness | 0.45 s |
| $49/100$ | fail | 78 s |
| $1/2$ | pass | 303 s, 324 s in a second run |

At radius $1/2$ the scan visits 48 breakpoint grades, 2,304 ordered and 756
comparable pairs and makes 3,024 `rankAt` calls. Of these 1,095 reach a
matrix and refer to 18 distinct triples of module, floored source and floored
target. These counts agree with an independent enumeration of the source scan.

The time is in `rankAt`. In a replayed scan the pair scan itself, the
validation and the breakpoint grid take together under 0.1 s. The generated grid
representation is lazy, so its slices and bases are built inside its `dim` and
`map` callbacks, that is inside `rankAt`; `toF2GridRep` itself takes no
measurable time. Of the 299 s in `rankAt` in a split run, 252 s are the rank of
the matrices and 48 s the fiber dimension queries. All fibers have dimension at
most one, so the enumeration of images is tiny. Evaluating a single matrix
entry costs about 0.16 s (mean over 564 sampled entries), and constructing the
matrix costs nothing measurable. This is consistent with the homology-map
computation being redone at every access to an entry and at every dimension
query, without sharing, and with the same 18 maps being recomputed among 1,095
calls. No library change tested this explanation.

Building the executable compiles object code for the 3,369 modules of the
import closure, 253 s on four threads from a state with all `.olean` files
present; the executable is 149 MB.

#### After sharing the ranks

On the same host, `memo 1 2` replays the scan with a memo table keyed by module, floored source
and floored target: the 3,024 `rankAt` calls and the 18 distinct keys are the same,
and the replay takes 5.9 s instead of about 300 s, with the pair scan outside
`rankAt` still taking about 1 ms. So the time was the repeated evaluation of the same
18 homology maps, and not the rank algorithm.

The library computes each of these ranks at most once (Issue #1218). `erosionFailureCached?`
reads the ranks of each module through a two-level table of thunks: one entry for each source
grade that the scan can read (the breakpoint grades and their shifts by $-e$, floored), each
holding a thunk of a row with one entry for each target grade (the breakpoint grades and their
shifts by $+e$, floored), each holding a thunk of the rank of the stored matrix. It then runs
the enumeration of `erosionFailure?` in the same order with the same reported fields, reading
each rank from that table. Only the outer list is built before the scan, so its size is linear
in the number of breakpoint grades; a row is built and a rank computed when first read, and then
kept, so a scan that stops at an early pair builds little. Equal grades share the first matching
entry. A grade that is not in the table is evaluated as `rankAt` does. The table is a `let` of
the scan, shared by all pairs. The theorem `erosionFailure?_eq_cached` states
that the two functions are equal, and `rankAtWith_rankTable` that the lookup through such
a table equals `rankAt` at every pair, whatever the listed grades. The theorem is
registered with `@[csimp]`, so compiled code, `runErosion` among it, runs the cached
scan; no definition and no other theorem changed. Kernel evaluations, such as
`decide +kernel` on the fixtures, ignore `@[csimp]`.

Measured on 2026-11-25 on the same host as above (Lean v4.35.0, one process, four
vCPUs of an Intel Xeon at 2.10 GHz, 16 GiB), wall times of the `runErosion` call
in the `lib` mode after module initialisation, runs of the cached scan (at $0$ and $1/2$ one
direct and one from `scripts/run-erosion-fixture.sh`, at $49/100$ the latter), and, for the 333 s entry, one run of the library
before the change:

| radius | outcome | before, uncached scan | after, cached scan |
|---|---|---|---|
| $0$ | fail, the pinned witness | 0.45 s | 0.42 s, 0.45 s |
| $49/100$ | fail | 78 s | 4.5 s |
| $1/2$ | pass | 303 s, 324 s, 333 s | 5.4 s, 5.4 s |

The "before" entries at $0$ and $49/100$ are from the first measurement above, and
that at $1/2$ includes one more run (333 s) of the library before the change.

The three outcomes of the fixture are unchanged: the pinned witness at radius $0$, a
failure at $49/100$ and a pass at $1/2$. This is one measurement of this fixture on
this host. It is no runtime bound and no claim for other inputs, radii or hosts. The
cache needs a rank evaluation for every distinct floored pair that the scan reads, so a
run whose scan reads many distinct pairs is not made cheap by it.

## Strict pairs

`StrictRankErosion ε M N` requires the two inequalities of `RankErosion ε M N`
only at the **strict pairs** of the product order: $a\le b$ and $a\ne b$.
`strictRankErosion_iff_lt` restates this with $a<b$. A strict pair need not be
strict in every coordinate; no predicate on coordinatewise strict pairs is
supplied. `strictRankErosionDistance` is the extended infimum of the radii
admissible for the strict predicate.

The weak predicate implies the strict one at the same radius
(`RankErosion.strict`), for every $n$ and without a finiteness hypothesis, so
the strict distance is at most the weak one
(`strictRankErosionDistance_le_rankErosionDistance`).

Conversely, let $n\ge1$ and let both modules have finite-dimensional fibers.
For a weak pair $a\le b$ and $\delta>0$, the pair
$(a-\delta\mathbf1,b+\delta\mathbf1)$ is strict. The strict test at this pair
and the fact that widening an interval does not increase its rank give

$$r_M(a-(\varepsilon+\delta)\mathbf1,b+(\varepsilon+\delta)\mathbf1)
\le r_N(a-\delta\mathbf1,b+\delta\mathbf1)\le r_N(a,b).$$

Hence strict erosion at $\varepsilon$ implies weak erosion at every larger
radius (`StrictRankErosion.rankErosion_add`,
`StrictRankErosion.rankErosion_of_lt`), and the two distances are equal,
infinite values included (`strictRankErosionDistance_eq_rankErosionDistance`).
Finite dimensionality enters through the rank comparison only.

The strict predicate is symmetric, composes with addition of radii without a
finiteness hypothesis, because widening a strict pair gives a strict pair, and
is monotone in the radius for finite-dimensional fibers
(`StrictRankErosion.symm`, `StrictRankErosion.trans`, `StrictRankErosion.mono`).
Its distance therefore has zero self-distance, symmetry and the extended
triangle inequality for every $n$. At radius zero the strict predicate is
equality of the ranks at strict pairs (`strictRankErosion_zero_iff`).

For finite-dimensional fibers, a radius at which one of the two predicates
fails is a lower bound of its distance
(`le_rankErosionDistance_of_not_rankErosion`,
`le_strictRankErosionDistance_of_not_strictRankErosion`). These bounds are not
strict.

Two boundary cases delimit these statements. The first shows that the two
predicates can differ at a fixed radius and that the weak infimum need not be
attained when the fibers are only finite-dimensional. The second shows that
the implication from strict to weak pairs and the equality of the distances
fail with no coordinates. They are proved in `StrictRankErosionExamples`.

- **A fixed radius.** Take the module with one copy of $\mathbb Q$ at each grade
  of the closed box $[0,2c]^n$ and zero elsewhere, against the zero module, for
  a radius $c\ge0$. For $a\le b$, the grades $a-c\mathbf1$ and $b+c\mathbf1$
  both lie in the box only when $a=b=c\mathbf1$. So strict erosion holds at
  radius $c$, and weak erosion fails there, on the diagonal at the centre of
  the box (`closedBox_strictRankErosion`, `closedBox_not_rankErosion`). For
  $n\ge1$, weak erosion holds at every radius above $c$ and both distances
  equal $c$ (`closedBox_rankErosion_of_lt`, `closedBox_rankErosionDistance`,
  `closedBox_strictRankErosionDistance`). The two predicates therefore differ
  at a fixed radius although their distances agree; the weak infimum is not
  attained; and for modules with finite-dimensional fibers a failed weak test
  at a radius does not show that the distance exceeds that radius. For $c=0$
  the module is supported at one grade.
- **No coordinates.** When $n=0$ there is one grade and no strict pair. The
  strict predicate holds for all modules at every radius and the strict
  distance is zero (`strictRankErosion_fin_zero`,
  `strictRankErosionDistance_fin_zero`). For two modules whose single fibers
  have dimensions three and two, weak erosion fails at every radius and the
  weak distance is infinite (`noCoordinates_not_rankErosion`,
  `noCoordinates_rankErosionDistance`).

The executed tests of the previous section are consumers. A passing test gives
strict erosion at its radius. For $n\ge1$, a failing test at a radius excludes
strict erosion at every smaller radius; and a failure reported at a strict pair
excludes strict erosion at the tested radius itself. For the interval module
`[0, 1)` against zero, the tests at radii `1/4` and `1/2` exclude strict erosion
at radius `1/8` and enclose the strict distance between `1/4` and `1/2`
(`interval_zero_not_strictRankErosion`,
`interval_zero_strictRankErosionDistance_bounds`); for the modules born at `0`
and at `1`, the failure at radius `1/2` is reported at the strict pair
`(1/2, 1)` (`rays_not_strictRankErosion`). These statements record what the
executed tests give and are not sharp: the distance of the interval module from
zero is `1/2`, and its strict predicate fails at every radius below `1/2`
(`interval_zero_strictRankErosionDistance` and
`interval_zero_not_strictRankErosion_of_lt` in `RankErosionAttainmentExamples`,
[below](#attainment-for-finitely-presented-modules)).

Nothing in this section identifies the two predicates at a fixed radius for a
restricted class of modules, or makes a lower bound strict. Both are done for
finitely presented modules in the next two sections.

## Attainment for finitely presented modules

Let $M$ and $N$ have original finite graded-free presentations
(`GradedFree.FinitelyPresented`). Their fibers are finite-dimensional. No
further hypothesis is used below, and $n=0$ is allowed.

A finitely presented module is constant under small diagonal moves to the
right: at every grade $a$ there is $\eta>0$ such that
$M(a)\to M(a+\delta\mathbf1)$ is an isomorphism for $0\le\delta\le\eta$
(`GradedFree.finitelyPresented_exists_pos_structureMap_isIso`). Hence, for a
weak pair $a\le b$ and all small $\delta\ge0$,

$$r_M(a,b+\delta\mathbf1)=r_M(a,b),
\qquad
r_M(a+\delta\mathbf1,b+\delta\mathbf1)=r_M(a,b).$$

The first equality follows a structure map by an isomorphism. The second uses
the commuting square of the four structure maps, whose two diagonal moves are
isomorphisms. This is
`GradedFree.finitelyPresented_exists_pos_rankOfStructureMap_erosionUpper`.
Nothing is claimed for moves to the left or for moves that are not diagonal,
and the bound $\eta$ depends on the pair.

Suppose an inequality of erosion fails at radius $\varepsilon$ and a pair
$a\le b$, say $r_N(a,b)<r_M(a-\varepsilon\mathbf1,b+\varepsilon\mathbf1)$.
Test the radius $\varepsilon+\delta$ at the pair
$(a+\delta\mathbf1,b+\delta\mathbf1)$. The widened structure map of $M$ runs
from $a-\varepsilon\mathbf1$ to $b+(\varepsilon+2\delta)\mathbf1$, and the
structure map of $N$ from $a+\delta\mathbf1$ to $b+\delta\mathbf1$. For small
$\delta$ both ranks are the ranks at $\delta=0$, so the inequality fails at
radius $\varepsilon+\delta$ as well
(`GradedFree.finitelyPresented_exists_pos_not_rankErosion_add`). A failure at
some radius above $\varepsilon$ is a non-strict lower bound of the distance by
the [previous section](#strict-pairs), so

$$\lnot\operatorname{RankErosion}(\varepsilon,M,N)\implies
\varepsilon<d_E(M,N)$$

(`GradedFree.finitelyPresented_lt_rankErosionDistance_of_not_rankErosion`),
also when the distance is infinite. Consequently:

- $d_E(M,N)\le\varepsilon$ if and only if `RankErosion ε M N` holds
  (`GradedFree.finitelyPresented_rankErosionDistance_le_iff_rankErosion`); a
  finite distance is itself an admissible radius
  (`GradedFree.finitelyPresented_rankErosion_at_distance`).
- The admissible radii form a closed set, which is the half-line
  $[d_E(M,N),\infty)$ when the distance is finite and is empty otherwise
  (`GradedFree.finitelyPresented_isClosed_rankErosion_parameters`,
  `GradedFree.finitelyPresented_rankErosion_parameters_eq_Ici`).
- $d_E(M,N)=0$ if and only if $r_M(a,b)=r_N(a,b)$ for every weak pair
  (`GradedFree.finitelyPresented_rankErosionDistance_eq_zero_iff`). This does
  not make the modules isomorphic.

A presentation of one of the two modules is not enough. The closed box
$[0,2c]^n$ of the previous section has finite-dimensional fibers, and the zero
module is finitely presented (`GradedFree.finitelyPresented_zero`). For
$n\ge1$ their distance is $c$ while erosion fails at radius $c$
(`closedBox_rankErosionDistance`, `closedBox_not_rankErosion`), so the distance
is not attained and the module of the closed box is not finitely presented
(`closedBox_not_finitelyPresented`); and for $c=0$ the
distance is zero while the rank invariants differ on the diagonal at the
origin (`closedBox_zero_distance_zero_and_ranks_differ`).

The Kan extension of a valid representation over the two-element field is
finitely presented (`F2GridRep.finitelyPresented_lan_toModule`), so a failing
executed test at a radius shows that the erosion distance exceeds that radius.
In `RankErosionAttainmentExamples`, the interval module `[0, 1)` and zero have
distance above `1/4` (`interval_zero_quarter_lt_rankErosionDistance`); the
modules born at `0` and at `1` have distance above `1/2` and at most `1`
(`rays_rankErosionDistance_bounds`); and two two-parameter modules whose test
fails at radius `0` have nonzero distance at most `1`
(`plane_flat_rankErosionDistance_bounds`).

For the interval module `[0, 1)` and zero the distance is computed. Below
radius `1/2` the diagonal pair at the grade `1/2` is a failed test, because the
widened structure map stays inside the interval
(`interval_zero_not_rankErosion_of_lt`), and the executed test passes at `1/2`.
So both distances equal `1/2` (`interval_zero_rankErosionDistance`,
`interval_zero_strictRankErosionDistance`), strict erosion fails at every
smaller radius (`interval_zero_not_strictRankErosion_of_lt`), and by attainment
erosion holds exactly at the radii from `1/2` on
(`interval_zero_rankErosion_iff`).

The strict predicate at a fixed radius and the interleaving distance are
treated in the next section.

## Fixed radius, certificates and nonseparation

Let $M$ and $N$ again have original finite graded-free presentations. The
statements of this section are in `TDA.Persistence.RankErosionCertificate`.

**The two predicates at a fixed radius.** Let $n\ge1$. Strict erosion at
$\varepsilon$ bounds the strict distance by $\varepsilon$; the strict distance
equals the weak one ([strict pairs](#strict-pairs)); and by
[attainment](#attainment-for-finitely-presented-modules) the weak predicate
holds at $\varepsilon$. With `RankErosion.strict` this gives

$$\operatorname{StrictRankErosion}(\varepsilon,M,N)\iff
\operatorname{RankErosion}(\varepsilon,M,N)$$

(`GradedFree.finitelyPresented_strictRankErosion_iff_rankErosion`). For every
$n$, the strict distance is at most $\varepsilon$ exactly when strict erosion
holds at $\varepsilon$, and a radius at which strict erosion fails is strictly
below the strict distance
(`GradedFree.finitelyPresented_strictRankErosionDistance_le_iff_strictRankErosion`,
`GradedFree.finitelyPresented_lt_strictRankErosionDistance_of_not_strictRankErosion`);
with no coordinates the strict predicate always holds and the strict distance
is zero. Both hypotheses of the equivalence are needed. The closed box of the
[strict-pair section](#strict-pairs) has finite-dimensional fibers and
separates the two predicates at the radius $c$. With no coordinates, the two
modules with fibers of dimensions three and two are finitely presented,
satisfy strict erosion and violate weak erosion at every radius
(`noCoordinates_finitelyPresented_not_iff` in
`RankErosionCertificateExamples`). For the interval module `[0, 1)` and zero,
strict erosion holds exactly at the radii from `1/2` on
(`interval_zero_strictRankErosion_iff`).

**The certificate of a failed test.** If erosion fails at $\varepsilon$, then

$$\varepsilon<d_E(M,N)\le d_I(M,N)$$

(`GradedFree.finitelyPresented_rankErosion_failure_certificate`), and in
particular $\varepsilon<d_I(M,N)$
(`GradedFree.finitelyPresented_lt_coordinateInterleavingDistance_of_not_rankErosion`).
The first inequality is the strict bound of the previous section. The second
is `rankErosionDistance_le_coordinateInterleavingDistance`, with the
finite-dimensional fibers taken from the presentations; it does not depend on
the failed test.

`radius_lt_coordinateInterleavingDistance_of_rank_violation`
([above](#using-a-failed-rank-test)) also concludes $\varepsilon<d_I(M,N)$. It
starts from one violated inequality at a named weak pair, asks for
presentations whose generators and relations are indexed in the universe of
the coefficients, and uses those presentations for finite dimensionality and
attainment of the interleaving distance. The certificate starts from the failure of
either inequality, asks for presentations indexed in `Type` and for no
instance, and places the erosion distance between the radius and the
interleaving distance. The two universe choices are exchanged by
`GradedFree.finitelyPresented_liftIndexUniverse` and
`GradedFree.finitelyPresented_lowerIndexUniverse`, and
`certificate_of_rank_violation` derives the certificate from the hypotheses of
the older theorem.

**Executed tests.** The Kan extensions of two valid representations over the
two-element field are finitely presented. For valid input and a rational
radius $e\ge0$:

- the test passes exactly when the erosion distance of the two Kan extensions
  is at most $e$ (`F2GridRep.runErosion_eq_pass_iff_rankErosionDistance_le`),
  and, for $n\ge1$, exactly when strict erosion holds at $e$
  (`F2GridRep.runErosion_eq_pass_iff_strictRankErosion`);
- a passing test gives both predicates at $e$ and bounds both erosion
  distances by $e$ (`F2GridRep.runErosion_eq_pass_certificate`); it does not
  bound the interleaving distance by $e$: in the nonseparation example below
  the test passes at radius $0$ and the interleaving distance is not zero;
- a failing test gives $e<d_E\le d_I$ (`F2GridRep.runErosion_eq_fail_certificate`),
  and for $n\ge1$ it refutes strict erosion at $e$ and shows that $e$ is
  strictly below the strict distance
  (`F2GridRep.runErosion_eq_fail_strict_certificate`). With no coordinates a
  failing test says nothing about the strict predicate.

The three certificate statements take only the equation for the executed
result; validity of the input is part of their conclusion. In
`RankErosionCertificateExamples` the failing test of the interval module
`[0, 1)` against zero at radius `1/4` gives the chain and refutes strict
erosion at `1/4` itself (`interval_zero_quarter_certificate`,
`interval_zero_quarter_strict_certificate`); the failing test of the modules
born at `0` and at `1` bounds their interleaving distance strictly from below
by `1/2` (`rays_half_lt_coordinateInterleavingDistance`); the failing test of
two two-parameter modules at radius `0` shows that they are not isomorphic
(`plane_flat_not_iso`); the failing test with no coordinates still bounds the
interleaving distance (`noCoordinates_lt_coordinateInterleavingDistance`); and
the test of the interval module against zero passes exactly at the rational
radii from `1/2` on (`interval_zero_runErosion_eq_pass_iff`).

**The closed box and interleavings.** For the module of the closed box
$[0,2c]^n$ and the zero module there is no interleaving at radius $c$, for
every $n$, because an interleaving gives weak erosion at its radius
(`closedBox_not_interleaving`). For $n\ge1$ and $c'>c$, the structure map of
the closed box from a grade $a$ to $a+2c'\mathbf1$ leaves the box and is zero,
so the two zero maps form an interleaving at radius $c'$
(`closedBox_interleaving_of_lt`). Hence the interleaving distance is $c$ and is
not attained (`closedBox_coordinateInterleavingDistance`). For modules that
have only finite-dimensional fibers, neither the erosion distance nor the
interleaving distance need be attained, and erosion can fail at a radius
equal to both distances.

**Nonseparation.** Take the grid $\{0,1\}^2$ and two modules over the field
with two elements, with fiber zero at $(0,0)$, one-dimensional fibers at
$(1,0)$ and $(0,1)$, and a two-dimensional fiber at $(1,1)$. In the first
module both arm maps into the top fiber send the generator to the same basis
vector; in the second they send it to the two basis vectors
(`armsCoincident`, `armsIndependent`). Their Kan extensions are finitely
presented. The executed test passes at radius `0`, so the two extensions have
the same rank at every weak pair and erosion distance zero (`arms_zero`,
`arms_rank_eq`, `arms_rankErosionDistance`); the test passes at every
nonnegative rational radius (`arms_runErosion_eq_pass_iff`). They are not
isomorphic: the images of the two structure maps into the fiber at $(1,1)$
have a nonzero common vector in the first extension and none in the second,
and this property is preserved by isomorphisms (`ImagesMeet`,
`armsCoincident_imagesMeet`, `armsIndependent_not_imagesMeet`,
`arms_not_iso`). For finitely presented modules interleaving distance zero is
isomorphism, so their interleaving distance is not zero
(`arms_nonseparation`); its value is not computed. Thus the rank invariant
does not determine a finitely presented two-parameter module, $d_E\le d_I$
can be strict with $d_E=0$, and a rank test that passes at radius $0$ does
not make the interleaving distance zero. The example is over the two-element
field, the field of the executable representations.

## Finite graded simplicial homology

Let $g,h$ be monotone grade assignments on one finite simplicial complex and
let $\delta\ge0$ bound every face-coordinate error $|g(s)_i-h(s)_i|$. The
statements of this section are in `TDA.Persistence.FiniteSimplicialErosion`;
they hold for every coefficient field, homology degree and number of
coordinates, including $n=0$, empty complexes and repeated grades.

The existing interleaving `finiteSimplicialHomology_interleaving` and the
finite-dimensional fibers of finite input give erosion at $\delta$
(`finiteSimplicialHomology_rankErosion`) and
$d_E(M_g,M_h)\le\delta$ (`rankErosionDistance_finiteSimplicialHomology_le`).
The `_supGradeError` forms take for $\delta$ the maximal error
`FiniteGraded.supGradeError`. The extended-rank forms
(`finiteSimplicialHomology_eRankErosion`,
`eRankErosionDistance_finiteSimplicialHomology_le` and their `_supGradeError`
forms) need no fiber finiteness, and on this input the two erosion distances
agree (`eRankErosionDistance_finiteSimplicialHomology_eq_rankErosionDistance`).

The homology modules are finitely presented
(`finiteSimplicialHomology_finitelyPresented`), so no caller-supplied
presentation is needed for the [certificate](#fixed-radius-certificates-and-nonseparation).
If erosion fails at $\varepsilon$, then

$$\varepsilon<d_E(M_g,M_h)\le d_I(M_g,M_h)\le\operatorname{supGradeError}(g,h)$$

(`finiteSimplicialHomology_rankErosion_failure_certificate`, and
`finiteSimplicialHomology_eRankErosion_failure_certificate` for the extended
rank). Hence $\varepsilon<\delta$ for every error bound $\delta$
(`lt_of_not_rankErosion_finiteSimplicialHomology`,
`lt_of_not_eRankErosion_finiteSimplicialHomology`) and
$\varepsilon<\operatorname{supGradeError}(g,h)$. These grade-error
corollaries do not need attainment: they also follow from erosion at
$\delta$ and monotonicity in the radius. The strict bound
$\varepsilon<d_E$ does use attainment.

The uniform translates of the tetrahedron-boundary grading
(`RankResolutionDegreeTwoSimplicial.translatedHomology`) have maximal grade
error exactly the translation gap $|t-s|$ (`supGradeError_translatedGrading`,
in `TDA.Persistence.FiniteSimplicialErosionTranslation`); erosion holds at that
gap, and both erosion distances are at most the exact interleaving distance
$\min(|t-s|,1/2)$ (`TDA.Persistence.FiniteSimplicialErosionExamples`). The
matching lower bound
is proved from actual structure maps in
`TDA.Persistence.FiniteSimplicialErosionTranslation`. For $s<t$,
$\varepsilon<t-s$ and $2\varepsilon<1$, test the diagonal pair at the earlier
birth plus $\varepsilon$ in every coordinate: the widened map of the earlier
translate is its birth map over the displacement $2\varepsilon<1$, which
survives, while the later translate has a zero fiber there. So erosion fails
at every radius below $\min(|t-s|,1/2)$, for both ranks
(`translatedHomology_not_rankErosion`, `translatedHomology_not_eRankErosion`),
and both erosion distances equal $\min(|t-s|,1/2)$, which is the
interleaving distance (`rankErosionDistance_translatedHomology`,
`eRankErosionDistance_translatedHomology`,
`rankErosionDistance_translatedHomology_eq_coordinateInterleavingDistance`).
The lower bound uses neither the interleaving distance nor attainment. These
hold over every field and every two real translations. The radius $1/8$
between the translates by $0$ and $1/4$ is a concrete failing radius, and the
certificate reads $1/8<1/4=1/4\le1/4$
(`translatedHomology_rankErosion_failure_certificate_eighth`); the examples
instantiate $\mathbb Q$ and the two-element field.

The same argument gives the exact erosion distance of the independent signed
coordinate translates `coordinateTranslatedHomology k u` and
`coordinateTranslatedHomology k v`
(`TDA.Persistence.FiniteSimplicialErosionCoordinateTranslation`). Their maximal
grade error is the coordinate gap $\max(|v_0-u_0|,|v_1-u_1|)$
(`supGradeError_coordinateTranslatedGrading`, valued in
`coordinateTranslationGap`). If $\varepsilon<v_i-u_i$ in one coordinate $i$
and $2\varepsilon<1$, test the diagonal pair at the $i$-th birth of the
$u$-translate plus $\varepsilon$ in every coordinate: the widened map of the
$u$-translate is its $i$-th birth map over the displacement $2\varepsilon$,
which survives, while the $v$-translate has a zero fiber there, because the
$i$-th coordinate of the tested grade is below $v_i$. When the larger gap
is negative the roles are exchanged by symmetry. So erosion fails at every
radius below $\min(\max(|v_0-u_0|,|v_1-u_1|),1/2)$, for both ranks
(`coordinateTranslatedHomology_not_rankErosion`,
`coordinateTranslatedHomology_not_eRankErosion`), and both erosion distances
equal that value, which is the interleaving distance
(`rankErosionDistance_coordinateTranslatedHomology`,
`eRankErosionDistance_coordinateTranslatedHomology`). Again the lower bound
uses neither the interleaving distance nor attainment. Between the translates
by $0$ and by the vector with coordinates $1/8$ and $-1/4$ the gap $1/4$ is
attained in the negative second coordinate, the radius $1/8$ is a failing
radius, and the certificate reads $1/8<1/4=1/4\le1/4$
(`coordinateTranslatedHomology_rankErosion_failure_certificate_eighth`).

For one positive scale $s$ and two signed common delays $t,u$, the
scaled-translated modules `scaledTranslatedHomology k s hs t` and
`scaledTranslatedHomology k s hs u`
(`TDA.Persistence.FiniteSimplicialErosionScaledTranslation`) have maximal grade
error exactly the delay gap $|t-u|$ (`supGradeError_scaledTranslatedGrading`).
Write $T=\operatorname{scaledLifetime}(s)$, the larger of the two arm
lifetimes. If $\varepsilon<u-t$ and $2\varepsilon<T$, test the diagonal pair at
the birth of the longer arm of the $t$-delayed module plus $\varepsilon$ in
every coordinate: the widened map is that arm's map over the displacement
$2\varepsilon<T$, which survives, while the $u$-delayed module has a zero fiber
there, because the tested grade is below $u$ in the coordinate where the arm
is born at the delay. The shorter arm does not suffice in general: its widened
map can already be zero. When $u<t$ the roles are exchanged by symmetry. So
erosion fails at every radius below $\min(|t-u|,T/2)$, for both ranks
(`scaledTranslatedHomology_not_rankErosion`,
`scaledTranslatedHomology_not_eRankErosion`), and both erosion distances equal
$\min(|t-u|,T/2)$, which is the interleaving distance
(`rankErosionDistance_scaledTranslatedHomology`,
`eRankErosionDistance_scaledTranslatedHomology`). Again the lower bound uses
neither the interleaving distance nor attainment. Erosion holds at the distance
itself, since the explicit optimal interleaving exists there
(`scaledTranslatedHomology_rankErosion_min`,
`scaledTranslatedHomology_eRankErosion_min`). Under the scale with
coordinates $1$ and $1/4$ the arm lifetimes are $1/4$ and $1/2$, so $T=1/2$;
between the delays $0$ and $1/2$ the radius $1/8$ is a failing radius at which
only the longer arm witnesses the failure, and the certificate reads
$1/8<1/4=1/4\le1/2$, with the maximal grade error strictly above the distance
(`scaledTranslatedHomology_rankErosion_failure_certificate_eighth`).

The scaled module `scaledHomology k s hs` itself, compared with the zero
module (`TDA.Persistence.FiniteSimplicialErosionScaling`), has interleaving
distance $T/2$ to zero (`coordinateInterleavingDistance_scaledHomology_zero`).
If $2\varepsilon<T$, test the diagonal pair at the birth of the longer arm plus
$\varepsilon$ in every coordinate: the widened map is that arm's map over the
displacement $2\varepsilon<T$, which survives, while every rank of the zero
module vanishes. So erosion against zero fails at every radius below $T/2$,
for both ranks (`scaledHomology_not_rankErosion_zero`,
`scaledHomology_not_eRankErosion_zero`), and both erosion distances to zero
equal $T/2$, which is the interleaving distance
(`rankErosionDistance_scaledHomology_zero`,
`eRankErosionDistance_scaledHomology_zero`). The lower bound uses neither the
interleaving distance nor attainment. Erosion against zero holds at $T/2$
itself, by the explicit optimal interleaving
(`scaledHomology_rankErosion_zero`, `scaledHomology_eRankErosion_zero`). Under the scale with coordinates $1$ and
$1/4$, $T=1/2$ and the radius $1/8$ is a failing radius at which only the longer
arm witnesses the failure. The fixture uses the general finitely presented
certificate, which needs no realization of the zero module as a finite
simplicial homology; the finite simplicial certificate would first require
exhibiting zero as such (for instance by a constant grading), which is not
attempted here. It gives $1/8<1/4=1/4$
(`scaledHomology_rankErosion_failure_certificate_zero_eighth`).

Two uniform scalings compare two nonzero modules
(`TDA.Persistence.FiniteSimplicialErosionTwoScales`). For $c,c'>0$ over any
field let $M_c$ be `scaledHomology k (fun _ => c) _`, with scaled lifetime
$c$ (`scaledLifetime_const`). Both erosion distances between $M_c$ and $M_{c'}$
equal
$$\min\bigl(2|c-c'|,\ \max(c,c')/2\bigr)$$
(`rankErosionDistance_scaledHomology_const`,
`eRankErosionDistance_scaledHomology_const`). There are two independent upper
bounds. Every literal face grade lies in $[0,2]$
(`boundaryTetrahedronGrading_grade_mem_Icc`), so the grade error of the two
scalings is at most $2|c-c'|$ and in fact equals it
(`scaledGrading_const_grade_error`, `supGradeError_scaledGrading_const`); the
grade-error bound on erosion then gives $2|c-c'|$. Once $2\varepsilon$ reaches
both scaled lifetimes, every widened rank of either module vanishes by the
four-point rank inequality, so erosion holds
(`scaledHomology_rankErosion_of_scaledLifetime_le`,
`scaledHomology_eRankErosion_of_scaledLifetime_le`); this cap lemma is stated
for arbitrary positive scales, but only the uniform case has a closed formula.
For the lower bound take $c<c'$ and $\varepsilon<2(c'-c)$ with
$2\varepsilon<c'$, and test the diagonal pair $a=b$ with first coordinate
$\max(2c,\,c'+\varepsilon)$ and second coordinate $\varepsilon$. The widened
map of $M_{c'}$ at this pair is the nonzero map of its second arm, so its rank
is at least one, while the fibre of $M_c$ at the pair is zero because the first
coordinate is at least $2c$. Both terms of the maximum are needed: neither
alone keeps the widened map of $M_{c'}$ alive and the fibre of $M_c$ zero.
Erosion therefore fails below the minimum, for both ranks
(`scaledHomology_const_not_rankErosion_of_lt`,
`scaledHomology_const_not_rankErosion`,
`scaledHomology_const_not_eRankErosion`), and the lower bound uses only the
failed tests, neither the interleaving distance nor attainment. For $c<c'$ the
formula has two regimes, separated by the critical ratio $c'/c=4/3$: up to it
the distance is $2(c'-c)$ and equals the maximal grade error; beyond it the
distance is $c'/2$, strictly below the maximal grade error; the two values agree
at $c'/c=4/3$, and the distance is $0$ for $c=c'$. The failing tests compare a
nonzero rank of the larger module with the zero fibre of the smaller one. No
equality of the erosion distance with an interleaving distance is claimed for
this family. The fixtures use the scales $1$ and $2$ (lifetime-cap regime): the
radius $3/4$ is a failing radius
(`scaledHomology_const_not_rankErosion_threeQuarters`), the certificate reads
$3/4<d_E\le d_I\le 2$
(`scaledHomology_const_rankErosion_failure_certificate_threeQuarters`), the
erosion distance is $1$ over the rationals while the maximal grade error is
$2$, and, over `ZMod 2`, the scales $1$ and $5/4$ (grade-error regime) have
extended erosion distance $1/2$.

## Zero radius, zero distance and future extensions

`rankErosion_zero_iff` identifies the **predicate** `RankErosion 0 M N` with
equality of all weak-pair ranks. Consequently equal rank invariants give distance
zero. This theorem does not identify the infimum equation $d_E(M,N)=0$ with
that predicate, nor does it classify modules up to natural isomorphism. The
four assertions `RankErosion 0`, $d_E=0$, equal rank invariants and
isomorphism are related as follows.

- For all modules, `RankErosion 0` is equality of the ranks at all weak pairs
  (`rankErosion_zero_iff`), and it gives $d_E=0$
  (`rankErosionDistance_le_of_erosion`).
- For finite-dimensional fibers, isomorphic modules have $d_I=0$ and hence
  $d_E=0$ (`coordinateInterleavingDistance_eq_zero_of_iso`,
  `rankErosionDistance_le_coordinateInterleavingDistance`); the isomorphism is
  an interleaving at radius zero and gives `RankErosion 0`
  (`CoordinateInterleaving.ofIso`, `CoordinateInterleaving.rankErosion`).
- $d_E=0$ gives equal rank invariants for finitely presented modules
  (`GradedFree.finitelyPresented_rankErosionDistance_eq_zero_iff`). It does
  not for finite-dimensional fibers in general: the module supported at one
  grade has distance zero from the zero module
  (`closedBox_zero_distance_zero_and_ranks_differ`).
- Equal rank invariants do not give an isomorphism, also for finitely
  presented modules: in two parameters, ranks do not record how the images of
  maps from incomparable grades meet
  ([nonseparation](#fixed-radius-certificates-and-nonseparation)).
- For finitely presented modules, $d_I=0$ is isomorphism
  (`GradedFree.finitelyPresented_distance_eq_zero_iff_iso`).

The supplied results of the [extension proposal](https://github.com/uda-lab/tda-lib/issues/865)
are routed in [choosing a result](#choosing-a-result); the remaining limits are
listed in [what is not provided](#what-is-not-provided).

## What is not provided

- **Further exact-distance families.** Exact erosion distances, with lower
  witnesses from actual structure maps and their caps, are proved for five
  tetrahedron-boundary PH₁ comparisons:
  `RankResolutionDegreeTwoSimplicial.rankErosionDistance_translatedHomology`,
  `RankResolutionDegreeTwoSimplicial.rankErosionDistance_coordinateTranslatedHomology`,
  `RankResolutionDegreeTwoSimplicial.rankErosionDistance_scaledTranslatedHomology`,
  `RankResolutionDegreeTwoSimplicial.rankErosionDistance_scaledHomology_zero` and
  `RankResolutionDegreeTwoSimplicial.rankErosionDistance_scaledHomology_const`
  (two uniform scalings). Further families with their own cap or critical-radius
  behaviour are not supplied: anisotropic or translated two-scale comparisons
  (for anisotropic scales only the upper bounds are proved, and no closed
  formula is claimed), and sharp tests between two nonzero ranks, since every
  failing test of the two-scale family compares a nonzero rank with a zero fibre
  ([#1048](https://github.com/uda-lab/tda-lib/issues/1048)).
- **Limits of the test on rationally graded complexes.**
  `RatGradedInput.runErosion` certifies pass and failure for the actual homology
  modules, with a worked example
  ([testing two rationally graded complexes](#testing-two-rationally-graded-complexes)).
  Its remaining limits:
  - it tests one selected degree per run;
  - its coefficients are `ZMod 2` only;
  - faces must be listed after their proper faces, and the input is not sorted
    internally;
  - the parameter count `n` is a free generalisation, untested for `n > 2`;
  - it performs no exact radius minimisation, and the exact erosion distance of
    the worked example is not formalised;
  - no runtime bound is claimed.
- **Other fields, radius minimisation and complexity bounds.** The runner works
  over F₂ at one given rational radius.
- **A coordinatewise-strict erosion predicate**, and a strict-pair predicate on the
  extended rank: `StrictRankErosion` uses `rankOfStructureMap` only.
- **Universe generality.** `RankErosion`, `StrictRankErosion`, `ERankErosion` and
  their distances take `PModule.{u,0,u}`; attainment and certificates take
  `GradedFree.FinitelyPresented.{u,0,0}`. `eRankOfStructureMap` and
  `PModule.CoordQTame` are polymorphic in the fibre universe.
- **Classification by ranks.** Equal rank invariants do not determine the module.
  The library exhibits this for two parameters:
  `RankErosionCertificateExamples.arms_nonseparation` gives
  two finitely presented two-parameter modules over `ZMod 2` with erosion distance
  $0$ and nonzero interleaving distance, and
  `RankErosionCertificateExamples.arms_not_iso` shows that they are not isomorphic. No example with more than two parameters is
  formalised.

## Imports and source convention

Import `TDA.Persistence` for the public area API. Narrow imports are
`TDA.Persistence.RankErosion`, `TDA.Persistence.RankErosionInterleaving`,
`TDA.Persistence.RankErosionWitness`, `TDA.Persistence.RankErosionGrid`,
`TDA.Persistence.F2GridRep`, `TDA.Persistence.F2GridErosion`,
`TDA.Persistence.F2GridHomologyInput`, `TDA.Persistence.F2GridHomologyIso`,
`TDA.Persistence.F2GridHomologyErosion`,
`TDA.Persistence.StrictRankErosion`,
`TDA.Persistence.RankErosionAttainment`,
`TDA.Persistence.RankErosionCertificate`,
`TDA.Persistence.StructureMapERank`, `TDA.Persistence.ERankErosion`,
`TDA.Persistence.ERankQTame`, `TDA.Persistence.CoordinateQTame`,
`TDA.Persistence.FiniteSimplicialErosion`,
`TDA.Persistence.FiniteSimplicialErosionTranslation`,
`TDA.Persistence.FiniteSimplicialErosionCoordinateTranslation`,
`TDA.Persistence.FiniteSimplicialErosionScaledTranslation`,
`TDA.Persistence.FiniteSimplicialErosionScaling` and
`TDA.Persistence.FiniteSimplicialErosionTwoScales`. Their declarations are in
`TDA.Persistence`, except that the translated- and scaled-family results are in its
`RankResolutionDegreeTwoSimplicial` namespace; the concrete hook witnesses are in its
`RankErosionWitness` namespace, the grid criterion is in
`TDA.Persistence.CoordinateGrid`, and the executable representations are in
`TDA.Persistence.RatGrid`, `TDA.Persistence.F2GridRep` and
`TDA.Persistence.RatGradedInput`.
The strict-pair examples are in `TDA.Persistence.StrictRankErosionExamples`
the attainment examples in `TDA.Persistence.RankErosionAttainmentExamples` and
the certificate examples in `TDA.Persistence.RankErosionCertificateExamples`,
the generated-input examples in `TDA.Persistence.F2GridHomologyInputExamples`,
`TDA.Persistence.F2GridHomologyIsoExamples` and
`TDA.Persistence.F2GridHomologyErosionExamples`,
the extended-rank examples in `TDA.Persistence.StructureMapERankExamples`,
the extended-rank erosion examples in
`TDA.Persistence.ERankErosionExamples`, the q-tame examples in
`TDA.Persistence.ERankQTameExamples`, the coordinatewise q-tame examples in
`TDA.Persistence.CoordinateQTameExamples` and the simplicial examples in
`TDA.Persistence.FiniteSimplicialErosionExamples`;
the attainment and certificate theorems are in `TDA.Persistence.GradedFree`.
Coordinate notation uses `open scoped TDA.Persistence`.

[Puuska](https://arxiv.org/html/1710.01577v1) takes the rank invariant to be the
image of F(a < b) (Definition 17) on strict pairs a < b, and defines the erosion
distance d_E (Definition 5); the
[source record](references.md#Puuska17-v1) limits the comparison to this pair
convention. The library's `RankErosion` uses weak pairs and a
finite-dimensional specialization. `StrictRankErosion` uses the strict pairs of
the product order with the same diagonal shift, and the
[comparison above](#strict-pairs) relates the two library predicates.

For the pair convention, the exact version arXiv:1710.01577v1 was consulted.
Its §1 defines the pair set Dgm_P as the pairs (a, b) of P × P with a < b, and
its footnote 2 fixes a < b to mean a ≤ b and a ≠ b. The introduction defines
Dgm_{Rⁿ} in the same way and states the erosion conditions as
f(a − ε, b + ε) ≤ g(a, b) and g(a − ε, b + ε) ≤ f(a, b) for all (a, b) in
Dgm_{Rⁿ}. Definition 5 defines d_E as the infimum of the ε with ∇Ω_ε f ≤ g and
∇Ω_ε g ≤ f, or ∞; Definition 17 takes the rank invariant to be the image of
F(a < b); Definition 23 uses Ω_ε(a) = a + ε·1. The set Dgm′_{Rⁿ} of the pairs
with aᵢ < bᵢ for each i is separate and is used only for d_T (Definition 29).
So the strict-pair relation `a ≤ b ∧ a ≠ b` and the diagonal shift of
`StrictRankErosion` match the paper's convention.

Two points were not verified. The paper does not state explicitly that ≤ on Rⁿ
is the product order; this is implied by the sublevel sets and by a
coordinatewise step after Theorem 30. And the paper works with images in a
preordered abelian category, not with `finrank`, so agreement of the predicates
beyond the pair convention is not established.

The comparison of the two library predicates, its boundary cases, the
finite-presentation erosion attainment, the fixed-radius equivalence, the
certificate, the nonseparation example and the extended image rank are
library derivations. No
theorem about strict pairs in this note is attributed to a numbered result of
the paper. See the [source record](references.md#Puuska17-v1).
