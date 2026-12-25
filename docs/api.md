# Public API and import guide

For a short overview, start with the [guide by subject](README.md). This guide
describes the current checkout; the [changelog](../CHANGELOG.md) links to published
versions and their migration information.

## Entry points

```lean
import TDA.Persistence -- one ordinary library area
```

Use `import TDA.Library` for all nine ordinary areas, including `TDA.Probability`,
`TDA.Sheaf` and `TDA.Stability`, which have their own aggregators and pin files. These entry points exclude the standalone example and
acceptance modules. The standalone `TDA.Persistence.EphemeralIntervalIso` module identifies
the algebraic sum of all real singleton intervals with the rational ephemeral module. The two
rational Hom-cover demonstrations are in
`TDA.Persistence.FiniteRankProjectiveHomCoverExamples`; import either module directly or use
`TDA.Persistence.Examples` for both and the other Persistence examples.
For other worked examples, import their module directly or import the area's example
aggregator.
`TDA.Examples` collects the eight example aggregators; `TDA.Probability` has no fixtures.

`import TDA` deliberately loads both `TDA.Library` and `TDA.Examples`. It is the
comprehensive root used by the build, theorem axiom audits and module-reachability
coverage. The default `lake build` therefore still builds every module, even though
ordinary consumer imports are smaller. `scripts/build-docs.sh` generates API pages
from `TDA.Library` and its transitive imports. Standalone examples remain available through
their source modules and example aggregators; they are outside the normal documentation target.

This is a module boundary, not an export whitelist: Lean imports expose the declarations
of their dependencies, including existing small examples embedded in implementation
modules. The area aggregators and the library/example roots contain only imports.
Namespaces containing `Examples` are for demonstrations, not the main consumer API.

`TDA.Basic` provides `TDA.finitePositivePartMax` for two real coordinate families
over a `Fintype`. It returns the maximum of the positive parts of `b i - a i`
as a nonnegative real. `finitePositivePartMax_le_iff` characterises an upper bound
by the corresponding inequalities on every coordinate, and
`finitePositivePartMax_eq_zero_of_isEmpty` gives zero for an empty index type.
Mapper's `coverResolution` and Persistence's `finiteUpsetPairCost` use this maximum.

## Areas and intended use

| Import and namespace | Main definitions and theorem families | Requirements and scope |
|---|---|---|
| `TDA.Filtration` / `TDA.Filtration` | `SimplicialFiltration`, support, `FilterFunction`, sublevels, `CompatibleOrder`, `OrderingEquivalent` and order chambers; ambient Čech complexes and relations (`Cech`); greedy sparse Rips filtrations (`SparseRips`, one-parameter) and normalized subdivision-Rips bifiltrations (`SubdivisionRips`) | Values belong to nonempty faces. Ordered values are separate from the ambient vertices; compatible enumerations require finite total faces. Support can grow with the index. |
| `TDA.Simplicial` / `TDA.Simplicial` | Face `Chain`, signed `boundary`, square-zero chain complex, inclusion maps, `vertexChainMap`, `simplicialChainMap`, `simplicialHomology` / `simplicialHomologyMap` with the order-free `simplicialHomologyOrderFree`, `simplicialHomologyOrderFreeIso`, `simplicialHomologyIso_of_linearOrder`, `simplicialHomologyMapOrderFree` and cross-universe `simplicialHomologyMapOrderFreeCrossUniverse`, finite coordinates, `VertexMap` / `Contiguous` / `PrismAdmissible`, arbitrary-apex cones (`ApexInsertionClosed`) and `barycentricHomologyIso` ([barycentric subdivision and prism homotopies](#barycentric-subdivision-and-prism-homotopies)) | Signed chains use an ambient vertex order and a ring. `simplicialHomologyMap` takes its source and target vertex types in one universe, with the ring in an independent universe. `simplicialHomologyOrderFree` is defined for an arbitrary vertex type (the order is chosen internally by `IsWellOrder.linearOrder WellOrderingRel`); `simplicialHomologyOrderFreeIso` identifies it with `simplicialHomology` for every supplied order, `simplicialHomologyIso_of_linearOrder` identifies the homology for two supplied orders, and `simplicialHomologyMapOrderFree` is natural against these isomorphisms (`simplicialHomologyMapOrderFree_iso_naturality`, `simplicialHomologyMap_comp_iso_of_linearOrder`); dimensions transfer through them (`finrank_simplicialHomologyOrderFree_eq`, `finrank_simplicialHomologyOrderFree_top_zero`). Finite-dimensional homology additionally uses a field and finite faces. A vertex map may identify vertices; contiguity is reflexive and symmetric, with composition laws, and is not asserted transitive. Cone contractions assume the chosen apex is a face and can be inserted into every face (`ApexInsertionClosed`). For barycentric homology, the vertex type is finite and nonempty, and its finite subsets have an auxiliary `LinearOrder (Finset V)`; naturality is for same-carrier inclusions. |
| `TDA.Persistence` / `TDA.Persistence` | `PModule`, structure maps and reindexing; finite intervals, rank barcodes and decomposition; `Diagram`, `dgm`, `dgmOrderFree`, reduction, stability and calculus | The functor core needs a ring and a preorder, with independent coefficient/index/carrier universes. Finite decomposition has its narrower field, finite-chain, pointwise finite-dimensional and same carrier/coefficient universe assumptions. Sublevel diagrams and calculus retain their stated finite-face and local-lift hypotheses. `dgm` takes its coefficient field in the universe of the vertex type (`V : Type u`, `k : Type u`). `dgmOrderFree` accepts finite total faces and places its internal finite support labels in the coefficient field's universe, independently of the original vertex universe; it needs no order on the original vertices. The order-free `Rips.diagram`, `Cech.diagram` and `alphaRadiusDiagramOrderFree` take finite labels and a field in independent universes, with the vertex order chosen internally. |
| `TDA.Topology` / `TDA.Topology` | `CoverFamily`, `Covers`, `Refinement`, `nerve`, `nerveMap`, `nerveMap_contiguous`, `MultiNerveCell`, its `projection` and `multiNerveMap`, path-cover and cosheaf interfaces; measure bifiltrations on the restricted two-copy index (`MeasureBifiltration`), finite-uniform Gromov–Prokhorov witnesses (`FiniteGromovProkhorov`, `FiniteGromovProkhorovWitness`) and the large-face multicover cover (`MulticoverCover`); [quotient maps after products](math/reeb-thickening-constructible.md#point-set-tools) with a locally compact or proper factor (`isQuotientMap_prodMap_id_left`, `isQuotientMap_prodMap_id_right`, `isQuotientMap_prodMap_id_Icc`, `isQuotientMap_prodMap_id_of_isProperMap`, `isQuotientMap_prodMap_id_of_compactSpace`); [realizations, subdivision mesh and nerves of nested convex families](#realizations-subdivision-mesh-and-nerves-of-nested-convex-families): `Realization`, `Realization.coordinateStar` and `Realization.nerve_coordinateStar`, iterated barycentric subdivision (`SubdivisionRealization.complex`, `realize`, `barycentricProjection`) with the mesh bound `SubdivisionRealization.diam_le`, nerve-preserving thickenings (`exists_pos_nerve_thickening_eq`, `exists_pos_common_convex_thickening`) and the nerve inclusion theorems `ConvexNerve.isIso_simplicialHomologyIncl` and `ConvexNerve.isIso_simplicialHomologyIncl_of_compact`; [the algebraic core of singular Mayer–Vietoris](#the-algebraic-core-of-singular-mayervietoris): small singular chains (`simplicesIn`, `smallSimplices`, `smallChains`), `shortExact_smallChains`, the connecting map `bicartδ` with `bicartδ_eq`, `bicartδ_flip` and `bicartδ_naturality`, and the criterion `quasiIso_of_iterate_mem`; [affine chains and the subdivision diameter bound](#affine-chains-and-the-subdivision-diameter-bound): `AffineChains.affineSSet`, the cone `coneMap` with `coneMap_d` and `coneMap_zero_d`, `toSingularChains`, and the bounds `IsSubdivisionSimplex.diam_range_realize_le` and `IsIteratedSubdivisionSimplex.diam_range_realize_le`; [small chains of a cover and the Mayer–Vietoris sequence](#small-chains-of-a-cover-and-the-mayervietoris-sequence): `quasiIso_smallChainsι` for a cover by interiors, `mayerVietorisδ` and the exactness lemmas `mayerVietoris_exact_inter`, `mayerVietoris_exact_sum` and `mayerVietoris_exact_space`; [the Mayer–Vietoris connecting map: sign and naturality](#the-mayervietoris-connecting-map-sign-and-naturality): `mayerVietorisδ_eq_bicartδ`, the sign lemma `mayerVietorisδ_liftCycles`, `mayerVietorisδ_flip`, and naturality `mayerVietorisδ_naturality`, `mayerVietorisInterMap_naturality` and `mayerVietorisSumMap_naturality` along `subsetRestrict`; [singular homology of contractible spaces and Mayer–Vietoris dimension counts](#singular-homology-of-contractible-spaces-and-mayervietoris-dimension-counts): `isIso_singularHomologyFunctor_map_of_homotopyEquiv`, `isZero_singularHomology_of_contractibleSpace`, `isZero_singularHomology_of_isEmpty`, `finrank_singularHomology_zero_of_contractibleSpace`, the Mayer–Vietoris vanishing and finiteness lemmas, `epi_mayerVietorisSumMap_zero` and the Euler identity `sum_finrank_singularHomology_of_mayerVietoris`, and the singular Euler–Poincaré formula for realizations of complexes on a finite type (`isZero_singularHomology_realization`, `finiteDimensional_singularHomology_realization`, `sum_finrank_singularHomology_realization`) | An indexed set family need not cover anything; `Covers` states coverage separately. Labels may repeat and members may be empty. A nerve face is nonempty and has a common witness. Refinement selectors need not be injective. A multinerve cell is a path component of a nonempty finite intersection; the projection to the nerve is an order isomorphism only under `IntersectionsPathSubsingleton`. The quotient-map product lemmas place no separation hypothesis on the quotient map; product stability is stated only for a locally compact factor or a proper surjection, not for arbitrary quotient maps. The convex nerve inclusion theorems take a finite linearly ordered index type and families of subsets of a real normed space; the subdivision, mesh and star-intersection contractibility statements take a finite vertex type. |
| `TDA.Probability` / `TDA.Probability` | Atomic `Coupling`, `iid`, `transportCost`, `wasserstein` and `wassersteinInfinity`; the `pairEnergy` and `pairMaximum` moment bounds; `gromovWasserstein` and `gromovWassersteinInfinity`; the measure forms `MeasureCoupling`, `iidMeasure`, `measureWasserstein`, `measureGromovWasserstein` and their infinity versions | Couplings have exact probability marginals and costs are extended nonnegative infima; no optimizer is assumed. Atomic inputs are `PMF`s, measure inputs `ProbabilityMeasure`s. Gromov–Wasserstein uses the one-half distortion convention. The area contains no diagrams; `TDA.Persistence.RipsSampling` and `RipsSamplingMeasureStability` consume it. |
| `TDA.Reeb` / `TDA.Reeb` | Inverse-image path components, Reeb quotients and comparison maps; interval cosheaves, smoothing, interleavings and extended distance; finite data, graph realizations with the finite tree criteria `isTree_iff_simplyConnectedSpace_realization` and `isTree_iff_contractibleSpace_realization`, the incidence quiver and `incidenceGraph` of finite data with `card_incidenceGraph_edgeSet_le` and `RGraph.cosheafEquivalence`; `thickeningQuotient`, `thickeningQuotientAbsorptionIso`, `thickeningQuotientCompIso`, and `isRGraph_quotient_thickening_of_isConstructibleSpace`; `rgraphToConstructible`, `quotientRGraphAdjunction`, `RGraph.constructibleSmoothing`, `ConstructibleInterleaving`, `ConstructibleInterleaving.equivGeometric`, `constructibleInterleavingDistance`, `constructibleInterleavingDistance_eq_geometricInterleavingDistance` and `constructibleInterleavingDistance_eq_interleavingDistance`; `RGraph.IsRGraph`, `IsConstructibleSpace`, `RGraph.geometricInterleavingDistance`, `constructibleInterleavingDistance` and `RGraph.constructibleInterleavingDistance_le_edist` have carriers in universe `0`, and `RGraph.overIsoOfHomeomorph`, `RGraph.isConstructibleSpace_iff_of_homeomorph` and `RGraph.constructibleInterleavingDistance_eq_of_homeomorph` use height-compatible homeomorphisms between two universe-`0` carriers. With `X : Type u` and `Z : Type`, `RGraph.constructibleInterleavingDistance_le_edist_of_homeomorph` bounds the distance between the constructible heights transported along `X ≃ₜ Z` by the uniform extended distance on the original heights. For a carrier `X : Type u` in any universe, `RGraph.IsConstructibleHeight f` asks for a presentation `P : CylinderPresentation.{u} n` with compact locally path-connected pieces and a homeomorphism `X ≃ₜ P.Realization S` carrying `f` to `P.height S`; `RGraph.HeightPresentation f` holds these data, with `RGraph.isConstructibleHeight_iff_nonempty` and the choice `RGraph.IsConstructibleHeight.presentation`, and for `X : Type` the predicate is `IsConstructibleSpace` of `Over.mk (TopCat.ofHom f)` (`RGraph.isConstructibleHeight_iff`). Constructible heights include realization heights, lifts along `ULift` and heights on empty carriers (`RGraph.isConstructibleHeight_height`, `RGraph.IsConstructibleHeight.ulift`, `RGraph.isConstructibleHeight_of_isEmpty`). `FiniteReebData.shrink D` moves finite data in any universe to universe `0`; `FiniteReebData.shrinkHomeomorph` and `FiniteReebData.height_shrinkHomeomorph` give a height-preserving homeomorphism between the realizations of `D` and `D.shrink` over the same `S`, built with `CylinderPresentation.realizationHomeomorph` and `height_realizationHomeomorph` from piecewise homeomorphisms between presentations in two universes; `CylinderPresentation.ulift`, `uliftHomeomorph` and `height_uliftHomeomorph` lift every piece along `ULift`, and `ReebQuotient.mapHomeomorph`, `mapHomeomorph_mk` and `height_mapHomeomorph` descend a height-compatible homeomorphism of carriers in any universes to the Reeb quotients. For a presentation `H`, `RGraph.HeightPresentation.data`, `graph`, `graphHomeomorph`, `height_graphHomeomorph`, `quotientHomeomorph`, `height_quotientHomeomorph` and `intervalComponentsIso` give the universe-`0` path-component data, its graph object and the comparisons with it. `RGraph.reebGraphOfHeight hf` is the graph object of the chosen presentation, and `RGraph.reebQuotientHomeomorphReebGraphOfHeight` with `RGraph.height_reebQuotientHomeomorphReebGraphOfHeight` is a height-preserving homeomorphism from `ReebQuotient f`; `RGraph.isoOfHomeomorph` makes a height-compatible homeomorphism of total spaces an isomorphism of graph objects, `RGraph.reebGraphOfHeightIsoOfHomeomorph` identifies the Reeb graphs of heights related by a homeomorphism of carriers in any universes, and for `X : Type` `RGraph.reebGraphOfHeightIso` identifies the Reeb graph with `quotientRGraphFunctor.obj`. `RGraph.constructibleHeightDistance hf hg` is the geometric interleaving distance of the Reeb graphs of heights on carriers in any two universes; it is invariant under height-compatible homeomorphisms (`RGraph.constructibleHeightDistance_congr`), equals `constructibleInterleavingDistance` for carriers in `Type` (`RGraph.constructibleHeightDistance_eq_constructibleInterleavingDistance`), equals the interleaving distance of the interval components for carriers in one universe (`RGraph.constructibleHeightDistance_eq_interleavingDistance`), and is at most the uniform extended distance of `f g : C(X, ℝ)` on one carrier in any universe (`RGraph.constructibleHeightDistance_le_edist`). The universe change uses `Interleaving.whiskerRight`, `Interleaving.ofFullyFaithful`, `interleavingDistance_comp_of_fullyFaithful` and `interleavingDistance_comp_uliftFunctor` (the interleaving distance is invariant under a fully faithful functor, in particular `uliftFunctor`), and `intervalComponentsIsoOfHomeomorph` and `intervalComponentsULiftIsoOfHomeomorph` (interval components of heights related by a homeomorphism, in one universe or lifted from two). The fixtures `Examples.ConstructibleHeight.parallelHeight`, `singleHeight`, `parallelHeightUp`, `isConstructibleHeight_parallel`, `isConstructibleHeight_single`, `isConstructibleHeight_parallelUp`, `constructibleHeightDistance_parallel_single`, `constructibleHeightDistance_parallelUp_single` (`1/4` across universes `1` and `0`) and `constructibleHeightDistance_empty` apply this API. Further entries include `CylinderPresentation.levelHomeomorph`, `realizationSpace`, `levelPerturbation`, `CriticalValues.translate`, the [vertex-height perturbation API](math/reeb-graph-pl.md#vertex-height-perturbations-of-a-fixed-graph) of graph-PL heights (`abs_plHeight_sub_le`, `edist_ofFun_plHeight`, `edist_ofFun_plHeight_eq_edist`, `vertexHeightInterleaving`, `interleavingDistance_intervalComponents_plHeight_le`, `interleavingDistance_intervalComponents_plHeight_le_edist_ofFun`), and the [level-change stability, range and exact-distance API](math/reeb-geometric-interleaving-equivalence.md#level-perturbations-of-a-fixed-presentation), and translation of interval precosheaves (`OpenInterval.translate`, `translateFunctor`, `translatePre`, `translationInterleaving`, `Interleaving.isEmpty_of_nonempty_of_isEmpty`, `le_interleavingDistance_of_forall_exists_isEmpty`, `intervalComponents_add_const`, `interleavingDistance_intervalComponents_add_const`) with `GraphPL.plHeight_add_const` and `RGraph.geometricInterleavingDistance_eq_zero_of_isEmpty`, and [vertical translation of graph objects](math/reeb-rgraph-translation.md) (`RGraph.translateOver`, `toOverTranslateIso`, `translateRGraph`, `translateRGraphZeroIso`, `translateRGraphCompIso`, `cosheafFunctor_translateRGraph_obj`, `Interleaving.translatePre`, `interleavingDistance_translatePre`, `geometricInterleavingDistance_translateRGraph`, `geometricInterleavingDistance_translateRGraph_self`, `reebRel_add_const_iff`, `quotientTranslateIso`, `thickeningTranslateIso`, `geometricSmoothingTranslateIso`); reindexing of interleavings along interval functors (`Interleaving.reindex`, `reindexIso`), interval scaling (`OpenInterval.scale`, `scalePre`, `Interleaving.scalePre`, `interleavingDistance_scalePre`, `intervalComponents_smul`, `interleavingDistance_intervalComponents_smul`), and height-controlled map pairs (`HeightMapPair`, `HeightMapPair.natTrans`, `HeightMapPair.natTransSymm`, `HeightMapPair.natTrans_app_mk`, `HeightMapPair.natTransSymm_app_mk`, `HeightMapPair.interleaving`, `HeightMapPair.symm`, `HeightMapPair.ofUniformBound`, `HeightMapPair.interleavingDistance_le`, `HeightMapPair.interleaving_eq_perturbationInterleaving`, `followsWithin`, `followsWithin_mono`, `followsWithin_height_bound`, `HeightMapPair.ofInterleavingFollowers` and its two map equalities), and [presentation morphisms on a common grid](math/reeb-thickening-constructible.md#presentation-morphisms) (`CylinderPresentation.Hom`, `Hom.realize`, `Hom.height_realize`, `Hom.realize_id`, `Hom.realize_comp`, `Hom.toOverHom`, `FiniteReebData.Hom.toPresentationHom`, `realize_toPresentationHom`, `isQuotientMap_prodMap_quotMk`, `prodMap_quotMk_eq_iff`, `isQuotientMap_rawBandMap`), and the [thickening of one cylinder](math/reeb-thickening-constructible.md#one-cylinder) (`Thickening.cylinderThick`, `Thickening.cylinderThickHomeomorph`, `Thickening.cylinderHeight_cylinderThickHomeomorph`, `Thickening.vertexStripHomeomorph`, `Thickening.botIncl`, `Thickening.topIncl`, `Thickening.mapSpace`, `Thickening.pairThickHomeomorph`), [windows and transfers of a presentation](math/reeb-thickening-constructible.md#windows-and-transfers) (`CylinderPresentation.Window`, `windowMk_eq_iff`, `windowToSpace`, `transfer`, `transferFamily`, `transferHomeomorph`), and [the thickening presentation of a presentation](math/reeb-thickening-constructible.md#the-general-presentation) (`CylinderPresentation.thick`, `edgeIncl`, `vertexIncl`, `toProd`, `ofProd`, `thickHomeomorph`, `height_thickHomeomorph`, `shiftedThickHomeomorph`), and [constructibility of thickenings](math/reeb-thickening-constructible.md#theorem-427) (`CylinderPresentation.thickOverIso`, `isConstructibleSpace_thickening_of_isConstructibleSpace`, `thickeningFunctor`, `isConstructibleSpace_thickening_of_isRGraph`, `CylinderPresentation.windowFiberHomeomorph`), and the [thickening–cosheaf comparison on constructible ℝ-spaces](math/reeb-thickening-cosheaf-comparison.md) (`constructibleThickeningComparisonIso`, `constructibleThickeningQuotientComparisonIso`, `thickeningFunctorZeroSection`, `thickeningFunctorZeroIso`, `constructibleThickeningValueEquiv`, `constructibleThickeningQuotientValueEquiv`) | Components are path components of the inverse-image subspace. The tree criteria assume a finite vertex type; realizations of infinite trees are not claimed. General quotient comparison is a natural transformation. The graph/constructible-cosheaf equivalence is scoped to the declared finite real-graph category and value universe `0`. Geometric thickening composes laxly by a height-preserving addition map. It is noninjective on a nonempty carrier when both radii are positive, as for a point at radii `1` and `1`. When either radius is zero, the corresponding unit law makes addition a homeomorphism after transport along the band equality. The induced map after the Reeb quotient is a homeomorphism for all radii, and geometric smoothing of graph objects composes additively, `U_ε U_δ ≅ U_(ε+δ)`. Geometric interleavings of graph objects correspond bijectively to interleavings of their component cosheaves, so the geometric and cosheaf interleaving distances coincide and the geometric one satisfies the triangle inequality. Geometric smoothing enlarges along `ε ≤ δ`, geometric interleavings are monotone in the parameter, and every graph object is within geometric distance `ε` of its `ε`-smoothing. Constructible interleavings correspond bijectively to geometric interleavings of the Reeb graphs; the constructible distance equals the cosheaf distance of the interval components of the spaces themselves; zero distance does not give an isomorphism of spaces. The incidence graph forgets parallel edges; edge counts use `Nat.card`. An interval-local component obstruction excludes geometric interleavings whose double-thickening restriction is injective from a nontrivial to a subsingleton value; the parallel loop and the single edge have geometric distance exactly `1/4`. Absorption `ℛ T_ε ≅ U_ε ℛ` holds on all constructible ℝ-spaces; constructibility of `T_ε X` itself is the separate `isConstructibleSpace_thickening_of_isConstructibleSpace`. Level-change stability fixes the presentation and number of levels; compact locally path-connected pieces supply constructibility. Exact translation distance requires a nonempty realization. Arbitrary continuous perturbations are outside that API. The vertex-height bound controls the piecewise-linear extension of the vertex heights on a fixed graph, not arbitrary continuous functions with the same vertex values. The exact translation distance of interval components assumes a nonempty space and a range bounded below; the identity height of `ℝ` shows the bound is needed. Translation of graph objects is an isometry of the geometric distance; the exact self-translation distance `\|c\|` assumes a nonempty total space and is `0` otherwise. Scaling on graph objects, translation of the display locale and of Mapper reconstructions as graph objects are not provided. Nonzero scaling multiplies interval-precosheaf distances by the absolute scalar; reflection is an isometry. A `HeightMapPair` supplies continuous maps with height error at most `ε` and composite paths with height deviation at most `2ε`; for arbitrary topological spaces it is a sufficient interleaving criterion with no general converse asserted, while for graph objects (`RGraphCat`) an actual `ε`-interleaving gives a `HeightMapPair` at radius `ε + σ` for every `0 < σ` (`RGraph.exists_heightMapPair_of_geometricInterleaving`). No functional-distortion identity or optimality claim is made for the `2ε` path-deviation allowance. `followsWithin` records an open interval containing the source height inside its closed `σ`-neighbourhood and requires the target point to represent the image of the source component under the given transformation. If continuous maps follow the two transformations of an `ε`-interleaving within `σ`, `HeightMapPair.ofInterleavingFollowers` gives a pair at `ε + σ` using those exact maps, with return-path deviations at most `2(ε + σ)`. Presentation morphisms fix the grid and the cylinder parameter and need no Hausdorff, compact or locally path-connected pieces; `isQuotientMap_rawBandMap` presents the thickened realization by its thickened raw pieces, and no colimit theorem for arbitrary constructible spaces is claimed. The realization of `cylinderThick` is homeomorphic to `E × [a, d] × [-ε, ε]`, preserving height, for every topological `E`, `ε ≥ 0` and `a ≤ d` on every grid listing the four events; for a whole presentation, `thickHomeomorph` is the corresponding homeomorphism on every grid listing the shifted levels. Windows carry the quotient topology of their raw pieces and are not claimed to be height-window subspaces; transfers need not be injective at slab ends. The thickening of every constructible ℝ-space is constructible for every `ε ≥ 0`, with no Hausdorff hypothesis, presented on the shifted witness `S.shifted ε`; this is an admissible critical set, and its minimality is not claimed. The identification of the vertex pieces with height fibers (`windowFiberHomeomorph`) follows from the theorem and is not used in its proof. On constructible ℝ-spaces, in universe `0`, `C' T_ε ≅ S_ε C'` (Theorem 4.24 restricted) and the companion `C'' ℛ T_ε ≅ S_ε C'` are natural in all height-preserving maps, with `S_ε` the smoothing of constructible cosheaves; the companion identifies components, not points of the Reeb quotient with points of the space, and on graph objects both are the existing graph comparisons. Degree-zero singular homology of interval preimages is naturally the linearized component cosheaf (`intervalSingularHomologyIso₀`; see the [API section](#degree-zero-singular-homology-of-interval-preimages)). |

### Cross-universe order-free simplicial barcodes

For `V : Type u`, a field `k : Type v`, a finite total-face type, and a compatible order `e`,
`facePrefixModuleOrderFreeCrossUniverse` has the actual order-free `k`-homology of the original
indexed prefixes `e.prefixComplex i.val`, in `ModuleCat.{max u v} k`. Its object theorem
`facePrefixModuleOrderFreeCrossUniverse_obj` gives each value, and
`facePrefixModuleOrderFreeCrossUniverse_map` gives the original inclusion map.
`facePivotBarcodeOrderFreeCrossUniverse` returns the pivot intervals on those same indices.
`nonempty_facePrefixModuleOrderFreeCrossUniverseIsoPivotBarcodeOrderFree` gives a natural
isomorphism to the interval module after the explicit carrier lift
`ModuleCat.uliftFunctor.{u, v} k`. The barcode and isomorphism statements require a field and
decidable equality on `k`; the prefix module and map require only the field. Callers pass the
original filter and compatible order without writing a vertex relabelling or transported filter.
When `u = v`, `facePivotBarcodeOrderFreeCrossUniverse_eq_facePivotBarcodeOrderFree` proves
equality with the existing order-free barcode for that same compatible order.
`simplicialComplexULift` and `simplicialComplexULift_mono` lift complexes and inclusions, while
`simplicialHomologyOrderFreeULiftIso` and
`simplicialHomologyOrderFreeULiftIso_naturality` compare order-free homology and its inclusion
maps, with an independent lift amount `r`.

### Cross-universe order-free simplicial homology maps

`VertexMap.uliftTo` lifts a vertex map to independently chosen source and target universe levels;
`VertexMap.ulift` chooses the opposite vertex universe on each side. The induced map
`simplicialHomologyMapOrderFreeCrossUniverse` acts between the corresponding lifted
order-free homology modules. It agrees with the ordinary order-free map after a single carrier
lift when the vertex types share a universe
(`simplicialHomologyMapOrderFreeCrossUniverse_eq_of_sameUniverse`) and preserves identities
(`simplicialHomologyMapOrderFreeCrossUniverse_id`). The composition law
(`simplicialHomologyMapOrderFreeCrossUniverse_comp`) uses `moduleCatULiftSwapIso` to align the
orders of the two carrier lifts at the source, middle, and target.
`simplicialHomologyOrderFreeULiftIso_naturality_vertexMap` gives naturality for every vertex
map between vertex types in one universe.
`simplicialHomologyMapOrderFreeCrossUniverse_apply_simplicialHomologyClass` identifies, after
transport along the lift isomorphisms, the image of the class of a cycle of the lifted source
complex with the class of the cycle `vertexMapCycle`, whose chain is the vertex-chain image
(`vertexMapCycle_coe`).
`simplicialHomologyOrderFreeULiftIso_chain_classes` gives the cycle representative for the
single-lift isomorphism.
The Simplicial examples include `hollowTriangle_crossUniverse_class_map_nonzero` over
`ZMod 3`, `mergeTwo_crossUniverse_degreeOne_zero` for a vertex merge,
`crossUniverse_comp_three_universes`, and
`emptyComplex_crossUniverse_map_eq_zero`.
The chain comparison is `chainULiftMappedComplexIso` for the inherited order on lifted
vertices. `chainULiftMappedComplexIso_hom_f_single` gives its action on each face generator.
The isomorphism `homologyFunctorMapIso` compares the homology functors before and
after applying a homology-preserving functor.

### Order-free simplicial persistence modules and diagrams

For a filtration `F` over a preorder on vertices `V : Type u` with no order and a ring
`R : Type v`, `simplicialHomologyPModuleOrderFree R F n : PModule.{v, w, max u v} R P` is the
degree-`n` simplicial homology module for the vertex order chosen internally
(`IsWellOrder.linearOrder WellOrderingRel`). Its value at `p` is
`simplicialHomologyOrderFree (F p) R n` (`simplicialHomologyPModuleOrderFree_obj`) and its
structure maps are the order-free homology maps of the inclusions
(`structureMap_simplicialHomologyPModuleOrderFree`). For two linear orders on `V`,
`simplicialHomologyPModuleIso_of_linearOrder` is the isomorphism of the ordered modules with
components `simplicialHomologyIso_of_linearOrder`
(`simplicialHomologyPModuleIso_of_linearOrder_hom_app`), and
`simplicialHomologyPModuleOrderFreeIso` identifies the order-free module with
`simplicialHomologyPModule` for every supplied order
(`simplicialHomologyPModuleOrderFreeIso_hom_app`).

Consequently the diagrams do not depend on the vertex order: `dgm_congr_linearOrder` equates
`dgm k f n` for two linear orders on `V`, for every value order `α`, field `k : Type u`, filter
and degree, and `logDgm_congr_linearOrder` does the same for the log-scale diagram `logDgm`.
`moduleDiagram_eq_of_iso` states that isomorphic real modules have equal module diagrams on one
grid. For a field `k : Type v` in any universe, `logDgmOrderFree k f n` is the module diagram of
the descent `PModule.descend` of the log-scale module for the internal order (its fibers are
finite-dimensional by `finiteDimensional_logModule_obj`); for `k` in the vertex universe,
`logDgmOrderFree_eq` equates it with `logDgm k f n` for every supplied order.
`TDA.Persistence.SublevelDiagramLinearOrderExamples` compares the hollow-triangle diagrams for
the natural order of `Fin 3` and the reversed order `fin3Reversed` over `ZMod 2` and `ZMod 3`
(`hollowReal_dgm_congr_reversed_zmod2`, `hollowReal_dgm_congr_reversed_zmod3`), computes the
reversed-order diagrams `{(1, ⊤)}` over both fields (`hollowReal_dgm_reversed_one` and
`hollowReal_dgm_reversed_one_zmod3`) and the order-free log-scale diagram `{(0, ⊤)}`
(`hollowReal_logDgmOrderFree_one`). For a field in the vertex universe, the order-free log-scale
diagram of a finite complex without faces has no points in every degree
(`logDgmOrderFree_points_eq_zero_of_isEmpty`).

### Universe descent of pointwise finite-dimensional persistence modules

For a field `k : Type u` and a persistence module `M : PModule.{u,v,w} k P` on a preorder with
finite-dimensional stages (`[∀ p, FiniteDimensional k (M.obj p)]`), `PModule.descend M :
PModule.{u,v,u} k P` has the stage `Fin (finrank k (M.obj p)) → k` at `p` (`descend_obj`) and the
structure maps of `M` conjugated by the coordinate equivalences `PModule.descendEquiv` of
`Module.finBasis` (`structureMapLinear_descend`); its stages are finite-dimensional
(`finiteDimensional_descend_obj`). `PModule.descendUliftIso` identifies
`M ⋙ ModuleCat.uliftFunctor.{u, w} k` with `descend M ⋙ ModuleCat.uliftFunctor.{w, u} k`, and
for carriers in a universe `max u w`, `PModule.descendIso : M ≅ descend M ⋙
ModuleCat.uliftFunctor.{w, u} k`. Structure maps of the descent have the ranks of those of `M`
(`finrank_range_structureMapLinear_descend`, from `finrank_range_equiv_comp_comp`), and an
isomorphism `M ≅ N` induces `descendMapIso : descend M ≅ descend N`
(`nonempty_iso_descend_of_iso`). `finiteDimensional_comp_uliftFunctor_obj` keeps
finite-dimensionality under `ModuleCat.uliftFunctor`.

On `Fin N`, `structureMapRank_descend` equates the ranks of `descend M` with the ranks of the
structure maps of `M`, and `rankBarcode_descend_eq_iff` characterises `rankBarcode (descend M)`
as the barcode `B` with `B.countP (fun I => I.birth ≤ i ∧ j < I.death)` equal to the rank of the
structure map of `M` from `i` to `j` for every `i ≤ j`. For `M` in the field's universe,
`structureMapRank_descend_self` and `rankBarcode_descend` give the ranks and the barcode of `M`;
`rankBarcode_descend_congr` equates the barcodes of the descents of isomorphic modules, and
`rankBarcode_descend_uliftFunctor` gives the barcode of `A` for the descent of
`A ⋙ ModuleCat.uliftFunctor.{w, u} k`.

For real modules over a ring, `RealInterleaving.mapFunctor` carries an interleaving of `M` and
`N` to `M ⋙ G` and `N ⋙ G` for every functor `G` between module categories, and
`RealInterleaving.ofFullyFaithful` carries it back along a fully faithful `G`;
`nonempty_realInterleaving_comp_iff`, `realInterleavingDistance_comp_of_fullyFaithful`,
`nonempty_realInterleaving_uliftFunctor_iff` and `realInterleavingDistance_uliftFunctor` are the
resulting equivalences and distance equalities. For pointwise finite-dimensional real modules
over a field, `RealInterleaving.descend` and `RealInterleaving.ofDescend` transport
interleavings with the same parameter between `M`, `N` and their descents, so
`realInterleavingDistance_descend` equates the two distances, and
`FiniteConstructible.IsConstructible.descend` keeps finite constructibility on the same grid.
`FiniteConstructible.bottleneck_le_of_interleaving_descend` and
`FiniteConstructible.bottleneck_eq_distance_descend` are the algebraic stability bound and the
isometry for the module diagrams of the descents of finite-constructible, pointwise
finite-dimensional modules with carriers in any universe;
`FiniteConstructible.moduleDiagram_descend` equates the diagram of the descent with that of the module in the field's universe.

`TDA.Persistence.UniverseDescentExamples` computes, from the component counts in `edgeH0_rank`,
the barcode `{essentialBar, shortBar}` of the descent of `edgeH0`, the degree-zero homology over
`ZMod 3` of the graph filtration `edgeFiltration` (stages `edgeStage`) on `TwoVertex : Type 1`
(`edgeH0_rankBarcode_descend`); the empty barcode of the descent of the zero module
`zeroModule` with carriers in `Type 1` (`zeroModule_rankBarcode_descend`); bottleneck distance
zero for the descent of the real zero module `zeroReal` on the grid `emptyGrid`
(`zeroReal_isConstructible`, `zeroReal_bottleneck_descend`); and, for the one-bar module
`liftedBar` lifted to `Type 1`, the barcode `{lateBar}` of its descent
(`liftedBar_rankBarcode_descend`) and its zero-dimensional stage `0`
(`liftedBar_descend_finrank_zero`). The fixture instances `edgeH0_finiteDimensional`,
`zeroModule_finiteDimensional` and `zeroReal_finiteDimensional` supply the finite-dimensional
stages.

### Cross-universe order-free sublevel diagrams

For a finite-face complex on `V : Type u`, `dgmOrderFree k f n` places the used vertices in a
finite support type in the coefficient field's universe. It accepts a field `k : Type v` and
requires no order on the original `V`; its grade type still has a `LinearOrder`. The support
API is `usedVertices`, `usedVertexType`, `instFintypeUsedVertexType`, `supportLabel`,
`supportComplex`, `totalFaceRelabelEquiv`, `instFintypeTotalFaceSupportComplex`,
`totalFaceRelabelEquiv_val`, `totalFaceRelabel_card`, `totalFaceRelabel_subset_iff`,
`FilterFunction.toSupport`, `FilterFunction.toSupport_value`, and
`FilterFunction.toSupport_mem_sublevel_iff`. With an order supplied on the original vertices,
the real-grade theorem `dgmOrderFree_eq_dgm` compares with the existing same-universe `dgm`;
`dgmOrderFree_eq_toSupport` gives the real-grade support relabelling equality.
`dgmOrderFree_isPositive` applies to every linearly ordered grade type;
`dgmOrderFree_empty_faces` states that the point multiset is zero for a real-grade filter whose
total-face type is empty.

For real grades, `dgmOrderFree_eq_of_vertexMaps` transports diagrams across mutually inverse
vertex maps that preserve every sublevel, with hypotheses `[DecidableEq V]` and
`[DecidableEq W]`. `bottleneck_dgmOrderFree_le_faceSupDifference` gives finite-filter
bottleneck stability, and `bottleneck_dgmOrderFree_le_of_abs_sub_le` gives the uniform
face-value error form. The `Cech.diagram` companion agrees with `dgmOrderFree` through
`Cech.diagram_eq_dgmOrderFree`; `Cech.bottleneck_diagramOrderFree_le_displacement` gives
stability under same-label point displacement. The examples are
`typeOne_zmod2_stability`, `typeOne_zmod3_stability`, `hollowReal_dgm_zmod2_one`,
`hollowReal_dgm_zmod3_one`, `typeOne_hollow_dgm_zmod2_one`,
`typeOne_hollow_dgm_zmod3_one`, `typeOne_repeated_face_values`,
`nat_singleton_ordered_diagram_agrees`, `nat_one_is_unused`, `nat_ambient_is_infinite`,
`no_face_diagram_has_no_points`,
`hollow_triangle_repeated_face_grades`, and `cech_stability_client`. They cover independent
label and coefficient universes, unused labels, empty complexes, repeated face grades, and the
Cech bound.

### Height-map pairs from graph interleavings

For arbitrary topological spaces, a `HeightMapPair` is a sufficient interleaving criterion; no
general converse is asserted. For graph objects, an actual `ε`-interleaving and any positive
`σ` also give a `HeightMapPair` at radius `ε + σ`, via
`RGraph.exists_heightMapPair_of_geometricInterleaving`. This is the positive-slack direction.
See the [geometric-interleaving digest](math/reeb-geometric-interleaving.md).

### Continuous followers on finite Reeb realizations

`TDA.Reeb.exists_continuous_follower_of_finiteReebData` takes
`S : CriticalValues n`, `D : FiniteReebData.{u} n`, the height
`f := (ofFiniteData D).height S`, any topological `Y : Type u` with
`g : C(Y, ℝ)`, any `ε : ℝ≥0`, a natural transformation
`α : intervalComponents f ⟶ (smoothing ε).obj (intervalComponents g)`, and
any positive `σ : ℝ≥0`. It returns
`Φ : C((ofFiniteData D).Realization S, Y)` with `followsWithin α Φ σ`.
The theorem has no further assumptions on `Y`, `ε`, the edge incidences or
connectedness of the realization.

`TDA.Reeb.exists_continuousMap_of_paths` glues finitely many paths on a
closed real interval into one continuous map, preserving the cut-point values
and placing every value in a path range for a closed piece containing its
argument. The client fixtures `singleEdge_component_follower_fixture`,
`isolatedVertex_component_follower_fixture` and
`parallelEdges_component_follower_fixture` apply the public follower theorem.

| Import and namespace | Main definitions and theorem families | Requirements and scope |
|---|---|---|
| `TDA.Mapper` / `TDA.Mapper` | `ComponentIndex`, pullback component covers, `mapper`, its one-skeleton, `multiNerveMapper` and its projection onto `mapper`, refinement maps including `multiNerveMapperMap`, graph-PL comparison, uniform interval covers (`uniformCover`) with attained-range coverage, the label-set cell equivalence `cellsOverLabelsEquiv` with graph-PL edge cells, height-separating uniform covers (`HeightSeparating`, `exists_heightSeparating_uniformCover`, `heightSeparating_covers_range`, `range_plHeight_eq_Icc`) with the splitting `cellComponentsEquivSum`, vertex cells (`vertexCellsEquiv`) and the cell classification `uniformVertexCellsEquivLevel`, `uniformVertexCellsEquivSpans`, `uniformEdgeCellsEquivSpans` through `EdgeCrosses` and `EdgeSpans`, finite Reeb data of graph-PL input (`CoversVertexHeights`, `vertexHeightLevels`, `LevelVertex`, `SpanEdge`, `levelEnd`, `graphPLReebData`, `uncoveredEdgeEquivCrossesOfLevel`, `induceComponentsEquivOfEq`) with the star and gap bijections `graphPLStarEquiv`, `graphPLGapEquiv`, their incidence laws `graphPLStarEquiv_map_left`, `graphPLStarEquiv_map_right` and the finite-data isomorphism `graphPLExtractHom`, `graphPLExtractIso`, closed level sets of graph-PL height (`ClosedLevel`, `IsLevelWindow`, `closedLevelComponentsEquiv`, `componentMap_levelInclusion_bijective`, `graphPLReebDataVEquivClosedLevel`), constructibility and the cosheaf identification of graph-PL height (`isConstructibleAt_intervalComponents_plHeight`, `cellGraphIsoOfSameLevels`, `graphPLCosheafIsoOfIso`, `graphPLCosheafIso`, `isConstructibleCosheaf_intervalComponents_plHeight`, `cosheafFunctorGraphPLIso`, `geometricInterleavingDistance_graphPL`), the Reeb quotient of graph-PL height (`compactSpace_realization`, `exists_coversVertexHeights`, `graphPLReebMap`, `graphPLReebQuotientHomeomorph`, `graphPLReebQuotientIso`, `graphPLReebQuotientIsoOfIso`, `intervalComponentNatTrans_graphPLReebMap`, `isRGraph_graphPLReebQuotient`, `graphPLReebGraph`, `graphPLReebGraphIso`, `isIso_intervalComponentComparison_plHeight`, `geometricInterleavingDistance_graphPLReebGraph`), [executable incidence extraction](math/mapper.md#executable-incidence-extraction) from a Boolean adjacency function and rational heights (`HeightGraph`, `HeightGraph.Valid`, `HeightGraph.levels`, `HeightGraph.criticalValues`, `HeightGraph.coversVertexHeights`, `HeightGraph.label`, `HeightGraph.label_eq_label_iff_reachable`, `HeightGraph.componentEquiv`, `HeightGraph.cellList`, `HeightGraph.edgeList`, `HeightGraph.incidence`, `HeightGraph.incidence?`) and its identification with the finite Reeb data and the Reeb quotient (`HeightGraph.reebData`, `HeightGraph.reebDataIso`, `HeightGraph.reebDataIso_hom_v_inl`, `HeightGraph.reebDataIso_hom_v_inr`, `HeightGraph.reebDataIso_hom_e`, `HeightGraph.extractReebDataIso`, `HeightGraph.reebQuotientIso`, `HeightGraph.isEmpty_realization`), vertex-height stability of the graph-PL Reeb quotient (`heightRange_graphPLReebGraph`, `geometricInterleavingDistance_graphPLReebGraph_le`, `geometricInterleavingDistance_graphPLReebGraph_le_edist_ofFun`, `geometricInterleavingDistance_graphPLReebGraph_le_edist`, and `geometricInterleavingDistance_graphPLReebGraph_le_of_heightMapPair`) with extremal vertex-height lower bounds and exact vertical translation (`sSup_range_plHeight`, `sInf_range_plHeight`, `ofReal_abs_sup'_sub_le_geometricInterleavingDistance_graphPLReebGraph`, `ofReal_abs_inf'_sub_le_geometricInterleavingDistance_graphPLReebGraph`, `geometricInterleavingDistance_graphPLReebGraph_add_const`), the graph-PL realization as a constructible ℝ-space (`barycentric`, `t2Space_realization`, `edgePoint_eq_vertex_iff`, `edgePoint_eq_edgePoint_iff`, `locallyPathConnectedSpace_realization`, `realizationMap_injective`, `LevelPiece`, `levelPieceHomeomorph`, `compactSpace_closedLevel`, `locallyPathConnectedSpace_closedLevel`, `graphPLPresentation`, `graphPLPresentationMap`, `graphPLPresentationHomeomorph`, `graphPLComponentDataIso`, `graphPLReebMap_graphPLPresentationMap`, `graphPLPresentationIso`, `isConstructibleSpace_graphPLOver`, `graphPLReebQuotientIsoOfIso_graphPLComponentDataIso`, `graphPLSpace`, `quotientRGraphFunctor_obj_graphPLSpace`, `overBaseMap_graphPLSpace`, `isRGraph_quotient_thickening_graphPLOver`), and `CoherentCoverTower`, member-adapted MultiNerve Mapper comparison (`LevelsAdapted`, `exists_levelsAdapted`, `labelFace`, `uniformMapperData`, `uniformMapperCellsEquiv`, `uniformMapperIso`), refinement of graph-PL finite Reeb data (`graphPLRefineIso`, `graphPLRefineHom_trans_v`, `uniformMapperCanonicalIso`, `exists_uniformMapperCanonicalIso`, `graphPLRefineToOverIso`), the ordinary one-skeleton comparison `incidenceGraphUniformMapperIso`, `mapperOneSkeletonGraphPLIso` and `mapperOneSkeleton_connected_iff`, refinement-induced homology maps `mapperHomologyMap` with `mapperHomologyMap_eq`, `mapperChainHomotopy`, and the persistence module `mapperHomologyPModule` of refinements along a preorder with `mapperHomologyPModule_eq` and `CoherentCoverTower.structureMap_mapperHomologyPModule`, interleavings from cover maps between real towers (`mapperHomologyShiftMap`, `mapperHomologyInterleaving`, `mapperHomologyInterleaving_app_eq`, `realInterleavingDistance_mapperHomologyPModule_le`, `realInterleavingDistance_mapperHomologyPModule_le_add`), the pullback identification `mapperHomologyPModule_pullback`, and perturbation stability along the centred tower (`centredCover`, `centredCoverRefinement`, `centredMapperHomologyInterleaving`, `realInterleavingDistance_centredMapperHomology_le`), height-map-pair bounds for centred Mapper modules (`centredMapperPairVertexMap`, `_natural`, `_comp`, `centredMapperPairHomologyMap`, `centredMapperPairHomologyMapSymm`, `centredMapperPairInterleaving`, `realInterleavingDistance_centredMapperPair_le`, `_ofUniformBound`, `_graphPL_le`); these require supplied component orders but no finiteness, coverage or nonemptiness, and provide no diagram or bottleneck bound for the centred tower itself (the capped centred map-pair bounds are below), no converse, multinerve Mapper, order independence or executable Mapper extraction; and finite Mapper barcodes `mapperBarcode` with `mapperHomologyPModule_finiteDimensional`, `mapperBarcode_eq`, `nonempty_mapperBarcodeIso`, `finrank_range_mapperHomologyMap`, `mapperBarcode_eq_iff`, `nonempty_iso_iff_mapperBarcode_eq`, `CoherentCoverTower.finrank_range_simplicialHomologyMap` and the graph-PL face-finiteness instance `GraphPL.finite_mapperFace`, and two-input stability of categorical Mapper reconstructions (`interleavingDistance_coverComponents_le_add`, `geometricInterleavingDistance_graphPLMapperReconstruction_eq`, `geometricInterleavingDistance_mapperReeb_le_add_edist`, `geometricInterleavingDistance_graphPLReebGraph_le_mapperReeb_add`, `geometricInterleavingDistance_mapperReeb_le_graphPLReebGraph_add`, `ofReal_abs_sup'_sub_le_geometricInterleavingDistance_mapperReeb_add`, `tendsto_geometricInterleavingDistance_mapperReeb_pair`, `exists_graphPLMapperReconstruction_pair_le`), and categorical Mapper reconstruction of constructible ℝ-spaces (`finite_intervalComponents_constructibleSpace`, `constructibleMapperReconstruction`, `geometricInterleavingDistance_constructibleMapperReeb_eq`, `_le`, `_le_retained`, `tendsto_geometricInterleavingDistance_constructibleMapperReeb`, `retainedCoverResolution_le_coverResolution`), and rank obstructions to real interleavings (`finrank_range_structureMapLinear_le_of_realInterleaving`, `structureMap_eq_zero_of_realInterleaving`, `isEmpty_realInterleaving_of_finrank_lt`, `le_realInterleavingDistance_of_finrank_lt`, `le_realInterleavingDistance_of_structureMap_ne_zero`) and the zero-map interleaving `nonempty_realInterleaving_of_structureMap_eq_zero`, with their Mapper and centred-tower forms (`isEmpty_face_mapper`, `isEmpty_realInterleaving_mapperHomologyPModule_of_finrank_lt`, `le_realInterleavingDistance_mapperHomologyPModule_of_finrank_lt`, `isEmpty_realInterleaving_mapperHomologyPModule_of_isEmpty_face`, `le_realInterleavingDistance_mapperHomologyPModule_of_isEmpty_face`, `le_realInterleavingDistance_centredMapperHomology_of_finrank_lt`), and diagrams of step towers (`mapper_eq_bot_of_isEmpty`, `mapper_eq_bot_of_isEmpty_componentIndex`, `isZero_simplicialHomology_mapper_of_isEmpty`, `stepTower`, `stepRefinement`, `mapperHomologyPModule_stepTower`, `isConstructible_stepTower`, `stepMapperDiagram`, `stepMapperDiagram_eq`, `stepMapperDiagram_isPositive`, `stepMapperDiagram_eq_ofIndexBars_succ`, `stepMapperDiagram_eq_ofIndexBars`, `bottleneck_stepMapperDiagram_le`, `bottleneck_stepMapperDiagram_le_add`, `bottleneck_stepMapperDiagram_eq`, `stepMapperDiagram_interleaving_iff_matching`, `realInterleavingDistance_stepTower_eq_top_iff`), and the tightness of the step bounds (`le_bottleneck_stepMapperDiagram_of_finrank_lt`, `le_bottleneck_stepMapperDiagram_of_isEmpty_face`, `le_bottleneck_stepMapperDiagram_of_structureMap_ne_zero`, `isEmpty_realInterleaving_stepTower_of_isEmpty_face`, `heq_stepTower_shiftGrid`, `stepTowerToShiftGrid`, `stepTowerOfShiftGrid`, `bottleneck_stepMapperDiagram_shiftGrid_le`, `SurvivesToLast`, `le_realInterleavingDistance_stepTower_shiftGrid`, `realInterleavingDistance_stepTower_shiftGrid_eq`, `bottleneck_stepMapperDiagram_shiftGrid_eq`, `mapperHomologyMap_zero_ne_zero`, `survivesToLast_zero`, `bottleneck_stepMapperDiagram_shiftGrid_eq_zero_degree`, `bottleneck_stepMapperDiagram_eq_top_iff`), and exact translation of categorical Mapper reconstructions (`coverResolution_add_const`, `coverComponentsTranslateIso`, `interleavingDistance_coverComponents_add_const`, `geometricInterleavingDistance_graphPLMapperReconstruction_add_const`, `_of_covers`, `isEmpty_graphPLMapperReconstruction_of_isEmpty_cover`, `geometricInterleavingDistance_graphPLMapperReconstruction_of_isEmpty`), and capped centred step towers (`centredInterval`, `cappedIndex`, `cappedCentredCover`, `stageRadius`, `mem_cappedCentredCover_succ_iff`, `cappedCentredRefinement`, `cappedCentredPullbackRefinement`, `cappedCentredDiagram`, `cappedCentredDiagram_eq_pullback`, `bottleneck_cappedCentredDiagram_le_of_stageRadius_le`, `bottleneck_cappedCentredDiagram_eq`, `bottleneck_cappedCentredDiagram_le`, `uniformGrid`, `bottleneck_cappedCentredDiagram_uniformGrid_le`, `bottleneck_cappedCentredDiagram_grid_le`, `bottleneck_cappedCentredDiagram_le_add`, `bottleneck_cappedCentredDiagram_plHeight_le`, `bottleneck_cappedCentredDiagram_plHeight_uniformGrid_le`), and direct different-domain capped centred map-pair results (`cappedCentredPairVertexMap`, `cappedCentredPairVertexMap_mk`, `cappedCentredPairVertexMapSymm`, `cappedCentredPairVertexMapSymm_mk`, `cappedCentredPairVertexMap_natural`, `cappedCentredPairVertexMap_comp`, `cappedCentredPairVertexMapSymm_comp`, `cappedCentredPairHomologyMap`, `cappedCentredPairHomologyMapSymm`, `cappedCentredPairInterleaving`, `bottleneck_cappedCentredDiagram_le_of_heightMapPair`, `bottleneck_cappedCentredDiagram_pair_le`, `bottleneck_cappedCentredDiagram_pair_uniformGrid_le`, `bottleneck_cappedCentredDiagram_pair_le_ofUniformBound`, `bottleneck_cappedCentredDiagram_pair_plHeight_le`, `bottleneck_cappedCentredDiagram_pair_plHeight_uniformGrid_le`), and essential counts (`card_essentialPart_stepMapperDiagram`, `bottleneck_stepMapperDiagram_lt_top_iff`, `fullComponentIndexEquiv`, `componentIndexFullEquiv`, `mapper_full_eq_top`, `fullMapperHomologyIso`, `finrank_simplicialHomology_mapper_full_zero`, `isZero_simplicialHomology_mapper_full_succ`, `isEmpty_mapper_face_one_of_unique`, `finrank_simplicialHomology_mapper_full_zero_of_unique`, `card_essentialPart_cappedCentredDiagram_zero`, `card_essentialPart_cappedCentredDiagram_succ`, `card_essentialPart_cappedCentredDiagram_zero_of_unique`, `bottleneck_cappedCentredDiagram_lt_top`, `card_essentialPart_cappedCentredDiagram_plHeight`, `card_essentialPart_cappedCentredDiagram_plHeight_zero_of_unique`); graph-PL height scaling (`plHeight_smul`, `geometricInterleavingDistance_graphPLReebGraph_smul`, `_neg`, `_affine`), split trees (`splitHeights`, `geometricInterleavingDistance_splitY`) and merge/split bounds (`ofReal_min_le_geometricInterleavingDistance_mergeY`, `_splitY`, `geometricInterleavingDistance_mergeY_bounds`, `_splitY_bounds`) | Input is a continuous map and an indexed target family. Coverage and multiplicity are explicit hypotheses where used. The MultiNerve Mapper is the multinerve of the component cover; its projection onto `mapper` is surjective and is an order isomorphism under `IntersectionsPathSubsingleton (componentCover f U)`. Every real number lies in at most two members of the uniform family exactly when `2g ≤ r` (for at least three members and `g < r`); its union is the window `(a, a + n(r − g) + g)` for `0 < g ≤ r` and `0 < n`. The graph-PL finite Reeb data need no covering hypothesis; closed-level components are classified by `LevelVertex` for finite vertex sets, and inclusion into any level window is bijective on components. The star and gap comparison assumes every vertex height is a level of the critical list, while the Mapper comparison is at member-adapted levels. The refinement comparison assumes the coarser list covers the vertex heights. Constructibility at the specified critical list and the corresponding cosheaf identification assume a list covering the vertex heights and `V : Type`; constructibility at a noncovering list can fail (fixture D5). The Reeb quotient identification assumes a covering list, which cannot be dropped (fixture R6); the slice statements use `V : Type`, while the list-free corollaries need no list. The presentation map is injective for every list, while the homeomorphism assumes a covering list (fixture K5). Closed levels are compact and locally path-connected for finite vertex sets. The slice statements use `V : Type`. Finiteness is conditional; tower identity/composition are supplied coherence data. Refinement-induced homology maps use supplied linear orders on component-index types in one universe and any ring; two refinements between the same families induce the same map, and `mapperHomologyPModule` needs no selector identity or composition equations, agrees with the strict tower's maps and is independent of the selected refinements. A finite Mapper barcode is the canonical rank barcode of `mapperHomologyPModule` on `Fin N`; it needs finitely many faces of the given degree at every stage, a field, and the field, domain and index types in one universe. It is independent of the selected refinements and classifies these modules up to natural isomorphism; finite graphs with finitely many interval labels satisfy the finiteness hypothesis without coverage. These diagram constructions use finite-constructible step modules. For a finite vertex type and `0 < ρ`, `exists_heightSeparating_uniformCover` supplies a separating cover with `0 < g`, `2g ≤ r < ρ`, `0 < n`, `m - (r - g) < a < m` and `M < a + n * (r - g) + g`. When the heights lie in `[m, M]`, `heightSeparating_covers_range` supplies coverage of the attained range. For a finite nonempty vertex type with heights in `[m₀, M]` and `0 < ρ`, `exists_uniformMapperCanonicalIso` supplies an adapted list containing the canonical heights and uniform cover parameters with `0 < g` and `2g ≤ r < ρ`. The isomorphism identifies the Mapper data with the refinement from the canonical list. The one-skeleton isomorphism assumes `2g ≤ r` and fails without it (fixture M5). Vertex-height stability fixes the graph and bounds the Reeb distance by `edist h g` without any order, level-count or constructibility hypothesis; it is not an equality in general, and extremal vertex heights bound it below and make it exact for vertical translations. Selected cover maps shifting by `η` in both directions between two real towers give an `η`-interleaving of their Mapper homology modules with no commutation assumed; maps at pointwise distance `δ` give a `δ`-interleaving along the centred tower. A step tower places finitely many cover families on the cells of a finite grid of radii, with an empty family before the first radius; its Mapper homology module is finite-constructible, and with finitely many faces in the given degree its real diagram `stepMapperDiagram` is the `ofIndexBars` image of the finite Mapper barcode. Cover maps shifting by `η` between two step towers bound the bottleneck distance of their diagrams by `η`, and that distance equals the real interleaving distance of the modules. The centred tower can fail finite constructibility. For spacing `1` and constant height `0` on the unit interval, degree-zero homology vanishes at radius `0` and is nonzero at every positive radius. For a nonempty grid, the capped centred tower starts with an empty stage, uses centred intervals at intermediate stages and ends with the full family at radius `⊤`. An empty grid has only stage `0`, with no labels and radius `⊥`. For maps at pointwise distance `δ`, their diagrams are at bottleneck distance at most `δ + μ` on a grid of mesh `μ`, and at most `δ` on a uniform grid of spacing `h` when `δ = p h`; for one map, two grids whose meshes, first radii and last radii are within `η` give diagrams within `η`. The perturbation fixtures exhibit the role of the full cap and the mesh term. Over a field, an `ε`-interleaving bounds the rank of each structure map `M(t → t + 2ε)` by the dimension of `N (t + ε)` when that one value is finite-dimensional; this gives lower bounds on the real interleaving distance, including the exact distance `1` of two shifted one-member towers and the bound `1/8` for the flat and steep maps. Bar-length lower bounds, tightness of the rank obstruction and the exact flat/steep distance are not claimed. Constructible-input reconstruction needs no Hausdorff, graph-PL or nonempty-input hypothesis and no supplied finiteness; its distance identity needs no coverage, while its error bounds and convergence need coverage of the attained heights. Two-input Mapper bounds require each cover to cover its own height's attained range, are inequalities rather than equalities, and compare reconstructions over one fixed graph only. The rank obstructions bound the bottleneck distance of two step diagrams below through the stage of the second tower at `t + ε`. For `le_bottleneck_stepMapperDiagram_of_finrank_lt`, the finite faces at each stage supply finite-dimensionality at that middle stage. The step tower on `shiftGrid ε c` has at `t` the family of the step tower on `c` at `t + ε`, and the selected stage refinements are cover maps shifting by `ε` in both directions, so the two diagrams are at bottleneck distance at most `ε`. If the homology map of the selected refinement from stage `1`, at the first grid value, to the last stage is nonzero in degree `n` (`SurvivesToLast`), the bottleneck distance and the real interleaving distance are exactly `ε`. In degree `0` a vertex at stage `1` supplies this condition. The bottleneck distance of two step diagrams is infinite exactly when their numbers of essential bars differ. Essential multiplicity equals last-stage homology dimension; finite bottleneck distance is equivalent to equality of these dimensions even for maps on different spaces. A finite nonempty full family on path-connected input is a simplex, so capped centred diagrams on nonempty grids have one essential degree-zero bar and none in positive degree, and any two such diagrams have finite bottleneck distance. With one label, the degree-zero count is the number of path components, or graph components for graph-PL input. Births, several-label disconnected degree-zero counts and finite bars are not computed. The survival hypothesis cannot be dropped (degree-one loop fixture). Exact distances for pairs of grids that are not translates, bar-length lower bounds and tightness of the bound `η` beyond translations are not claimed. Translating the height and a finite bounded cover by `c` moves the reconstruction by exactly `|c|` when some member has nonempty inverse image; over empty covers the distance is `0`. A continuous map `φ` with `f' ∘ φ = f` induces the vertex map `mapperDomainMap φ hφ U : mapper f U → mapper f' U` (`pullbackRestrict`, `domainIndexMap`, `componentDomainRefinement`, `mapperDomainMap_id`, `mapperDomainMap_comp`, `mapperMap_comp_mapperDomainMap`) and, for domains in one universe, homology maps `mapperHomologyDomainMap` and the module morphism `mapperHomologyPModuleMap` with identity and composition laws, commuting with the refinement-induced maps; the component orders of the two domains are independent supplied data and `φ` is arbitrary. A homeomorphism over the codomain gives the isomorphism `mapperHomologyPModuleIso`, real interleaving distance `0` (`realInterleavingDistance_mapperHomologyPModule_homeomorph`) and bottleneck distance `0` of step diagrams with an empty initial family (`bottleneck_stepMapperDiagram_homeomorph`) and of capped centred diagrams (`bottleneck_cappedCentredDiagram_homeomorph`); for a graph isomorphism with corresponding vertex heights, `realizationHomeomorph` and `bottleneck_cappedCentredDiagram_plHeight_iso` give distance `0` of the capped centred diagrams of the piecewise-linear heights. `stepMapperDiagram_eq_of_homeomorph` and `cappedCentredDiagram_eq_of_homeomorph` give diagram equality for independently ordered domains related by a height-compatible homeomorphism. The ordered constructors take component orders, and the identity homeomorphism gives equality across these orders on the same domain. `cappedCentredDiagram_congr` takes the orders as explicit arguments. The constructor `cappedCentredDiagramOrderFree` takes no order instance, equals `cappedCentredDiagram` for every supplied family of orders (`cappedCentredDiagramOrderFree_eq`) and carries the bounds `bottleneck_cappedCentredDiagramOrderFree_le`, `_plHeight_le` and `_plHeight_uniformGrid_le`. The same internal choice of component orders gives `mapperHomologyPModuleOrderFree`, isomorphic to `mapperHomologyPModule` for every supplied family of orders (`mapperHomologyPModuleOrderFreeIso`) and over a field, finite-dimensional at every parameter when the Mapper complex of every stage has finitely many faces in the degree (`mapperHomologyPModuleOrderFree_finiteDimensional`); `stepMapperDiagramOrderFree` and, on `Fin N`, `mapperBarcodeOrderFree` equal the ordered diagram and barcode for every supplied family of orders (`stepMapperDiagramOrderFree_eq`, `mapperBarcodeOrderFree_eq`), the module is isomorphic to the realization of its barcode (`nonempty_mapperBarcodeOrderFreeIso`), and two order-free modules on `Fin N` are isomorphic exactly when their barcodes agree (`nonempty_iso_iff_mapperBarcodeOrderFree_eq`). Along the centred tower, `realInterleavingDistance_centredMapperHomologyOrderFree_le` bounds the distance of the order-free modules of `f` and `g` by `δ` when `|f x - g x| ≤ δ`, and `le_realInterleavingDistance_centredMapperHomologyOrderFree_of_finrank_lt` states the rank lower bound through the structure maps and values of the order-free modules. The capped centred essential counts and finite bottleneck distance hold for `cappedCentredDiagramOrderFree` (`card_essentialPart_cappedCentredDiagramOrderFree_zero`, `card_essentialPart_cappedCentredDiagramOrderFree_succ`, `card_essentialPart_cappedCentredDiagramOrderFree_zero_of_unique`, `card_essentialPart_cappedCentredDiagramOrderFree_plHeight`, `card_essentialPart_cappedCentredDiagramOrderFree_plHeight_zero_of_unique`, `bottleneck_cappedCentredDiagramOrderFree_lt_top`). The fixtures `TDA.Mapper.RefinementHomologyOrderFreeCompanionsExamples` state the perturbation bound for the identity of `ℝ` and its translate `shiftByOne` over `ZMod 3` (`id_shiftByOne_interleavingDistance_le`), the merge barcode `{[0, 2), [0, 1)}` and its agreement with the ordered barcode for the reversed well order `mergeReversedOrder` (`merge_mapperBarcodeOrderFree`, `merge_mapperBarcodeOrderFree_eq_reversed`, `merge_mapperBarcode_reversed`, with `mergeIndex_finite`), the single edge with heights `h01` and `h31` on the grid `quarterGrid9` (`edge_bottleneck_cappedCentredDiagramOrderFree_lt_top`, `edge_essential_zero_orderFree`), and the empty barcode of the empty domain (`emptyDomain_mapperBarcodeOrderFree`, with `emptyMap_componentIndex_isEmpty` and `emptyMap_face_isEmpty`). Common nonzero affine changes scale distances across finite graphs by the absolute slope. A `HeightMapPair` between finite graph-PL spaces bounds the geometric distance of their Reeb quotients; it supplies no map between graph objects and no Mapper cover or reconstruction consequence; its Mapper homology consequences are the centred and capped centred map-pair bounds above. For the three-edge merge tree, `mergeSection` and `exists_mergeSection_path` give height-preserving sections and bounded realization paths, including the horizontal top edge when `c = M`; `mergeFoldHeightMapPair` gives a `b/2` height-map pair. For `0 < a < b ≤ M`, `geometricInterleavingDistance_mergeY_eq_min` proves distance `min (b-a) (b/2)`, recovering `b-a` when `b ≤ 2a` and giving `b/2 < b-a` when `2a < b`. Reflection gives the same exact split-tree value (`geometricInterleavingDistance_splitY_eq_min`). These formulas are specific to this tree and do not give a converse to the height-map-pair bound. |
| `TDA.Sheaf` / `Alexandrov` | `equivalence` | [Upper Alexandrov spaces][sheaf-alexandrov] |
| `TDA.Sheaf` / `AlexandrovTranslation` | [Real shifts][real-shifts] | `upperSpace ℝ` |
| `TDA.Sheaf` / `AlexandrovCoordinateTranslation` | [Shifts][coord] | `upperSpace (Fin n → ℝ)` |
| `TDA.Sheaf` / `RaySheaf` | `rayQ`, `rayB`, localization | [Open rays][sheaf-ray] |
| `TDA.Sheaf` / `StrictBasis` | `Q`, `B`, localization | [Join-semilattice basis][sheaf-basis] |
| `TDA.Sheaf` / `OrthantSheaf` | `orthantBasis`, distance | [Open orthants][sheaf-basis] |
| `TDA.Sheaf` / `TDA.Sheaf.AlternatingDecomposition` | `exists_decomposition`, `multiset_eq_of_iso`, `barcode`, `barcodeIso : M ≅ barcodeDiagram o (barcode M)`, `nonempty_iso_iff_barcode_eq`, `barcode_interval`, `intervalMultiplicity`; `reflectSink` (additive functor), `reflectSinkIntervalSumIso`, `reflectSource`, `reflectSourceUnitIso`; `chainToDiagram` | `o : Fin n → Bool` orients the path on `Fin (n + 1)`; `M : Paths (Vertex o) ⥤ ModuleCat.{u} k` over a field with `[∀ X, FiniteDimensional k (M.obj X)]`. See [Finite alternating diagrams](#finite-alternating-diagrams). |
| `TDA.Sheaf` / `TDA.Sheaf.AlternatingHeredity` | `pathTensor`, `pathTensorAdjunction`, `projective_pathTensor`, `representable`, `pathTensorObjEquiv`; `resolution`, `resolutionSplitting`, `resolution_shortExact`, `enoughProjectives_diagram`, `hasProjectiveDimensionLT_two`, `ext_eq_zero` | Same diagrams `M : Paths (Vertex o) ⥤ ModuleCat.{u} k` over a field, with no finiteness assumption; `Ext` in any `HasExt` universe. See [Finite alternating diagrams](#finite-alternating-diagrams). |
| `TDA.Sheaf` / `TDA.Sheaf.RealStratification` | `orient`, `paths_hom_subsingleton`; `IsBasicOpen`, `isBasis_basicOpen`, `IsBasicOpen.inf`, `IsBasicOpen.anti`, `BasicCat`, `basicIncl`, `basicTopology`; `star`, `tau`, `tau_eq_iff`, `exists_star_tau`, `tauFunctor`; `isSheaf_basic_of_isIso_sameStratum`, `isSheaf_tauFunctor_comp`; `basisEquiv` | Breakpoints `p : Fin m → ℝ` strictly increasing; the basis sheaf condition holds for presheaves in any category; `basisEquiv` uses `ModuleCat.{0} k` for `k : Type`. See [Stratifications of the real line](#stratifications-of-the-real-line). |
| `TDA.Sheaf.LocalSystem` | `IsLocallyConstantOn` | [Local constancy][local-constancy] |
| `TDA.Sheaf.RealConstructible` | `IsConstructible` | [Constructibility][constructibility] |
| `TDA.Sheaf` / `TDA.Sheaf.RealConstructibleAdjunction` | `starBasic`, `starTauAdjunction`, `extensionAdjunction`, `extensionAdjunction_unit`, `toBasis`, `toBasis_app_hom_app`, `extensionAdjunction_counit_app_eq`, `extensionAdjunction_counit_app`, `equivalence_counitIso_inv_app_hom`, `equivalence_unitIso_inv_app_hom`, `extensionFullyFaithful`, `extension_full`, `extension_faithful`, `preservesFiniteColimits_extension`, `preservesFiniteLimits_extension`, `sections_additive`, `extension_additive`, `starGenerator`, `homExtensionRepresentableEquiv`, `homExtensionRepresentableEquiv_apply`, `homExtensionRepresentableEquiv_comp`, `homExtensionRepresentableEquiv_add`, `homExtensionRepresentableEquiv_zero`, `homExtensionPathTensorEquiv`, `homExtensionPathTensorEquiv_apply`, `homExtensionPathTensorEquiv_comp`, `hasExt_sheaf_realLine`, `hasExt_diagram`, `ext_extension_eq_zero_of_lift`, `ext_extension_representable_eq_zero`, `ext_extension_sumTensor_eq_zero`, `starCocycles`, `starCoboundaries`, `starCohomology`, `homExtensionRepresentableEquiv_symm_comp_d`, `extOfStarCocycle`, `extOfStarCocycle_apply`, `extOfStarCocycle_surjective`, `extOfStarCocycle_eq_zero_iff`, `extStarEquiv`, `extStarEquiv_mk` | Strictly increasing breakpoints `p : Fin m → ℝ`, `k : Type` a field; the adjunction and the universal property hold for every sheaf of `k`-modules on `ℝ`; the `Ext` statements take an instance `HasExt.{0}` and an injective resolution `R`. See [The extension–sections adjunction](#the-extensionsections-adjunction). |
| `TDA.Sheaf` / `TDA.Sheaf.RealConstructibleExt` | `germ_extension_surjective`, `exists_forall_mem_star_breakpoints_eq`, `germ_pullback_extension_star_surjective`, `sections_exact_star`, `ext_representable_extension_eq_zero`, `ext_sumTensor_extension_eq_zero`, `mapExt_bijective_extension`, `extensionExtEquiv`, `extensionExtEquiv_apply`, `ext_extension_eq_zero_of_two_le`, `ext_constructible_eq_zero_of_two_le` | Strictly increasing breakpoints `p : Fin m → ℝ`, `k : Type` a field, all diagrams on `orient m` (no finite-dimensionality); every injective resolution of `Φ N`; `Ext` for instances `HasExt.{0}` of sheaves of `k`-modules on `ℝ` and, where diagram `Ext` occurs in the statement, of diagrams; all degrees. See [The `Ext` comparison on the real line](#the-ext-comparison-on-the-real-line). |
| `TDA.Sheaf` / `TDA.Sheaf.HereditarySplitting` | `biproductInsertIso`, `inl_biproductInsertIso_hom`, `inr_biproductInsertIso_hom`, `biproductIsoOfIsZero` (with `biproductIsoOfIsZero_hom`, `biproductIsoOfIsZero_inv`), `isZero_biproduct_of_isZero`; `isZero_homology_singleFunctor_obj`, `nonempty_iso_singleFunctor_homology`, `isIso_homologyMap_truncLTι`, `isIso_homologyMap_truncGEπ`, `singleFunctor_hom_eq_zero_of_ext`; `exists_iso_biproduct_homology`, `exists_iso_biproduct_homology_of_two_le`; `homologyBiproductSingleIso`, `isZero_homology_biproduct_single`, `nonempty_iso_homology_of_iso_biproduct_single`, `nonempty_iso_of_iso_biproduct_single` | An abelian category `C` with instances `HasDerivedCategory C` and, for the splitting theorems, `HasExt C`; objects of Mathlib's `DerivedCategory C` bounded for its canonical t-structure (`K.IsGE a`, `K.IsLE b`); the direct sum is indexed by `Finset.Icc a b`. See [Hereditary splitting](#hereditary-splitting). |
| `TDA.Sheaf` / `TDA.Sheaf.RealConstructibleDerived` | `intervalSheafSum`, `intervalSheafSum_nil`, `intervalSheafSum_cons`, `extensionIntervalSumIso`, `barcodeSheaf`, `extensionBarcodeDiagramIso`, `isConstructible_barcodeSheaf`, the instance `finiteDimensional_sections_barcodeSheaf`, `barcode_sections_barcodeSheaf`, `barcode_sections_extension_interval`; `HasConstructibleCohomology`, `HasConstructibleCohomology.of_iso`, `HasConstructibleCohomology.mono`, `hasConstructibleCohomology_singleFunctor`, `hasConstructibleCohomology_biproduct`, `hasConstructibleCohomology_of_isConstructible`, `exists_iso_biproduct_homology_of_constructible`; `gradedBarcode`, `gradedBarcode_eq_of_iso_barcodeDiagram`, `gradedBarcode_eq_of_iso`, `gradedBarcode_eq_zero_of_isZero`, `gradedBarcode_eq_zero_of_lt`, `gradedBarcode_eq_zero_of_gt`, `gradedBarcode_singleFunctor`, `nonempty_homology_iso_barcodeSheaf`, `exists_iso_biproduct_barcodeSheaf`, `gradedBarcode_eq_of_iso_biproduct`, `gradedBarcode_eq_zero_of_iso_biproduct`, `gradedBarcode_biproduct` | Strictly increasing breakpoints `p : Fin m → ℝ`, `k : Type` a field; objects of Mathlib's `DerivedCategory (TopCat.Sheaf (ModuleCat.{0} k) realLine)` for an instance `HasDerivedCategory`, bounded for its canonical t-structure (`K.IsGE a`, `K.IsLE b`) where stated, with every cohomology sheaf constructible for the breakpoints of `p` (one breakpoint set for all degrees; `hasConstructibleCohomology_of_isConstructible` collects per-degree breakpoint sets into one). See [Graded barcodes on the real line](#graded-barcodes-on-the-real-line). |
| `TDA.Sheaf` / `TDA.Sheaf.RealIntervalSets` | `stratum`, `mem_stratum`, `stratum_subset_star`, `stratum_of_even`, `stratum_odd`, `stratum_odd_of_val`, `stratum_nonempty`, `lt_of_mem_stratum`, `eq_of_mem_stratum`, `exists_mem_stratum`, `eq_of_mem_star_inter_breakpoints`; `intervalSet`, `mem_intervalSet`, `stratum_subset_intervalSet`, `mem_intervalSet_iff_alive`, `ordConnected_intervalSet`, `isLocallyClosed_intervalSet`, `intervalSet_eq_univ`, `intervalSet_eq_stratum`, `intervalSet_eq_singleton`, `intervalSet_eq_Icc`, `intervalSet_eq_Ico`, `intervalSet_eq_Ioc`, `intervalSet_eq_Ioo`, `intervalSet_eq_Iio`, `intervalSet_eq_Iic`, `intervalSet_eq_Ioi`, `intervalSet_eq_Ici`; `isIso_interval_map_gen`; `isIso_germ_star_of_mem_stratum`, `nonempty_stalk_extension_iso`, `nonempty_stalk_extension_interval_iso`, `isZero_stalk_extension_interval`, `finrank_stalk_extension_interval_of_mem`, `finrank_stalk_extension_interval_of_notMem`, `finrank_stalk_extension_interval`, `isIso_extension_interval_map` | Strictly increasing breakpoints `p : Fin m → ℝ` (the order lemma, disjointness, `mem_intervalSet_iff_alive` and `intervalSet_eq_stratum` hold for every `p`); `k : Type`, a division ring for `isIso_germ_star_of_mem_stratum`, a field for the interval sheaves `Φ (interval J)`; stalks are Mathlib's `TopCat.Presheaf.stalk`; `finrank_stalk_extension_interval` takes an instance `[Decidable (x ∈ intervalSet p J)]`. See [Interval sets and stalks on the real line](#interval-sets-and-stalks-on-the-real-line). |
| `TDA.Sheaf` / `TDA.Sheaf.RealIntervalSections` | `eq_or_arrow_of_mem_star_of_mem_stratum`; `isIso_germ_star_extension_interval`, `injective_germ_extension_interval`, `surjective_germ_extension_interval`, `isIso_germ_extension_interval`, `isZero_sections_extension_interval_of_inter_eq_empty`, `isZero_sections_extension_interval_of_mem_closure`, `isZero_sections_extension_interval`, `finrank_sections_extension_interval_eq_one`, `finrank_sections_extension_interval_eq_zero`, `isIso_map_extension_interval` | Strictly increasing breakpoints `p : Fin m → ℝ` (`eq_or_arrow_of_mem_star_of_mem_stratum` for every `p`), a field `k : Type`, the interval sheaf `Φ (interval J) = (extension k hp).obj (interval (orient m) J)` with `I = intervalSet p J`, sheaves in `ModuleCat.{0} k` on `realLine : TopCat.{0}`; opens `U` with `(U : Set ℝ).OrdConnected`, and any open `U` for surjectivity and for `U ∩ I = ∅`; case (a) is `closure I ∩ U ⊆ I` with `U ∩ I` nonempty, case (b) its negation. See [Sections of interval sheaves over order-connected opens](#sections-of-interval-sheaves-over-order-connected-opens). |
| `TDA.Sheaf` / `TDA.Sheaf.RealConstructibleRefinement` | `refinementVertex`, `stratum_subset_stratum_refinementVertex`, `refinementVertex_eq_of_mem`, `refinementVertex_mono`, `refinementVertex_surjective`, `refineInterval`, `alive_refineInterval`, `intervalSet_refineInterval`, `sortedBreakpoints`, `strictMono_sortedBreakpoints`, `breakpoints_sortedBreakpoints`; `sectionsExtensionIntervalIso`, `sectionsIntervalSheafSumIso`, `barcode_sections_eq_map_refineInterval`, `barcode_sections_map_intervalSet_refine`, `gradedBarcode_eq_map_refineInterval`, `gradedBarcode_map_intervalSet_refine`; `gradedBarcodeSets`, `gradedBarcodeSets_refine`, `gradedBarcodeSets_eq_of_iso`, `gradedBarcodeSets_eq`, `hasConstructibleCohomology_sortedBreakpoints` | Strictly increasing breakpoints `p : Fin m → ℝ` and `q : Fin m' → ℝ` with `breakpoints p ⊆ breakpoints q` for the refinement statements; `k : Type` a field; sheaves constructible for the breakpoints of `p`; graded statements for an instance `HasDerivedCategory` and constructible cohomology for both breakpoint families (any proofs). See [Refinement of the breakpoints on the real line](#refinement-of-the-breakpoints-on-the-real-line). |
| `TDA.Sheaf` / `TDA.Sheaf.SheafFlasque` | `isFlasque_of_injective`, `GermSurjective`, `germSurjective_of_isFlasque`, `germSurjective_of_injective`, `germSurjective_of_epi`, `exists_local_preimage_of_exact`, `exists_glue₂` | Sheaves `X.Sheaf (ModuleCat k)` over a ring `k : Type` on `X : TopCat.{0}`. See [Flasque sheaves and section lifting on intervals](#flasque-sheaves-and-section-lifting-on-intervals). |
| `TDA.Sheaf` / `TDA.Sheaf.IntervalSections` | `openIoo`, `exists_glue_monotone`, `exists_section_lift_extend_right`, `exists_section_lift_extend`, `exists_section_lift_extend_left`, `exists_section_lift_ordConnected`, `sections_exact_ordConnected`, `exists_section_lift_Icc`, `sections_exact_Icc` | Subspaces `S ⊆ ℝ`, order-connected for the lifting statements (open, half-open, closed and unbounded intervals and `ℝ`); germ-surjectivity of the first term on the opens above or below `a'` (extension steps) or avoiding a point `c` (global lifting). See [Flasque sheaves and section lifting on intervals](#flasque-sheaves-and-section-lifting-on-intervals). |
| `TDA.Sheaf` / `TDA.Sheaf.StalkPullback`, `TDA.Sheaf.PointSheaf` | `stalkPullbackSheafIso`, `stalkPullbackSheafIso_unit`, `germ_stalkPullbackSheafIso_hom` (and `germ_stalkPullbackSheafIso_hom_assoc`), `pullbackPushforwardAdjunction_unit_app_hom`, `stalkPullbackSheafIso_hom_naturality` (and `stalkPullbackSheafIso_hom_naturality_assoc`), `stalkPullbackSheafNatIso`, `stalkPullbackSheafNatIso_app`, `pullbackSectionsIso`, `pullbackOpenSectionsIso`, `pullbackUnitRes`, `germ_pullbackUnitRes`, `injective_pullbackUnitRes`, `surjective_pullbackUnitRes`, `bijective_pullbackUnitRes`, `isIso_pullbackUnitRes`, `pullbackUnitRes_naturality` (and `pullbackUnitRes_naturality_assoc`), `pullbackUnitRes_map` (and `pullbackUnitRes_map_assoc`); `pt`, `toPt`, `ptOf`, `ptOf_apply`, `eq_top_of_mem_pt`, `germ_top_bijective`, `exact_of_sections_top`, `isIso_of_bijective_app_top`, `constSh`, `germSurjective_constSh` | Continuous maps `f : X ⟶ Y` in `TopCat.{0}`, sheaves of `k`-modules over a ring `k : Type`; `pullbackUnitRes` for opens `W ≤ f⁻¹ B`, injective when `f` maps `W` onto `B`, bijective when moreover `f` sends opens inside `W` to opens and the fibres `W ∩ f⁻¹ {y}` are preconnected. See [Cohomology of compact intervals](#cohomology-of-compact-intervals) and [The thickening formula for the band functors](#the-thickening-formula-for-the-band-functors). |
| `TDA.Sheaf` / `TDA.Sheaf.RightDerivedHomology` | `homologyRightDerivedIsoOfInjective`, `homologyRightDerivedIsoOfQuasiIso`, `isIso_Q_map_comp_rightDerivedFunctorPlusUnit`, `singlePlus`, `singleFunctorIsoQ`, `rightDerivedFunctorPlusSingleIso`, `singlePlusFunctor`, `singleFunctorIsoCompQPlus`, `singlePlusFunctorCompIso`, `singleRightDerivedFunctorPlusComparison`, `singleRightDerivedFunctorPlusComparison_app`, `isIso_singleRightDerivedFunctorPlusComparison`, `singleRightDerivedFunctorPlusIso`, `quasiIsoAt_zero_map_of_preservesFiniteLimits`, `isIso_homologyFunctor_map_rightDerivedFunctorPlusUnit_app`, `singleFunctorCompHomologyFunctorIsoPlus`, `toHomologyZeroRightDerivedSingle`, `toHomologyZeroRightDerivedSingle_app`, `isIso_toHomologyZeroRightDerivedSingle`, `homologyZeroRightDerivedSingleIso`, `homologyZeroRightDerivedSingleIso_inv` | Additive `F : C ⥤ D` between abelian categories, `C` with enough injectives; derived categories as instance arguments. `singleRightDerivedFunctorPlusIso` for an exact `F` (finite limits and colimits preserved); `homologyZeroRightDerivedSingleIso` and the degree-`0` statements for a left exact `F` (`PreservesFiniteLimits F`). The categories are in any universes. See [Cohomology of compact intervals](#cohomology-of-compact-intervals). |
| `TDA.Sheaf` / `TDA.Sheaf.DerivedStalks` | `isIso_iff_isIso_stalk_homology` | `X : TopCat.{0}`, sheaves of `ModuleCat.{0} k` over a ring `k : Type`, `[HasDerivedCategory (X.Sheaf (ModuleCat k))]`. See [Cohomology of compact intervals](#cohomology-of-compact-intervals). |
| `TDA.Sheaf` / `TDA.Sheaf.IntervalCohomology` | `isZero_H_ordConnected`, `isZero_H_of_germSurjective`, `isZero_H_constSh_ordConnected`, `isZero_H_Icc`, `isZero_H_Icc_of_germSurjective`, `isIso_unit_constSh_Icc`, `isZero_H_constSh_Icc`, `isIso_derivedUnit_toPt_Icc` | Order-connected `S ⊆ ℝ` as `TopCat.of S`, `[u, v]` as `TopCat.of (Set.Icc u v)`, `k : Type` a ring; `Hⁱ` is homology of `pushforwardPlus k (toPt _)`. Vanishing holds for every order-connected `S` (all `u`, `v` for `[u, v]`); the unit statements need `u ≤ v`. See [Cohomology of compact intervals](#cohomology-of-compact-intervals). |
| `TDA.Sheaf` / `TDA.Sheaf.AcyclicClass` | `AcyclicClass`, `acyclic_map_of_acyclicClass`, `quasiIso_map_of_acyclicClass`, `isIso_rightDerivedFunctorPlusUnit_app_of_acyclicClass` | Additive left exact `F : A ⥤ B` between abelian categories, `A` with enough injectives for the derived statement; derived categories as instance arguments. See [Flasque acyclicity](#flasque-acyclicity). |
| `TDA.Sheaf` / `TDA.Sheaf.FlasqueAcyclic` | `sections_exact_of_left_exact`, `epi_of_shortExact`, `isFlasque_of_shortExact`, `isFlasque_biprod`, `preservesFiniteLimits_pushforward`, `pushforward_shortExact_of_isFlasque`, `acyclicClass_isFlasque`, `acyclic_pushforward_of_isFlasque`, `quasiIso_pushforward_of_isFlasque`, `isIso_rightDerivedFunctorPlusUnit_app_of_isFlasque`, `isIso_rightDerivedFunctorPlusUnit_app_toPt_of_isFlasque` | Sheaves of `k`-modules over a ring `k : Type` on `X : TopCat.{0}`, continuous `f : X ⟶ Y`; derived categories as instance arguments. See [Flasque acyclicity](#flasque-acyclicity). |
| `TDA.Sheaf` / `TDA.Sheaf.IntervalFibre` | `comp_toPt`, `H_iso_of_homeo`, `isIso_derivedUnit_toPt_app_of_homeo`, `isIso_toPt_Icc_self`, `isIso_derivedUnit_toPt_Icc_self`; `BandConvolution.fibre`, `fibreHomeo`, `coe_fibreHomeo_apply`, `fibreIso`, `fibreIso_toPt`, `isZero_H_fibre`, `isIso_derivedUnit_toPt_fibre` | Homeomorphisms `h : X ⟶ Y` in `TopCat.{0}` (`[IsIso h]`), `k : Type` a ring; fibres of the band projection `BandConvolution.q a`. The fibre statements take a derived category structure on `[y - a, y + a]` as an instance argument; the unit statement needs `0 ≤ a`. See [Cohomology of compact intervals](#cohomology-of-compact-intervals). |
| `TDA.Sheaf` / `TDA.Sheaf.BaseChange` | `isRightDerivedFunctor_rightDerivedFunctorPlus_comp`, `pullbackPushforwardAdjunctionPlus`, `isLeftDerivedFunctor_pullbackPlus`, `derivedCounit`, `derivedCounit_fac_app`, `derivedAdjunction`, `isIso_derivedCounit`, `pullbackPlusSquare`, `baseChange`, `baseChange_eq`, `baseChange_app`, `derivedUnit_baseChange`, `baseChange_naturality`, `isIso_baseChange_of_isIso` (an instance) | Sheaves of `k`-modules over a ring `k : Type` on spaces in `TopCat.{0}`; a commutative square `w : g' ≫ f = f' ≫ g`; derived categories as instance arguments. See [Derived base change](#derived-base-change). |
| `TDA.Sheaf` / `TDA.Sheaf.IntervalAcyclic` | `germ_pullback_surjective`, `germSurjective_pullback`, `germSurjective_pullback_of_isFlasque`, `germSurjective_of_id_eq_add`, `pushforward_toPt_shortExact_Icc`, `acyclicClass_germSurjective_Icc`, `isIso_rightDerivedFunctorPlusUnit_app_toPt_Icc_of_germSurjective`, `isZero_H_Icc_pullback_of_isFlasque`, `isIso_derivedUnit_Icc` | Continuous maps in `TopCat.{0}`, sheaves of `k`-modules over a ring `k : Type`; the interval statements are for `[u, v]`, all `u`, `v`, and the derived unit statement for `u ≤ v`. See [Flasque acyclicity](#flasque-acyclicity). |
| `TDA.Sheaf` / `TDA.Sheaf.BandStalks` | `BandConvolution.ptAt`, `ptAt_eq`, `fibreEmb`, `coe_fibreEmb_apply`, `fibreEmb_eq`, `mem_range_fibreEmb`, `fibreEmb_comp_q`, `fibreCoordinate_q`, `fibreCoordinate_q_t`, `isFibreParam_fibreEmb`, `intervalFibration_q`, `intervalFibration_q_e`, `exists_preimage_q_le`, `exists_preimage_q_le_of_fibreEmb`, `exists_unit_eq_fibreEmb`, `stalkComparison`, `baseChangeSheaf_fibreEmb_app`, `stalkComparison_app_top`, `stalkComparison_naturality`, `isIso_stalkComparison`, `stalkIso`, `stalkIso_hom_app`, `stalkSectionsIso`, `nonempty_stalkFormula`, `nonempty_stalkFormula_homology`, `isZero_H_stalk_pushforwardPlus_q` | The band projection `BandConvolution.q a` for all `a y : ℝ`, `k : Type` a ring; the fibre `(q a)⁻¹ {y}` is parametrised by `[y - a, y + a]` through `fibreEmb a y`, and stalks at `y` are read through `(ptAt y)⁻¹`. The derived statements take derived category structures on `D a`, `ℝ`, `pt` and `[y - a, y + a]` as instance arguments. See [Stalks of band projections](#stalks-of-band-projections). |
| `TDA.Sheaf` / `TDA.Sheaf.BandAmplitude` | `isGE_rightDerivedFunctorPlus_obj`, `nonempty_homology_rightDerivedFunctorPlus_of_exact`, `isLE_rightDerivedFunctorPlus_obj_of_exact`, `isLE_pushforwardPlus_toPt_Icc`, `isGE_isLE_pushforwardPlus_toPt_Icc`, `boundedToPlus`, `PreservesBounded`, `PreservesBounded.id`, `PreservesBounded.comp`, `restrictBounded`, `restrictBounded_comp_boundedToPlus`, `whiskerRight_whiskerRight_restrictBounded`, `whiskerLeft_restrictBounded_whiskerLeft`, `restrictBoundedMap`, `restrictBoundedMap_app`, `whiskerRight_restrictBoundedMap`, `restrictBoundedMap_id`, `restrictBoundedMap_comp`, `restrictBoundedIso`, `restrictBoundedIso_hom`, `restrictBoundedIso_inv`, `restrictBoundedId`, `restrictBoundedComp`, `restrictBoundedCompMap`, `whiskerRight_restrictBoundedCompMap`, `restrictBoundedCompMapIso`; `BandConvolution.isGE_T_obj`, `isLE_T_obj`, `isGE_isLE_T_obj`, `preservesBounded_T`, `TB`, `TB_comp_boundedToPlus`, `restrB`, `whiskerRight_restrB`, `restrB_refl`, `restrB_trans`, `T0IsoB`, `whiskerRight_T0IsoB_hom`, `augB`, `whiskerRight_augB`, `augB_eq`, `augB_zero`, `restrB_comp_augB`, `compIsoB`, `whiskerRight_compIsoB_hom` | Degrees are those of the canonical t-structure (`IsGE`, `IsLE`) on `DerivedCategory.Plus`; `Dᵇ` is `DerivedCategory.Bounded`. The general statements are for abelian categories with derived category structures, the source with enough injectives; the derived functor of an exact functor for `F` preserving finite limits and colimits. The band statements take derived category structures on `ℝ` and every `D a`; the upper bound and the bounded functors also on `pt` and every `[u, v]`. See [Amplitude of the band functors](#amplitude-of-the-band-functors). |
| `TDA.Sheaf` / `TDA.Sheaf.BaseChangePasting` | `pullbackSquareSheaf`, `isIso_pullbackSquareSheaf`, `baseChangeSheaf`, `baseChangeSheaf_app`, `unit_baseChangeSheaf`, `baseChangeSheaf_app_hom_app_top`, `pullbackSquareCochain`, `pullbackSquareCochain_app_hom_f`, `baseChangeCochain`, `baseChangeCochain_app`, `baseChangeCochain_app_hom_f`, `isIso_baseChangeCochain_app`, `pullbackPlusSquare_fac_app`, `pullbackPlusSquare_fac_app_assoc`, `baseChange_app_Q`, `baseChange_comp_app` | Sheaves of `k`-modules over a ring `k : Type` on spaces in `TopCat.{0}`; commutative squares `w : g' ≫ f = f' ≫ g`, and for pasting a second square `w₂ : h' ≫ f' = f'' ≫ h` stacked along the inverse images; derived categories as instance arguments. See [Underived base change and pasting](#underived-base-change-and-pasting). |
| `TDA.Sheaf` / `TDA.Sheaf.BandBaseChange` | `BandConvolution.baseChangeCochain_fibreEmb_app_hom_f`, `isIso_baseChangeCochain_fibreEmb_app`, `isIso_baseChange_fibreEmb`, `stalkFormula`, `stalkFormula_hom`, `stalkFormula_hom_app_Q` | The fibre square `fibreEmb a y ≫ q a = toPt _ ≫ ptAt y` of the band projection for all `a y : ℝ`, `k : Type` a ring; derived category structures on `D a`, `ℝ`, `pt` and `[y - a, y + a]` as instance arguments. See [Base change on band fibres](#base-change-on-band-fibres). |
| `TDA.Sheaf` / `TDA.Sheaf.PointDetection` | `rightDerivedFunctorPlusCompHomologyIso`, `isIso_iff_forall_isIso_pullbackPlus_pt`, `isIso_baseChange_congr`, `isIso_baseChange_of_fibres` | Exact functors between abelian categories with derived category structures, the source with enough injectives; sheaves of `k`-modules over a ring `k : Type` on spaces in `TopCat.{0}`, points read through `ptOf x : pt ⟶ X`; commutative squares `w : g' ≫ f = f' ≫ g` with a family of squares `e z ≫ f' = toPt (F z) ≫ ptOf z` over the points of `Y'`; derived categories as instance arguments, for the family `[∀ z, HasDerivedCategory ((F z).Sheaf _)]`. See [Interval fibrations and the fibrewise criterion](#interval-fibrations-and-the-fibrewise-criterion). |
| `TDA.Sheaf` / `TDA.Sheaf.IntervalFibration` | `exists_le_eq_zero_of_pullback_eq_zero`, `exists_unit_eq_of_pt`, `exists_preimage_le_of_isClosedMap`; `FibreCoordinate`, `FibreCoordinate.IsFibreParam`, `IsFibreParam.apply_eq`, `IsFibreParam.mem_range_iff`, `IsFibreParam.exists_preimage_le`, `IsFibreParam.exists_unit_eq`, `IsFibreParam.isIso_baseChangeSheaf_app`, `IsFibreParam.isIso_baseChangeCochain_app`, `IsFibreParam.isIso_baseChange`, `IsFibreParam.isZero_H_stalk_pushforwardPlus`; `IntervalFibration`, `IntervalFibration.e_comp`, `t_e`, `mem_range`, `apply_e`, `isIso_baseChangeSheaf_app`, `isIso_baseChange`, `stalkFormula`, `stalkFormula_hom`, `isZero_H_stalk_pushforwardPlus`; `isIso_baseChange_of_isFibreParam`; `IntervalFibration.isIso_derivedUnit` | Continuous `π : X ⟶ Y` in `TopCat.{0}` with a fibre coordinate `t : C(X, ℝ)` (`(π, t)` inducing, `π` closed); fibre parametrisations `ε : [u, v] ⟶ X` for all `u v : ℝ`, empty and one-point intervals included; the derived unit statement for nonempty fibres `lo y ≤ hi y` at every `y`; `k : Type` a ring; derived category structures on `X`, `Y`, `pt` and the fibre interval as instance arguments. See [Interval fibrations and the fibrewise criterion](#interval-fibrations-and-the-fibrewise-criterion). |
| `TDA.Sheaf` / `TDA.Sheaf.BandComposition` | `BandConvolution.bandChain`, `mem_bandChain`, `isClosed_bandChain`, `Z`, `dist_le_add_of_mem_bandChain`, `pr₁₂`, `pr₂₃`, `pr₁₃`, `coe_pr₁₂_apply`, `coe_pr₂₃_apply`, `coe_pr₁₃_apply`, `pr₁₂_q`, `pr₁₃_p`, `pr₁₃_q`, `isProperMap_pr₂₃`, `isProperMap_pr₁₃`; `fibreCoordinate_pr₂₃`, `fibreCoordinate_pr₂₃_t`, `fibreEmb₂₃`, `coe_fibreEmb₂₃_apply`, `isFibreParam_fibreEmb₂₃`, `intervalFibration_pr₂₃`, `intervalFibration_pr₂₃_e`, `lo_le_hi_pr₂₃`; `fibreCoordinate_pr₁₃`, `fibreCoordinate_pr₁₃_t`, `fibreEmb₁₃`, `coe_fibreEmb₁₃_apply`, `isFibreParam_fibreEmb₁₃`, `intervalFibration_pr₁₃`, `intervalFibration_pr₁₃_e`, `lo_le_hi_pr₁₃`; `isIso_baseChange_pr₁₂_q`, `isIso_derivedUnit_pr₁₃`, `TCompRestr`, `TCompRestr_eq`, `TCompRestr_app`, `isIso_TCompRestr`, `TComp`, `TComp_hom_app_TCompRestr`, `TComp_inv_app` | `Z a b = {(x, y, z) ∈ ℝ³ | dist x y ≤ a ∧ dist y z ≤ b}` as `TopCat.{0}`, all `a b : ℝ` for the spaces, maps, interval fibrations and the base change; nonempty fibres, the derived unit of `pr₁₃`, `isIso_TCompRestr` and `TComp` for `0 ≤ a`, `0 ≤ b`; `k : Type` a ring; derived category structures on `ℝ`, every `D a`, every `Z a b`, `pt` and every `[u, v]` as instance arguments. See [The composition isomorphism of the band functors](#the-composition-isomorphism-of-the-band-functors). |
| `TDA.Sheaf` / `TDA.Sheaf.BandCompositionLaws` | `BandConvolution.inclZ`, `pr₁₃Of`, `pr₁₃Of_zero_add`, `pr₁₃Of_add_zero`, `TCompCounit`, `TCompCounit_eq`, `TComp_hom_app_TCompRestr_eq`, `TComp_hom_app_TCompRestr_eq_assoc`, `restr_TCompRestr`, `whiskerRight_restr_TComp_hom`, `whiskerLeft_restr_TComp_hom`, `hcomp_restr_TComp_hom`, `eqToHom_TCompRestr`, `T0Iso_eq_corrUnitIso`, `T0Iso_inv_TCompCounit`, `eqToHom_TCompRestr_zero_add`, `TCompOfEq`, `TCompOfEq_rfl`, `TCompOfEq_hom`; `TCompB`, `whiskerRight_TCompB_hom`, `eq_of_whiskerRight_boundedToPlus`, `whiskerRight_restrB_TCompB_hom`, `whiskerLeft_restrB_TCompB_hom`, `hcomp_restrB_TCompB_hom` | `0 ≤ a`, `0 ≤ b` for the composition isomorphism, `a ≤ a'`, `b ≤ b'` for the radius maps, `a + b = c` for `pr₁₃Of` and `TCompOfEq`; `k : Type` a ring; derived category structures on `ℝ`, every `D a`, every `Z a b`, `pt` and every `[u, v]` as instance arguments. See [Laws of the composition isomorphism](#laws-of-the-composition-isomorphism). |
| `TDA.Sheaf` / `TDA.Sheaf.BandThickening` | `BandConvolution.bandOpen`, `mem_bandOpen`, `bandOpen_zero`, `le_bandOpen`, `bandOpen_mono`, `bandOpen_mono_right`, `ordConnected_bandOpen`, `coe_bandOpen_Ioo`, `tube_le_bandOpen`, `exists_mem_tube`, `isOpenMap_p`, `isPreconnected_tube_fibre`, `thickening`, `thickeningSectionsIso`, `thickeningSectionsIso_inv`, `thickeningSectionsIso_inv_naturality` (and `thickeningSectionsIso_inv_naturality_assoc`), `thickeningSectionsIso_hom_naturality` (and `thickeningSectionsIso_hom_naturality_assoc`), `thickeningSectionsNatIso`, `thickeningSectionsNatIso_app`, `thickeningSectionsIso_inv_map` (and `thickeningSectionsIso_inv_map_assoc`), `thickeningSectionsIso_hom_map` (and `thickeningSectionsIso_hom_map_assoc`), `H0TIso`, `H0TIso_inv_app`, `H0TSectionsIso` | `k : Type` a ring, sheaves in `ModuleCat.{0} k` on `TDA.Sheaf.realLine : TopCat.{0}`; every `ε : ℝ` for the thickening and its sections, an order-connected open `U` (`(U : Set ℝ).OrdConnected`) for the formula, `0 ≤ ε` for `le_bandOpen` and `coe_bandOpen_Ioo`; `H0TIso` and `H0TSectionsIso` take derived category structures on `ℝ` and every `D a` as instance arguments. See [The thickening formula for the band functors](#the-thickening-formula-for-the-band-functors). |
| `TDA.Sheaf` / `TDA.Sheaf.BaseChangeRestriction` | `derivedCounit_comp_app`, `derivedUnit_comp_app_counit`, `derivedUnit_comp_app_pullbackPlusCompIso_inv`, `corrRestr_counit`, `corrRestr_app_comp_map`, `pullbackPlusCompIso_transport`, `eqToHom_comp_transport`, `pullbackPlusCompIso_hom_app_eqToHom`, `pullbackPlusCompIso_inv_app_eqToHom`, `corrRestr_eq_of_eq`, `corrUnitIso`, `pullbackPlus_map_corrUnitIso_inv_app_counit`, `pullbackPlus_map_corrUnitIso_inv_app_transport`, `transportCounit`, `transportCounit_app`, `whiskerRight_corrUnitIso_inv_transportCounit`, `corrUnitIso_inv_corrRestr`, `whiskerLeft_derivedUnit_transportCounit`, `corrUnitIso_corrRestr_transportCounit` | Sheaves of `k`-modules over a ring `k : Type` on spaces in `TopCat.{0}`; `corrUnitIso` for maps `u = v` whose derived unit `𝟭 ⟶ v⁻¹ ⋙ Rv_*` is invertible; derived categories as instance arguments. See [Units, counits and restrictions of correspondences](#units-counits-and-restrictions-of-correspondences). |
| `TDA.Sheaf` / `TDA.Sheaf.ClientExamples` | `isOpen_of_isOpen_generateFrom_orthant`, `isOpen_generateFrom_orthant`, `inferInstance_eq_generateFrom`; `ephemeral_orthantBasis_iff_two`, `isZero_orthantQ_iff_two`, `isZero_orthantQ_iff_structureMap`; `q2`, `q2_strictMono`, `Jc`, `Jco`, `stratum_q2_three`, `intervalSet_q2_Jc`, `half_mem_intervalSet_q2_Jc`, `two_notMem_intervalSet_q2_Jc`, `finrank_stalk_Jc_half_of_mem`, `finrank_stalk_Jc_two_of_notMem`, `decidableMemJc`, `finrank_stalk_Jc_half`, `finrank_stalk_Jc_two`, `finrank_stalk_extension_interval_isTrue`, `finrank_stalk_extension_interval_classical`, `barcode_sections_extension_Jc`, `barcode_sections_barcodeSheaf_Jc_Jco`, `isConstructible_Jc`, `gradedBarcode_singleFunctor_Jc`, `ext_representable_extension_Jc`; `isIso_baseChange_id_realLine`, `realLine_eq`, `isGE_isLE_T_one`, `TCompOneOne` | Fixtures written as a client writes them: public declarations and library instances, decidability supplied explicitly; the only local instances are `HasDerivedCategory.standard`, `hasExt_sheaf_realLine` and `hasExt_diagram`. See [Sheaf statements as a client writes them](#sheaf-statements-as-a-client-writes-them). |
| `TDA.Sheaf` / `TDA.Sheaf.BandCompositionUnit` | `BandConvolution.pr₁₂_q_add_zero`, `TCompCounitNT`, `TCompCounitNT_app`, `TCompCounitNT_eq`, `whiskerRight_T0Iso_inv_TCompCounitNT`, `TComp_hom_TCompRestr`, `whiskerRight_T0Iso_inv_TComp_hom`, `TCompOfEq_zero_left_hom`, `whiskerLeft_T0Iso_inv_TComp_hom`, `TCompOfEq_zero_right_hom`, `restr_eqToHom`, `hcomp_aug_TComp_hom`; `compIsoB_TCompOfEq_zero_left_hom`, `compIsoB_TCompOfEq_zero_right_hom` | `0 ≤ a`, `0 ≤ b` for the composition isomorphism, `c ≤ d` and `c = c'` for `restr_eqToHom`; `k : Type` a ring; derived category structures on `ℝ`, every `D a`, every `Z a b`, `pt` and every `[u, v]` as instance arguments. See [Unit laws of the composition isomorphism](#unit-laws-of-the-composition-isomorphism). |
| `TDA.Stability` / `TDA.Stability.Flow` | `TDA.Stability.Flow` (strong flow: endofunctors `obj`, order maps `le`, `zeroIso`, `compIso` and coherence laws), `Flow.eqIso`, `Flow.unit`, `unit_zero`, `unit_comp_le`, the composition naturality and whiskered-unit laws, `Flow.toFunctor`; `TDA.Stability.Translation` and `Flow.ofTranslation` with its component lemmas; `Flow.IsInterleaving`, `Flow.Interleaving` with `symm`, `refl`, `mono`, `trans`, `congr`, `ofIso`, `toIso` and `zeroEquivIso`; `Flow.interleavingDist` with `interleavingDist_self`, `interleavingDist_eq_zero_of_iso`, `interleavingDist_comm`, `interleavingDist_triangle`, `interleavingDist_congr`, `interleavingDist_eq_top_iff` and `interleavingDist_eq_zero_iff` ([strong flows](math/stability-flow.md)) | Any category `C` and parameters in `ℝ≥0`; the unit and the composition are isomorphisms. `ofTranslation τ D` is a flow on `P ⥤ D` for a translation `τ` of a preorder `P` and any category `D`. The distance takes values in `ℝ≥0∞` and need not be attained; no metric instance. The flow structure imports only Mathlib. |

[sheaf-alexandrov]: #alexandrov-sheaves-of-persistence-modules
[real-shifts]: #real-alexandrov-shifts
[coord]: #coordinate-alexandrov-shifts
[sheaf-ray]: #real-alexandrov-and-upper-ray-sheaves
[sheaf-basis]: #sheaves-on-a-strict-basis-and-orthant-sheaves

### Strong-flow identifications

`TDA.Stability.intervalThickening` and `intervalSmoothing C` identify the existing
interval-precosheaf smoothing with a strong flow. `intervalSmoothing_obj`,
`intervalSmoothing_le`, `intervalSmoothing_zeroIso`, `intervalSmoothing_compIso` and
`intervalSmoothing_unit` compare its functors and structure maps with the concrete API.
`intervalInterleavingEquiv` identifies interleaving witnesses, and
`interleavingDist_intervalSmoothing` gives equality with the concrete extended distance.

`TDA.Stability.realTranslation` is the core translation of real indices, defined in a module
that imports only `TDA.Stability.FlowTranslation` and Mathlib. `realTranslation_apply` states
that it adds the nonnegative parameter. `realShift R` identifies the existing positive shift
of real-indexed modules as a strong flow. `realTranslation_toFun_eq` identifies the translation
with `TDA.Persistence.RealShift.translation`. `realShift_obj`, `realShift_le_app`,
`realShift_zeroIso_app`, `realShift_compIso_app` and `realShift_unit_app` compare its functors
and structure maps with the existing shift. `realInterleavingEquiv` identifies witnesses, and
`interleavingDist_realShift` gives equality with the concrete extended distance.

`coordinateTranslation n` is the diagonal translation of `Fin n → ℝ`, and
`coordinateShift R n` identifies the existing coordinate-module shift as a strong flow for
every ring `R`, including the empty coordinate set. `coordinateShift_obj`,
`coordinateShift_le_app`, `coordinateShift_zeroIso_app`, `coordinateShift_compIso_app` and
`coordinateShift_unit_app` compare the flow data with `CoordinateShift`. The equivalence
`coordinateInterleavingEquiv` identifies the concrete and flow witnesses, and
`interleavingDist_coordinateShift` identifies their extended distances. The fixtures check
the object identification at `n = 0` and `n = 2`, generic composition and the triangle
inequality.

For a space translation `τ : TDA.Sheaf.SpaceTranslation X`, the explicit hypothesis
`h0 : ∀ V, (Opens.map (τ.T 0)).obj V = V` gives the strong flow `τ.toFlow C h0` on
`X.Sheaf C`. `interleavingEquiv` identifies its witnesses with `τ.Interleaving`, and
`interleavingDistance_eq_interleavingDist` identifies the extended distances.
`interleavingDistance_triangle` gives the triangle inequality under the same hypothesis.
The ray and orthant translations satisfy `h0` by `rayTranslation_zero_fixed` and
`orthantTranslation_zero_fixed`, with specialized distance results
`raySheafInterleavingDistance_triangle` and
`orthantTranslation_interleavingDistance_triangle`. The fixture
`TDA.Stability.Examples.nonNormalizedSierpinskiTranslation` has a zero preimage map that fails
`h0` at `{True}`.

`TDA.Sheaf.BandConvolution.bandOpFlow k` is the strong flow on the opposite bounded-below
derived category of sheaves of `k`-modules on the real line. Its endofunctors and order maps
are the opposites of the band functors and restrictions. `bandOpFlow_unit` identifies the
unit with the opposite augmentation. `bandWitnessEquiv` sends a band witness to the
interleaving given by its opposite maps in reverse order at the same radius.
`distance_eq_bandOpFlow` identifies the extended band distance with the interleaving
distance of the opposite flow.

`Flow.Compatible T T' Φ` equips a functor with same-parameter natural transformations
`T.obj a ⋙ Φ ⟶ Φ ⋙ T'.obj a`, compatible with order, unit and composition. The comparison need
not be invertible. `Compatible.mapInterleaving` transports each witness at the same parameter,
and `Compatible.interleavingDist_le` proves that the extended distance cannot increase.
The identity functor is compatible (`Compatible.id`), compatible functors compose
(`Compatible.comp`), and `Translation.compatibleWhiskeringRight` supplies the comparison for
postcomposition of translation flows. The public corollaries
`intervalInterleavingDistance_postcomp` and `realInterleavingDistance_postcomp` give the distance
bounds for arbitrary functors on interval precosheaves and real-indexed modules.

### Directional lower-star homology

`TDA.Topology.DirectionalLowerStar` defines the linear height, its maximum on each finite face,
and the closed lower-star subcomplex, including vertices tied at the threshold.
`range_barycentricMap` identifies the barycentric image with the geometric support without a
finiteness hypothesis. `Vertex`, `labelComplex` and `GeometricRealization` require only an additive
commutative group with a real module structure. The continuous barycentric map and its range
theorem also require a topological additive group with continuous scalar multiplication;
`barycentricHomeomorph` additionally requires a Hausdorff geometric support and finite vertex set.
`lowerStarBarycentricHomeomorph` identifies a lower-star realization with its geometric support
when the selected stage has finitely many faces and Hausdorff geometric support.
`faceHeight_le_iff` and `mem_complex_iff`
characterize the closed lower-star subcomplex, while `mem_labelSubcomplex_iff` gives the
corresponding labelled-face criterion. The forward lower-star constructions use seminormed real
inner product spaces. For finite vertex sets, `lowerStarRealizationHomotopyEquiv` compares the
lower-star realization with its geometric sublevel and requires that sublevel to be Hausdorff. The
all-threshold `lowerStarHomologyComparison` requires finite vertices and Hausdorff geometric
support. It gives the natural singular homology isomorphism in every degree for a coefficient object
`R : C`, where category `C` has category, coproduct, preadditive and `CategoryWithHomology`
instances. Its maps are induced by the inclusions, as stated by
`lowerStarHomologyComparison_hom`.
`lowerStarRealizationHomotopyEquiv_toFun_eq_inclusion` identifies its forward map with the
inclusion.
`TDA.Topology.DirectionalLowerStarExamples.unitSquare_xPlusY_thresholdOne` checks both square
diagonals: the lower-star carriers differ, while their geometric sublevels agree.
`unitSquare_integerDegreeZeroComparison_maps` specializes both degree-zero comparisons to integer
coefficients and identifies the maps at threshold `1` with the induced inclusion maps;
`unitSquare_vertices_finite` supplies the finite vertex instances for the two triangulations, and
`unitSquare_space_eq` states that the two triangulations have the same support.
`unitSquareVertex_injective` states that the four corner labels give distinct points.
`unitSquare_faces` identifies the faces of each triangulation with the images of its labelled
faces under `pointVertices unitSquareSite`, using `good` for the AC triangulation and
`unitSquareBDTriangles` for the BD triangulation.

### Sign-cell Euler inversion

`TDA.Topology.SignCell` works with a family of normals `n : ι → E` in a real inner product space.
`signPattern n u` records the signs of `⟪n i, u⟫`; `IsRealizable n σ` states that some unit vector
has the sign pattern `σ`; `equalitySubspace n σ` is the common kernel of the normals whose sign
in `σ` is zero; `cellWeight n σ` is `1 - (-1) ^ finrank ℝ W` for the all-zero pattern and
`(-1) ^ (finrank ℝ W - 1)` for any other pattern, where `W = equalitySubspace n σ`
(`cellWeight_zero`, `cellWeight_of_ne_zero`).
`cellPoint n σ` is a chosen unit vector of a realizable pattern (`norm_cellPoint`,
`signPattern_cellPoint`), and `cellSum n f` adds `cellWeight n σ * f (cellPoint n σ)` over the
realizable patterns; `cellSum_eq_finset_sum` evaluates it from an explicit finset of the
realizable patterns. `IsCellConstant n f` states that `f` takes equal values at unit vectors with
equal sign patterns, and `IsCellConstant.apply_cellPoint` replaces the chosen point by any unit
vector of the cell. `cellSum_congr_of_norm_eq_one` gives equal sums for two functions that
agree at every unit vector, for any index type and ambient dimension. For finite index types
and finite-dimensional `E`, `cellSum_eq_of_isCellConstant` gives `cellSum n f = cellSum m f`
whenever `f` is constant on the cells of both families, which may contain zero, repeated or
proportional normals. `cellSum_one` gives the total weight `1 - (-1) ^ finrank ℝ E`.
For a nonempty finset `A` of normals from the family, `cellSum_openHemispheres` evaluates the
weight of the intersection on the unit sphere of the open hemispheres specified by those
normals. The weight is `(-1) ^ (finrank ℝ E - 1)` if the intersection is nonempty and `0` if it
is empty. Two nonzero perpendicular normals in the plane give an open quadrant on the circle.
`openHemispheresIndicator A` is the integer-valued function on `E` that returns `1` when
`∀ a ∈ A, 0 < ⟪a, u⟫` and `0` otherwise. Under the same hypotheses as
`cellSum_openHemispheres`, `cellSum_openHemispheresIndicator` evaluates the sum of this
named indicator.
`cellSum_add`, `cellSum_const_mul` and `cellSum_sum` state linearity in `f`.

`TDA.Topology.DirectionalEulerInversion` defines `eulerChar L`, the `finsum` of
`(-1) ^ (s.card - 1)` over the faces `s` of a geometric simplicial complex (`0` when there are
infinitely many faces), the directional Euler curve `eulerCurve K u t = eulerChar (complex K u t)`
and `signCellEulerSum K n x = cellSum n (fun u => eulerCurve K u (height u x))`. When `n` contains
`v - x` for every vertex `v` of `K`, `complex_eq_of_signPattern_eq` shows that the closed
lower-star subcomplex at the probe height `height u x` depends only on the sign pattern of `u`,
and `isCellConstant_eulerCurve` records the consequence for the Euler curve. For `K` with finitely
many vertices in a finite-dimensional real inner product space `E`, a finite index type and any
such family, `signCellEulerSum_eq` states
`signCellEulerSum K n x = eulerChar K - (-1) ^ finrank ℝ E * K.space.indicator 1 x` at every probe
point `x`.
`TDA.Topology.DirectionalEulerInversionExamples` evaluates the sum on the closed unit segment of
the real line (`2` at the endpoints `0` and `1` and at `1 / 2`, `1` at `2`), directly from the
sign cells at the endpoint `0` (`unitSegment_signCellEulerSum_zero_direct`,
`unitSegment_eulerCurve_endpoint`), for a family with zero, repeated and proportional normals
(`unitSegment_signCellEulerSum_redundant`), for a single point where only the all-zero sphere
contributes (`originPoint_signCellEulerSum_direct`).
`TDA.Topology.DirectionalSquareExamples` evaluates the sum in the Euclidean plane on the filled
unit square `unitSquareACComplex` and its boundary `unitSquareBoundary` at an interior point, an
edge point, a corner and an exterior point (`unitSquareAC_signCellEulerSum`,
`unitSquareBoundary_signCellEulerSum`).

### Support recovery from directional Betti numbers

`TDA.Simplicial.EulerPoincare` states the Euler–Poincaré formula. For a preabstract simplicial
complex `K` with finitely many faces, a field `k` and a degree `N` such that every face has at most
`N + 1` vertices, `finsum_faces_eq_sum_finrank_simplicialHomology` (for a supplied linear order on
the vertices) gives `∑ᶠ s ∈ K.faces, (-1) ^ (s.card - 1)` =
`∑ n ∈ Finset.range (N + 1), (-1) ^ n * finrank k (simplicialHomology K k n)`, and `finsum_faces_eq_sum_finrank_simplicialHomologyOrderFree` gives the same formula with
`simplicialHomologyOrderFree K k n` for an arbitrary vertex type. The homology is that of the
unaugmented face chain complex, and the empty complex is included.

`TDA.Topology.DirectionalBettiInversion` specializes the formula to a geometric simplicial complex
`L` with finitely many faces and its face complex `L.toPreAbstractSimplicialComplex`
(`eulerChar_eq_sum_finrank_simplicialHomologyOrderFree`). `faces_finite` gives finitely many faces
from finitely many vertices. For two geometric simplicial complexes over ℝ in the same real
module, each with finitely many vertices, `exists_common_face_card_bound` gives an `N : ℕ` such
that every face of either complex has at most `N + 1` vertices.
`complex_eq_self_of_forall_height_le` identifies the closed lower-star subcomplex with the whole
complex at a threshold at or above every vertex height. For
`K` with finitely many vertices in a finite-dimensional real inner product space `E`, a probe point
`x` and a finite family `n` containing `v - x` for every vertex `v` of `K`, `space_indicator_eq`
recovers the indicator of the support:
`K.space.indicator 1 x = (-1) ^ finrank ℝ E * (eulerChar K - signCellEulerSum K n x)`. Let `K` and
`L` have finitely many vertices in a finite-dimensional real inner product space `E` with
`0 < finrank ℝ E`. `space_eq_of_eulerCurve_eq` gives `K.space = L.space` when
`eulerCurve K u t = eulerCurve L u t` for every unit vector `u` and every `t : ℝ`.
`space_eq_of_finrank_simplicialHomologyOrderFree_eq` gives `K.space = L.space` for a field `k`
when, for every unit vector `u`, every `t : ℝ` and every `n : ℕ`,
`finrank k (simplicialHomologyOrderFree (complex K u t).toPreAbstractSimplicialComplex k n)`
equals the same dimension for `L`.
`TDA.Topology.DirectionalBettiInversionExamples` obtains `eulerChar unitSegment = 1` from the
homology dimensions `1` and `0` of the face complex of the unit segment
(`unitSegment_finrank_simplicialHomologyOrderFree`, `unitSegment_eulerChar_eq_one`).
`TDA.Topology.DirectionalSquareExamples` tests the inversion step on the two triangulations
`unitSquareACComplex` and `unitSquareBDComplex` of the filled unit square at its midpoint.
In the unit direction `diagonalDirection` (`norm_diagonalDirection`), the two closed lower-star
subcomplexes at the height of the midpoint differ
(`unitSquare_lowerStar_ne_at_midpoint`), the Euler curves at the height of the midpoint agree in
every direction (`unitSquare_eulerCurve_midpoint_eq`), the indicators recovered with the corner
displacements agree and equal `1` (`unitSquare_recoveredIndicator_midpoint`,
`unitSquare_midpoint_mem_space`), and the recovered indicator of `unitSquareBoundary` is `0`
(`unitSquareBoundary_recoveredIndicator_midpoint`, `unitSquare_midpoint_notMem_boundary`).
The same module gives the Euler characteristics `1` of `unitSquareACComplex` and `0` of
`unitSquareBoundary` (`eulerChar_unitSquareAC`, `eulerChar_unitSquareBoundary`), the Euler curves
at every threshold at or above the heights of the four corners
(`unitSquareAC_eulerCurve_of_forall_height_le`,
`unitSquareBoundary_eulerCurve_of_forall_height_le`), and the finite vertex instance of the
boundary (`unitSquareBoundary_vertices_finite`).

### Support recovery from singular homology of geometric sublevels

`TDA.Topology.DirectionalSingularBettiInversion` works with a geometric simplicial complex `K` in a
real inner product space `E`, a direction `u : E` and a threshold `t : ℝ`. The geometric
sublevel `(geometricSublevelFiltration (K := K) u).obj t` is the space
`{x : E // x ∈ K.space ∧ height u x ≤ t}`. To construct an input using
`Geometry.SimplicialComplex.ofAffineIndependent`, add
`import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion`. This constructor
requires the union of the face vertex sets to be affinely independent.

For `[DecidableEq E]`,
`bijOn_image_val_faces_labelSubcomplex` states that `Finset.image Subtype.val` is a bijection from
the faces of `labelSubcomplex K u t` onto the faces of `complex K u t`; it preserves the number of
vertices, and `finsum_faces_labelSubcomplex` gives
`∑ᶠ s ∈ (labelSubcomplex K u t).faces, (-1) ^ (s.card - 1) = eulerCurve K u t`. Let `K` have
finitely many vertices in a real normed inner product space and write
`((singularHomologyFunctor (ModuleCat k) n).obj M).obj` for singular homology in degree `n` with
coefficients in a `k`-module `M`, where the ring `k` lies in the universe of `E`.
For a division ring `k` with `M = ModuleCat.of k k`,
`finiteDimensional_singularHomology_geometricSublevel` gives finite dimension in every degree.

If every face of `complex K u t` has at most `N + 1` vertices,
`isZero_singularHomology_geometricSublevel` gives vanishing of the singular homology of the
geometric sublevel in every degree `n > N`. For every such `N` and a division ring `k` with
`M = ModuleCat.of k k`, `sum_finrank_singularHomology_geometricSublevel` identifies the alternating
sum of the singular homology dimensions of the geometric sublevel over degrees `0, …, N`
with the alternating face count `eulerCurve K u t`.
For two complexes with finitely many vertices in the same real normed inner product space,
`eulerCurve_eq_of_space_eq` gives `eulerCurve K u t = eulerCurve L u t` at every direction
`u : E` and threshold `t : ℝ` when `K.space = L.space`.

Let `K` and `L` have finitely many vertices in a finite-dimensional real inner product
space `E` with `0 < finrank ℝ E`, and let `k` be a division ring in the universe of `E`.
`space_eq_of_finrank_singularHomology_geometricSublevel_eq` gives `K.space = L.space` when, for
every unit vector `u`, every `t : ℝ` and every `n : ℕ`, the singular homology over `k` in degree
`n` of `(geometricSublevelFiltration (K := K) u).obj t` has the same dimension as that of
`(geometricSublevelFiltration (K := L) u).obj t`.
`space_eq_of_finrank_singularHomology_geometricSublevel_eq_of_le` also gives `K.space = L.space`
under the same ambient, vertex finiteness and coefficient hypotheses. Given `N : ℕ` such that
every face of either input complex has at most `N + 1` vertices, it suffices that the same
sublevel ranks agree for every unit vector, every real threshold and every degree `n ≤ N`.
`space_eq_of_singularHomology_geometricSublevelFiltration_iso` gives equality of supports when,
for every unit vector `u` and every `n : ℕ`, the functors
`geometricSublevelFiltration (K := K) u ⋙ (singularHomologyFunctor (ModuleCat k) n).obj
(ModuleCat.of k k)` (persistence modules `PModule k ℝ`) and the same for `L` are isomorphic.
The hypothesis `0 < finrank ℝ E` is needed, as for `space_eq_of_eulerCurve_eq`.
`TDA.Topology.DirectionalSingularBettiInversionExamples` checks that the two triangulations
`unitSquareACComplex` and `unitSquareBDComplex` of the filled square have the same geometric
sublevels and singular homology of the same dimension in every direction, threshold and degree
(`unitSquare_geometricSublevel_eq`, `unitSquare_finrank_singularHomology_eq`). As clients of the
Euler-curve identity, in the unit direction `xDirection` (`norm_xDirection`) at threshold `1` the
alternating sums over the degrees `0, 1, 2` are `1` for `unitSquareACComplex` and `0` for
`unitSquareBoundary` (`unitSquare_sum_finrank_singularHomology_geometricSublevel`), so their
dimensions differ in some degree (`unitSquare_finrank_singularHomology_ne_boundary`).
`TDA.Topology.DirectionalSquareExamples` applies the same identity to the square boundary at
first-coordinate threshold `0`. The closed lower star is the left edge. Over any division ring
`k : Type`, the alternating sum of the dimensions of singular homology of this geometric sublevel
over degrees `0, 1` is `1`.

### Capped centred height-map pairs

`cappedCentredHomologyPModule k f a s ℓ c n` is the real step persistence module of the
degree-`n` Mapper homology of the capped centred stages of `f` on grid `c`. The field `k`,
the domain type `X` of `f`, and the label type `W` of `ℓ` lie in the same universe.
The cover is specified by `a`, `s`, and `ℓ`, with a linear order supplied on the component
index of each stage. For two height maps on the same space with the same cover
parameters and possibly different grids,
`bottleneck_cappedCentredDiagram_eq_homologyPModule` equates the bottleneck distance between
their capped centred diagrams with the real interleaving distance between these modules.
The equality uses finite faces in degree `n` and stagewise component orders on both grids.

`TDA.Mapper.RefinementHomologyCappedMapPair` adds direct stage maps, their strict naturality and
double-shift composite laws, the induced homology transformations, and
`cappedCentredPairInterleaving` for `HeightMapPair`s between possibly different domains. With
finite faces in the selected degree, `bottleneck_cappedCentredDiagram_le_of_heightMapPair`
transfers that interleaving to a bottleneck bound; the same-grid mesh and exact uniform-grid
corollaries include recovery from a same-domain pointwise bound and graph-PL specializations.
Fixtures cover the recovery, an edge-to-point bracket, and failure when only height-preserving
maps are supplied. Component orders are caller-supplied, and these results need no coverage or
nonempty-domain assumption.

For a finite simple graph and a finite label window, with the graph vertex type, label type
and coefficient field in the same universe, the order-free capped centred diagrams use the
same cover parameters, degree and grid for both piecewise-linear heights. If the heights
differ by at most `ε` at every vertex,
`bottleneck_cappedCentredDiagramOrderFree_plHeight_le` bounds their distance by `ε + μ`
when each adjacent grid gap is at most `μ`, and
`bottleneck_cappedCentredDiagramOrderFree_plHeight_uniformGrid_le` bounds it by `ε` on a
uniform grid of positive spacing `h` when `ε = p * h` for a natural number `p`.

Graph realizations expose `GraphRealization.edgeSegment` for the path along a dart between any two
parameters, with endpoint and evaluation laws `edgeSegment_zero`, `edgeSegment_one` and
`edgeSegment_apply`. `GraphPL.plHeight_edgeSegment_bounds` bounds the piecewise-linear height along
that path by its endpoint heights. These results apply to one dart and do not classify arbitrary
paths in a realization.

For a small dependency footprint, import an individual implementation module rather than
the whole area. Generic simplicial contiguity depends only on the simplicial vertex-map
API; nerve-specific contiguity is owned by `TDA.Topology.NerveContiguity`. Mapper Tower
consumes that Topology theorem. This removes the previous Simplicial-to-Topology dependency.
`TDA.Mapper.RefinementHomology` consumes the signed prism homotopy and the Persistence
functor core, `TDA.Mapper.RefinementHomologyInterleaving` consumes the real interleaving
distance, `TDA.Mapper.RefinementHomologyBarcode` consumes the finite interval
decomposition, `TDA.Mapper.RefinementHomologyLowerBound` consumes the real
interleaving distance and simplicial homology, `TDA.Mapper.RefinementHomologyDiagram`
consumes the finite-constructible isometry, `TDA.Mapper.RefinementHomologyDiagramTightness`
consumes the diagram and lower-bound modules, and `TDA.Mapper.RefinementHomologyCappedTower`
consumes the step diagrams and the bottleneck triangle inequality; the Persistence core does
not import Mapper. `TDA.Mapper.DomainMap` consumes only the refinement and vertex-chain-map
APIs; `TDA.Mapper.RefinementHomologyDomainMap` adds the capped tower and graph-PL heights;
`TDA.Mapper.RefinementHomologyOrderFree` consumes the domain-map isomorphism;
`TDA.Mapper.RefinementHomologyMapPair` and `TDA.Mapper.RefinementHomologyCappedMapPair`
consume `TDA.Reeb.HeightMapPair`; and `TDA.Mapper.RefinementHomologyEssential` consumes the
simplicial cone, `H₀` augmentation and essential-vanishing APIs.

Arbitrary vertex maps induce signed maps of the chains and homology over a ring,
with independent source and target orders in a common vertex universe. Collapsed faces
map to zero; injective images retain their permutation signs. Identity, composition and
compatibility with the existing inclusions are strict. Contiguous maps have a signed prism homotopy and induce equal homology maps in every natural degree.
For real-indexed filtrations, `shiftedSimplicialHomologyMap` gives the degree-ε
natural map of a global function, and `multivaluedSimplicialHomologyMap` gives the canonical
map of a total relation satisfying the nonempty finite-image face condition. It equals the
map of every subordinate function, over any ring and for every real ε. Its target evaluates
at t + ε and agrees with `RealShift.shift` for nonnegative ε. Relational images may be
infinite; totality covers ambient ghosts while face tests preserve support.
Native relation composition is first C then D. Their canonical homology maps
compose with degree ε + δ, using the second component at t + ε and the canonical
index transport `(t + ε) + δ = t + (ε + δ)`. The specialized comparison agrees with
`RealShift.compIso` for nonnegative degrees. Total subrelations induce the same canonical
transformation. Two total ε-simplicial relations whose native round trips contain the
identities give a `RealInterleaving ε`, with the canonical maps as its fields;
a relation and its converse specialize this construction. Subrelation invariance permits
all real degrees, while interleavings use finite nonnegative ε. See
[signed simplicial vertex maps](math/simplicial-vertex-maps.md).

Structure projections and the existing coercions provide access to values and vertex-map
functions; they do not erase support, monotonicity or face-preservation hypotheses. Use
the declared field/ring, order, finite-face and topological instances at the call site.
Universe requirements belong to each definition's signature; the areas do not impose a
single shared universe on the whole library.

### Sparse patch coordinates

`TDA.Simplicial.Patch.Ports r c` stores each column as a list of row indices in `Fin r`.
Repeated row indices are retained, and `mass P` counts all list positions.
`size P` is `3 * r + 4 * mass P + 5 * c + 3`.
`columnStart P j` is the first label for column `j`, after the rows and all preceding columns.
`code P` bijects the row, pole, rim, collar and padding labels with `Fin (size P)`;
`code_injective` records its injectivity. The theorems `code_row`, `code_pole`, `code_rim`,
`code_collar` and `code_pad` give their natural-number labels. `mat P` stores each row count
modulo two.
For a duplicate-free column, `mat_apply_eq_ite_of_nodup` gives its membership indicator.
`mat_mulVec_eq_sum_occurrences` sums each matching list position separately.

### Cyclic strip triangulation

`TDA.Simplicial.Patch.cycNext` is `finRotate m`. The maps `outer` and `inner` define the two
triangles at each cyclic position, and `stripTri` labels the `2m` triangles by `Bool × Fin m`.
Under injective, disjoint ring maps and `3 ≤ m`, `stripTri_card` gives three vertices per
triangle and `stripTri_injective` distinguishes all labels. `cycPair_injective` records the
uniqueness of each ring's cyclic boundary pair.

`stripEdge` labels the outer boundary, inner boundary, diagonal and radial pairs in `Fin 4 × Fin m`.
`stripEdge_injective` and `stripEdge_exhaustive` give the distinct labels and characterize every
two-vertex face of a strip triangle. `outerEdge_incident_iff`, `innerEdge_incident_iff`,
`diagonal_incident_iff` and `radial_incident_iff` state the incident triangle labels exactly; a
radial edge at `i` belongs to the inner triangle at `i` and the outer triangle at
`(finRotate m).symm i`. `stripAdjacent` uses shared diagonal or radial edges, and
`strip_connected` connects every pair of triangle labels by those shared mixed edges.

### Port complex

For `P : Ports r c`, `TDA.Simplicial.Patch.complex P : FiniteComplex (size P)` is the nonempty
downward closure of the row edges `rowEdge P i t` and the labelled triangles `tri P z`, and
`K P` is its preabstract complex. `rowEdge P i t` joins `rowRing P i t` and
`rowRing P i (cycNext t)`. A tag `z : Tri P` is `.inr ()` for the padding triangle or
`.inl ⟨j, x⟩` with `x : PatchTri P j`. For `k = (P.rows j).length`, `.inl g` is the bottom
triangle `{bottomPole P j, rimVertex P j g, rimVertex P j (cycNext g)}` and `.inr (.inl t)` is
the top triangle `{topPole P j, rimVertex P j (Fin.natAdd k t), rimVertex P j (cycNext
(Fin.natAdd k t))}`. `.inr (.inr (s, false, h, t))` is `stripTri (gapRing P j s)
(collarRing P j s) (h, t)` and `.inr (.inr (s, true, h, t))` is `stripTri (collarRing P j s)
(rowRing P ((P.rows j).get s)) (h, t)`, where `gapRing P j s` is the ordered cycle `topPole P j`,
`rimVertex P j (Fin.castAdd 3 s)`, `rimVertex P j (cycNext (Fin.castAdd 3 s))`. Pole `0` of
`code P` is `topPole` and pole `1` is `bottomPole`.

`mem_complex` characterizes membership by containment in a row edge or a triangle.
`singleton_mem` makes every label of `Fin (size P)` a vertex. `rowEdge_card`, `rowEdge_mem`,
`tri_card` and `tri_mem` give two vertices per row edge and three per triangle, all of them
faces. `card_le_three_of_mem` bounds every face by three vertices. For `s.card = 2`,
`mem_iff_of_card_eq_two` gives `s ∈ K P ↔ (∃ i t, s = rowEdge P i t) ∨ ∃ z, s ⊆ tri P z`;
for `s.card = 3`, `mem_iff_of_card_eq_three` gives `s ∈ K P ↔ ∃ z, s = tri P z`.
`rowEdge_subset_tri` places the row edge at `h` of the row of port `s` in the inner
second-strip triangle with tag `(s, true, true, h)`.
`gapRing_injective`, `collarRing_injective` and `rowRing_injective` make each of the rings
`gapRing P j s`, `collarRing P j s` and `rowRing P i` injective on `Fin 3`;
`cycNext_ne_self` says that the cyclic successor is not fixed on any ring of length `n + 3`;
`gapRing_disjoint_collarRing` and `collarRing_disjoint_rowRing` show that the ranges of
`gapRing P j s` and `collarRing P j s`, and of `collarRing P j s` and `rowRing P i`, are
disjoint. These are the ring hypotheses of `stripTri_card` and the strip classification.
`gapRing_ne_collarRing`, `gapRing_ne_rowRing` and `collarRing_ne_rowRing` separate the
gap-ring, private-triple and row vertices of any two ports and rows.

### Port complex face indices

`TDA.Simplicial.Patch.Edge P` tags the edges of `complex P`: `.inl (i, h)` is the row edge
`rowEdge P i h`, `.inr (.inr h)` joins `padVertex P h` and `padVertex P (cycNext h)`, and
`.inr (.inl ⟨j, x⟩)` with `x : LocalEdge P j` is an edge of column `j`. A shell tag
`.inl (f, g)` with `g : Rim P j` is the rim edge `{rimVertex P j g, rimVertex P j (cycNext g)}`
for `f = 0`, the top spoke `{topPole P j, rimVertex P j g}` for `f = 1` and the bottom spoke
`{bottomPole P j, rimVertex P j g}` for `f = 2`. A port tag `.inr (s, q, h)` gives, with
`a = gapRing P j s`, `b = collarRing P j s` and `w = rowRing P ((P.rows j).get s)`, the private
ring edge `{b h, b (cycNext h)}` for `q = 0`, the first-strip radial `{a h, b h}` and diagonal
`{a h, b (cycNext h)}` for `q = 1, 2`, and the second-strip radial `{b h, w h}` and diagonal
`{b h, w (cycNext h)}` for `q = 3, 4`. `edge P` returns these vertex pairs.

`edge_card` and `edge_mem` give two vertices per tagged edge and make each a face of `K P`.
`edge_injective` and `tri_injective` show that distinct edge and triangle tags give distinct
vertex sets. `edgeEquiv P : Edge P ≃ Face (K P) 1` and `triEquiv P : Tri P ≃ Face (K P) 2`
enumerate the one- and two-dimensional faces, with forward equations `edgeEquiv_val` and
`triEquiv_val`. `card_face_zero`, `card_face_one` and `card_face_two` give
`Nat.card (Face (K P) n)` as `size P = 3 * r + 4 * mass P + 5 * c + 3`,
`3 * r + 18 * mass P + 9 * c + 3` and `13 * mass P + 6 * c + 1` for `n = 0, 1, 2`, and
`faces_card` gives `(complex P).faces.card = 6 * r + 35 * mass P + 20 * c + 7`.

### Port complex edge stars

For `P : Ports r c`, `TDA.Simplicial.Patch.incident P e t` is `edge P e ⊆ tri P t`.
`portFace P j s h` is the triangle tag `.inl ⟨j, .inr (.inr (s, true, true, h))⟩`, the inner
second-strip triangle at `h` of the list position `s` of column `j`. `edge_row`,
`rowEdge_eq_pair` and `stripEdge_inner_eq_rowEdge` show that the row edge label `(i, h)`, the
pair `{rowRing P i h, rowRing P i (cycNext h)}` and the inner boundary edge at `h` of every
second strip of row `i` coincide, and `tri_portFace` lists the port face as
`{collarRing P j s h, rowRing P i h, rowRing P i (cycNext h)}` for `i = (P.rows j).get s`.
`row_incident_iff` gives `incident P (.inl (i, h)) t ↔ ∃ j s, (P.rows j).get s = i ∧
t = portFace P j s h`. `rowStarEquiv P i h` bijects the list positions `p : Σ j, Occ P j` with
`(P.rows p.1).get p.2 = i` with the triangles on the row edge `(i, h)`, and `rowStarEquiv_val`
gives its value `portFace P p.val.1 p.val.2 h`; repeated positions of one row in a column give
distinct triangles, and a row that occurs in no column lies in no triangle.

For `g : Rim P j` and `slot : Fin 3`, `capTri P j slot g` is the outer first-strip triangle
`.inr (.inr (s, false, false, slot))` for `g = Fin.castAdd 3 s` and the intact top triangle
`.inr (.inl t)` for `g = Fin.natAdd (P.rows j).length t`. `privateStar P j e` is the pair of
triangles of column `j` on the edge `e : LocalEdge P j`: the bottom triangle at `g` and
`capTri P j 1 g` for the rim edge, `capTri P j 0 g` and `capTri P j 2 ((finRotate _).symm g)`
for the top spoke, and the bottom triangles at `g` and `(finRotate _).symm g` for the bottom
spoke at `g`; for port `s` at `h`, the inner first-strip and outer second-strip triangles at `h`
for the private ring edge, and for each radial or diagonal edge the two triangles of its strip
given by `radial_incident_iff` or `diagonal_incident_iff`. `privateStar_ne` shows that the two
are distinct, and `privateStar_incident_iff` that a triangle tag `t : Tri P` contains the edge
exactly when it is one of them; `private_incident_iff` states this as the existence of two
distinct triangles of column `j`. `pad_incident_iff` places each padding edge in the padding
triangle alone.

`adjacent P j x y` holds for distinct `x y : PatchTri P j` that both contain one edge
`e : LocalEdge P j`. `connected P j x y` gives `Relation.ReflTransGen (adjacent P j) x y` for
any two triangles of column `j`, including columns with no ports.

## Interval supports, presentations and rank-exact lifting

`SupportInterval.module` constructs a module on any order-convex subset of a
preorder over a ring, including the empty support. A structure map with an
endpoint outside the support is zero over any ring; the converse requires a
nontrivial ring. The comparison and morphism lemmas remain over fields.
`IntervalMatching.MatchingDatum` describes a partial bijection between arbitrary
families of order-connected real supports. Its `forward`, `backward` and `matches_iff`
fields give the partial bijection; `close_of_forward`, `thin_of_forward_none` and
`thin_of_backward_none` require symmetric `epsilonClose` conditions on matched supports
and `twoThin` conditions on unmatched supports. `directedClose` and `epsilonClose` encode
the support conditions, and `transition_eq_zero_of_twoThin` proves the structure-map
vanishing used for unmatched intervals. `matchedSupportInterleaving` gives an actual
interleaving for a matched pair. Over a field, `realInterleaving_of_matchingDatum`
constructs an interleaving of the corresponding algebraic sums of support modules at the
datum's radius, with no finiteness condition on the index types. The fixtures
`closed_open_endpoint_fixture`, `two_sided_unmatched_fixture` and
`infinite_family_fixture` apply the public theorem to a matched closed/open endpoint pair,
unmatched short intervals on both sides, and an infinite matched family. The lemmas
`boolLeftSupport_ordConnected`, `boolRightSupport_ordConnected`,
`infiniteLeftSupport_ordConnected` and `infiniteRightSupport_ordConnected` give the support
hypotheses used by the latter fixtures; `boolLeftSupport`, `boolRightSupport`,
`infiniteLeftSupport` and `infiniteRightSupport` define those families.
`Rectangle.diagonal_maps_eq_zero_iff` gives the exact endpoint-sensitive
vanishing criterion for bounded rectangles over a field.
`RectangleStabilityGeometry.reverse_value_of_alphaLE` bounds the reverse displacement
of a selected endpoint by `(2n − 1)δ` from the endpoint-sum inequality and the forward
bounds with budget `δ` at every other endpoint.
For a field, a lattice `P : Type` and a finite indexed family of generators,
`GeneratedUpsetResolution.term`, `differential` and `augmentation` construct the
join-indexed projective resolution of its generated-upset support module.
`term_projective`, `differential_comp_differential`,
`differential_comp_augmentation` and `resolution_pointwise_exact_at` establish
projectivity, the chain laws, surjectivity and exactness at every index. Repeated
generator values remain distinct occurrences; the empty-family boundary is stated
separately. `termEvaluationEquiv` identifies the evaluated terms with the simplicial chains
of the active-occurrence simplex, sending the differential to the signed simplicial boundary.
`GeneratedUpsetResolution.chainComplex` and `projectiveResolution` package these actual maps
as a canonical Mathlib projective resolution, with characteristic object, differential and
augmentation equations. `term_isZero_of_degree_ge` shows that the degree-`r` term vanishes
for `m ≤ r`. `generatedSupport_hasProjectiveDimensionLE` and
`generatedSupport_projectiveDimension_le` bound the ordinary projective dimension by `m−1`
with truncated natural subtraction. The empty-family module has numerical dimension `⊥`;
a singleton-generated upset is projective. Repeated labels need not give a shortest resolution.
The upset generated by the two incomparable atoms of `Bool × Bool` has ordinary dimension
exactly one over every field. No minimality or global-dimension conclusion is asserted.
For direct `.app` evaluation of the ordinary or quotient resolution maps on a product
grade type `Grid`, use `local instance : SmallCategory Grid := Preorder.smallCategory Grid`.
See [product-grade examples](math/generated-upset-resolution.md#evaluating-at-product-grades).

Over any field and for n ≥ 1, `RectangleHall.card_le_neighbors` applies to an
actual ε-interleaving of rectangle family modules with finite occurrence
indices `ι κ : Type` (universe 0). For selected source occurrences whose
`(4n−2)ε` transitions are nonzero, it bounds their count by the number of
neighbors at radius `(2n−1)ε`. A neighbor is a target occurrence whose
rectangle module has an actual interleaving at that radius with some selected
source module. Under the same field and n ≥ 1 hypotheses,
`RectangleMatching.exists_matching` uses this bound and the reversed
interleaving to produce one radius-`(2n−1)ε` occurrence matching.
Every paired rectangle module has an actual interleaving at that radius, and
every unmatched module on either side is actually interleaved with zero.
`IsMatching.source_covered` and `IsMatching.target_covered` expose coverage of
all significant occurrences by that same matching. Multiplicities, arbitrary
endpoint decorations and ε = 0 are retained. `IsMatching.interleaving` assembles
these pair and deletion witnesses into an actual interleaving of the finite
biproduct families, with public component laws for paired and zero entries.
`RectangleMatching.bottleneckDistance` is the extended infimum of actual matching
radii. `two_sided_distance_bounds` proves `d_I ≤ d_B ≤ (2n−1)d_I` for n ≥ 1,
and `bottleneckDistance_eq_interleavingDistance_one` gives equality for this
decorated-rectangle family distance in dimension one. No minimizing radius is
assumed: over ℚ, a singleton module versus zero has distance zero without a
parameter-zero witness. On positive finite half-open intervals,
`RectangleBarcodeBridge.realizationIso` identifies the existing rectangle
biproduct with the reindexed existing real barcode realization, retaining every
occurrence. `rectangle_bottleneck_eq_diagram` and
`diagram_bottleneck_eq_real_distance` identify their distances;
`interleaving_iff_cost_matching` compares actual witnesses at every radius.
An actual matching may pair short intervals whose endpoint cost exceeds the
radius; the bridge removes those pairs and proves both ends deletable.
Empty occurrence families are included. Empty half-open supports are zero in
the raw barcode constructor and are excluded by the positive-length bridge;
other endpoint decorations are not identified with half-open modules. On this positive half-open
subclass, `real_distance_zero_iff_iso` shows that zero distance implies a natural isomorphism.
`RectangleHall.significant_iff_transition_ne_zero` identifies δ-significance of a rectangle
(some `p` and `p + δ·1` both lie in its support) with nonvanishing of its actual δ transition,
and `Rectangle.hom_ext` shows that a morphism of rectangle modules is determined by its scalar
at one point of a nonempty overlap. `RectangleFamily.module` is the finite biproduct of interval
modules with indices labelling occurrences, and `RectangleFamily.component_ext` lifts
componentwise equations to the family. `FiniteOccurrenceMatching.exists_two_sided` combines two
relation-preserving injections on selected occurrences from finite types `α β : Type` (universe 0)
into one partial matching covering both selected sides; the underlying `OccurrenceMatching`
structure is universe-polymorphic. The two Hall injections from the actual interleaving and its
reverse instantiate this combinator. For this rectangle instantiation, the
Schröder–Bernstein argument uses auxiliary labels to allow deletion only of
non-significant occurrences, then discards those labels. See the
[rectangle source mapping](math/references.md#Bjerkevik21).
`FiniteOccurrenceMatching.neighbors` counts the possible partners of a finite selection
on the whole opposite side. Its membership test is `FiniteOccurrenceMatching.mem_neighbors`.
`FiniteOccurrenceMatching.exists_two_sided_of_hall` covers two specified selections by
one partial matching whenever each subset on either selected side has at least as many
neighbours as members.

`FiniteMatchingRank.card_le_of_restricted_triangular_product` bounds the number of labels by
the number of kept intermediate indices. Off-diagonal product entries must vanish whenever
the row score is at most the column score, diagonal entries must be nonzero, and contributions
through discarded indices must strictly increase the score. Equal-score blocks are diagonal.
`FiniteMatchingRank.lt_of_abs_sub_gt` and `FiniteMatchingRank.sum_lt_of_sup_abs_sub_gt` give
the strict score increase from the directed coordinate inequalities and a violation of the
absolute-distance bound on both steps in one or two coordinates.

The sharpness fixture is the standalone module
`TDA.Persistence.RectangleSharpExample`, loaded by
`TDA.Persistence.Examples` and not by the ordinary `TDA.Persistence`
aggregator. `RectangleSharpExample.interleaving` constructs
[Bjerkevik's Example 5.2](math/references.md#Bjerkevik21) over any field, using two
`Fin 3`-indexed families of open rectangles and the source's integral coefficient matrices.
`interleavingDistance_eq_one` and
`bottleneckDistance_eq_three` prove the exact values 1 and 3, with lower
bounds on every actual witness radius. The explicit radius-three matching
retains all occurrences. `fails_smaller_constant` establishes sharpness of
the two-dimensional factor three, including in characteristic two; it makes
no optimality assertion in higher dimensions. `GradedFree.lift`
and `GradedFree.exists_lift_of_surjective` provide the natural universal property and lifting
property of graded free modules over a ring; `GradedFree.FinitelyPresented`
expresses finite presentation by homogeneous cokernels. For finitely presented modules on
`Fin n → ℝ`, `GradedFree.finitelyPresented_exists_finite_criticalCoordinates`
gives finite coordinate sets `S` such that `a ≤ b` has an invertible structure map whenever no
`Sᵢ` meets `(aᵢ, bᵢ]`, and `GradedFree.finitelyPresented_exists_pos_structureMap_isIso`
gives positive right-diagonal slack at every index.
`GradedGenerators.rename` reindexes a generator family through an equivalence;
`GradedFree.renameModuleIso` gives the resulting natural isomorphism, with
`renameModuleIso_birth` and `renameModuleIso_apply_val` specifying its generator and fiber
actions.
Over a field and any preorder, `GradedFree.finitelyPresented_finiteDimensional`
proves every fiber of a finitely presented module finite-dimensional. Its proof
uses the actual finite free cover and its componentwise surjectivity; finite
generators suffice, so this consequence needs neither finite relations nor a
finite indexing poset.
The free module on a disjoint union of graded families has the sum universal property
(`GradedFree.sumDesc`, `GradedFree.sumDesc_unique`). `Presentation.adjoinRedundant` adjoins an
arbitrary graded family of redundant generators by adding the relations `new_v − chosenLift_v`,
and `Presentation.adjoinRedundantIso` proves the enlarged quotient naturally isomorphic to the
original one; finite families remain finite. For any morphism between two presented modules,
`Presentation.exists_chainMap_lift` supplies maps between their generator and relation free
modules making both presentation squares commute. These statements work over any ring and
preorder without finiteness assumptions. For real coordinate grades, `W(σ)` has generator grades
`gr(w) − σ`; `GradedFree.shiftIso` identifies `F(W(ε))` with `F(W)[ε]`, `GradedFree.delayedInclusion`
embeds `F(W(−ε))` in `F(W)`, `Presentation.cover_presentedShiftIso` records the free-cover
compatibility of `Presentation.presentedShiftIso`, and `GradedFree.finitelyPresented_shift` gives
closure of finite presentation under shifts. See
[the constructions and their scope](math/multiparameter-foundations.md#graded-free-modules-and-finite-presentations).
For a ring and any coordinate dimension, `finitelyPresented_exists_finiteGridKan`
constructs a finite product grid, its order embedding and an actual natural
isomorphism from the chosen Mathlib left Kan extension to the original module.
`finitelyPresented_exists_pfd_finiteGridKan` supplies pfd grid fibers over a
field. `Presentation.gridKanIso` gives the comparison for a chosen finite
presentation, and `gridHomEquiv` extends every natural map on that grid
uniquely. Its restriction laws expose the constructed maps.
More generally, `Presentation.kanIso` and `isLeftKanExtension` apply to an order
embedding containing all generator and relation births. Both comparison
inverse laws are derived using existing presentation lifting and Mathlib Kan
uniqueness. Repeated births remain separate generator occurrences, empty
families and n=0 are allowed, and the reconstructed module may have unbounded
support.

`OccurrenceMatching.target_le_cost_decidable` and `OccurrenceMatching.cost_le_of_decidable` are the
forms of `target_le_cost` and `cost_le_of` that use caller-supplied decidability of the target
matched condition `∃ i, M.finite i = some j`. `Rips.mem_tupleFilter_iff` takes
`[DecidableEq (Sample t)]` for the image of a tuple-index face in the metric sample.
`TDA.Persistence.OccurrenceMatchingClientExamples` (imported by `TDA.Persistence.Examples`) is a
downstream regression fixture (#1286) for matchings between `Fin 2` indices and for a decidable
equality on the sample. `OccurrenceMatching.cost_le_of_cases` accepts separate bounds for
matched and deleted finite source occurrences, with the target and essential cost premises
and the target decidability of `cost_le_of_decidable`.

For a finite coordinate grid, `CoordinateGrid.lan` is Mathlib's actual left
Kan extension along the grid inclusion. At each real grade with a lower grid
point, `floor` selects the greatest such point and `appIso` identifies the
actual Kan fiber with the grid fiber there. `kanInclusion` is the Kan unit
followed by the real structure map; without a lower grid point, the actual
fiber is zero. `appIso_map_apply` and `appIso_structureMap_apply` identify the
images of actual Lan maps and transitions with the corresponding grid maps,
not only with equal fiber dimensions.

Over a field, `lan_finiteDimensional` preserves pointwise finite-dimensional
fibers. Here `IsRankExact` means a pointwise short exact sequence (the first map
is injective, the second is surjective, and the image of the first equals the
kernel of the second at every index), with finite-dimensional middle fibers
and additive ranks of structure-map images for every comparable pair. Given
such a sequence on the finite product grid, `lan_isPointwiseShortExact` proves
ordinary pointwise exactness after applying the actual Lan functor, while
`lan_isRankExact` preserves finite-dimensional middle fibers and rank
additivity. These theorems require a finite product coordinate grid; they do
not assert exactness for arbitrary order embeddings. The focused
`CoordinateGridKanExamples` module exercises nonzero finite-death lifts, actual
within-cell and death transitions, characteristic two, empty and zero inputs,
grades below the grid and a principal-upset tail.

Naturally split pointwise short exact sequences with pointwise finite-dimensional middle fibers
are rank exact (`IsPointwiseShortExact.rankExact_of_section`), and restriction along a monotone
map preserves rank exactness (`IsRankExact.reindex`). Over a field, for `i < j` in a partial
order, the hook has support `{a | i ≤ a and j ≰ a}`, `Hook.homEquivKernel` identifies maps from it
to `N` with vectors of `N(i)` killed at `j`. `Hook.end_eq_smul_id` and
`HookInfinity.end_eq_smul_id` show that every endomorphism acts by one scalar throughout the
support, and `Hook.indecomposable` and `HookInfinity.indecomposable` prove indecomposability in
mathlib's categorical sense, with neither a finite grade set nor bounded support.
`RankDeflationExamples.epi_not_rankDeflation` verifies that the principal upset born at zero on
the two-grade chain surjects onto the hook dying at grade one without being a rank-exact
deflation. See
[rank exactness and hook lifting](math/multiparameter-foundations.md#rank-exactness-and-hook-lifting).

At each pair of comparable indices, `IsPointwiseShortExact.rank_add_iff_lift_kernel`
equates rank additivity with lifting dying vectors when the middle source fiber
is finite dimensional. `lan_lift_kernel` gives the corresponding lift that dies
at the same real grade after applying the finite-grid Kan functor, and
`Hook.exists_lift` constructs lifts of finite-death hook morphisms in this
pointwise finite-dimensional domain.
`HookInfinity.homEquivFiber` identifies principal-upset morphisms with birth-fiber
vectors; surjectivity at birth suffices to lift them over any ring and preorder.
Consequently, for `R : Type u` and `P : Type v` with `[Ring R]` and
`[Preorder P]`, `HookInfinity.module (R := R) i` is an ordinary projective
object of `PModule.{u,v,u} R P`; its canonical instance is available by
importing `TDA.Persistence.HookInfinityProjective`.

Over a field and partial order, `Hook.endRingEquiv` and
`HookInfinity.endRingEquiv` identify the actual endomorphism rings with the
coefficient field by evaluation at birth. Their public scalar/evaluation laws
imply categorical indecomposability, including unbounded supports.
`SupportInterval.support_eq_of_iso` recovers supports from natural isomorphisms.
`Hook.nonempty_iso_iff` retains both finite endpoints, and the corresponding
principal-upset law retains its birth; finite and infinite death cannot be
isomorphic. Death at or before birth gives the zero hook. These are results
about individual hooks. `FiniteRankProjectiveClassification.RankProjectiveHookTag`
records either a strict finite birth/death pair or the birth of a principal
upset; on a finite poset with decidable equality, `rankProjectiveHookSum_multiplicity_unique`
proves that isomorphic finite sums of nonzero hooks have the same multiplicity for each tag;
`rankProjectiveHookSum_multiplicity_unique_of_iso` is the `Fin n → ℝ` form.
Over a field `k : Type u` and a partial order `P : Type`, the field-side
`IsRankProjective`, `IsRankDeflation`, `FiniteHookDeflation`, and
`IsRankExact.pushout` APIs use modules `PModule.{u,0,u} k P`. Here `P : Type`
is a universe-zero restriction, not a finiteness assumption. The generic
`IsPointwiseShortExact` and `IsRankExact` predicates remain generic over field
coefficients `k : Type u`, preorders `P : Type v`, and modules
`PModule.{u,v,w} k P`. The ring/preorder `HookInfinityProjective` and
`PullbackFiber` results also retain their broader universe-polymorphic scopes.
`IsRankProjective Q` itself has no pfd hypothesis on `Q` and no `[Fintype P]`
hypothesis; it states the relative lifting property against actual rank-exact
sequences. Finite-death hooks, principal
upsets and their finite categorical biproducts satisfy it; natural isomorphisms
and retracts preserve it. The finite-hook cover construction additionally
requires `[Fintype P]` and pfd fibers of its target `M`. For such an `M` on a
finite poset, `FiniteHookDeflation.π M` is an actual natural surjection from a
finite occurrence-indexed hook sum. Fiber and structure-map kernel bases prove
surjectivity and all dying-element lifts. `FiniteHookDeflation.rankExact` gives
the actual rank-exact kernel sequence; both source and kernel are pfd.
`isRankProjective_iff_retract` characterizes rank projectivity by splitting this
constructed map. This proves enough relative projectives on finite posets,
without claiming minimality or signed stability. For pointwise finite-dimensional
modules on a finite poset, `rankProjective_iff_exists_canonical_subfamily`
characterizes rank projectivity exactly by isomorphism to a finite selection of
the actual cover occurrences, retaining repeated hooks.

Over a field, `IsPointwiseShortExact.of_iso` and `IsRankExact.of_iso` transport
actual short exact and rank-exact sequences along natural isomorphisms,
constructing the conjugated maps. For a finite coordinate grid,
`CoordinateGrid.lan_isRankProjective` preserves relative rank projectivity by
restricting an actual rank-exact sequence and using the Kan/restriction
adjunction. `lanBiproductIso` is the canonical comparison for finite
categorical sums over a ring, with projection and inclusion laws. Over a ring,
`infinityLanIso` identifies the actual Kan image of a principal upset with the
corresponding real principal upset and provides its coefficient law. Over a
field, `hookLanIso` does the same for finite-death hooks.
`embeddedCoverFamily` applies the coordinate embedding to the existing
occurrence-indexed `FiniteHookDeflation.family`, preserving multiplicities;
over a field, `finiteHookDeflationLanIso` gives its actual finite-biproduct
comparison with projection/inclusion equations. Finally,
`GradedFree.finitelyPresented_exists_finiteHookRankExactCover` constructs for
every originally finitely presented real-coordinate module a rank-exact map
from such a relative rank-projective hook sum, with pointwise finite-dimensional
kernel fibers. This theorem requires a field. It does not assert that this
kernel is finitely presented or that the cover is minimal. The focused
`CoordinateGridHookExamples` module checks planar death across a real
transition, principal-upset tails, repeated and mixed occurrences, empty and
zero-dimensional cases, characteristic two, and consumers of the cover
theorem over `ℚ` and `ZMod 2`.

`GradedFree.pfd_finitelyPresented_of_finite_poset` constructs a genuine finite
graded-free presentation of every pointwise finite-dimensional module on a
finite poset. Its generator and relation occurrences are finite basis indices
of the fibers and component kernels, and the componentwise image/kernel
equality identifies the actual quotient with the input. For a finite
coordinate grid, `CoordinateGrid.lanFreeIso` transports each finite free
occurrence sum through the actual Lan hook comparison, while
`GradedFree.finitelyPresented_lan_of_finiteGrid` conjugates the actual
relation map and uses preservation of its cokernel to prove that Lan preserves
finite presentation. `GradedFree.finitelyPresented_kernel_lan_finiteHookDeflation` takes a
coordinate grid `G` and a pointwise finite-dimensional module `A` over a field on that grid.
It proves finite presentation of the actual categorical kernel of
`G.lan.map (FiniteHookDeflation.π A)`.
`GradedFree.finitelyPresented_exists_finiteHookRankExactCoverKernel` extends
the finite-dimensional grid kernel presentation and identifies its actual
Lan with the categorical kernel of the displayed `finiteHookDeflationLanIso`
cover map. Starting only from finite presentation of the original module, the
theorem returns this constructed finite-hook rank-exact cover, proves its
cover term relatively rank projective, and proves its actual categorical
kernel finitely presented. The focused
`FinitePresentationHookKernelExamples` module applies the result to the
nonzero relation presentation over `ℚ` and `ZMod 2`, and checks empty-family
and zero-dimensional zero-module boundaries. Its fixture
`FinitePresentationHookKernel.Examples.finitelyPresented_actual_cover_kernel_finiteDimensional`
(an example, not loaded by `import TDA.Persistence`) applies the finite-dimensional fiber theorem
to the actual constructed kernel using only the original module's finite-presentation hypothesis.

For a field `k` and `M : PModule k (Fin n → ℝ)` (no positivity of `n` is needed),
`GradedFree.finitelyPresented_rankProjective_iff_exists_hook_sum` gives the
following classification under only the original
`GradedFree.FinitelyPresented M` predicate: `M` is rank projective exactly
when it is isomorphic to a finite biproduct of hooks tagged by
`RankProjectiveHookTag (Fin n → ℝ)`. A finite tag records a strict birth/death
pair; an infinite tag records the birth of a principal upset. The `Fin m`
indexing retains repeated occurrences, including the zero module as the empty
sum. The forward proof splits the actual cover from
`finitelyPresented_exists_finiteHookRankExactCover`, descends the section
through the actual grid Kan unit and finite-biproduct comparisons, and applies
the finite-poset canonical-subfamily classification. `CoordinateGrid.lanMapPreimage`
constructs a grid map representing any morphism between Lan images;
`CoordinateGrid.lan_map_preimage` proves that this grid map reconstructs the
morphism, and `CoordinateGrid.lan_map_surjective` states that every such
morphism arises this way. Together with `CoordinateGrid.lan_map_injective`,
these declarations expose full faithfulness, so the grid-map preimage is
unique. No hook decomposition is assumed for `M`.
`GradedFree.rankProjectiveHookSum_multiplicity_unique_of_iso` proves that any
two naturally isomorphic finite sums of real-coordinate hook tags have equal
occurrence counts for every tag. It constructs a common coordinate grid from
both families' endpoints and the queried tag, transports each actual hook sum
through the Lan hook and biproduct comparisons, reflects the isomorphism with
`lanMapPreimage`, `lan_map_preimage`, and `lan_map_injective`, then applies the
finite-poset multiplicity theorem. The result includes repeated hooks,
finite-death and infinite-death hooks, tags absent from either family, and empty
families. It needs no finite-presentation or pointwise finite-dimensionality
hypothesis, no preselected grid, and no endpoint-membership premise.
`FinitePresentationRankProjectiveClassificationExamples` checks a nonzero
finite-death hook, an unbounded principal upset, two repeated hooks, the
zero/empty-sum case, and multiplicity invariance for a reordered mixed sum and
empty families. Together, these results give choice-independent hook
multiplicities for finite real-coordinate rank-projective decompositions.
`FiniteRankProjectiveResolution.finitelyPresented_exists_minimal_resolution_with_hook_sum_terms`
then constructs a minimal resolution for every finitely presented module on
`Fin n → ℝ`, with each zero-padded term represented by an actual
finite hook sum. The proof transports the occurrence-indexed terms of a finite
grid resolution through the genuine left Kan extension, its hook and
biproduct isomorphisms, and the reconstructed presentation of the original
module. `MinimalFiniteRankProjectiveResolution.hookBettiMultiset_eq` combines
zero-padded termwise uniqueness with hook-sum multiplicity uniqueness to show
that the multiset in each degree is independent of the selected resolution
and of the finite hook presentation. Given a concrete term presentation,
`hookBettiMultiset_eq_tagMultiset` identifies its occurrence multiset with the
choice-based value without exposing the internal choice. `evenHookBetti_eq`
and `oddHookBetti_eq`
extend each finite sum by the empty multisets beyond the chosen resolution
length, so they remain invariant when the compared resolutions have different
raw lengths. `signedHookBarcode_eq` records those two finite multisets
separately; repeated hooks retain their multiplicity and even and odd degrees
are not cancelled against one another. The principal-upset example confirms
that positive-degree terms vanish when the resolved module is already
projective. These hook-Betti and signed-barcode declarations take
`M : PModule.{u,0,u} k (Fin n → ℝ)` with the finite-presentation hypothesis
`GradedFree.FinitelyPresented.{u,0,0}` (index carriers in `Type 0`), as the
existence and `2*n-2` bound theorems do, and assume no positivity of `n`.
`GradedFree.finitelyPresented_lowerIndexUniverse` converts a finite
presentation with index carriers in `Type u` to this form, and
`GradedFree.finitelyPresented_liftIndexUniverse` is the converse.

For a field `k`, `n ≥ 1`, and two finite occurrence-indexed families of these
finite-death or principal-upset hooks over `Fin n → ℝ`,
`HookMatching.exists_matching` turns an actual `ε`-interleaving of their
biproducts into an occurrence matching at radius `(2n−1)ε`. Every matched pair
has an actual `((2n−1)ε)`-interleaving, and every unmatched hook on either side
has an actual interleaving with zero at that radius. Repeated isomorphic tags
remain separate occurrences, and the unbounded principal-upset supports are
included. The proof derives the Hall
inequality `card_le_neighbors` from the component maps: endpoint geometry and
composition of the hook coefficients make the selected finite matrix product
triangular with unit diagonal, after which finite Hall matching and the
two-sided injection construction give the matching. For `ε = 0`, the result
uses hook-sum multiplicity uniqueness to produce the matching directly.
This is the finite-family matching consequence of
[Botnan–Oppermann–Oudot–Scoccola, Theorem 4.1 and Proposition 4.3](https://arxiv.org/html/2208.00300v3).
It does not assert countable-family stability or the signed-barcode stability
of a full resolution.

For a field and any preorder, `FiniteRankExactResolution.rank_eq_alternating_sum` proves, for a
supplied finite family of rank-exact rows `0 → K_(i+1) → Q_i → K_i → 0` (`i : Fin m`) with
`K_0 ≅ M` and `K_m ≅ 0`, that `r_M(a,b) = ∑ i, (-1)^i r_(Q_i)(a,b)` in the integers for every
`a ≤ b`, where `r` is the rank of the structure map; when `m = 0` the endpoint isomorphisms
identify `M` with zero. `FiniteRankProjectiveResolution.rank_eq_alternating_sum` gives the same
formula for the projective-resolution package, stated for partial-order index types in universe
zero; the telescope does not use projectivity. The statement concerns a supplied family of rows:
by itself it asserts no existence, minimality, uniqueness or length bound, and no stability.
`FiniteRankProjectiveResolutionExamples` covers the zero-length boundary, a nonzero
principal-upset hook and a two-term contractible resolution whose ranks cancel. See
[the Euler formula for finite rank-exact resolutions](math/finite-rank-projective-resolution.md).

For real-coordinate modules, `FiniteRankProjectiveResolution.identity` constructs the
selected length-one resolution from rank projectivity and pointwise finite-dimensional
fibers. `appendZero` and `appendZeros` preserve the zero-padded terms and add exactly the
requested number to the stored length; `termAt` reads the recorded term below that length
and returns zero afterward. When `0 < R.length`, `R.tail hpos` resolves the selected next
kernel and has stored length `R.length - 1`; no tail is defined at length zero. `R.shift ε`
transports the selected kernels, terms, rows and endpoint data along the diagonal evaluation
shift. The selected isomorphism `R.termAt_shiftIso ε j` identifies each zero-padded term
of the shifted resolution with the shift of the corresponding original zero-padded term.
The base-only examples include a nonminimal two-row resolution of zero whose tail resolves
the nonzero principal-upset module, and a positive shift carrying its actual map from
grades `-1` to `0` to the original map from `0` to `1`. These operations live in
`TDA.Persistence.FiniteRankProjectiveResolution`, so ordinary finite-resolution clients do
not need a Schanuel import. Open the `TDA.Persistence` scope to select coordinatewise order.
Padding can increase the stored length while leaving every `termAt` value unchanged.

When `R.length = S.length`,
`FiniteRankProjectiveResolution.biprod R S hlen` resolves the selected categorical sum `M ⊞ N`
and keeps the common stored length. Each kernel and term uses the `Fin.cast` alignment specified by
`hlen`; the row maps are the selected `biprod.map` morphisms. The public
`FiniteRankProjectiveResolution.termAt_biprodIso R S hlen j` identifies the result's
zero-padded term with the biproduct of the two zero-padded terms, using the chosen zero-biproduct
isomorphism at and beyond the common boundary. The constructor requires equal stored lengths;
pad a shorter input with `appendZero` or `appendZeros` before applying it. Repeated inputs remain
separate summands, and stored length is not a minimality or intrinsic-degree claim. The examples
include both nonzero component structure maps, repeated summands, zero summands and empty
resolutions, and the explicit padding of unequal original lengths.

The signed-multiset results do not select a canonical hook decomposition or a
unique comparison isomorphism. Choice independence of the signed multisets is by itself not a
stability theorem. Signed-barcode stability and the `2n−2` degree bound on the nonzero terms of
minimal resolutions (a bound on the highest nonzero zero-padded term, not on the stored length;
[Theorem 5.18](https://arxiv.org/html/2208.00300v3)) are proved separately: see the
real-coordinate degree bound below and
[signed hook bottleneck stability](#signed-hook-bottleneck-stability). The rank-exact structure
axioms of [Theorem 2.7(1)](https://arxiv.org/html/2208.00300v3) are not packaged as an
`ExactCategory` instance.

For any natural number `n`, field `k`, and originally finitely presented module
`M : PModule k (Fin n → ℝ)`,
`FiniteRankProjectiveResolution.exists_finiteRankProjectiveResolution_of_finitelyPresented`
constructs an actual finite rank-projective resolution of `M`. This includes
`n = 0`, where `Fin 0 → ℝ` is a one-point poset and the result applies to
nonzero modules as well. The existing
`finitelyPresented_exists_finiteRankProjectiveResolution` name remains the
positive-dimensional specialization. The proof first uses the finite
presentation to reconstruct `M` as the actual left Kan extension of a
pointwise finite-dimensional module on a finite coordinate grid. On that finite
poset it chooses rank-exact hook-sum covers with the fewest summands for each
successive kernel. A nonzero same-hook component into the preceding kernel
would split off a summand and contradict that choice. Thus every nonzero
differential arrow lowers the weight from its source hook to its target hook;
equivalently, the weights strictly increase as one passes to covers of
successive kernels. The weight is built from the sizes of the hooks' endpoint
lower sets, with infinite hooks placed above finite hooks. It is bounded on the
finite poset, so the iteration ends with zero kernel. The existing Kan
preservation maps then transport all rows and projective terms back to `M`.
No pfd, grid, hook decomposition, or resolution is an extra input.

For a quotient `π : Q ⟶ K`, `IsRankProjectiveCover π` certifies that `Q` is
rank-projective, that the actual categorical-kernel row
`kernel.ι π` followed by `π` is rank exact, and that every endomorphism of `Q`
fixed by `π` is an isomorphism. `IsRankProjectiveCover.exists_iso_over_quotient`
uses both covers' rank-projective lifting properties against the opposite
actual kernel rows and both quotient-fixed endomorphism criteria to show that
any two certified covers of the same target are naturally isomorphic over
that target. It makes no finiteness or resolution assumption, and does not
claim uniqueness of the comparison isomorphism or of an entire resolution.
For a coefficient field and partially ordered index type `P : Type`,
`IsRankProjectiveCover.of_identity` certifies the identity map of a pointwise
finite-dimensional rank-projective module, using its actual categorical-kernel
row.
On a finite poset, the separate
`FiniteRankProjectiveResolution.exists_minimalFiniteRankProjectiveResolution_of_pfd_finitePoset`
theorem constructs a resolution whose every quotient row has this certificate.
The public `CoordinateGrid.lanMinimalFiniteRankProjectiveResolution` transfers
the certificates through the actual left Kan extension. It preserves the
projective middle terms and rank-exactness of the actual categorical-kernel
rows; for the endomorphism condition,
it lifts each quotient-fixed endomorphism to the grid by full faithfulness,
applies the grid cover certificate, and maps the resulting isomorphism through
Lan.

For any natural number `n`, field `k`, and
`M : PModule k (Fin n → ℝ)`, the original public
`GradedFree.FinitelyPresented M` hypothesis proves that an actual
`MinimalFiniteRankProjectiveResolution` of `M` exists:
`FiniteRankProjectiveResolution.exists_minimalFiniteRankProjectiveResolution_of_finitelyPresented`.
This includes the one-point index poset at `n = 0`, including nonzero modules.
The existing
`finitelyPresented_exists_minimalFiniteRankProjectiveResolution` name remains
the positive-dimensional specialization. The construction reconstructs `M` up
to isomorphism as the actual left Kan extension of a pointwise finite-dimensional
module on a finite coordinate grid, applies the finite-poset minimal theorem,
transfers every row through Lan, and transports the result across the
reconstruction isomorphism. Every quotient row in the returned resolution
carries the public projective-cover certificate.
This is the finite-grid Kan transfer of [Theorem 2.7(2) and Appendix A of
Botnan–Oppermann–Oudot–Scoccola](https://arxiv.org/html/2208.00300v3).
`FiniteRankProjectiveResolutionKanExamples` checks the finite-resolution and
minimal-resolution interfaces on nonzero principal-upset free modules in zero
and one real coordinates. At zero coordinates it also derives both existence
results from an empty-generator presentation of the zero module.

For a certified minimal resolution `R`, `R.termAt j` is its recorded term when
`j < R.resolution.length` and the zero module afterward. Degree-vanishing
statements about `termAt` therefore concern the highest nonzero degree and do
not bound the stored length.

For arbitrary `k`, `n ≥ 1`, and only the original
`GradedFree.FinitelyPresented.{u,0,0}` hypothesis on `M`,
`FiniteRankProjectiveResolution.finitelyPresented_exists_minimalFiniteRankProjectiveResolution_with_bound`
constructs a certified minimal resolution whose `termAt j` is zero whenever
`2*n-2 < j`. The companion
`finitelyPresented_minimalFiniteRankProjectiveResolution_termAt_isZero` proves
the same strict bound for every supplied certified minimal resolution. Its
proof reuses the finite-grid theorem
`FiniteRankProjectiveHomQuotientDimension.coordinateGrid_minimalResolution_termAt_isZero`,
the actual left Kan transfer, and
`MinimalFiniteRankProjectiveResolution.termAt_nonempty_iso`; it assumes no
grid, pfd condition on `M`, or bound on the input resolution. The all-degree
comparison `CoordinateGrid.lanMinimalFiniteRankProjectiveResolutionObj_termAtIso`
exposes the correspondence of the actual transferred terms and zero padding.
This is a highest-nonzero-degree result, not a bound on the raw stored
`resolution.length`. Examples cover nonzero originally presented modules in
dimensions one and two, repeated birth occurrences, the zero module, and
arbitrary supplied resolutions. The proof follows the upper-bound portion of
BOOS Theorem 5.18 and Proposition 5.17; this upper-bound result itself has no
lower-witness or equality conclusion. In two real coordinates, the explicit
`RankResolutionDegreeTwo.realModule` is the actual Kan extension of a
three-point L-shaped finite-grid module. Its original finite-presentation
predicate is derived from the finite grid, and
`RankResolutionDegreeTwo.realMinimalResolution_termAt_two_iso` identifies the
second term of its concrete transferred minimal resolution with the actual
hook `H((1,1),(2,2))`. Every certified minimal resolution of that real module
has nonzero degree two and zero terms above degree two. Separately,
`finite_hookHom_projectiveDimension_eq_two` computes ordinary projective
dimension two for the finite hook-generator Hom object; it is not the ordinary
functor-category projective dimension of the module. See
[the degree-two rank-resolution witness](math/rank-resolution-degree-two.md)
for the maps, rank-exactness argument and claim boundaries. This concrete
two-coordinate equality case does not assert lower bounds in every dimension.
The same independently defined module is realized as the actual degree-one
simplicial homology of a four-vertex tetrahedron boundary filtration.
`RankResolutionDegreeTwoSimplicial.finiteIso` proves the grid-restricted natural
isomorphism, while `realIso` globalizes it to every real coordinate grade through
the canonical finite-simplicial Kan comparison. The actual homology's original
finite-presentation predicate is `homology_finitelyPresented`; the separate
`RankResolutionDegreeTwoSimplicialExamples` module proves actual nonzero arm maps,
cap deaths, and between-grid and below-grid behavior. See the [simplicial
realization note](math/rank-resolution-simplicial-realization.md) for the face
grades and signed-chain quotient proof.
Uniformly translating every face grade by a signed real parameter gives the
actual module `RankResolutionDegreeTwoSimplicial.translatedHomology`. Its exact
coordinate interleaving distance is `ENNReal.ofReal (min |t-s| (1/2))`; the
actual magnitude and half-radius witnesses and the subcritical obstruction are
documented in the [translation-distance note](math/rank-resolution-simplicial-translation.md).
Independent signed delays on the two actual face-grade coordinates have exact
distance `ENNReal.ofReal (min (max |v 0-u 0| |v 1-u 1|) (1/2))`; the actual
reindexing, witnesses, coordinate obstruction, and ordinary-import consumers
are documented in the [coordinate translation note](math/rank-resolution-simplicial-coordinate-translation.md).
Here the translated object is the full PH₁ persistence module: its fibers are
degree-one homology groups of the sublevel complexes, and its structure maps
are induced by their inclusions. The distance compares these modules with
their maps, not isolated homology groups.
Strictly positive independent coordinate scaling of the same actual PH₁ module
has an exact distance-to-zero formula from its two arm lifetimes; its reindexing,
actual transition maps and ordinary-import consumers are in the
[simplicial scaling note](math/rank-resolution-simplicial-scaling.md).
After fixing such a positive scale, adding a uniform signed delay to every
actual face grade gives a translated full PH₁ persistence module: its fibers
are the H₁ groups of the sublevel complexes and its maps are induced by their
inclusions. `scaledTranslatedHomology` defines this family, whose modules are
compared together with their maps. Its exact pairwise distance, actual
witnesses, and signed-delay consumers are documented in the
[scaled translation note](math/rank-resolution-simplicial-scaled-translation.md).
The finite-hypothesis signed hook stability result is proved in
[signed hook bottleneck stability](#signed-hook-bottleneck-stability). The
ordinary one-dimensional barcode connection and its half-open boundary
conventions are proved in [One-dimensional signed hooks and ordinary
barcodes](#one-dimensional-signed-hooks-and-ordinary-barcodes). The concrete
two-coordinate signed triangle failure is proved below. Finite-presentation
closure for categorical colimits, exact extensions and pullbacks, and composite
kernels is described in the corresponding sections below.

For any field and any partially ordered index type in universe zero, two
`MinimalFiniteRankProjectiveResolution`s of the same module have isomorphic
terms in each degree after padding the shorter resolution by zero:
`MinimalFiniteRankProjectiveResolution.termAt_nonempty_iso` returns the
comparison as a `Nonempty` isomorphism, and `termAt_rank_eq` shows that every
structure-map rank in corresponding terms is independent of the chosen
resolution. The theorem uses only the cover certificates carried by the two
inputs; it neither assumes equal raw lengths nor chooses a canonical
comparison isomorphism. The simp lemma
`MinimalFiniteRankProjectiveResolution.termAt_eq_resolution_termAt` is available from
`TDA.Persistence.FiniteRankProjectiveResolutionUniqueness`. The example
`FiniteRankProjectiveResolutionUniquenessExamples.principalHook_positive_terms_are_zero`
uses a one-term resolution of a principal-upset projective to show that every
positive-degree term in any minimal resolution of that module is zero.

`MinimalFiniteRankProjectiveResolution.ofIso` transports a finite minimal rank-projective
resolution along an isomorphism of modules on the same universe-zero partial order, over the
same field. It uses the original quotient cover certificates. On real coordinate grades,
`MinimalFiniteRankProjectiveResolution.ofIso_termAt` gives equality of the zero-padded terms
at every natural-number degree.

`IsRankDeflation` means that a natural map is the quotient of an actual
rank-exact sequence. Its `rankExact_kernel` law supplies the categorical
kernel sequence; `IsRankDeflation.id` proves identity closure for pfd modules,
and `IsRankDeflation.comp` proves composition closure from two actual deflation
certificates without an extra pfd premise. `IsRankDeflation.pullback_snd`
proves closure under the actual categorical pullback along a map whose source
`T` is pfd. `PullbackFiber.mk` constructs compatible pairs; its projection laws
and `element_ext` characterize them by their two components. These
pullback-fiber constructions remain available over rings and preorders with
their broader universe-polymorphic scope.
In the field case, the pullback fibers are pfd when both source fibers are pfd.
Same-death lifts derive rank additivity without an exact-category assumption.
A principal upset surjecting onto its finite-death truncation shows that an
ordinary pointwise epimorphism need not be rank admissible. The deflation-side
closure laws do not establish the full exact structure; inflation-side pushout
closure is proved separately below.
`IsPointwiseShortExact.kernelIso` identifies a given exact sequence's left
term with its actual categorical kernel and preserves its inclusion.
`IsRankDeflation.splitKernelIso` derives a splitting when the quotient is
rank projective. For rank-exact sequences K→P→M and L→Q→N over a field,
with rank-projective P,Q, `RankSchanuel.interleavingOfSequences` constructs
an ε-interleaving between P⊕L[ε] and K[ε]⊕Q from an actual ε-interleaving
of M,N. The crossed-pullback maps, their projection laws and both
double-transition equations are public; the pullback construction itself
works over any ring. `kernelSumIso` gives the static specialization for
two deflations onto the same quotient. Consumers include redundant covers
with nonzero kernels, positive width, width zero, characteristic two, zero
modules and zero coordinate directions. This one-step result supplies the
first row in the finite-resolution comparison below. The real-coordinate
minimal-resolution degree bound is proved separately; the finite signed-hook
matching and squared bound are documented in
[signed hook bottleneck stability](#signed-hook-bottleneck-stability).

For a field `k`, finite coordinate dimension `n`, actual finite
rank-projective resolutions `R` of `M` and `S` of `N`, and an actual
`CoordinateInterleaving ε M N`,
`schanuelInterleavingOfResolutions R S ε i` constructs an
`ε`-interleaving between the following finite biproducts. Set
`L = max R.length S.length`, extend each resolution's term sequence by zero
after its last term, and shift its degree-`j` summand by `jε`. The first sum
uses `R` in even degrees and `S` in odd degrees; the second uses the opposite
choice. This is the rank-exact specialization of [Proposition 2.9 and
Appendix A](https://arxiv.org/html/2208.00300v3).

The theorem covers unequal lengths, including length zero, and includes both
interleaving maps and their two double-transition equations. It requires no
minimality, grid, or additional finiteness assumption on the given finite
resolutions. `RankSchanuelResolutionExamples` exercises the zero-length,
one-term, nonzero two-term-tail, unequal-length, and `ε = 0` cases. The result
retains the degree shifts; by itself it does not establish a shift-free signed
barcode inequality. That finite signed-hook result is documented in
[signed hook bottleneck stability](#signed-hook-bottleneck-stability). The
real-coordinate minimal-resolution degree bound is documented above; it does
not bound raw stored resolution lengths.

For any field `k`, `n ≥ 1`, and originally finitely presented modules
`M,N : PModule k (Fin n → ℝ)`, `RankSchanuelUnshifted` removes the shifts for
any supplied certified minimal resolutions `R,S`. From an actual
`ε`-interleaving of `M,N`, it constructs an interleaving of the unshifted
alternating biproducts at radius `(2*n-1)*ε`; the existence specialization
obtains the resolutions from the finite presentations. For these same
fixed-resolution objects it proves

```text
coordinateInterleavingDistance (unshiftedSchanuelLeftBiproduct R.resolution S.resolution)
  (unshiftedSchanuelRightBiproduct R.resolution S.resolution)
  ≤ ((2*n-1 : ℕ) : ℝ≥0∞) * coordinateInterleavingDistance M N.
```

The distance bound assumes neither finite distance nor an attained infimum.
The asymmetric finite-family comparison maps, their two equations, and their
component computation laws are in `CoordinateInterleavingDelay`. The explicit
parity-sum definitions and construction appear in
[unshifted Schanuel interleavings](math/unshifted-schanuel-stability.md).
This is the module-interleaving step only; the actual finite signed matching
and `(2*n-1)^2` bound are proved in
[signed hook bottleneck stability](#signed-hook-bottleneck-stability).

### Signed hook bottleneck stability

Let `k` be a field, `n ≥ 1`, and let `M,N : PModule k (Fin n → ℝ)` satisfy
the original `GradedFree.FinitelyPresented.{u,0,0}` hypotheses. For any
supplied certified minimal finite-rank-projective resolutions `R,S`, write
`C = R.signedHookBarcode M` and `D = S.signedHookBarcode N`. Their positive
and negative multisets remain separate. Put
`L = max R.resolution.length S.resolution.length`; the actual unshifted
Schanuel biproducts collect `R` in even degrees and `S` in odd degrees on one
side, with the choices exchanged on the other. Their finite hook-sum
presentations are constructed from the actual term presentations. The
occurrence-indexed biproduct construction
`FiniteHookSumPresentation.biproduct` proves that their tag multisets are
`C.positive + D.negative` and `D.positive + C.negative`, with every repeated
tag counted.

For any dimension `n` and finite occurrence-indexed family
`tag : Fin m → RealHookTag (n := n)`, `hookTagMultiset` retains every index,
including repeated tags. `hookTagMultiset_eq_ofFn` identifies it with the
`List.ofFn` enumeration, and `hookTagMultiset_eq_map_univ` identifies it with
the multiset map of `tag` over the value of `Finset.univ`; this maps indices
without deduplication. `hookTagMultiset_count` counts indices with each tag.
These enumeration and count statements include `m = 0` and `n = 0`.

`HasMultisetMatching ρ A B` means that exact finite enumerations of `A` and
`B` carry an existing `HookMatching.IsMatching`: each paired occurrence has
an actual coordinate interleaving, and every deleted occurrence on either
side has an actual interleaving with zero. The extended bottleneck
dissimilarity `hookMultisetBottleneckDistance A B` is the ENNReal infimum of
finite radii admitting such a matching. The signed dissimilarity is the
cross-sign comparison
`dHook(C.positive + D.negative, D.positive + C.negative)`, where
`dHook(A,B) := hookMultisetBottleneckDistance (k := k) A B` and
`dSigned(C,D) := signedHookBottleneckDissimilarity (k := k) C D` are shorthand
for the existing declarations.

For every actual `ε`-interleaving of `M,N`,
`finitelyPresented_exists_signedHookMultisetMatching` constructs an actual
matching of these cross-sign multisets at radius `(2*n-1)^2 * ε`. For any
fixed supplied `R,S`,
`finitelyPresented_signedHookBottleneckDistance_le` bounds their signed
dissimilarity by `((2*n-1 : ℕ) : ℝ≥0∞)^2` times the extended interleaving
distance:

```text
dSigned(C, D) ≤ ((2*n-1 : ℕ) : ℝ≥0∞)^2 * coordinateInterleavingDistance M N.
```

It assumes neither finite distance nor attainment. The module-level
barcode choice `finitelyPresentedSignedHookBarcode` comes from proved minimal
resolution existence and agrees with every supplied resolution by the
existing choice-independence theorem, giving
`finitelyPresented_moduleSignedHookBottleneckDistance_le` under the original
finite-presentation hypotheses alone. The result formalizes the finite-hook
matching argument of [BOOS Theorem 6.1 and §§2.7–2.9, with the finite part of
Proposition 4.3](https://arxiv.org/html/2208.00300v3); it does not claim the
source's countable extension or a metric instance. The ordinary one-dimensional
barcode connection is a separate result documented below; a concrete
two-coordinate signed triangle failure is proved in the next section. Examples apply
the capstone in dimensions one and two (coefficients one and nine), at zero interleaving
parameter, and to nonzero finite-presentation inputs; finite-death,
principal-upset, empty, and repeated cross-sign tags are also exercised. In
dimension one the capstone also compares two distinct principal upsets, born at
`0` and at `1`, through an explicit radius-one interleaving, giving signed
distance at most one.

### Finite simplicial input and grade perturbations

For `C : Simplicial.FiniteComplex m`, `Filtration.FiniteGraded C n` assigns
coordinatewise monotone grades in `Fin n → ℝ` to its nonempty faces.
`finiteSimplicialHomology k g q` is the actual inclusion-induced homology
module of its sublevels, for any field `k : Type u` and degree `q : ℕ`.
`finiteSimplicialHomology_finitelyPresented` derives the original
`GradedFree.FinitelyPresented.{u,0,0}` property from the finite input, using
finite-dimensional grid fibres and a natural grid Kan comparison.

For grades `g,h` on the same complex, a uniform coordinate error bound
`δ : ℝ≥0` constructs `finiteSimplicialHomology_interleaving` and bounds the
coordinate interleaving distance by `δ`. `FiniteGraded.supGradeError` is the
finite maximum of the face-coordinate errors, with empty maximum zero.
The same bounds hold for rank erosion; see
[weak-pair rank erosion](#weak-pair-rank-erosion).
For `n ≥ 1`, `finiteSimplicialSignedHookBarcode` uses the derived finite
presentation, and `finiteSimplicial_signedHookBottleneckDissimilarity_le`
bounds the canonical signed dissimilarity by `(2*n-1)^2 * δ`. The caller
supplies grades and their error bound, without a presentation or interleaving.
Repeated grades, empty input and arbitrary homology degrees are included;
the input, presentation and interleaving APIs also allow `n = 0`.
See [finite graded simplicial stability](math/finite-simplicial-stability.md)
for the proof and conventions.

### Minimum support in a fixed binary homology class

`TDA.Simplicial.Localization` works over `F = ZMod 2` on a finite complex
`C : FiniteComplex n`, with the scoped degreewise face enumeration `faceFintype`.
`EdgeOf C` is the edge type, `Chain1 C` the binary edge coordinates and `Cycle1 C`
the coordinate 1-cycles. For edge weights `w : EdgeOf C → ℕ`, `cost C w z` sums the
weights of the edges where `z` is nonzero. `attainable C w z k` states that some
`y : Cycle1 C` with `y - z` in the coordinate boundaries has `cost C w y.val ≤ k`; the
threshold `k` is closed. `attainable_iff_quotient` restates it by equality of the classes
under `(coordinateBoundaries C.toPre F 1).mkQ`, and `attainable_iff_filling` by some
`x : Face C.toPre 2 → F` with `cost C w (z.val + boundaryMatrix C.toPre F 1 *ᵥ x) ≤ k`.
`cost_zero` evaluates the zero chain, and for weights that are all positive
`cost_eq_zero_iff` says that only the zero chain has cost `0`; with the same hypothesis
`attainable_zero_iff_mem_boundaries` identifies threshold `0` with `z` being a boundary.
`cost_one` counts the support for unit weights. `attainable_self` and `attainable_mono`
give the reference cycle's own cost as a threshold and monotonicity in `k`. The fixtures
in `TDA.Simplicial.Localization.BasicExamples` use unit weights and the three-edge cycle
on `Fin 3`: with its filling triangle it attains `0` and `3` (`filled_zero`,
`filled_three`, `filled_mem_boundaries`); without it, it attains `3` but not `2` or `0`
(`unfilled_three`, `unfilled_not_two`, `unfilled_not_zero`,
`unfilled_not_mem_boundaries`). `empty_zero` is the zero reference on the empty complex
at threshold `0`.

### Unit-edge subdivision with an independent collar for each triangle

`TDA.Simplicial.Localization.Plan n` bundles a complex `base : FiniteComplex n` whose stored
faces have at most three vertices (`dim`), a weight `weight : EdgeOf base → ℕ` with
`positive : ∀ e, 0 < weight e`, and a collar depth `depth` with `depth_pos : 0 < depth`. The
sides of a triangle `t` with vertices `v₀ < v₁ < v₂` are `side L t 0 = {v₀, v₁}`,
`side L t 1 = {v₁, v₂}` and `side L t 2 = {v₀, v₂}` (`side_zero_val`, `side_one_val`,
`side_two_val`), and `perimeter L t` is the sum of their three weights.

`mesh L : FiniteComplex (vertices L)` replaces each old edge `e` by a path of `L.weight e` unit
segments and each old triangle `t` by its own collar: ring `0` is the perimeter, traversed
`v₀ → v₁ → v₂ → v₀`, followed by `L.depth` private rings of length `perimeter L t`, the cyclic
strip of `TDA.Simplicial.Patch.stripTri` between consecutive rings, and a cone from a private
centre over the last ring. `vertices_eq` gives
`vertices L = n + ∑ e, (L.weight e - 1) + ∑ t, (L.depth * perimeter L t + 1)`. The vertex maps
`oldVertex`, `pathVertex`, `perimVertex`, `ringVertex` and `centerVertex` number the old
labels first, then the path interiors edge by edge and the collar blocks triangle by triangle,
each in the colex order of the stored faces (`oldVertex_val`, `pathVertex_val`,
`ringVertex_succ_val`, `centerVertex_val`). A path starts at the smaller endpoint and ends at the
larger one (`pathVertex_zero`, `pathVertex_last`), ring `0` is the perimeter (`ringVertex_zero`),
and `pathVertex_eq_oldVertex` says that a path vertex is old only at these two ends.

`edgeEquiv L` bijects the labels `EdgeLabel L`, the path segments `Σ e, Fin (L.weight e)` and
the collar edges `CollarEdge L.depth (perimeter L t)` of each triangle, with `EdgeOf (mesh L)`;
`triEquiv L` bijects `TriLabel L`, the band and cap triangles `CollarTri`, with
`Face (mesh L).toPre 2`; `vertexEquiv L` bijects the tags of `Tag L` that are mesh vertices
(`Tag.Supported`) with `Face (mesh L).toPre 0`. Their
values are `edgeEquiv_inl`, `edgeEquiv_ring_val`, `edgeEquiv_radial_val`,
`edgeEquiv_diagonal_val`, `edgeEquiv_spoke_val`, `triEquiv_band_val` and `triEquiv_cap_val`.
`segment L e i` is the `i`-th segment of the path of `e` (`segment_val`,
`segment_injective`). `perimEquiv` lists the perimeter positions as side segments:
`perimEquiv_side_zero` and `perimEquiv_side_one` keep the order and `perimEquiv_side_two`
reverses it, and `segment_perimEquiv` joins each position to the next one;
`perimVertex_side_zero`, `perimVertex_side_one` and `perimVertex_side_two` give the
corresponding path vertices; `TDA.Simplicial.Patch.cycNext_val` gives
`(cycNext i).val = (i.val + 1) % m`. `perimVertex_injective` says that the vertices of each
perimeter are distinct, and `perimVertex_eq_perimVertex` that two perimeters meet only in shared
old vertices or interior vertices of a shared old edge. The private ring vertices
`ringVertex L t k.succ i` and the centres are separated from path vertices, perimeter vertices,
old vertices, every centre and the private ring vertices of other triangles, for arbitrary
triangles `t` and `t'`: `ringVertex_succ_ne` (rings of distinct triangles),
`centerVertex_injective`, `ringVertex_succ_ne_centerVertex`, `ringVertex_succ_ne_pathVertex`,
`centerVertex_ne_pathVertex`, `ringVertex_succ_ne_oldVertex`, `centerVertex_ne_oldVertex`,
`ringVertex_succ_ne_perimVertex` and `centerVertex_ne_perimVertex`; `oldVertex_injective`
separates the old vertices. The remaining lemmas on the tagged vertex type `Tag L`
(`pathTag_*`, `perimTag_*`, `ringTag_*`, `edgeTags_*`, `tagFaces_*`) serve these proofs; the
vertex maps with their value and separation lemmas are the interface.

`card_vertexFaces`, `card_edges` and `card_triangles` count the vertices, the
`∑ e, L.weight e + ∑ t, (3 * L.depth + 1) * perimeter L t` edges and the
`∑ t, (2 * L.depth + 1) * perimeter L t` triangles. `mesh_card_le` bounds every face by three
vertices, `mesh_faces_eq_empty_iff` says the mesh is empty exactly when the base is,
`singleton_oldVertex_mem_iff` keeps the old vertices, and `exists_edge_of_oldVertex_mem` puts an
old vertex on a mesh edge only when it lies on an old edge. `exists_not_oldVertex_of_triangle`
gives every mesh triangle a vertex that is not old, so no old triangle is a face, and
`pair_oldVertex_mem_iff` says that two distinct old vertices span a mesh edge exactly when they
span an old edge of weight one.

The fixtures in `TDA.Simplicial.Localization.SubdivisionExamples` cover one triangle with
weights `1, 1, 2` at depth `1` (`heavy_perimeter`, `heavy_vertices`, `heavy_vertexFaces`,
`heavy_edges`, `heavy_triangles`: perimeter `4`, `9` vertices, `20` edges, `12` triangles;
`heavy_old_faces`: the old triangle and the heavy edge are not faces, the unit edge is);
the triangles `{0, 1, 2}` and `{0, 2, 3}` sharing the weight-two edge `{0, 2}`, traversed in
opposite directions (`t012_side_two`, `t023_side_zero`, `kite_perimeter`, `kite_perimEquiv`,
`kite_reversed`, `kite_segments`; `kite_collars_disjoint` separates the private vertices of
each collar from the other collar and the other perimeter); a standalone weight-two edge
(`edgePlan_counts`: `3` vertices, `2` edges, no triangle); the empty complexes on `Fin 0` and
`Fin 1` (`emptyPlan_zero`, `emptyPlan_one`); an isolated vertex (`isolated_stays`); and one
unit triangle at depth `2` (`deep_perimeter`, `deep_vertexFaces`, `deep_edges`,
`deep_triangles`: `10` vertices, `24` edges, `15` triangles), where each edge of the
intermediate ring lies in a triangle of both adjacent bands (`deep_intermediate`).

### Finite graph complexes and edge-weight filtrations

For a finite simple graph `G` on a linearly ordered vertex type,
`TDA.Simplicial.Graph.complex G` is its one-dimensional simplicial complex.
Under `[DecidableEq V]`,
`TDA.Simplicial.Graph.complex_eq_mathlib_ofSimpleGraph` identifies it with
Mathlib's abstract graph complex. `TDA.Simplicial.Graph.edge_pair_mem` constructs
the face of any adjacent vertex pair.
`TDA.Simplicial.Graph.homologyComponentEquiv` identifies its degree-zero
homology over a field with the free module on `G.ConnectedComponent`;
`TDA.Simplicial.Graph.homologyComponentEquiv_vertex` sends the class of a vertex
to the basis vector of its connected component.
`TDA.Simplicial.Graph.finrank_homology_eq_card_connectedComponent` gives the
component count as its dimension.
`TDA.Simplicial.Graph.finrank_homology_eq_natCard_connectedComponent` gives the same
dimension as `Nat.card G.ConnectedComponent`. For an inclusion `G ≤ H`,
`TDA.Simplicial.Graph.finrank_homologyIncl_range_eq_card_connectedComponent`
gives the rank of the induced H₀ map.
`TDA.Simplicial.Graph.edgeEnds_pair` gives an edge face as the unordered pair
of its ordered endpoints.

For nonnegative edge weights, `TDA.Filtration.edgeSetWeightFilter G w hw`
assigns grade zero to every vertex and weight `w e` to each edge. The edge
restriction lemmas `TDA.Filtration.edgeSetWeightFilter_vertex` and
`TDA.Filtration.edgeSetWeightFilter_edge` recover these values.
`TDA.Filtration.edgeFace` constructs the face of an adjacency, and
`TDA.Filtration.edgeOfFace` maps an edge face back to the graph's edge set.
`TDA.Filtration.thresholdGraph_adj_iff_edgeSetWeight` relates graph adjacency
at a threshold to the edge weight, while
`TDA.Filtration.thresholdGraph_complex_eq_sublevel` identifies each
nonnegative filtration sublevel with the graph of edges at or below that
threshold. `TDA.Filtration.graphFilter` also accepts weights directly on edge
faces.

`TDA.Simplicial.Graph.acceptedGraph G A` is the graph generated by a finite
edge set `A`, without requiring a finite vertex type. `acceptedGraph_adj_iff`
characterizes its adjacency, `acceptedGraph_le` gives its inclusion in `G`, and
`acceptedGraph_card_edgeSet` gives its edge count. `kruskalAccepted G w` scans
all graph edges in nondecreasing weight order, accepting an edge when its
endpoints are not already connected;
equal weights are ordered by edge position in the chosen finite enumeration.
`kruskalGraph G w` is the resulting forest. Its acyclicity and reachability
preservation hold for every finite input graph; in particular, it is connected
exactly when `G` is connected. `weightThresholdGraph G w t` keeps exactly the
edges of weight at most `t`, also without requiring a finite vertex type, and
`weightThresholdGraph_mono` states that it is monotone in `t`. The
accepted edges at or below `t` together with the threshold graph's connected
components count to the number of vertices, including tied weights as one
threshold batch. `weightThresholdGraph_eq_thresholdGraph` identifies
`weightThresholdGraph` with the graph threshold from the induced edge-face
weights. For nonnegative weights and `0 ≤ t`, `weightThresholdGraph_complex_eq_sublevel`
identifies the complex of `weightThresholdGraph G w t` with the sublevel at `t` of
`edgeSetWeightFilter G w hw`. For a finite ordered vertex type, field coefficients and
`0 ≤ t ≤ s`, `edgeSetWeightFilter_sublevelH0Rank_eq_card` gives the rank of the degree-zero
sublevel homology map from `t` to `s` as the component count at `s`. The finite forest identity
`SimpleGraph.IsAcyclic.card_edgeSet_add_card_connectedComponent` gives the
edge and connected-component count for any acyclic graph on a finite vertex
type. The API also includes `TDA.Simplicial.Graph.acceptedGraph_adj_iff`,
`TDA.Simplicial.Graph.acceptedGraph_mono`,
`TDA.Simplicial.Graph.acceptedGraph_le`,
`TDA.Simplicial.Graph.acceptedGraph_edgeSet`,
`TDA.Simplicial.Graph.acceptedGraph_card_edgeSet`,
`TDA.Simplicial.Graph.weightThresholdGraph_adj_iff`,
`TDA.Simplicial.Graph.weightThresholdGraph_mono`,
`TDA.Simplicial.Graph.weightThresholdGraph_eq_acceptedGraph_filter`,
`TDA.Simplicial.Graph.kruskalGraph_isAcyclic`,
`TDA.Simplicial.Graph.kruskalGraph_reachable_iff`,
`TDA.Simplicial.Graph.kruskalGraph_connected`,
`TDA.Simplicial.Graph.kruskalAccepted_filter_card_add_threshold_component_card`,
`TDA.Simplicial.Graph.weightThresholdGraph_eq_thresholdGraph`,
`TDA.Simplicial.Graph.weightThresholdGraph_complex_eq_sublevel`,
`TDA.Simplicial.Graph.thresholdSublevelH0Rank_eq_card`, and
`TDA.Simplicial.Graph.edgeSetWeightFilter_sublevelH0Rank_eq_card`.

For a finite connected graph with nonnegative edge weights,
`kruskalThreshold_component_count` expresses each threshold component count as
one plus the number of accepted edges above that threshold.
`kruskalThreshold_component_count_drop_at_weight` specializes this identity to
the number of accepted edges at a weight when no edge weight lies between the
two thresholds. `kruskalAccepted_filter_card_add_threshold_component_card`
states that the number of accepted edges at most the threshold plus the
threshold component count equals the vertex count. Every accepted edge in a
tied batch is included; rejected edges that close cycles are excluded.
`connectedComponentNatCardEqOne` gives the component count of a
connected graph, and `kruskalAccepted_card` gives the number of edges in the
spanning tree. For an ordered finite vertex type and a field,
`kruskalH0Barcode` defines the predicted diagram, and
`dgm_edgeSetWeightFilter_eq_kruskalH0Barcode` identifies it with the ordinary
H₀ diagram: one essential class born at zero and one diagram point `(0, w e)`
for each positive-weight accepted edge, retaining multiplicity. This point
represents the half-open interval `[0, w e)`. Edges of weight zero contribute
no finite bars, and the essential class represents `[0, ∞)` and is excluded
from the finite persistence sum; `zeroWeight_edges_produce_no_finite_bar`
verifies the zero-weight behavior. `kruskalH0Barcode_finitePart` identifies the
finite-point multiset with the positive accepted-edge weights, retaining
multiplicity. For the barcode and lifetime theorems, install a face enumeration
for the graph `G` in the calling scope.

```lean
letI : Fintype (TotalFace (complex G)) := Fintype.ofFinite _
```

Use the same instance to build the diagram and apply the theorem.
`totalPersistence_one_eq_kruskalAccepted_weight` sums the finite bar lengths
as the accepted edge-weight sum. `spanningTreeWeight` defines the weight of a
spanning tree. For `T ≤ G`, `spanningTreeWeight_eq_edgeFinset_sum` expresses
this weight as the sum of inherited weights over the attached finite edge set
of `T`, using the caller's `[Fintype T.edgeSet]` instance.
`kruskalGraph_weight_eq_accepted_sum` computes the Kruskal tree weight from its
accepted edges. `kruskalGraph_le` states that the Kruskal graph is a subgraph
of its input. `kruskalGraph_weight_le` proves its weight is
no greater than that of any spanning tree. The spanning-tree hypothesis implies
that the input graph is connected, so callers need no separate connectivity
proof. `kruskalGraph_isMinimumSpanningTree` packages this minimality. The theorem
`totalPersistence_one_eq_mst_weight` identifies the finite H₀ lifetime sum
with the minimum spanning tree weight; `totalPersistence_one_le_spanningTreeWeight`
also bounds it by the weight of every spanning tree, again without a separate
connectivity proof. The triangle and all-zero
fixtures are in `TDA.Simplicial.Graph.Examples.Triangle` and
`TDA.Simplicial.Graph.Examples.ZeroWeight`. The triangle checks its edge weights
with `triangle_edge_weights` and `triangleWeight_nonneg`, then proves the
positive deaths and total `triangle_1_1_2`. See
[finite H₀ lifetimes and spanning-tree weight](math/finite-h0-mst.md).

For a fixed set of `k ≥ 1` vertex labels, there are `k ^ (k - 2)` simple trees.
In `TDA.Simplicial.Graph`, `cayleyTree_count` counts the subtype of trees on `Fin k`,
and `cayleyTree_count_finset` gives the same count for graphs on the elements of any
`k`-element finset `S`. For `k = m + 2`, `cayleyPruferEquiv m` identifies these trees on
`Fin (m + 2)` with words `Fin m → Fin (m + 2)`. Its `symm` assigns a tree to each word,
and the two round-trip laws recover the original tree or word. The singleton has one tree.
`completeGraphEdgeSetEquiv S` sends each subset of the complete graph’s edges to its
spanning graph on `S` by `acceptedGraph` (`completeGraphEdgeSetEquiv_apply`).
An edge belongs to the inverse image of a graph precisely when its value belongs to the graph’s
edge set (`mem_completeGraphEdgeSetEquiv_symm`). Hence `cayleyTree_completeGraphEdgeSet_count`
counts the subsets that give a tree. The specializations `cayleyTree_count_one`,
`cayleyTree_count_two`, `cayleyTree_count_three` and `cayleyTree_count_four`
give counts of 1, 1, 3 and 16, respectively.

For a finite simple graph `G` on a nonempty vertex type, let `m` be its number of edges.
For each edge subset `A`, let `κ(A)` count the connected components of `acceptedGraph G A`,
including isolated vertices. In `TDA.Simplicial.Graph`, `componentCountContribution G A` is
$κ(A)-1$ in $ℚ$. The polynomial `componentCountPolynomial G` sums
$(κ(A)-1)X^{|A|}(1-X)^{m-|A|}$ over these subsets in $ℚ[X]$. Its real evaluation formula is
`componentCountPolynomial_eval`. With a caller-supplied `Fintype G.edgeSet`,
`componentCountPolynomial_eval_of_fintype` uses that instance in the sum over
`Finset.univ.powerset`. By `integral_pow_mul_one_sub_pow`, each subset of size $j$
has integrated weight $1/((m+1)\binom{m}{j})$. The theorem
`componentCountPolynomial_integral_eq_oracle` equates the real integral over $[0,1]$
to the real cast of the rational weighted sum `componentCountOracle G`.

`componentCountLayerTotal G j` sums $κ(A)-1$ over all $j$-edge subsets, and
`componentCountLayerMean G j` divides the total by their count $\binom{m}{j}$,
given by `Finset.card_powersetCard`.
`componentCountOracle_eq_sum_layerMeans` gives the oracle as the average of the
$m+1$ layer means. For an edgeless graph,
`componentCountOracle_of_card_edgeSet_eq_zero` gives $|V|-1$. In `TDA.Simplicial.Graph.Examples`,
`componentCountOracle_completeGraph_fin_one`, `componentCountOracle_completeGraph_fin_two`
and `componentCountOracle_completeGraph_fin_three` evaluate the complete-graph oracles
to $0$, $1/2$ and $3/4$, respectively.

For a finite index type `E`, `uniformWeightMeasure E` is the product over `E` of Lebesgue
measure restricted to $[0,1]$, a measure on `E → ℝ`: the law of independent uniform $[0,1]$
weights. It is a probability measure for every finite `E`, the empty type included
(`uniformWeightMeasure_isProbabilityMeasure`). `uniformWeightMeasure_pi` gives the mass of a box
as the product of the Lebesgue measures of its sides intersected with $[0,1]$,
`uniformWeightMeasure_cube` gives the cube $[0,1]^E$ mass one, and
`ae_uniformWeightMeasure_mem_Icc` states that almost every weight function has all its values
in $[0,1]$. `thresholdEdgePattern ω p` is the finite set of indices `e` with $ω(e) ≤ p$
(`mem_thresholdEdgePattern`). The event that this pattern equals a given `A` is measurable
jointly in $(ω,p)$ by `measurableSet_thresholdEdgePattern_prod` and at a fixed $p$ by
`measurableSet_thresholdEdgePattern`. For $p ∈ [0,1]$, endpoints included, its intersection
with the cube is the rectangle with sides $[0,p]$ on `A` and $(p,1]$ off `A`
(`thresholdEdgePattern_eq_inter_cube`), and its probability is $p^{|A|}(1-p)^{|E|-|A|}$:
`uniformWeightMeasure_thresholdEdgePattern` states this in the extended nonnegative reals and
`uniformWeightMeasure_real_thresholdEdgePattern` in the reals.

For a finite simple graph `G` with real edge weights `w`, `thresholdComponentExcess G w p` is
the number of connected components of `weightThresholdGraph G w p` (all vertices, edges of
weight $≤ p$) minus one, as a real number. It is at most $|V|-1$ by
`thresholdComponentExcess_le` and, when the vertex type is nonempty, nonnegative by
`thresholdComponentExcess_nonneg`.
`intervalIntegral_zero_one_ite_lt` integrates the strict indicator $1_{p<a}$ over $p ∈ [0,1]$
to $a$ for every $a ∈ [0,1]$. For a connected `G` whose weights all lie in $[0,1]$,
`intervalIntegral_thresholdComponentExcess_eq_mst_weight` equates the integral of the excess
over $p ∈ [0,1]$ with `spanningTreeWeight G w (kruskalGraph G w)`; tied weights are allowed.
`weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern` identifies the threshold graph
with `acceptedGraph G (thresholdEdgePattern w p)`, and
`thresholdComponentExcess_eq_componentCountContribution` identifies the excess with the real
cast of `componentCountContribution G (thresholdEdgePattern w p)`. The excess is jointly
measurable in $(w,p)$ (`measurable_thresholdComponentExcess`) and integrable for the product of
`uniformWeightMeasure G.edgeSet` with Lebesgue measure restricted to `Set.Ioc 0 1`
(`integrable_thresholdComponentExcess`). For a finite, nonempty vertex type
and a `Fintype G.edgeSet` instance, `intervalIntegrable_integral_thresholdComponentExcess`
gives Lebesgue interval integrability of the expected excess from $a$ to $b$ whenever
$0 ≤ a ≤ b ≤ 1$, under the same edge-weight law. For $p ∈ [0,1]$,
`integral_thresholdComponentExcess_eq_eval_componentCountPolynomial` gives its expectation
under `uniformWeightMeasure G.edgeSet` as the real evaluation of `componentCountPolynomial G`
at $p$.

Let `G` be a finite connected graph with a `Fintype G.edgeSet` instance and edge weights
with law `uniformWeightMeasure G.edgeSet`.
`integral_mst_weight_eq_integral_thresholdComponentExcess` writes the expectation of
`spanningTreeWeight G ω (kruskalGraph G ω)` as the integral over $p ∈ [0,1]$ of the expected
threshold component excess, and `integral_mst_weight_eq_componentCountOracle` equates it with
`(componentCountOracle G : ℝ)`; `integrable_mst_weight` gives integrability.
`clampUnitWeight ω` clamps each coordinate to $[0,1]$ (`clampUnitWeight_nonneg`,
`clampUnitWeight_le_one`, `clampUnitWeight_eq_self`), and `ae_clampUnitWeight_eq_self` states
that it equals `ω` almost surely. With the vertex type linearly ordered, all vertices born
at zero and coefficients in a field in the vertex type's universe,
`integral_totalPersistence_one_eq_componentCountOracle` equates the expectation of the sum of
finite H₀ lifetimes of `edgeSetWeightFilter G (clampUnitWeight ω)` with
`(componentCountOracle G : ℝ)`, and `integrable_totalPersistence_one` gives integrability.
The two oracle equalities derive vertex nonemptiness from connectivity. The expected
H₀ lifetime results use the caller's `Fintype G.edgeSet` instance and face enumeration.
Set `letI : Fintype (TotalFace (complex G)) := Fintype.ofFinite _` in the calling scope and
use the same face instance in the diagram and theorem application. In
`TDA.Simplicial.Graph.Examples`, `integral_mst_weight_completeGraph_fin_one`,
`integral_mst_weight_completeGraph_fin_two` and `integral_mst_weight_completeGraph_fin_three`
give expected minimum spanning tree weights $0$, $1/2$ and $3/4$ on the complete graphs with
one, two and three vertices, and `integral_totalPersistence_one_completeGraph_fin_one`,
`integral_totalPersistence_one_completeGraph_fin_two` and
`integral_totalPersistence_one_completeGraph_fin_three` give the same values for the expected
sums of finite H₀ lifetimes.

For a finite index type `E` and the law `uniformWeightMeasure E`,
`measurableSet_thresholdEdgePattern_mem` states that every set of patterns gives a measurable
event `{ω | thresholdEdgePattern ω p ∈ s}`, for every real $p$. For disjoint finsets $F_1$,
$F_0$ and $p ∈ [0,1]$, `uniformWeightMeasure_real_thresholdEdgePattern_cylinder` gives
probability $p^{|F_1|}(1-p)^{|F_0|}$ to the event that every coordinate of $F_1$ is $≤ p$ and
every coordinate of $F_0$ is $> p$; the other coordinates are unrestricted. For every real
$p$, every real function of the `≤`-threshold pattern `thresholdEdgePattern ω p` is integrable
(`integrable_comp_thresholdEdgePattern`); for $p ∈ [0,1]$ its expectation is the sum over
patterns $A$ of its value times $p^{|A|}(1-p)^{|E|-|A|}$
(`integral_comp_thresholdEdgePattern`). For every real $p$,
`integral_card_filter_thresholdEdgePattern` writes the expected number of indices of a finite
family whose pattern predicate holds as the sum of the probabilities of those predicates.

For a simple graph `H`, `componentCountOfSize H k` is the number of connected components with
exactly $k$ vertices and `treeComponentCountOfSize H k` the number of those whose induced graph
is a tree; `treeComponentCountOfSize_le_componentCountOfSize` compares them on a finite vertex
type. With $n$ vertices, `componentCountOfSize_zero` and `componentCountOfSize_eq_zero_of_lt`
give zero for $k = 0$ and $k > n$, `card_connectedComponent_eq_sum_componentCountOfSize` writes
the number of connected components as $\sum_{k=1}^{n}$ `componentCountOfSize H k`, and
`sum_mul_componentCountOfSize` gives $\sum_{k=1}^{n} k \cdot{}$ `componentCountOfSize H k`
$= n$. `exists_connectedComponent_supp_eq_iff` characterizes the vertex sets of connected
components as the sets $S$ for which `H.induce S` is connected and no edge of `H` leaves $S$;
`exists_connectedComponent_supp_eq_and_isTree_iff` is the statement for components whose
induced graph is a tree. `ncard_connectedComponent_supp_eq_card_filter` counts the components
with exactly $k$ vertices whose vertex set satisfies a predicate as a filtered family of
$k$-element vertex finsets, with specializations `componentCountOfSize_eq_card_filter` and
`treeComponentCountOfSize_eq_card_filter`.

`treeComponentAbsentEdgeCount n k` is $b = k(n-k) + (\binom{k}{2} - (k-1))$ in natural
numbers; `pred_le_choose_two` shows that the inner subtraction is exact, and
`treeComponentAbsentEdgeCount_one` and `treeComponentAbsentEdgeCount_self` give $n-1$ at
$k = 1$ and $\binom{n}{2} - (n-1)$ at $k = n$. `expectedTreeComponentCount n k p` is
$T_{n,k}(p) = \binom{n}{k} k^{k-2} p^{k-1} (1-p)^{b}$ with natural-number exponents, so its
tree factor is $1$ at $k = 1$. The expectation interpretation applies for $k ≥ 1$ and
$p ∈ [0,1]$. At $k = 0$ the polynomial is $1$ and the count is $0$.
`integratedTreeComponentCount n k` is
$I_{n,k} = \binom{n}{k} k^{k-2} (k-1)!\, b!/(b+k)!$. `expectedTreeComponentCount_one`,
`expectedTreeComponentCount_self` and `expectedTreeComponentCount_one_one` evaluate $T_{n,k}$
at $k = 1$, at $k = n$ and at $n = k = 1$, for every real $p$;
`expectedTreeComponentCount_eq_zero_of_lt` gives zero for $n < k$,
`expectedTreeComponentCount_nonneg` nonnegativity for $p ∈ [0,1]$ and
`continuous_expectedTreeComponentCount` continuity in $p$. For all natural numbers $n$ and
$k$, `intervalIntegral_expectedTreeComponentCount` gives
$\int_0^1 T_{n,k}(p)\,dp = I_{n,k}$ from `integral_pow_mul_one_sub_pow`.
`integratedTreeComponentCount_one` gives $I_{n,1} = 1$ for $n ≥ 1$,
`integratedTreeComponentCount_self` evaluates $I_{n,n}$,
`integratedTreeComponentCount_eq_zero_of_lt` gives zero for $n < k$ and
`integratedTreeComponentCount_nonneg` nonnegativity. For each fixed $k ≥ 1$,
`tendsto_integratedTreeComponentCount` proves $I_{n,k} → 1/k^3$ as $n → ∞$. The values
`integratedTreeComponentCount_one_one`, `integratedTreeComponentCount_two_one`,
`integratedTreeComponentCount_two_two`, `integratedTreeComponentCount_three_one`,
`integratedTreeComponentCount_three_two` and `integratedTreeComponentCount_three_three` are
$1$; $1$, $1/2$; $1$, $1/4$, $1/4$.

For a finset `S` of vertices of a type `V`, `completeGraphEdgeEmbedding S` includes the edges of
the complete graph on the vertices of `S` into those of the complete graph on `V`
(`completeGraphEdgeEmbedding_val`), and `restrictEdgePattern S A` is the part of an edge set
`A` with both endpoints in `S` (`mem_restrictEdgePattern`, `restrictEdgePattern_eq_iff`).
`induce_acceptedGraph_top` identifies the graph induced on `S` by `acceptedGraph ⊤ A` with
`acceptedGraph ⊤ (restrictEdgePattern S A)`. `completeGraphCrossEdges S` is the finset of edges
with exactly one endpoint in `S` (`mem_completeGraphCrossEdges`); for finite `V` it has
$|S|(|V|-|S|)$ elements (`card_completeGraphCrossEdges`), it is disjoint from every image of
`completeGraphEdgeEmbedding S` (`disjoint_map_completeGraphEdgeEmbedding_crossEdges`), and
`disjoint_completeGraphCrossEdges_iff` states that it is disjoint from `A` exactly when no edge
of `acceptedGraph ⊤ A` leaves `S`. `natCard_edgeSet_top` counts the $\binom{|W|}{2}$ edges of
the complete graph on any finite type `W`; `natCard_edgeSet_top_coe` is its specialization
$\binom{|S|}{2}$ to the vertices of `S`, and `card_of_isTree_acceptedGraph_top` gives
$|B| + 1 = |S|$ for an edge set `B` whose spanning subgraph is a tree.

Let the edges of the complete graph on a finite vertex type `V` with $n$ vertices have the law
`uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet`, with the caller's `Fintype` instance on
that edge subtype, let `weightThresholdGraph ⊤ ω p` keep all vertices and the edges of weight
$≤ p$, and let $p ∈ [0,1]$, endpoints included.
`uniformWeightMeasure_real_restrictEdgePattern_eq`
gives probability $p^{|B|}(1-p)^{\binom{|S|}{2}-|B|+|S|(n-|S|)}$ to the event that the edges of
weight $≤ p$ with both endpoints in `S` are exactly those of `B` and no edge of weight $≤ p$
has exactly one endpoint in `S`. For $|S| = k ≥ 1$,
`uniformWeightMeasure_real_isTree_induce_weightThresholdGraph_top` gives probability
$k^{k-2} p^{k-1} (1-p)^{b}$, $b$ = `treeComponentAbsentEdgeCount n k`, to the event that
`weightThresholdGraph ⊤ ω p` induces a tree on `S` and has no edge leaving `S`, and
`uniformWeightMeasure_real_exists_treeComponent_supp_eq` states the same probability for the
event that `S` is the vertex set of a connected component whose induced graph is a tree. For
$k ≥ 1$, `integral_treeComponentCountOfSize_weightThresholdGraph_top` identifies the expectation
of `treeComponentCountOfSize (weightThresholdGraph ⊤ ω p) k` with
`expectedTreeComponentCount n k p`. In `TDA.Simplicial.Graph.Examples`,
`integral_treeComponentCountOfSize_one_completeGraph_fin_one`,
`integral_treeComponentCountOfSize_two_completeGraph_fin_two`,
`integral_treeComponentCountOfSize_one_completeGraph_fin_two` and
`integral_treeComponentCountOfSize_three_completeGraph_fin_three` evaluate it, on the complete
graphs on one, two, two and three vertices and for $k = 1, 2, 1, 3$, to $1$, $p$, $2(1-p)$
and $3p^2(1-p)$.

For a simple graph `H`, `nonTreeComponentCountOfSize H k` is the number of connected components
with exactly $k$ vertices whose induced graph is not a tree. On a finite vertex type,
`componentCountOfSize_eq_treeComponentCountOfSize_add` writes `componentCountOfSize H k` as the
sum of the tree and non-tree counts, and `nonTreeComponentCountOfSize_eq_card_filter` counts
the non-tree components through $k$-element vertex finsets. On a finite vertex type with $n$
vertices and for every natural number $K$, `card_connectedComponent_eq_sum_Icc_add_sum_Ioc`
splits the number of connected components into the components with at most $K$ vertices and
those with more than $K$ vertices; `succ_mul_sum_Ioc_componentCountOfSize_le` states that
$K+1$ times the number of components with more than $K$ vertices is at most $n$, and
`sum_Ioc_componentCountOfSize_le_div` is its real form, at most $n/(K+1)$;
`sum_componentCountOfSize_of_card_lt_two_mul_le_one` states that at most one component has
more than $n/2$ vertices; and `card_connectedComponent_le_one_add_sum` bounds the number of
components by one plus the number of components with at most $n/2$ vertices.

Let the edges of the complete graph on a finite vertex type `V` with $n$ vertices have the law
`uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet`, with the caller's `Fintype` instance on
that edge subtype, let `weightThresholdGraph ⊤ ω p` keep all vertices and the edges of weight
$≤ p$, and let $p ∈ [0,1]$, endpoints included. For a set `S` of $k ≥ 1$ vertices,
`uniformWeightMeasure_real_connected_induce_weightThresholdGraph_top_le` bounds by
$k^{k-2} p^{k-1} (1-p)^{k(n-k)}$ the probability that the threshold graph induces a connected
graph on `S` and has no edge leaving `S`. For a set `S` of $k$ vertices,
`uniformWeightMeasure_real_connected_not_isTree_induce_weightThresholdGraph_top_le` bounds by
$\binom{\binom{k}{2}}{k} p^k$ the probability that it induces on `S` a connected graph that is
not a tree; `val_mem_edgeSet_acceptedGraph_top_iff` is the edge-membership lemma for
`acceptedGraph ⊤ B` on the vertices of `S` used there. Hence
`integral_componentCountOfSize_weightThresholdGraph_top_le` bounds the expected number of
connected components with exactly $k ≥ 1$ vertices by
$\binom{n}{k} k^{k-2} p^{k-1} (1-p)^{k(n-k)}$, and
`integral_nonTreeComponentCountOfSize_weightThresholdGraph_top_le` bounds the expected number
of components with exactly $k$ vertices whose induced graph is not a tree by
$\binom{n}{k}\binom{\binom{k}{2}}{k} p^k$, for every $k$. Write $h(p)$ for the expected
threshold component excess `∫ ω, thresholdComponentExcess ⊤ ω p`, the expected number of
connected components minus one, and $T_{n,k}(p)$ for `expectedTreeComponentCount n k p`.
`abs_integral_thresholdComponentExcess_top_sub_sum_le` gives
$|h(p) - \sum_{k=1}^{K} T_{n,k}(p)| ≤ 1 + n/(K+1) + \sum_{k=1}^{K}
\binom{n}{k}\binom{\binom{k}{2}}{k} p^k$ for every natural number $K$; its two sides are
`neg_one_le_integral_thresholdComponentExcess_top_sub_sum`
($h(p) - \sum_{k=1}^{K} T_{n,k}(p) ≥ -1$) and
`integral_thresholdComponentExcess_top_sub_sum_le` (at most $n/(K+1) + \sum_{k=1}^{K}
\binom{n}{k}\binom{\binom{k}{2}}{k} p^k - 1$), and
`abs_integral_thresholdComponentExcess_top_sub_sum_card_le` gives the same bound, for every
natural number $K$, for $|h(p) - \sum_{k=1}^{n} T_{n,k}(p)|$;
`integral_thresholdComponentExcess_top_sub_sum_eq` is the exact decomposition behind them:
$h(p) - \sum_{k=1}^{K} T_{n,k}(p)$ equals the expected number of components with at most $K$
vertices whose induced graph is not a tree, plus the expected number of components with more
than $K$ vertices, minus one;
`sum_Ioc_expectedTreeComponentCount_le` gives $\sum_{K<k≤n} T_{n,k}(p) ≤ n/(K+1)$ for all
natural numbers $n$ and $K$; and `integral_thresholdComponentExcess_top_le_sum` gives
$h(p) ≤ \sum_{1≤k,\,2k≤n} \binom{n}{k} k^{k-2} p^{k-1} (1-p)^{k(n-k)}$. For any simple graph
with a finite edge type and every real $p$, `integrable_comp_weightThresholdGraph` makes every
real function of the threshold graph integrable under `uniformWeightMeasure G.edgeSet`, and
`integral_thresholdComponentExcess_nonneg` gives a nonnegative expected threshold component
excess when the vertex type is finite and nonempty.

`nonTreeComponentConstant A K` is $C(A,K) = \sum_{k=1}^{K} \binom{\binom{k}{2}}{k} A^k/k!$,
nonnegative for $A ≥ 0$ (`nonTreeComponentConstant_nonneg`).
`choose_mul_pow_le_pow_div_factorial` gives $\binom{n}{k} p^k ≤ (np)^k/k!$ for $p ≥ 0$, and
`sum_choose_mul_choose_mul_pow_le_nonTreeComponentConstant` gives
$\sum_{k=1}^{K}\binom{n}{k}\binom{\binom{k}{2}}{k}p^k ≤ C(A,K)$ for $p ≥ 0$ and $np ≤ A$.
`mul_le_three_mul_treeComponentAbsentEdgeCount` gives $kn ≤ 3b$ with $b$ =
`treeComponentAbsentEdgeCount n k` for $n ≥ 9$ and $1 ≤ k ≤ n$, and `mul_le_three_mul_mul_sub`
gives $kn ≤ 3k(n-k)$ for $2k ≤ n$. `treeCount_div_factorial_le_exp` gives
$k^{k-2}/k! ≤ e^k$ for every natural number $k$, with the natural-number power $k^{k-2}$, and
`exp_one_mul_mul_exp_neg_div_three_le_half` gives $e\,x\,e^{-x/3} ≤ 1/2$ for real $x ≥ 40$.
For $k ≥ 1$, a natural number $m$ with $kn ≤ 3m$ and $p ∈ [0,1]$,
`choose_mul_treeCount_mul_pow_mul_one_sub_pow_le` gives
$\binom{n}{k} k^{k-2} p^{k-1}(1-p)^m ≤ n\,e\,e^{-np/3}\,(e\,np\,e^{-np/3})^{k-1}$, and for
$np ≥ 40$, `sum_Icc_geometric_exp_le` bounds the sum of the right-hand sides over
$1 ≤ k ≤ N$ by $2e\,n\,e^{-np/3}$. Consequently, for $p ∈ [0,1]$ and $np ≥ 40$,
`sum_expectedTreeComponentCount_le_exp` gives $\sum_{k=1}^{n} T_{n,k}(p) ≤ 2e\,n\,e^{-np/3}$
and `sum_filter_choose_mul_treeCount_mul_pow_le_exp` gives the same bound for
$\sum_{1≤k,\,2k≤n}\binom{n}{k}k^{k-2}p^{k-1}(1-p)^{k(n-k)}$, both for every natural number
$n$ (the hypotheses force $n ≥ 40$).
`intervalIntegral_exp_tail_le` gives $\int_a^1 2e\,n\,e^{-np/3}\,dp ≤ 6e\,e^{-na/3}$ for
every natural number $n$ and real $a$.

For the complete graph with the same law and threshold rule and $p ∈ [0,1]$,
`abs_integral_thresholdComponentExcess_top_sub_sum_le_of_mul_le` gives
$|h(p) - \sum_{k=1}^{K} T_{n,k}(p)| ≤ 1 + n/(K+1) + C(A,K)$ when $np ≤ A$,
`abs_integral_thresholdComponentExcess_top_sub_sum_card_le_of_mul_le` gives the same bound for
$|h(p) - \sum_{k=1}^{n} T_{n,k}(p)|$, and
`integral_thresholdComponentExcess_top_le_exp` gives $h(p) ≤ 2e\,n\,e^{-np/3}$ when
$np ≥ 40$. In the rescaled threshold $x = np$ and after division by $n$:
`abs_integral_thresholdComponentExcess_top_sub_sum_div_card_le` is the bound
$1/n + 1/(K+1) + C(A,K)/n$ for a nonempty vertex type and $x ≤ A$;
`integral_thresholdComponentExcess_top_div_card_mem_Icc` places $h(p)/n$ in
$[0, 2e\,e^{-x/3}]$ when $x ≥ 40$, which forces $n > 0$; and
`sum_expectedTreeComponentCount_div_mem_Icc` places $\sum_{k=1}^{n} T_{n,k}(p)/n$ in the same
interval for every natural number $n$ and $x ≥ 40$. In `TDA.Simplicial.Graph.Examples`,
`nonTreeComponentConstant_two` and `nonTreeComponentConstant_three` evaluate $C(A,2) = 0$ and
$C(A,3) = A^3/6$ for every real $A$, and
`integral_thresholdComponentExcess_completeGraph_fin_two_sub_sum` shows that the lower bound
$-1$ is attained: on the complete graph on two vertices,
$h(p) - (T_{2,1}(p) + T_{2,2}(p)) = -1$ for every $p ∈ [0,1]$.

Let the edges of the complete graph on $n$ vertices have the law
`uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet`, independent uniform $[0,1]$ weights
on the actual edge subtype. The edge enumeration family synthesizes through
`import TDA.Simplicial`, and callers may supply their own. For the H₀ limits, provide
a family of finite face enumerations, for example the following local instance.

```lean
noncomputable local instance completeFaces (n : ℕ) :
    Fintype (TotalFace (complex (⊤ : SimpleGraph (Fin n)))) := Fintype.ofFinite _
```

Use the same families in the sequence and theorem application. The limit value is the real
number `∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3`, the series
$\sum_{k ≥ 1} 1/k^3$ with its index shifted to start at $0$:
`summable_one_div_succ_pow_three` proves that the series is summable,
`sum_Icc_one_div_pow_three_eq_sum_range` identifies $\sum_{k=1}^{K} 1/k^3$ with its $K$-th
partial sum, `tsum_one_div_succ_pow_three_eq_riemannZeta` identifies its coercion to `ℂ` with
`riemannZeta 3`, and `tsum_one_div_succ_pow_three_eq_re_riemannZeta` identifies it with
`(riemannZeta 3).re`. `tendsto_integral_mst_weight_completeGraph` proves that the expectation
of `spanningTreeWeight ⊤ ω (kruskalGraph ⊤ ω)`, the weight of Kruskal's minimum spanning tree,
tends to this value as $n → ∞$, and `tendsto_integral_totalPersistence_one_completeGraph`
proves the same limit for the expectation of
`Diagram.totalPersistence 1 (dgm k (edgeSetWeightFilter ⊤ (clampUnitWeight ω) _) 0)`, the sum
of the finite H₀ lifetimes of the edge-weight filtration of the complete graph, with all
vertices born at zero, on the weights clamped to $[0,1]$, over a field `k : Type` (a field in
the universe of the vertex types `Fin n`), with the caller's `Fintype` instances on the faces
of the graph complexes. Both sequences are indexed by the number $n$ of vertices; their terms
for $n ≥ 1$ are `(componentCountOracle ⊤ : ℝ)`, and the term at $n = 0$ does not affect the
limit. `tendsto_integral_mst_weight_completeGraph_riemannZeta` states the first limit and
`tendsto_integral_totalPersistence_one_completeGraph_riemannZeta`, which again takes a field
`k : Type`, the second, for the same law, observables and indexing, with the value
`(riemannZeta 3).re`. `tendsto_componentCountOracle_completeGraph` proves that
`(componentCountOracle (⊤ : SimpleGraph (Fin (n + 1))) : ℝ)`, indexed so that the vertex type
is nonempty, tends to `∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3` as $n → ∞$.

The limit is assembled from integrated estimates with $I_{n,k}$ =
`integratedTreeComponentCount n k` and $C(A,K)$ = `nonTreeComponentConstant A K`. For a
natural number $n$, a real $A$ with $40 ≤ A ≤ n$ and every natural number $K$,
`sum_Ioc_integratedTreeComponentCount_le` gives
$\sum_{K<k≤n} I_{n,k} ≤ A/(K+1) + 6e\,e^{-A/3}$. On a nonempty finite vertex type `V` with
$n$ vertices, `componentCountOracle_top_sub_sum_eq_intervalIntegral_nonTree` identifies
`(componentCountOracle ⊤ : ℝ)` minus $\sum_{k=1}^{n} I_{n,k}$ with the integral over
$p ∈ [0,1]$ of the expected number, under the law
`uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet` with the caller's `Fintype` instance on the
edge subtype, of connected components of the threshold graph of the complete graph on `V`
(all vertices, edges of weight $≤ p$) whose induced graph is not a tree, minus one; for
$40 ≤ A ≤ n$ and every natural number $K$,
`abs_componentCountOracle_top_sub_sum_integratedTreeComponentCount_le` bounds its absolute
value by $A(1 + C(A,K))/n + A/(K+1) + 6e\,e^{-A/3}$, and
`abs_componentCountOracle_top_sub_sum_Icc_integratedTreeComponentCount_le` bounds
$|$`componentCountOracle ⊤`$ - \sum_{k=1}^{K} I_{n,k}|$ by
$A(1 + C(A,K))/n + 2A/(K+1) + 12e\,e^{-A/3}$.
`tendsto_componentCountOracle_completeGraph_sub_sum_integratedTreeComponentCount` proves that
`(componentCountOracle (⊤ : SimpleGraph (Fin (n + 1))) : ℝ)` minus
$\sum_{k=1}^{n+1} I_{n+1,k}$ tends to $0$ as $n → ∞$;
`tendsto_intervalIntegral_nonTreeComponentCount_sub_one_completeGraph` states this for the
complete graph on $n$ vertices in terms of the model (the law
`uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet` with the caller's `Fintype`
instances, indexed by the number $n$ of vertices), as the limit $0$ of the integral over
$p ∈ [0,1]$ of the expected number of connected components of the threshold graph (all
vertices, edges of weight $≤ p$) whose induced graph is not a tree, minus one, with the
subtraction inside the integral; and
`exists_forall_sum_Ioc_integratedTreeComponentCount_le` gives, for every $ε > 0$, natural
numbers $K_0$ and $N$ with $\sum_{K<k≤n} I_{n,k} ≤ ε$ for all $K ≥ K_0$ and $n ≥ N$. In
`TDA.Simplicial.Graph.Examples`, `nine_eighths_le_tsum_one_div_succ_pow_three` and
`tsum_one_div_succ_pow_three_le_five_fourths` give the bounds $9/8$ and $5/4$ for the limit
value `∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3`.

`TDA.Persistence.Internal.bottomMapRank_zero` and
`TDA.Persistence.Internal.incl_rank_congr` are internal utilities for zero-source
and equal-endpoint homology-map rank calculations. `Internal.finitePart_add` and
`Internal.finitePart_top_singleton` share the finite-part multiset calculations
used by the graph and reduced-H₀ barcode proofs.

When constructing `dgm` directly, install the graph-complex face finiteness
instance locally:

```lean
letI : Fintype (TDA.Simplicial.TotalFace (TDA.Simplicial.Graph.complex G)) :=
  Fintype.ofFinite _
```

The barcode proof installs this instance locally. The triangle and zero-weight
fixture theorems accept it as an implicit argument, so callers can reuse an
existing instance or install the snippet above.

For an ordered vertex type and a complex containing every singleton face,
`TDA.Simplicial.vertexChain` is the degree-zero chain at a vertex.
`TDA.Simplicial.edgeEnds` orders the endpoints of an edge face, and
`TDA.Simplicial.face_eq_endpoints` identifies their unordered pair.
`TDA.Simplicial.signed_boundary_edge` computes the boundary of an edge, and
`TDA.Simplicial.signed_path_boundary` shows that a chain difference along a
finite edge path is a boundary. `TDA.Simplicial.cycleIncl_zero_bijective` states
that inclusion induces a bijection on zero-cycles when the source contains the
singleton face of every ambient vertex.

`TDA.Filtration.GraphH0Examples.twoVertexThreshold_example` checks the sublevels
and H₀ inclusion rank for the unit-weight edge on two vertices. Its graph,
weight, threshold graph and filter are `twoVertexGraph`, `twoVertexEdgeWeight`,
`twoVertexThresholdGraph` and `twoVertexFilter`.

### Two-coordinate signed hook triangle failure

For any field `k`, `RankSignedNontriangle` defines the two-coordinate
staircase with positive birth tags at `pᵢ = (i, 3 − i)` for `0 ≤ i ≤ 3` and
negative tags at the adjacent joins `qⱼ = (j + 1, 3 − j)` for `0 ≤ j ≤ 2`.
Each displayed point denotes its principal infinite-death hook tag. Define
`L = ({p₀}, 0)`, `C = ({p₀,p₁,p₂,p₃}, {q₀,q₁,q₂})`, and
`R = ({p₃}, 0)` as signed hook barcodes, with the displayed multisets retaining
all occurrences. The existing signed cross-sign dissimilarity has
`dSigned(L,C) ≤ 1`, `dSigned(C,R) ≤ 1`, and
`dSigned(L,R) = 3`, so this is an actual failure of the triangle inequality
on `SignedHookBarcode 2`. The upper bounds come from occurrence matchings,
and the long-edge lower bound applies to every matching radius, including
attempted deletion.

The module also constructs the support module generated by the four `pᵢ` and
the principal modules at `p₀` and `p₃`. It proves their original finite-
presentation hypotheses and identifies their existing
`finitelyPresentedSignedHookBarcode` choices with `C`, `L`, and `R`; the strict
inequality therefore holds for actual module-level choices without caller-
supplied resolutions or matching certificates. This is the concrete signed
example of [BOOS v3, §2.9 and Remark 6.3](https://arxiv.org/html/2208.00300v3#S6.SS2),
using the staircase of [Oudot--Scoccola v4, Example 4.1](https://arxiv.org/html/2112.11901v4)
rescaled by three. It does not show a triangle failure for ordinary numerical
bottleneck distance or identify `dSigned` with that distance.

### One-dimensional signed hooks and ordinary barcodes

For a real-indexed module `M`, the original input hypothesis is
`GradedFree.FinitelyPresented.{u,0,0}
(CoordinateRealBridge.fromReal M)`. The declarations in
`RankSignedBarcodeOneDimensional` use the existing choice
`finitelyPresentedSignedHookBarcode`; they derive a finite constructibility
grid and finite-dimensional critical fibers internally. In dimension one,
positive-degree terms of every minimal resolution vanish, so the positive
signed multiset is the degree-zero hook presentation and the negative multiset
is empty. `oneDimensionalHookEndpoints` sends finite hooks to `[b,d)` and
principal hooks to `[b,∞)`, retaining negative births and each occurrence.
`finitelyPresentedOneDimensionalBarcodeDiagram` is the resulting ordinary
diagram, and `finitelyPresentedOneDimensionalBarcodeRealizationIso` realizes
the original module by it.

`finiteHook_intervalIso a b hab` deliberately keeps a strict endpoint premise
to follow the nonempty finite branch of `RealHookTag`;
`oneDimensionalHookEndpoints_positive` records that endpoint condition. The
support identification behind the isomorphism itself is valid without strict
endpoints. For raw endpoints on a positive affine restriction, the existing
`PositiveAffineLine.finiteHook_reindex_eq` identifies the actual reindexed hook
with its interval, `PositiveAffineLine.finiteHook_structureMap_val` describes
its actual map, and `PositiveAffineLine.finiteHook_reindex_isZero_iff` detects
collapse. Equal or reversed entrance times give a zero module, so they are not
nonempty finite barcode tags. See [positive affine slices](#positive-affine-slices)
for this separate reindexing interface.

For every pair of modules with those original finite presentations,
`finitelyPresentedOneDimensionalBarcode_bottleneck_eq_distance` proves that
the ordinary bottleneck distance of their diagrams equals their real
interleaving distance. The coordinate-distance version follows through
`CoordinateRealBridge.distance_eq`. The proof compares with the module diagram
on an internally derived critical grid and reuses the existing finite-
constructible isometry; it assumes no supplied grid, matching, finite-distance
condition, or infimum attainment. This result concerns the ordinary diagrams
of the module-level signed barcode choice. It does not identify `dHook` or
`dSigned` with ordinary bottleneck distance; the separate two-coordinate
example above proves that `dSigned` is not triangular in general, without
affecting the ordinary metric result. The examples cover negative births,
repeated finite bars, finite and essential bars together, the empty diagram, the exact
finite-death deletion boundary, and a nonzero interval with an actual original
finite presentation. They apply the isometry both to that interval against
itself and to two distinct essential intervals, born at `0` and `1`, whose
bottleneck distance is bounded by an explicit radius-one interleaving. The endpoint conventions follow
[Bauer--Lesnick, §§2.1--2.3](https://arxiv.org/abs/1311.3681). This library's
critical-grade argument derives finite constructibility from the actual
presentation using its critical coordinates, free cover, and
transition-isomorphism criterion. The one-dimensional collapse and
ordinary-barcode connection follow the [BOOS v3 introduction after Result D](https://arxiv.org/html/2208.00300v3#S1),
[§2.10's one-dimensional paragraph](https://arxiv.org/html/2208.00300v3#S2.SS10),
and the `n = 1` consequence of [Theorem 5.18](https://arxiv.org/html/2208.00300v3#S5.Thmtheorem18);
[Theorem 6.1](https://arxiv.org/html/2208.00300v3#S6.SS1) gives signed-stability
context.

### Signed-hook cancellation along affine slices

`AffineSliceSignedBarcode` recovers the ordinary barcode of an actual
positive affine restriction from the canonical signed hook barcode of an
originally finitely presented module. Its main theorem proves
`B(slice M).points + slice(odd hooks) = slice(even hooks)` over every field.
Collapsed hooks are omitted, repeated endpoints retain their multiplicities,
and principal deaths remain infinite. Domination is proved before the
equivalent multiset-subtraction formula.

`RealBarcodeRankUniqueness` compares finite positive endpoint multisets
through all their rank counts. Its theorem
`RealBarcode.multiset_eq_of_rankCounts_eq` is the real instance of
`multiset_eq_of_sliceCounts_eq` of `TDA.Persistence.DiagramRankUniqueness`,
which holds over any linear order (with `Diagram.eq_of_sliceCounts_eq`).
`RankExactBarcodeCancellation` telescopes actual rank-exact rows, and
`AffineSliceRank` converts the actual hook-sum presentations into these
counts. The capstone derives the needed resolution and ordinary barcode
realization from the original presentation. See
[affine slice cancellation](math/affine-slice-cancellation.md).

### Finite matrix presentations, regrading and slice stability

`MatrixPresentation k P g r` records finite generator and relation occurrences
with grades in a preorder and a coefficient matrix over the field `k`. Its
support condition requires each nonzero matrix entry to involve a generator
available at that relation grade. `toPresentation` is the corresponding actual
`GradedFree.Presentation.ofRelations` construction, and `finitelyPresented`
retains that finite cokernel presentation. `regrade` accepts every monotone map
of grades and preserves the coefficient matrix. `regradeLabels` assigns heights
directly to the finite generator and relation labels, subject to the same support
condition; it does not require the assignments to factor through the original
preorder. `regradeLabels_congr` identifies label regradings when their generator and relation
height functions agree. `pairedLabelRegrade` stores two such assignments together. For a
Galois connection, the presented module of the left-adjoint regrading is
isomorphic to the reindexing of the original presented module. In particular,
`PositiveAffineLine` identifies the actual ordinary slice barcode with the
ordinary barcode of the matrix regraded by its entrance-time map.

`PositiveAffineLine.slopeIntercept m c hm` represents the normalized line
`y = m x + c` for `0 < m`. Its minimum coordinate slope is
`min 1 m / max 1 m`, and its entrance time is
`(max 1 m / m) * max (m * z 0) (z 1 - c) - slopeInterceptConstant m c`.
`AffineSwitch.gradePair` is the single conversion from `Fin 2 → ℝ` grades to
the pair form used by `AffineSwitch.cost`; the endpoint and diagonal identities
recover its denominators `1` and `2` from the weighted entrance difference.

`MatrixPresentation.regrade_interleaving` constructs an actual `RealInterleaving`
for two monotone regradings when their heights differ by at most the radius on
every generator and relation occurrence. `MatrixPresentation.regrade_continuity`
accepts two independently assigned, support-compatible height lists on the same
coefficient matrix. It constructs an actual interleaving and bounds the
bottleneck distance of the actual ordinary diagrams. This includes assignments
that split tied source grades, empty occurrence families and radius zero.
`MatrixPresentation.monotone_regrade_continuity` is its specialization to two
monotone maps from a common grade preorder.
`PositiveAffineLine.regrading_continuity` states the same bound for two positive
lines when their entrance heights differ by at most the radius on every matrix
label.

The exported model lemmas are `relationVector_apply`, `toPresentation_generators`,
`toPresentation_relations`, `toPresentation_relation_at_birth`, `toPresentation_finite`,
`finitelyPresented`, `regrade_coefficients`, `regradeLabels`, `pairedLabelRegrade`,
`pairedLabelRegrade_first`, `pairedLabelRegrade_second`, `regradeLabels_eq_regrade`
and `finitelyPresented_fromReal`. The
presentation comparison lemmas are `toPresentation_regrade_relationMap_square`,
`presented_regrade_iso` and `ordinarySliceBarcode_eq_matrixRegradeBarcode`. The shift-map
and stability declarations are `gradedFamily`, `gradedFamilyShiftMap`,
`height₂_le_height₁_add` (deprecated; use `abs_sub_le_iff`), `matrixGeneratorShiftMap`, `matrixRelationShiftMap`,
`matrixRelationShiftSquare`, `matrixGeneratorShiftInterleaving`,
`matrixGeneratorShiftInterleaving_of_one_sided_bound`, `regrade_interleaving`,
`regrade_continuity`, `monotone_regrade_continuity` and `regrading_continuity`.

The normalized-line identities are `slopeIntercept_normalized`, `slopeIntercept_offset_zero`,
`slopeIntercept_offset_one`, `slopeIntercept_slope_zero`, `slopeIntercept_slope_one`,
`slopeIntercept_minSlope`, `slopeIntercept_entrance`,
`slopeIntercept_weightedHeightDifference`, `slopeIntercept_endpointCost` and
`slopeIntercept_diagonalCost`. The fixture theorems are
`actual_interval_matrix_barcode`, `concreteLine_generator_height`,
`concreteLine_relation_height`, `concrete_slice_barcode_eq_regraded`,
`tied_actual_barcode_eq_empty`, `tied_regrading_bottleneck_le_one`,
`tied_regrading_actual_barcode_fixture` and `tiedSourceSplit_bottleneck_le_one`,
whose actual diagrams come from distinct height assignments on generators tied
at their source grade.

For a matrix presentation on `Fin 2 → ℝ`, `MatrixPresentation.affineGradeSet`
collects its generator and relation grades for the `AffineSwitch` arrangement.
`AffineSwitch.SameCell.sign_push_sub_eq` fixes the sign of every pairwise push-height
difference on a cell, including ties. `MatrixPresentation.ordinaryBarcode_endpoint_labels`
proves that each birth of the actual one-dimensional barcode is a generator grade and
each finite death is a relation grade. `MatrixPresentation.SliceBarcodeTemplate` records
finite generator-relation label pairs with multiplicity and essential generator labels;
its `toDiagram` evaluates those tokens on a positive line. For every positive sample line,
`MatrixPresentation.exists_sliceBarcodeTemplate_on_cell` supplies one fixed token template
whose `toDiagram` is the actual ordinary slice barcode throughout that sign cell. Every
finite token remains strictly ordered inside the cell, so no zero-length finite point is
included.

For a real-graded matrix presentation, `MatrixPresentation.ordinaryBarcode_essential_count`
identifies the number of essential occurrences with the finrank of the cokernel of its full
coefficient map. `MatrixPresentation.coefficientMap` sends relation-label coordinates to
generator-label coordinates using the full coefficient matrix, and
`MatrixPresentation.coefficientCokernel` is its quotient cokernel.
`PositiveAffineLine.ordinarySliceBarcode_essential_count` gives the same
count for every positive affine line, independent of sign cells. If two full coefficient
cokernels have different finranks, then
`PositiveAffineLine.weightedSliceBottleneck_eq_top_of_coefficientCokernel_finrank_ne`
sets their weighted slice bottleneck to `⊤` on every positive line. The actual-diagram
fixtures `strictCell_has_fixed_template`, `rightCell_has_fixed_template`,
`tieWallCell_has_fixed_template`, `strictCell_actual_ordinaryDiagram`,
`rightCell_actual_ordinaryDiagram`, `tieWall_actual_ordinaryDiagram`,
`strictCell_template_token_data`, `rightCell_template_is_empty`,
`zeroMatrix_sliceBarcode_repeatedEssentialPoint`,
`emptyMatrix_sliceBarcode_points_empty`,
`repeatedGenerator_sliceBarcode_repeatedEssentialPoints`,
`equalEssentialCounts_are_one` and `unequalEssentialCounts_force_top` exercise the finite,
empty, repeated-endpoint and essential-count cases. The sample points for the strict and
right cells are distinct by `strict_and_right_samples_in_distinct_cells`.

`AffineSwitch.SameCell.mono_of_subset` restricts a sign cell from a larger grade set to any
subset, allowing the union arrangement of two presentations to carry both fixed slice templates.
`MatrixPresentation.weightedSliceBottleneck_active_cost_on_cell` applies the token matching
theorem to the actual ordinary slice diagrams. When their essential counts agree, one occurrence
matching attains the ordinary bottleneck throughout every positive part of the cell, and the
weighted bottleneck is identically zero or one selected endpoint or deletion cost. The selected
grades lie in the union grade set; the cost is the difference of their active affine forms divided
by `δ * max 1 m`, where `δ` is `1` for endpoints or `2` for a finite-token deletion. The
comparisons include zero costs and ties. Unequal essential counts give `⊤` by
`PositiveAffineLine.weightedSliceBottleneck_eq_top_of_coefficientCokernel_finrank_ne`.
`MatrixPresentation.ordinaryBarcode_regrade_orderIso` transports the actual ordinary barcode
through every order isomorphism of `ℝ`. The actual-diagram fixture
`MatrixPresentationSliceActiveCostExamples.activeDeletion_keeps_half_length` checks a finite
interval against the empty presentation and distinguishes the half-length cost from the value
obtained when that factor is omitted.
`MatrixPresentationSliceActiveCostExamples.ordinaryBarcode_transport_addRight_one` applies the
transport theorem to translation by one.

### Rational-height executable barcodes

`TDA.Persistence.Reduction.PresentationBarcode` orders generator and relation
occurrences by rational height, placing generators first when a generator and a
relation have the same height. `eventOrder_get` identifies each list entry with
the inverse of its reducer position. `barcodeOutput` returns finite `(birth, death)`
pairs and essential birth heights in `List (ℚ × ℚ)` and `List ℚ`; repeated
occurrences are retained and zero-length finite pairs are omitted. Its diagram
casts those heights to `ℝ`. For every `MatrixPresentation k P g r` and rational
height assignments satisfying the coefficient-support condition,
`barcodeOutputDiagram_eq_ordinaryBarcode` identifies that diagram with the actual
ordinary barcode after `regradeLabels`.

### Finite token diagrams and active bottleneck costs

`TokenDiagramData` represents finite and essential tokens by multisets with parameter-dependent
height functions, so repeated token entries remain distinct occurrences. `toDiagram` requires
every finite birth to be strictly below its death at the chosen parameter; finite tokens map to
finite diagram points and essential tokens to points with death `⊤`. The lemmas
`TokenDiagramData.finitePart_toDiagram` and
`TokenDiagramData.essentialPart_toDiagram` identify the two parts of the diagram with the
corresponding mapped multisets.

`FiniteCostSelection.exists_sup_eq_of_constant_le` and
`FiniteCostSelection.exists_inf_eq_of_constant_le` select one fixed term for a nonempty finite
maximum or minimum when all pairwise comparisons among members of that finite family are
constant on a parameter set. The min--max theorem
`FiniteCostSelection.exists_inf_sup_eq_of_constant_le` also selects one fixed outer and inner
index for nonempty finite index sets when comparisons among entries from those sets are constant;
the selected inner index attains its row maximum throughout the set. Ties are allowed.
`FiniteCostSelection.sup_empty_eq_zero` and
`FiniteCostSelection.inf_empty_eq_top` state that the empty finite maximum and minimum are `0`
and `⊤`, respectively, in `ℝ≥0∞`; both are deprecated in favour of `Finset.sup_empty` and
`Finset.inf_empty`.

For token diagrams with strictly ordered finite-token heights,
`TokenCostTerm.baseValue` evaluates endpoint and deletion terms, while
`TokenCostTerm.weightedValue` applies a nonnegative weight and `TokenCostTerm.selected` records
whether a matching uses a term. `OccurrenceMatching.cost_eq_iSup_tokenCostTerms` expands the
matching cost as the finite supremum of its selected terms.
`TokenDiagramData.bottleneck_eq_iInf_iSup_tokenCostTerms` identifies the actual library
bottleneck with the minimum over occurrence matchings of the maximum selected cost. The terms
are matched birth and death differences, half-lifetimes for unmatched finite tokens, and
differences of matched essential births.
`TokenDiagramData.exists_attaining_token_matching_iff` characterizes
when an optimal occurrence matching exists, and
`TokenDiagramData.bottleneck_eq_top_iff_essential_card_ne` gives `⊤` exactly when the essential
counts differ. The min--max formula evaluates to `0` when all finite and essential token
multisets are empty.

`TokenDiagramData.exists_fixed_cost_and_matching_on` assumes equal essential occurrence counts,
strict finite-token heights on the parameter set and a positive weight there. When pairwise
comparisons of weighted token costs are constant on the set, it returns one occurrence matching
that attains the bottleneck at every parameter and proves that the value is identically zero or
equals one fixed unweighted token cost selected by that matching. In the fixed-term case, the
weighted bottleneck equals that term's `TokenCostTerm.weightedValue` at every parameter. A client
can establish its comparison premise for affine costs using `AffineSwitch.SameCell.cost_le_iff`
after identifying weighted token terms with `AffineSwitch.cost` values.

### Positive affine slices

For `n ≥ 1`, `PositiveAffineLine` parameterizes a line `L(t) = b + t*a`
with every slope positive. Its entrance time is the maximum of
`(p i - b i) / a i`, characterized by `entrance p ≤ t ↔ p ≤ L(t)`.
`FinitePresentationReindex` uses this adjunction to regrade the actual
generators and relations while preserving their cokernel.
`AffineSlicePresentation` derives the original finite-presentation predicate
for the actual real restriction and its one-coordinate identification,
over arbitrary coefficient rings.

`AffineSliceHooks` identifies finite hook restrictions with
`[entrance p, entrance q)` and principal restrictions with
`[entrance p, ∞)`. Equal endpoints give the zero module. Its endpoint
multiset removes these collapsed intervals and preserves all multiplicities,
including collisions between distinct hooks. See
[positive affine slices](math/positive-affine-slices.md) for the construction,
coefficient scope and endpoint conventions.

### Matching distance of ordinary affine slices

`AffineSliceInterleaving` sends an actual coordinate `ε`-interleaving to a
real `ε/minSlope`-interleaving along any positive affine line. Its components
include the actual structure-map padding needed for unequal slopes. The
extended-distance bound works over arbitrary rings, without finite-distance
or attainment assumptions.

Over an arbitrary field, `AffineSliceMatching` derives ordinary slice
barcodes from original finite presentations. It bounds their weighted
bottleneck distance by coordinate interleaving distance and defines
`sliceMatchingDistance` as the supremum over lines with maximum slope one
and offset sum zero. The normalized family contains the diagonal line.
The resulting extended pseudometric is invariant under natural isomorphism
and is bounded by coordinate interleaving distance. See
[affine slice matching distance](math/affine-slice-matching.md).

### Compact chart for slice matching

For finite matrix presentations over an arbitrary field with grades in `Fin 2 → ℝ`,
`compactChartToPlane (m, c) = (m / (1 + m), c / (1 + m))` and
`compactChartFromPlane (p, q) = (p / (1 - p), q / (1 - p))`. The inverse laws are
`compactChartFromPlane_toPlane` for `0 < m` and `compactChartToPlane_fromPlane` for
`0 < p < 1`. `CompactSliceParameter` is the closed interval `[0,1]`, and
`compactSliceParameterOfOpen` embeds its open interval.

`compactSliceHeight z p q = max (p * z 0) ((1 - p) * z 1 - q)` is monotone in `z`
for every `p : CompactSliceParameter` and `q : ℝ`, by `compactSliceHeight_monotone`.
`compactSliceNormalization p = max p (1 - p)` is at least one half on the closed
interval (`compactSliceNormalization_ge_half`). `compactSliceHeightOrderHom` and
`compactSliceRegrade` regrade the fixed matrix presentation for every closed-strip
parameter and every shear. `compactSliceChartValue` is the inverse normalization
times the bottleneck of the two regraded ordinary barcodes; its axis values are
closed-strip candidates and are not defined as slices.

`compactChartAffineOrderIso` is a positive affine order isomorphism, and
`bottleneck_affine_map` proves that mapping both diagrams by the same positive
affine map scales their bottleneck by its positive factor. This includes common
translation invariance. `NormalizedAffineLine.exists_slopeIntercept` represents
every normalized affine line in two coordinates by a positive slope and intercept.
For each `p ∈ Set.Ioo 0 1`, `compactSliceChartValue_eq_weightedSliceBottleneck`
identifies the closed-chart value with the actual weighted slice bottleneck at
`m = p / (1 - p)` and `c = q / (1 - p)`. The supremum identities
`sliceMatchingDistance_eq_slopeIntercept_sup` and
`sliceMatchingDistance_eq_compactChart_open_sup` account for every normalized line.

When the two coefficient cokernels have equal finrank,
`compactSliceChartValue_ne_top_of_cokernel_finrank_eq` gives a finite value at
every closed-strip point, and `compactSliceChartValue_continuous_of_cokernel_finrank_eq`
proves continuity on the full closed strip. If the finranks differ,
`compactSliceChartValue_eq_top_of_cokernel_finrank_ne` gives value `⊤` for every
open-strip slope and every shear.

`compactSlicePresentationGradeRadius` is the largest absolute grade coordinate of
one presentation, and `compactSliceGradeRadius` takes the maximum for a pair.
`compactSliceShearBound` is one plus that radius, and `compactSliceClamp` clips a
shear to the resulting closed interval. `compactSliceChartValue_eq_of_upper_shear`
and `compactSliceChartValue_eq_of_lower_shear` prove invariance when both shears
are at or beyond the positive or negative grade radius. Consequently,
`compactSliceChartValue_shear_clamp` preserves the value for every shear, and
`compactSliceShearBound_eq_one_of_no_grades` gives cutoff one when both presentations
have no generators or relations. For equal coefficient-cokernel finranks,
`sliceMatchingDistance_eq_compactBox_sup` identifies `sliceMatchingDistance` with
the supremum of `compactSliceChartValue` over `[0,1] × [-B,B]`.

The exact F₂ fixture is `f2ZeroPresentation` against
`f2SharedRelationPresentation`. Its coefficient map is surjective
(`f2SharedRelation_coefficientMap_surjective`), its coefficient cokernel has finrank
zero (`f2SharedRelation_coefficientCokernel_finrank`), and its relation heights tie
at the chart centre (`f2SharedRelation_tiedAtCenter`). The centre fiber and barcode
are recorded by `f2SharedRelation_centerFiberFinrank` and
`f2SharedRelation_centerBarcode`; `f2SharedRelation_centerValue` gives chart value
one half there. `f2CenterParameter`, `f2CenterPresentation` and
`f2CenterIntervalDiagram` name the corresponding centre data. On the two axes,
`f2SharedRelation_leftAxisPresentation` and
`f2SharedRelation_rightAxisPresentation` are the fixed-matrix regradings. Their
fiber finranks are zero
(`f2SharedRelation_leftAxisFiber_finrank_zero` and
`f2SharedRelation_rightAxisFiber_finrank_zero`), the ordinary barcodes are empty
(`f2SharedRelation_leftAxisBarcode_empty` and
`f2SharedRelation_rightAxisBarcode_empty`), and the chart values are zero
(`f2SharedRelation_leftAxisValue` at `(p,q) = (0,0)` and
`f2SharedRelation_rightAxisValue` at `(p,q) = (1,0)`). The positive-slope limits
along `q = 0` are zero at both axes by
`f2SharedRelation_leftBoundaryApproach` and
`f2SharedRelation_rightBoundaryApproach`.

`boundaryZeroPresentation` and `boundaryDeletionPresentation` encode the generator
at `(0,0)` and relation at `(0,2)`; `boundaryDeletionSwappedPresentation` swaps the
coordinates. `boundaryDeletion_coefficientMap_surjective`,
`boundaryDeletion_coefficientCokernel_finrank`,
`boundaryDeletionSwapped_coefficientCokernel_finrank`, and
`boundaryZero_coefficientCokernel_finrank` record their essential counts. The
`boundaryDeletionIntervalDiagram` is the finite interval diagram, and
`boundaryDeletionLeftPresentation` and `boundaryDeletionRightPresentation` are the
axis regradings. The left and right axis fiber finranks are one
(`boundaryDeletion_leftAxisFiber_finrank_one` and
`boundaryDeletion_rightAxisFiber_finrank_one`), and their interval barcodes are
`boundaryDeletion_leftAxisBarcode` and `boundaryDeletion_rightAxisBarcode`.
`boundaryDeletion_leftAxisValue` gives value one at `(p,q) = (0,0)`, and
`boundaryDeletion_rightAxisValue` gives value one at `(p,q) = (1,0)` for the swapped
presentation. `boundaryDeletion_leftBoundaryApproach` and
`boundaryDeletion_rightBoundaryApproach` prove the positive-slope limits along `q = 0`
are one.

`compactSliceNoGradePresentation` has zero chart value against itself at every
parameter (`compactSliceNoGradeValue`) and cutoff one
(`compactSliceNoGradeShearBound`). `compactSliceUnequalTailPresentation` has one
essential generator, certified by `compactSliceUnequalTail_coefficientCokernel_finrank`,
while `compactSliceNoGrade_coefficientCokernel_finrank` records the zero count;
`compactSliceUnequalTailValue` gives `⊤` on the open strip. The two F₂ tail fixtures
`compactSliceF2UpperTailShear` and `compactSliceF2LowerTailShear` apply the cutoff
to shears `3` and `-3` at the centre.

### Finite candidates for the matching distance

`compactSliceCandidateBox` is the closed chart rectangle `[0,1] × [-B,B]`.
`compactSliceCandidateForms` pulls each affine switch cut to chart coordinates, adds
`p - 1/2` and the four box sides, and retains zero forms. The pullback
`compactSliceSwitchChartForm` satisfies `compactSliceSwitchChartForm_eval`: for `p < 1`
its value is the original cut multiplied by `1 - p`, so it has the same sign for positive
slopes. `compactSliceCandidateSignVector_eq_sameCell` sends equal chart sign vectors in the
open box to parameters in the same `AffineSwitch.SameCell`.

`compactSliceCandidatePoints` is the finite set of box-contained intersections of pairs of
forms with independent linear parts. `compactSliceCandidatePoints_nonempty` supplies its
corners. The arrangement allows zero and repeated forms, parallel and concurrent cuts, and
does not impose a general-position hypothesis. `compactSliceCandidateBox_contains_iff`,
`mem_compactSliceCandidateForms_iff` and `mem_compactSliceCandidatePoints_iff` characterize
box membership, the three kinds of candidate forms, and candidate points as box-contained
intersections of two candidate forms with nonzero determinant. `compactSliceShearBound_pos`
gives `0 < B`, from `compactSliceGradeRadius_nonneg` and
`compactSlicePresentationGradeRadius_nonneg`.

For equal coefficient-cokernel finranks,
`compactSliceCandidateRealValue_has_open_cell_formula` proves the open-box hypothesis used
by the affine arrangement theorem. On a sign class, the real evaluator is zero or an
absolute affine numerator divided by `δ` times one of `p` and `1 - p`; the selected
denominator is positive on the weakly compatible points of the closed box.
`sliceMatchingDistance_eq_compactSliceCandidateSup` identifies the supremum of the actual
slice matching distance with the maximum of `compactSliceCandidateValue` over the explicit
candidate set. It does not assume that a positive line attains the supremum.
`sliceMatchingDistance_eq_top_of_coefficientCokernel_finrank_ne` handles unequal essential
counts: then every chart value is `⊤` on the closed chart
(`compactSliceChartValue_eq_top_of_cokernel_finrank_ne_closed`), and
`sliceMatchingDistance_eq_compactSliceCandidateSup'` states the candidate-maximum equation for
all pairs of finite matrix presentations. `compactSliceCandidateValue_continuous` gives
continuity of the candidate evaluator on the plane for equal coefficient-cokernel finranks.

`compactSliceCandidateValue_eq_regradedBarcodes` expresses the candidate evaluator as the
inverse normalization times the bottleneck of the actual ordinary barcodes of the two
regraded presentations. `compactSliceRegrade_generatorGrade` and
`compactSliceRegrade_relationGrade` state the label heights
`compactSliceHeight z p q = max (p * z 0) ((1 - p) * z 1 - q)`. These formulas use only
field operations, maxima and absolute values of input grades; candidate intersections use
the affine coefficients and determinant division, with no square roots. The open-parameter
equation `compactSliceCandidateValue_eq_weightedSliceBottleneck` connects the evaluator to
the actual positive line family. The theorems
`compactSliceCandidateValue_leftAxis_is_limit_of_weightedSliceBottleneck` and
`compactSliceCandidateValue_rightAxis_is_limit_of_weightedSliceBottleneck` identify the
`p = 0` and `p = 1` candidate values as limits of values on positive lines when the two
coefficient-cokernel finranks agree; the axis points are not slices. The lines are explicit:
`compactSliceCandidateLeftApproachLine n q` and `compactSliceCandidateRightApproachLine n q`
have chart point `(p_n, q)` with `p_n = 1 / (n + 2)` and `p_n = 1 - 1 / (n + 2)`
(`compactSliceCandidateLeftApproachParameter_tendsto`,
`compactSliceCandidateRightApproachParameter_tendsto`), and
`compactSliceCandidateValue_leftAxis_tendsto_approachLine` and
`compactSliceCandidateValue_rightAxis_tendsto_approachLine` give the limits along them.

`f2SharedRelation_sliceMatchingDistance_eq_half` and
`f2SharedRelation_candidateMaximum_eq_half` verify the full supremum and finite maximum for
the F₂ shared-relation fixture. The two axis values remain zero. The boundary deletion and
its coordinate swap have full distance and candidate maximum one
(`boundaryDeletion_sliceMatchingDistance_eq_one`, `boundaryDeletion_candidateMaximum_eq_one`,
`boundaryDeletionSwapped_sliceMatchingDistance_eq_one`,
`boundaryDeletionSwapped_candidateMaximum_eq_one`), with positive-line limits from both axes. `compactSliceNoGrade_sliceMatchingDistance_eq_zero` and
`compactSliceNoGrade_candidateMaximum_eq_zero` cover the empty grade set, while
`compactSliceUnequalTail_sliceMatchingDistance_eq_top` keeps unequal essential counts out of
the finite statement.

`RationalPresentationInput.RawPresentation` stores a rectangular F₂ matrix with rational
grades, and `validateInput` checks graded support before constructing either presented module.
`RationalSliceMatching.candidateForms` and `candidatePoints` compute rational chart cuts and
their box-contained Cramer intersections; `candidateForms_cast_iff` and
`candidatePoints_cast_iff` identify their real casts with the compact-slice arrangement,
including its axis sides. `candidateIntersection` is the total rational Cramer formula; it is
the geometric intersection when `rationalDeterminant` is nonzero and returns the default point
for parallel forms, which candidate enumeration filters out. `candidateIntersection_toReal`
connects each nonsingular rational Cramer point to the real intersection. `chartDiagram`
reduces each validated presentation at a rational chart point, preserving repeated finite and
essential occurrences; `chartDiagram_to_ordinaryBarcode` identifies it with the ordinary barcode
of the regraded presentation. `candidateValue_correct` states the exact normalized bottleneck
at each enumerated candidate. `evaluateCandidate` records the two diagrams, rational value,
occurrence matching, and whether the point is an interior positive line or an axis limit.
`run` selects a maximal candidate; `run_winner_spec` identifies its candidate, `run_maximal`
proves maximality, and `run_chartPoint_classification` classifies its chart point. `compute`
validates raw inputs before running it. `run_witness_cost` states the
matching cost in normalized coordinates, `run_value_top_iff` characterizes the infinite result
by unequal coefficient-cokernel dimensions, and `run_matching_eq_none_iff_value_top` states
that no matching is returned exactly for an infinite result. `run_embedded_permuteRowsColumns`
gives row and column permutation invariance, and `run_correct` identifies the embedded result
with the slice matching distance of the actual validated modules.

### Rational heights of coefficients and intersections

`TDA.Persistence.rationalHeight q` is the maximum of the natural absolute value of the
normalized numerator of `q` and its denominator. Natural casts have height `max n 1`, and
integer casts have height `max z.natAbs 1`. The generic API gives lower bounds and exact
heights for zero and one; negation and absolute value preserve height. Addition and
subtraction are bounded by twice the product of the input
heights, while multiplication and division are bounded by that product, including division
by zero. Inversion preserves height, including `rationalHeight (0 : ℚ)⁻¹ = 1`, and the
height of a maximum or minimum is at most the maximum of the input heights. For `2 ≤ B`,
if the input heights are at most `B^a` and `B^b`, the power bounds have exponent `a + b + 1`
for addition and subtraction and `a + b` for multiplication and division.
The generic declarations are `one_le_rationalHeight`, `rationalHeight_zero`,
`rationalHeight_one`, `rationalHeight_natCast`, `rationalHeight_intCast`,
`rationalHeight_neg`, `rationalHeight_abs`, `rationalHeight_add_le`,
`rationalHeight_sub_le`, `rationalHeight_mul_le`, `rationalHeight_inv`,
`rationalHeight_div_le`, `rationalHeight_max_le`, `rationalHeight_min_le`,
`rationalHeight_add_pow_le`, `rationalHeight_sub_pow_le`,
`rationalHeight_mul_pow_le` and `rationalHeight_div_pow_le`.

If all six coefficients of two `RationalAffineForm`s have height at most `B`,
`RationalSliceMatching.candidateIntersection_height_le` bounds both coordinates of the
public Cramer intersection by `4 * B^8`, with no determinant hypothesis.
`RationalSliceMatching.candidateIntersection_height_pow_le` gives the bound `B^10` when
`2 ≤ B`, including the zero-determinant case.
`rationalHeight_cast_eq_mulHeight₁` identifies the real cast of `rationalHeight q` with
mathlib's `Height.mulHeight₁ q`.

For stored slice matching inputs whose grade coordinates have `rationalHeight ≤ H₀`, with
`2 ≤ H₀`, the box bound has height at most `H₀^3` (`storedBoxBound_height_le`), every raw
`formsAt` cut coefficient from the concatenated grade lists has height at most `H₀^19`
(`storedFormsAt_height_le`), and every cut coefficient from the deduplicated list used by
`Stored.points` has the same bound (`storedFormsAtDedup_height_le`). Their normalized
coefficients have height at most `H₀^38`
(`storedNormalizeCut_height_le`, `storedNormalizeCutDedup_height_le`). A
successful `Stored.meet` of any two cuts whose coefficients meet those bounds has both
coordinates bounded by
`H₀^306` (`storedMeet_height_le`); every member of `Stored.points` has the same bound
(`storedPoints_height_le`). Every chart height at such a point is bounded by `H₀^616`
(`storedChartHeight_height_le`). The stored barcode output uses generator labels for finite
births and essential births and relation labels for finite deaths
(`barcodeOutputStored_finiteEndpoints_mem`, `barcodeOutputStored_essentialBirth_mem`), so
`storedDiagram_height_le` bounds all stored finite endpoints and essential births by `H₀^616`.
For diagrams with endpoints bounded by `H₀^616`, the direct rational threshold specification
bounds pair, deletion and essential costs and every listed threshold by `H₀^1234`
(`rationalThresholdCosts_height_le`, `rationalThresholdList_height_le`). Their chart-normalized
cost entries have height at most `H₀^1542` when the first chart coordinate has height at most
`H₀^306` (`rationalThresholdNormalizedCosts_height_le`). If the selected threshold is finite
under the same first-coordinate bound, its chart-normalized value has height at most `H₀^1542`
(`rationalThresholdNormalizedValue_height_le`). The numerator and denominator `Nat.log2` of a
rational with height at most `H₀^c` are each at most `c * (Nat.log2 H₀ + 1)`
(`rationalHeight_num_den_log2_le`, `rationalSliceHeight_num_den_log2_le`); the slice bounds
therefore use the single uniform exponent `1542`. These exponents are independent of the
numbers of generators and relations.

### Stored evaluation of the rational F₂ slice matching distance

`RationalSliceMatching.computeStored` checks both raw presentations. Its validation error or
exact value agrees with `compute` (`computeStored_value_eq`). The stored order gives priority to
the zero-shear lower and upper axis points when present, in that order. A tie can therefore
select a different maximizing point. For validated inputs, `runStored_value_eq` preserves the
maximum and `runStored_correct` identifies its embedding with the slice matching distance of
the presented modules.

For computation without the module semantics, import
`TDA.Persistence.RationalSliceStoredKernel`. In `RationalSliceMatching.Stored`, `compute`
returns `none` on invalid graded support. On success it returns an `Entry` with the exact
value, chart classification, chart point and optional finite and essential index pairs.
`Entry.report` retains the first three fields and the presence of a matching.
`observe_computeStored` identifies this computation on `encode I` with the observation of
the winning evaluation in `computeStored I`, with a validation error mapped to `none`.
`observe_evaluateCandidateStored` and `observe_runStored` preserve the same data at any
rational point and at the stored maximum respectively. The theorem
`computeStored_report_of_eval` transports any successful standalone report to the four
public projections in `Result.report` without evaluating the search again.

`candidateFormsStored_perm` and `candidatePointsStored_perm` preserve the two lists up to
permutation. The enumeration combines distinct scaled branch differences and intersects
representatives of proportional cuts. `chartDiagramStored_eq`, `evaluateCandidateStored_eq`
and `candidateValueStored_eq` hold at every rational point. The integer search stores each
assignment with its cost. `IntegerBottleneck.twiceCostStored_eq` and
`IntegerBottleneck.runStored_eq` preserve the cost and the entire search result.

`runStored_winner_spec`, `runStored_winner_mem`, `runStored_winner_value` and `runStored_maximal`
identify an attaining evaluation in the original list. `runStored_chartPoint_classification`
distinguishes positive lines from the two axis limits. `runStored_witness_cost` gives the
normalized cost of the returned matching. By `runStored_matching_eq_none_iff_value_top` and
`runStored_value_top_iff`, a matching is absent exactly when the coefficient cokernels have
different dimensions. `runStored_embedded_permuteRowsColumns` preserves the embedded value
under independent permutations of each presentation's rows and columns.

`RationalSliceMatching.polynomialRunCounted` evaluates the stored polynomial slice-matching
search and returns its result with a counter; `polynomialRun` is its first projection by `rfl`.
For `n` equal to the total number of generators and relations in both stored presentations,
the raw form list has exactly `64 * n^4 + n + 6` entries. It keeps duplicate branches,
differences and cuts, normalizes each entry, computes the box bound once, and scans unordered
line pairs with nested folds over that one list. It does not build a list of pairs or points.
Each visited intersection computes both counted barcode outputs, the counted rational
threshold bottleneck, the chart normalization and the running maximum with its point.

The counter of `polynomialFormsCounted` is at most `1024 * (n + 1)^4`
(`polynomialFormsCounted_count_le`). The pair-operation counter is at most
`33554432 * (n + 1)^8` (`polynomialPairsCounted_pair_count_le`); its exact unordered
position-attempt tally is `forms.length * (forms.length - 1) / 2`. For one candidate, its
score and running-maximum comparison together cost at most `268435456 * (n + 1)^3`
(`polynomialCandidateCounted_count_le`); the candidate-stage counter is at most
`281474976710656 * (n + 1)^11` (`polynomialPairsCounted_candidate_count_le`). The total
counter is at most `562949953421312 * (n + 1)^11` (`polynomialRun_count_le`). These
inequalities bound the counters returned by the counted definitions. Charges cover rational
operations, stored accesses, and list traversals that include append, filter, and array
construction; grade and coefficient access are unit cost. A charge can exceed the number of
operations at its site.

For every validated input, `polynomialRun_value_eq_run` identifies the polynomial evaluator's
value with `run`. `polynomialRun_winner_spec` proves that the returned chart point comes from a
visited line pair, belongs to `candidatePoints`, and has the returned value. Equal maxima can
give the two traversals different chart points. `polynomialRun_correct` gives the semantic
slice-matching distance from this value. `polynomialCandidateScore_value_eq_candidateValue`
identifies each counted score with its public candidate value. `polynomialRun_witness_cost`
gives an exact-oracle matching at the polynomial evaluator's returned chart point and
identifies its normalized cost with the returned value whenever that value is finite.
`polynomialRun_threshold_witness` gives, for a finite returned value, the counted threshold
backend's checked perfect matching and essential bijection on `polynomialRunDiagrams X`; the
backend value divided by `polynomialRunNormalization X` is the returned value.
`polynomialInputSize_encode` (`simp`, by `rfl`) expresses `n` for an encoded raw input as its
total number of generators and relations, and `storedGradeHeightBound_encode_iff` expresses
the grade height hypothesis of `polynomialPath_height_le` on the raw grades.
`polynomialTwoGenerator_polynomialRun_value` and `polynomialBoundary_polynomialRun_value`
evaluate the polynomial evaluator on two fixtures through `polynomialRun_value_eq_run`.
`polynomialTwoGeneratorInput : RawInput`,
`polynomialTwoGeneratorValidated : ValidatedInput`, and `polynomialTiedInput : RawInput` are
the named inputs for the two-generator and tied-cost fixture statements.

Both the raw and normalized forms lists have length `64 * n^4 + n + 6`.
`polynomialRawFormsStage_forms_eq` identifies the counted raw output with
`polynomialRawForms`; `polynomialFormsCounted_forms_eq` identifies the normalized
output with its map. `storeRectColumns_storage_lengths` gives `g` outer slots and
`r` entries in each stored column. `polynomialRectColumnsStorageEntries_eq` gives
`g + g * r` slots for one input matrix. `polynomialCountedBarcodeStorageEntries_le`
bounds each barcode stage's listed storage by `2 * (g + r)^2 + 9 * (g + r)` entries.
The list includes the block and reduced matrices, event, owner and pivot vectors,
pivot data lists, and the finite and essential barcode outputs.
`polynomialCountedBarcodeOutput_size` bounds the two output list lengths together by
`2 * (g + r)` for each side.

`polynomialFiniteCostTableArray_storage_lengths` gives the sizes of the bar arrays
backing the cost table as the off-diagonal list lengths `p` and `q`.
`polynomialTreeGrowthPartner_length` gives `p + q` slots for the returned partner table.
`polynomialCandidateGrowthMemoryTrace_state` gives six arrays of `p + q` slots and
a bound of `p + q` edges on each stored path at each recorded growth-call input.
`polynomialRunWorkingSetEntries_le` bounds the sum of the forms, matrix, barcode and
partner-table lengths, the bar arrays backing the cost table, and the arrays and paths of
reached growth-call inputs by `4096 * (n + 1)^4`. Buffers internal to list primitives,
intermediate versions inside one step, and recursion frames are outside this sum.
The evaluator streams form pairs; `polynomialStream_member_iff_candidatePoints` identifies
the points that `Stored.meet` returns, with the computed box bound, for pairs of its normalized
forms with `candidatePoints`.

`polynomialPath_height_le` bounds every rational on the evaluator path by `H^1542` when input
grade coordinates have height at most `H` and `2 ≤ H`. Its numerator and denominator
logarithms are bounded by `1542 * (Nat.log2 H + 1)` through
`polynomialPath_num_den_log2_le`. `polynomialFormConstructionOnPath` lists the grade,
branch, difference and cut-coefficient intermediates, and `polynomialRadiusRationalOnPath`
lists the radius-fold intermediates. `polynomialRationalOnPath_covers_formConstruction` and
`polynomialPath_covers_radiusConstruction` place those values on the path;
`polynomialRationalOnPath_covers_rawForm`, `polynomialRationalOnPath_covers_normalizedCut`,
`polynomialRationalOnPath_covers_pairComputations`, and `polynomialRationalOnPath_covers_meet`
cover raw and normalized forms and every line-pair computation. The candidate chart, diagram
cost, score and running comparison values are covered by
`polynomialRationalOnPath_covers_candidateChart`,
`polynomialRationalOnPath_covers_candidateCosts`,
`polynomialRationalOnPath_covers_candidateScore`, and
`polynomialPath_covers_runningComparisonScore`. Rational costs in best slots, update
and scan prefixes, and the final matching scan come from table edges. The matching
value is zero when the final scan returns no rational cost. The essential paired suffix
maximum is zero or a cost of two original birth occurrences. For equal essential birth
list lengths, the full paired maximum is the evaluated essential maximum.
`polynomialStoredLength_log2_le` bounds one plus each length in
`polynomialRunStoredLengths` after applying `Nat.log2`. The same bound
`64 + 11 * Nat.log2 (n + 2)` holds for the named arrays and paths of a reached
growth-call input (`polynomialReachedGrowthLength_log2_le`), the returned attempt tally
(`polynomialPairAttempts_log2_le`), the forms, pair-operation and accumulated
candidate-operation counters (`polynomialStageCounters_log2_le`), and the total
counter (`polynomialRunCounter_log2_le`).
`polynomialCandidateBarcodeLengths_log2_le` bounds the logarithm of one plus the sum
of the finite and essential output lengths across both diagrams.
The rational path uses direct operations on individual rationals and never forms a
common denominator for the input.

`polynomialFamilyInput n` has `n / 2` generators and `(n + 1) / 2` relations on one side,
with the other side empty. The block is an identity matrix with a zero extra relation row when
`n` is odd, so members with `n ≥ 2` have finite bars at the named chart `(0, 0)`.
`polynomialFamily_lineCount` gives its exact raw line count `64 * n^4 + n + 6`, and
`polynomialFamily_pairCount` and `polynomialFamily_pairAttempts` give the exact unordered
position-pair count and the attempt tally of the actual nested fold. The size-zero member's
forms counter is 83, and `PolynomialFamilyFixture.family_zero_run_evaluates` kernel-checks its
full result `(0, (1, 1))` and total counter 347. At size two, the family fixtures check forms
counter 15990 and candidate score `(1/2, 545)` at `(0, 0)`.

For rational event heights over a field with decidable equality,
`Reduction.PresentationBarcode.eventOrderStored_get` and `blockRows_eq` identify the event
vector and block matrix entries. `Reduction.columnPivotStored_eq`, `reduceRows_eq`,
`pivotPairsStored_eq` and `essentialIndicesStored_eq` compare the row operations and extracted
indices with the chronological reducer on every square input. `barcodeOutputStored_eq`
preserves both output lists of the rectangular presentation, including multiplicities.

`Reduction.Counted.countedReduceColumns` reduces columns in order with a pivot-owner table;
`Reduction.Counted.reduceColumns` is its result projection by `rfl`. For every square matrix
over a field with decidable equality, `countedReduceColumns_read_eq_reduced` and
`countedPivotData_eq_reference` identify the reduced matrix, pivot pairs and essential indices
with the chronological reducer. The reduction counter is bounded by `64 * (m + 1)^3`, and
the pivot-data counter by `96 * (m + 1)^3`. `Counted.PresentationBarcode.countedEventOrder`
counts insertion-sort comparisons, and `countedBlockTable` fills the ordered block matrix once.
`countedBarcodeOutput_eq` identifies its output with `PresentationBarcode.barcodeOutput` for
every input; the event-order and block-table counters are each bounded by `32 * (g + r + 1)^2`,
and the combined output counter by `256 * (g + r + 1)^3`. The cost model charges one tick per
loop iteration, field operation, and stored-table read or write; each vector access is one
operation by assumption. `PresentationBarcode.Event` aliases `PresentationBarcode.Label`, and
`Counted.vector_get_ofFn` exposes the value of a stored vector built by `Vector.ofFn`.
The matrix proof names also include `reduceColumns_eq_counted_projection`,
`scanColumnPivot_eq_stored`, `scanColumnPivot_eq`, `addScaledColumn_apply`,
`countedReduceColumns_count_le` and `countedPivotData_count_le`. The presentation proof names
also include `countedEventOrder_eq`, `countedEventOrder_count_le`,
`countedBlockTable_count_le`, `countedBarcodeOutput_count_le`, `countedBlockTable_read_eq`,
`countedBlockPivotData_eq_stored` and `countedBarcodeOutput_eq_stored`.
`TDA.Persistence.Reduction.Counted.Examples.twoCancellationFixture_evaluates` and
`TDA.Persistence.Reduction.Counted.Examples.edgeFixtures_evaluate` check the
two-cancellation, zero-column and zero-dimensional outputs and counters `132`, `27` and `0`.
`TDA.Persistence.Reduction.Counted.PresentationBarcode.Examples.sharedRelationFixture_evaluates`
checks the shared-relation barcode `[(0, 1/2)]`, no essential births, and counter `463`.
`nonunitCancellationFixture_evaluates` checks the rational matrix `!![1, 2; 2, 3]`: it returns
the two bars `[(0, 1), (0, 1)]`, exercises the actual `-3/2` reducer cancellation with reduced
coefficient `1/2`, and applies the counted matrix and barcode correctness theorems.

### Finite interleaving certificates for validated presentations

Import `TDA.Persistence.InterleavingComplexity.Certificate`. In
`TDA.Persistence.InterleavingComplexity`, for validated presentations `X Y` the matrix
`D X : Matrix (G X) (R X) F` over `F = ZMod 2` is the transpose of the stored coefficients:
generator occurrences index its rows and relation occurrences its columns. `gen X` and `rel X`
are the real grades of `X.toMatrixPresentation`. `fits ε s t A` holds when every nonzero entry
`A i j` satisfies `t i ≤ translation ε (s j)`. A `Cert X Y` consists of six matrices acting on
columns: generator lifts `A`, `B`, relation lifts `U`, `V`, and doubled-shift witnesses `H`, `K`.
`ValidAt ε X Y w` is the conjunction of `fits ε` for `A` (from `gen X` to `gen Y`), `B`, `U`
(from `rel X` to `rel Y`) and `V`, `fits (ε + ε)` for `H` (from `gen X` to `rel X`) and `K`, and
the equations `A * D X = D Y * U`, `B * D Y = D X * V`, `B * A + 1 = D X * H` and
`A * B + 1 = D Y * K`. `ValidAt.intro` assembles the ten conditions, and `ValidAt.fits_A`,
`fits_B`, `fits_U`, `fits_V`, `fits_H`, `fits_K`, `A_mul_D`, `B_mul_D`, `B_mul_A_add_one` and
`A_mul_B_add_one` project them. `Cert.swap` exchanges `A`/`B`, `U`/`V` and `H`/`K`;
`Cert.swap_swap` and `ValidAt.swap` show it is an involution preserving validity.

The fixtures in `TDA.Persistence.InterleavingComplexity.CertificateExamples` check a
two-generator, one-relation presentation against a one-generator presentation without relations
at shift `1`: the relation born at `(2,2)` passes (`asym_two_validAt`) and the same matrices fail
with the birth at `(3,3)` (`asym_three_not_validAt`). `asymCert_equations` gives the four
matrix equations of that certificate for every nonnegative birth. `asymRaw_negative_rejected`
shows that `validate` rejects the same row born at `(-1,-1)`, and `asymRaw_two_accepted` that it
returns the fixture born at `(2,2)`. `empty_validAt` covers two empty presentations at every
shift and `single_validAt` a one-occurrence self-certificate at shift `0`.

### Prescribed binary dot products for three-literal clauses

Import `TDA.Persistence.InterleavingComplexity.OneTest`. A `Formula n m` lists three signed
literal occurrences per clause over `n` variables. A literal is a variable and the Boolean
value that makes it true. `Sat φ` requires at least one true occurrence in each clause.
`OneTest a d b` records the support masks `allowA` and `allowB` and the required product
entries `must`. `Feasible T` asks for an `a × d` matrix and a `d × b` matrix over `F = ZMod 2`
with zeros outside the support masks and product one at each required entry.

`tests φ` constructs a `OneTest (n + 2) (2 * n + 1) (1 + 3 * n + m)` with one row per variable
and two additional rows for the assignment and guard. Each clause uses the union of its
literal coordinates as its support. `tests_iff φ` states `Feasible (tests φ) ↔ Sat φ` for all
`n` and `m`, including empty formulas, repeated literals and unused variables.

### Fibers of validated presentations as supported columns

Import `TDA.Persistence.InterleavingComplexity.Fiber`. For a validated presentation `X`,
`P X` is `X.toMatrixPresentation.toPresentation`. A column `v : α → F` is `live b p v` when
every nonzero entry `v i` has `b i ≤ p` (`live.mono`, `live.add`). `pack X p v hv` and
`packRel X p w hw` are the vectors of the free generator and relation fibers at `p` with these
columns (`pack_apply`, `packRel_apply`, `pack_injective`); `eq_pack` and `eq_packRel` show that
every fiber vector is such a pack, with live columns by `live_val` and `live_val_rel`, and
`structureMap_pack` and `structureMap_packRel` keep the column along `p ≤ q`.
`relationMap_generator` sends an available relation generator to its coefficient row,
`live_mulVec` keeps liveness under `D X *ᵥ ·`, and `relationMap_packRel` identifies the
relation map on `packRel X p w hw` with `pack X p (D X *ᵥ w) (live_mulVec w hw)`. The class
`cls X p v hv : X.presentedModule.obj p` is the cover image of `pack X p v hv`. `cls_zero_iff`
states `cls X p v hv = 0 ↔ ∃ w, live (rel X) p w ∧ D X *ᵥ w = v`, `cls_eq_iff` the same for
`v + u` and equality of two classes, and `cls_surjective` that every element of
`X.presentedModule.obj p` is a class.

The fixtures in `TDA.Persistence.InterleavingComplexity.FiberExamples` use two generators born
at `(0,0)` and the rows `(1,1)`, `(1,1)`, `(0,0)` born at `(1,0)`, `(1,0)`, `(0,0)`
(`rel_fiberFixture`, `rel_fiberFixture_eq`, `rel_fiberFixture_le`, `fiberFixture_mulVec`; the
unit column `e j` is live at every `p` with `0 ≤ p` by `e_live`, and `pt a b` is nonnegative
when `0 ≤ a` and `0 ≤ b` by `pt_nonneg`). The two singleton classes differ at every `0 ≤ p` not above `(1,0)`
(`singleton_classes_ne`), in particular at `(0,0)` and at `(0,1)`
(`singleton_classes_ne_origin`, `singleton_classes_ne_incomparable`), and agree at `(1,0)`
(`singleton_classes_eq_at_birth`, with `row0_live`). `duplicate_rows_cancel` and
`zero_row_image` (with `dup_live` and `zeroRow_live`) give zero relation images. At `(-1,0)` both
free fibers are zero (`empty_free_fibers`) and so is the presented fiber (`empty_fiber`);
`emptyInput_fiber` shows that every fiber of the input without generators or relations is zero.

### Shifted morphisms of validated presentations as supported lifts

Import `TDA.Persistence.InterleavingComplexity.MapLift`. `MapAt ε X Y` is the type of morphisms
`X.presentedModule ⟶ (shift ε).obj Y.presentedModule`. `Respects ε X Y A` holds when
`fits ε (gen X) (gen Y) A` and some `U : Matrix (R Y) (R X) F` with `fits ε (rel X) (rel Y) U`
satisfies `A * D X = D Y * U`. `Represents ε X Y A f` holds when, for every grade `p` and every
column `v` with `hv : live (gen X) p v`, there is `hw : live (gen Y) (translation ε p) (A *ᵥ v)`
with `(f.app p).hom (cls X p v hv) = cls Y (translation ε p) (A *ᵥ v) hw`. `lift_map` gives,
for every `f : MapAt ε X Y`, a matrix `A` with `Respects ε X Y A ∧ Represents ε X Y A f`;
`descend_map` gives, for every `A` with `Respects ε X Y A`, some `f` with
`Represents ε X Y A f`. `represents_zeroIso_inv X` shows that `1` represents
`(zeroIso X.presentedModule).inv` at shift `0`.

Supporting results: `live_mulVec_of_fits` (a matrix whose support fits `ε` sends columns live at
`p` to columns live at `translation ε p`), `live.smul`, `live_single`; `cls_congr`, `cls_add`,
`cls_smul` and `cls_structureMap` (classes are linear in the column and natural in the grade);
`birth_eq_pack` and `birth_eq_packRel` (free generators at their births are packs of unit
columns); `colMap A hA`, the morphism from the free generator module sending each live column `v`
at `p` to the class of `A *ᵥ v`, with `colMap_app_pack`; and `represents_of_cover_comp`
(a morphism whose composite with the cover is `colMap A hA` is represented by `A`).

The fixtures in `TDA.Persistence.InterleavingComplexity.MapLiftExamples` (with `liftSource_D`,
`liftTarget_D` and `glued_mulVec`) check, at shift `1`, a source generator at `(0,0)` with the
relation `[1]` at `(1,1)` and a target generator at `(1,1)`: `A = [1]` is rejected when the
target relation is born at `(3,3)` (`lift_late_relation_rejected`) and accepted with `U = [1]`
when it is born at `(2,2)` (`lift_timely_relation_accepted`, `lift_timely_descends`).
`identity_at_zero` checks the identity at shift `0`. `unit_columns_same_map` shows that the two
unit columns into two generators glued by two repeated rows (`glued`, whose matrix action is
`glued_mulVec`) represent the same nonzero morphism, so lifts are not unique; the first column
respects the shift by `unitFirst_respects`, and `empty_descends` covers the presentations
without generators or relations at every shift.

### Finite certificates and coordinate interleavings

Import `TDA.Persistence.InterleavingComplexity.Equivalence`. For every `ε : ℝ≥0` and validated
presentations `X Y`, `cert_iff ε X Y` states
`(∃ w : Cert X Y, ValidAt ε X Y w) ↔
Nonempty (CoordinateInterleaving ε X.presentedModule Y.presentedModule)`.
`composite_iff` is the one-sided step: for `f` represented by `A` and `g` represented by `B`,
`f.app p ≫ g.app (translation ε p)` equals the structure map to the twice-translated grade at
every `p` exactly when `B * A + 1 = D X * H` for some `H` with `fits (ε + ε) (gen X) (rel X) H`.
`translation_translation` identifies `translation ε (translation ε p)` with
`translation (ε + ε) p`.

The fixtures in `TDA.Persistence.InterleavingComplexity.EquivalenceExamples` check that the
empty presentations are interleaved at every shift (`empty_interleaved`). At shift `0`, for the
free modules of ranks `1` and `2` born at `(0,0)` with the inclusion and the projection, the first
composite equation holds (`first_equation_passes`) and the second fails
(`second_equation_fails`); no certificate exists (`free_ranks_no_certificate`), so the modules
are not `0`-interleaved (`free_ranks_not_interleaved`). At shift `1`, one generator born at
`(0,0)` with two identical unit rows born at `(2,2)` has a valid certificate against the empty
presentation (`twoRows_validAt`, `twoRows_interleaved`), and with both rows born at `(2,3)` no
certificate is valid (`twoRows_late_no_certificate`); `twoRows_D_mul` evaluates its relation
matrix on a column.

### Rational certificate checker at shift one

Import `TDA.Persistence.InterleavingComplexity.Check`. For validated rational presentations
`X Y`, `bits X Y` is the number of entries in `Cert X Y` as given by `bits_eq`.
`encode` lists the entries of A, B, U, V, H and K in that order, row-major within each matrix,
with coefficient zero encoded as false and one as true. `encode_length` establishes the exact
length required by `decode`. The inverse laws are `decode_encode` and `encode_decode`.
`bits_le` bounds the number of bits by twice the square of the total generator and relation
occurrence count across both presentations.

`checkOne I w` validates the two raw presentations in `I`, requires an exact-length list
`w`, checks support in both rational coordinates at shifts one and two and verifies the four
matrix equations over F₂. `checkOne_witness_iff` characterizes acceptance by successful
validation and `ValidAt 1` of the decoded certificate. `checkOne_length` gives the exact
length of any accepted list for those validated inputs. `checkOne_iff` characterizes existence
of an accepted list by `oneYes I`, meaning successful validation and existence of a coordinate
one-interleaving of the resulting presented modules.

### Rectangular inverse completion

Import `TDA.Persistence.InterleavingComplexity.Completion`. Given
`L : Matrix (Fin t) (Fin (t + u)) F` and `R : Matrix (Fin (t + u)) (Fin t) F` with
`L * R = 1` over `F = ZMod 2`, `complete_corner` gives square matrices `A` and `B`
of size `t + u` with both `B * A = 1` and `A * B = 1`. The first `t` rows of `A`
are exactly `L`, and the first `t` columns of `B` are exactly `R`, indexed by
`Fin.castAdd u`. The theorem includes `t = 0` and `u = 0`.

### Two-sided zero-pattern inverse tests

Import `TDA.Persistence.InterleavingComplexity.Corner`. A `Mask n` has two Boolean masks,
`banF` and `banG`; a `true` entry forbids the corresponding matrix entry. `InverseOK M` asks for
square matrices `A` and `B` over `F = ZMod 2` with both `B * A = 1` and `A * B = 1`, while
respecting the two masks. `dim a d b` is `(a + b) + 1 + d + (a + b) * (a + b)`, and executable
`corner T` encodes a `OneTest a d b` at that size. `corner_iff T` proves
`InverseOK (corner T) ↔ Feasible T`.

The fixtures in `TDA.Persistence.InterleavingComplexity.CornerExamples` check zero outer size,
zero data with a required or free cell, a feasible 2×2 partial product, repeated product
entries, and a regression where a required-cell slack is allowed on both sides.

### Finite presentations of categorical colimits

`GradedFree.FinitelyPresented` remains the existence of a finite graded-free
generators/relations presentation. `Presentation.cokernelPresentation` adjoins
the lifted source generators to the target relation occurrences, and
`Presentation.biprodPresentation` takes disjoint unions of both original
occurrence families. Their comparison isomorphisms identify these constructed
presentations with the actual categorical cokernel and binary biproduct; cover,
quotient, and inclusion laws expose how the canonical maps act on the chosen
presentations. Consequently,
`finitelyPresented_cokernel` and `finitelyPresented_biprod` prove closure for
actual categorical objects over any ring and preorder in the compatible
presentation universes. Repeated grades remain distinct occurrences, and empty
families or redundant relations are allowed.

`pushoutCokernelComparison` identifies the actual pushout with the cokernel of
`biprod.lift f (-g)`, using Mathlib's cokernel characterization of a pushout in
an abelian category. `finitelyPresented_pushout` therefore proves finite
presentation of actual pushouts from finite presentation of the three input
objects, with no closure certificate supplied by the caller. For a
rank-exact sequence over a field indexed by a partial order `P : Type` in
universe zero, `IsRankExact.pushout_finitelyPresented`
reuses `IsRankExact.pushout` and derives pointwise finite-dimensionality of the
new left object from its finite presentation. Pullback and composite-kernel closure are
proved in the next two subsections (`IsRankExact.pullback_finitelyPresented`,
`IsRankExact.comp_finitelyPresented`). These closure laws are standalone results: the
signed-stability proof obtains its finite resolutions by finite-grid Kan reconstruction and
does not consume them.

`FinitePresentationColimitsExamples` checks a nonzero quotient and actual
pushout, an empty/zero boundary, repeated grades with a genuine relation, a
redundant relation, and the arbitrary-field rank-exact consumer. It also
applies the cokernel theorem to the nonzero relation map between free modules
born at grades `0` and `2` (distinct for `n > 0`).
The constructions and their scope are summarized in the
[finite-presentation closure digest](math/multiparameter-foundations.md#finite-presentation-closure).

### Finite presentations of exact extensions and pullbacks

The field-side closure results of this and the next subsection, and
`IsRankExact.pushout_finitelyPresented` above, are stated for `P : Type`, modules in
`PModule.{u,0,u}` and presentations with index carriers in `Type 0`
(`GradedFree.FinitelyPresented.{u,0,0}`); a `FinitelyPresented.{u,0,u}`
witness is lowered to `{u,0,0}` by
`GradedFree.finitelyPresented_lowerIndexUniverse`. Let `k` be a field,
`P : Type` a partially ordered type, and
`0 → L → M → N → 0` a pointwise short exact row of persistence modules. If
`L` and `N` are finitely presented, `IsPointwiseShortExact.finitelyPresented_middle`
proves that `M` is finitely presented. The row is assumed pointwise exact in
each fiber; the result does not require pointwise finite-dimensionality or rank
exactness of the original row.

The proof chooses a finite presentation of `N` and pulls the quotient map back
along its free cover. The resulting row onto the finite graded-free module
splits because the free generators lift through the original quotient. Its
middle object is therefore finitely presented by closure under biproducts.
The lifted relation map then has image equal to the kernel of the projection
to `M`, and that projection is an epimorphism. Exactness identifies `M` with
the actual categorical cokernel of the lifted relation map. The relation map
need not be injective.

Given `π : M ⟶ N` in a pointwise short exact row and a map `f : T ⟶ N`, write
`S := Limits.pullback π f` for the actual categorical pullback.
`IsPointwiseShortExact.pullbackInclusion` and its projection laws give the
canonical ordinary short exact row `0 → L → S → T → 0`.
`IsPointwiseShortExact.finitelyPresented_pullback` proves finite presentation
of `S` from finite presentation of `L` and `T`.
For a rank-exact deflation, `IsRankExact.pullback_finitelyPresented` also proves
that the actual kernel of the pullback projection is finitely presented and
that its canonical kernel row is rank exact. Its only presentation inputs are
`L` and `T`; pointwise finite-dimensionality of `T` is derived from its finite
presentation. Closure for kernels of composites of deflations is not part of
this result.

`FinitePresentationPullbackExamples` checks the ordinary extension and
rank-exact pullback on the repeated-grade presentation with a genuine relation,
over an arbitrary field and with the smallest presentation-index universe. It
also checks the empty-presentation zero case. On the non-split row given by
the genuine relation, with both outer terms nonzero, it applies the extension
theorem and the pullback of the quotient map along itself, which contains a
pair with distinct coordinates.
The split-pullback argument and its hypotheses are summarized in the
[finite-presentation closure digest](math/multiparameter-foundations.md#finite-presentation-closure).

### Finite presentations of composite kernels

Over a field and a partially ordered index type `P : Type` (universe scope as in the previous
subsection), for any composable maps
`π : M ⟶ N` and `σ : N ⟶ O`, `kernelCompIsoPullback` identifies the actual
categorical kernel of `π ≫ σ` with the actual pullback of `π` along
`kernel.ι σ`. Its first and second projection laws and its inverse inclusion
law expose the comparison without unfolding its construction. The comparison
itself needs no exactness, finite-presentation, or epimorphism hypotheses.

Now suppose the maps occur in rank-exact rows
`0 → L → M --π→ N → 0` and `0 → K → N --σ→ O → 0`. If the original left
terms `L` and `K` are finitely presented, `IsRankExact.comp_finitelyPresented`
proves finite presentation of the actual categorical kernel of the composite
and rank exactness of its canonical kernel row. The proof transfers `K` to the
actual kernel of `σ`, applies finite presentation of actual pullbacks, and
transports the result along `kernelCompIsoPullback`. The unchanged middle and
right objects retain their presentation witnesses for callers working in the
original finite-presentation subcategory; the theorem itself takes only the
two original left-term presentations. It does not require finite presentation
of the new composite kernel as an input. This result covers kernels of
composites of rank-exact deflations, not kernels of arbitrary maps. The actual
pullback closure is exposed separately by
`IsRankExact.pullback_finitelyPresented`.

`FinitePresentationCompositeKernelExamples` checks the result over an arbitrary
field using the repeated-grade presentation with a genuine relation, including
a nonzero fiber of the actual composite kernel, and the empty/zero case. A
second consumer composes two split deflations whose rows have nonzero outer
terms and exhibits a composite-kernel vector outside the kernel of the first
deflation.
The kernel comparison and its finite-presentation scope are summarized in the
[finite-presentation closure digest](math/multiparameter-foundations.md#finite-presentation-closure).

### Pushouts of rank-exact sequences

Let `0 → L --ι→ M --π→ N → 0` be rank exact over a field, with partial order
`P : Type` in universe zero, and let `f : L ⟶ L'` have pointwise
finite-dimensional fibers in the new left term `L'`. This pushout result has no
finiteness assumption on `P`. `IsPointwiseShortExact.pushoutQuotient` defines the quotient map
from the actual categorical pushout by applying `π` on `M` and zero on `L'`.
`IsPointwiseShortExact.pushout_pointwise` proves that this quotient and the
canonical map from `L'` form a pointwise short exact row. `IsRankExact.pushout`
also proves that the pushout fibers are finite dimensional and that the new
row is rank exact. Each middle fiber is finite dimensional because the actual
`ModuleCat` pushout is a quotient of `M(p) ⊕ L'(p)`.

For rank additivity, the proof lifts a quotient vector killed by a structure
map through the original rank-exact row with a lift killed at the same grade,
then maps that lift into the pushout. `RankExactPushoutExamples` checks the
theorem on a nonzero pushout of a split sequence with zero left term. It also
pushes the nonzero left term of a split row out along a nonzero truncation map,
and exhibits a pushout vector that dies at a later grade while its quotient
image is nonzero. This closure result supplies
the pushout part of the rank-exact theory; the remaining exact-structure laws
are separate results.

`FinitePresentationLifting` proves that maps from a presented module lift through
a natural transformation surjective at generator grades and injective at relation
grades. With bijectivity at generator grades, the lift is unique. For coordinatewise
real indices, import `RealCoordinates` and use `open scoped TDA.Persistence` to
select the preorder category; rectangles and finite grids already import it.
`CoordinateInterleaving` supplies actual diagonal-shift witnesses and their
composition laws. `GradedFree.CrossData` specifies shared shifted generators
and primitive homogeneous relations. `CrossData.quotientInterleaving` constructs
the interleaving of the resulting cross-presented quotients, over any ring;
`CrossData.interleavingOfIso` transports it along presentation isomorphisms.
For finitely presented modules,
`GradedFree.finitelyPresented_interleaving_iff_crossPresentation` equates an
actual ε-interleaving with finite shared cross-presentation data and natural
isomorphisms to both modules. `Presentation.crossData` reconstructs the data
from any supplied presentations and interleaving; `crossDataLeftIso` and
`crossDataRightIso` prove the quotient identifications. `Presentation.presentedShiftIso`
also identifies the quotient of a shifted presentation with its shifted quotient.
For two finitely presented modules on `Fin n → ℝ`,
`GradedFree.finitelyPresented_distance_le_iff_interleaving` identifies a finite
distance bound with an interleaving at that exact parameter. Finite distances
are attained, admissible parameter sets are closed, and distance zero is
equivalent to natural isomorphism, over any ring and including dimension zero.
`GradedFree.FinitePresentationIsoClasses` equips their natural-isomorphism classes
with an `EMetricSpace` whose extended distance agrees with the module distance.
See [attainment and separation](math/multiparameter-closure.md) and
[the constructions and their scope](math/multiparameter-foundations.md).

For a ring and `n : ℕ`, `CoordinateShift.shift` evaluates a module on `Fin n → ℝ` at `a + ε·1` for a
finite nonnegative parameter. A `CoordinateInterleaving ε M N` consists of natural maps `M → N[ε]`
and `N → M[ε]` whose two composites are the structure maps to `M[2ε]` and `N[2ε]`, and
`CoordinateInterleaving.zeroEquivIso` identifies zero interleavings with natural isomorphisms.
`coordinateInterleavingDistance` is the extended infimum of the admissible finite parameters; an
empty parameter set has distance infinity. `coordinateInterleavingDistance_eq_zero_of_iso` shows
that naturally isomorphic modules have distance zero, while
`coordinateInterleavingDistance_congr` gives invariance under natural isomorphisms in both
arguments. `coordinateInterleavingDistance_comm` gives symmetry, and
`coordinateInterleavingDistance_triangle` gives the extended triangle inequality. For a finitely presented
source, `GradedFree.finitelyPresented_exists_finite_postcomp_tests` gives a finite set of generator
and relation grades at which bijectivity of a natural map induces a bijection on maps out of the
module, and `GradedFree.finitelyPresented_exists_pos_postcomp_shiftLE_bijective` combines this test
set with a finitely presented target's finite critical coordinates so that `Hom(M,N[ε]) → Hom(M,N[ε+δ])` is bijective
for all sufficiently small `δ ≥ 0`. `CoordinateInterleaving.of_postcomp_lifting` is the algebraic
lowering step, taking the two surjections and the two injections as hypotheses; the
finite-presentation proof establishes all four. `FinitePresentationClosure` also proves
`finitelyPresented_interleaving_at_distance`, `finitelyPresented_distance_eq_zero_iff_iso`,
`finitelyPresented_interleaving_parameters_eq_Ici` and
`finitelyPresented_isClosed_interleaving_parameters`, and `FinitePresentationIsoClasses.edist_classOf`
identifies the descended distance on representatives. These statements include the zero ring, empty
presentations and `n = 0`.

The support and module constructors `finiteUpsetSupport` and `finiteUpsetModule` accept finite
indexed families `f : Fin m → Fin n → ℝ`, including empty families and `n = 0`. The module is
defined over a ring `k`. For `n > 0`, `finiteUpsetPairCost` for births `a` and `b` is
`max 0 (max_i (b i - a i))`, with value zero at `n = 0`. Given nonempty families
`f : Fin m → Fin n → ℝ` and `g : Fin l → Fin n → ℝ`, `directedFiniteUpsetCost` takes each
source birth's minimum cost to a
target birth, then the maximum over the source. `finiteUpsetInterleavingBound` is
the maximum of the two directed costs.
`finiteUpsetPairCost_le_iff` and `directedFiniteUpsetCost_le_iff` characterize the costs by
coordinate inequalities. `isUpperSet_finiteUpsetSupport` gives upward closure for every
finite birth family. `mem_finiteUpsetSupport_iff` and `mem_shiftedFiniteUpsetSupport_iff`
describe membership, while
`finiteUpsetInterleavingBound_le_iff_supports` characterizes the symmetric bound by the two
support inclusions. Over a field, `finiteUpsetCoordinateInterleaving_iff` identifies an
interleaving at `r` with this bound being at most `r`; applying the iff at the bound gives an
interleaving there. `coordinateInterleavingDistance_finiteUpsetModule_eq` proves the extended
distance equals the bound. Repeated births are allowed; they do not change the generated supports
or costs.
`FiniteUpsetInterleavingExamples` checks directed costs `0` and `2` for a two-birth family and the
origin, interleaving at `2`, non-interleaving at `0`, and distance `2`. The fixture inputs are
`twoBirths` and `originBirth`; `twoBirths_directed_costs`, `twoBirths_interleave_at_two`,
`twoBirths_do_not_interleave_at_zero`, and `twoBirths_distance_is_two` state the checks.

`CoordinateRealBridge.interleavingEquiv` identifies the real-indexed and one-coordinate interleaving
witness types, and `CoordinateRealBridge.distance_eq` identifies their distances. Some hypothesis is
needed for attainment and separation: over a field, `RealRay.distance_eq_zero` shows that
`k_[0,∞)` and `k_(0,∞)` have interleaving distance zero, `RealRay.not_nonempty_iso` that they are not
naturally isomorphic, and `RealRay.not_nonempty_zero_interleaving` that the zero distance is not
attained. (Informally, the closed ray is finitely presented and the open ray is not; this
ray-presentability remark is not formalized.) For
right-continuous real modules on finite critical grids with zero left tails and finite-dimensional
critical fibers, over a field, `FiniteConstructible.distance_le_iff_interleaving`,
`FiniteConstructible.interleaving_at_distance`, `FiniteConstructible.isClosed_interleaving_parameters`
and `FiniteConstructible.distance_eq_zero_iff_iso` give the one-dimensional attainment, closedness
and separation from the barcode isometry and an optimal finite matching; they do not prove the
multidimensional finite-presentation theorem. See
[finite-constructible closure](math/constructible-isometry.md#attainment-and-separation) and
[why the finite-presentation hypothesis matters](math/multiparameter-closure.md).

### Weak-pair rank erosion

For a task-oriented route through these results see
[choosing a result](math/rank-erosion.md#choosing-a-result).

For field-valued modules on `Fin n → ℝ` with pointwise finite-dimensional fibers,
`RankErosion ε M N` compares the ranks of `M(a−ε → b+ε)` with `N(a → b)` and
vice versa for every weak pair `a ≤ b`. Diagonal ranks are included, also for
`n = 0`. `rankErosionDistance` is the extended infimum of admissible finite radii;
it has zero self-distance, symmetry and the extended triangle inequality, none
of which needs a finiteness hypothesis.
`CoordinateInterleaving.rankErosion` derives the inequalities from actual
interleaving maps, and `rankErosionDistance_le_coordinateInterleavingDistance`
proves `dE ≤ dI` without an attainment assumption.

`no_coordinateInterleaving_of_rank_violation` turns one failed rank comparison
into an obstruction at that radius.
`radius_le_coordinateInterleavingDistance_of_rank_violation` gives a non-strict
lower bound; `radius_lt_coordinateInterleavingDistance_of_rank_violation` makes
it strict for original finitely presented modules, using the presentations for
pointwise finite dimensionality and for interleaving attainment.
`rankErosion_zero_iff` concerns erosion at radius zero, not the equation that its
infimum is zero, and makes no module-isomorphism claim. The current rank uses
`Module.finrank`; its intended scope is finite-dimensional fibers, not arbitrary
infinite-dimensional modules. `eRankOfStructureMap` (`TDA.Persistence.StructureMapERank`)
is the `ℕ∞`-valued image rank, `⊤` on an infinite-dimensional image; its composition
and four-point laws (`eRankOfStructureMap_trans_le_left`, `_trans_le_right`,
`_four_point`) need no finiteness, `rankOfStructureMap_eq_toNat_eRankOfStructureMap`
relates the two ranks for every module, and
`eRankOfStructureMap_eq_rankOfStructureMap_of_finiteDimensional` and
`eRankOfStructureMap_eq_rankOfStructureMap_of_finiteDimensional_source` identify
them on finite-dimensional images and source fibers.
`eRankOfStructureMap_le_eRankOfStructureMap_iff_of_finiteDimensional` equates the extended
and ordinary rank inequalities for two structure maps with finite-dimensional images,
possibly from different modules over the same field and grade preorder, with fibers in
the field's universe. `ERankErosion` and
`eRankErosionDistance` (`TDA.Persistence.ERankErosion`) are erosion and its
distance on the extended rank; their laws and
`eRankErosionDistance_le_coordinateInterleavingDistance` need no finiteness, and
`eRankErosion_iff_rankErosion` and `eRankErosionDistance_eq_rankErosionDistance`
identify them with `RankErosion` and `rankErosionDistance` on pointwise
finite-dimensional modules. For one parameter only (`TDA.Persistence.ERankQTame`),
`PModule.qTame_iff_eRankOfStructureMap_fromReal_ne_top` characterizes q-tame real
modules by finite extended ranks on strict pairs, `RealInterleaving.eRankOfStructureMap_ne_top`
is the local finite-image bound through a finite-dimensional middle fibre, and
`RealInterleaving.eRankErosion` and
`eRankErosionDistance_fromReal_le_realInterleavingDistance` transport the
interleaving bound across `CoordinateRealBridge.fromReal`.
For several parameters (`TDA.Persistence.CoordinateQTame`), `PModule.CoordQTame`
is q-tameness with strictness in every coordinate (`∀ i, a i < b i`, not the
product-strict `a < b`), equivalent to finite extended rank of every positive
diagonal shift (`PModule.coordQTame_iff_eRankOfStructureMap_translation_ne_top`)
and to `PModule.QTame` for one coordinate (`PModule.qTame_iff_coordQTame_fromReal`);
`CoordinateInterleaving.eRankOfStructureMap_ne_top` is the local finite-image bound,
and `CoordinateInterleaving.eRankOfStructureMap_ne_top_of_coordQTame` gives finite
extended rank across gaps above `2ε` when the other module is coordinatewise q-tame.
Erosion test domains are unchanged.
For finite graded simplicial homology (`TDA.Persistence.FiniteSimplicialErosion`),
`finiteSimplicialHomology_rankErosion`,
`rankErosionDistance_finiteSimplicialHomology_le_supGradeError` and
`eRankErosionDistance_finiteSimplicialHomology_le_supGradeError` bound erosion by
the grade error, and `finiteSimplicialHomology_rankErosion_failure_certificate`
turns a failed test into `ε < dE ≤ dI ≤ supGradeError`.
For the uniform translates of the tetrahedron-boundary witness
(`TDA.Persistence.FiniteSimplicialErosionTranslation`),
`RankResolutionDegreeTwoSimplicial.translatedHomology_not_rankErosion` exhibits
failed tests below `min |t-s| (1/2)` from actual structure maps, and
`RankResolutionDegreeTwoSimplicial.rankErosionDistance_translatedHomology` and
`RankResolutionDegreeTwoSimplicial.eRankErosionDistance_translatedHomology` give both
erosion distances exactly `ENNReal.ofReal (min |t-s| (1/2))`, equal to the interleaving
distance.
For independent signed coordinate translates
(`TDA.Persistence.FiniteSimplicialErosionCoordinateTranslation`),
`RankResolutionDegreeTwoSimplicial.coordinateTranslatedHomology_not_rankErosion` exhibits
failed tests below `min (max |v 0 - u 0| |v 1 - u 1|) (1 / 2)`, and
`RankResolutionDegreeTwoSimplicial.rankErosionDistance_coordinateTranslatedHomology` and
`RankResolutionDegreeTwoSimplicial.eRankErosionDistance_coordinateTranslatedHomology` give
both erosion distances exactly that value, equal to the interleaving distance.
For signed delays of one positive scaling
(`TDA.Persistence.FiniteSimplicialErosionScaledTranslation`),
`RankResolutionDegreeTwoSimplicial.scaledTranslatedHomology_not_rankErosion` exhibits
failed tests below `min |t - u| (scaledLifetime s / 2)` at the longer arm, and
`RankResolutionDegreeTwoSimplicial.rankErosionDistance_scaledTranslatedHomology` and
`RankResolutionDegreeTwoSimplicial.eRankErosionDistance_scaledTranslatedHomology` give
both erosion distances exactly that value, equal to the interleaving distance.
For one positive scaling against the zero module
(`TDA.Persistence.FiniteSimplicialErosionScaling`),
`RankResolutionDegreeTwoSimplicial.scaledHomology_not_rankErosion_zero` exhibits failed
tests below `scaledLifetime s / 2` at the longer arm, and
`RankResolutionDegreeTwoSimplicial.rankErosionDistance_scaledHomology_zero` and
`RankResolutionDegreeTwoSimplicial.eRankErosionDistance_scaledHomology_zero` give both
erosion distances to zero exactly that value, equal to the interleaving distance.
For two uniform scalings of the tetrahedron-boundary witness
(`TDA.Persistence.FiniteSimplicialErosionTwoScales`), with `0 < c` and `0 < c'` over any
field, `RankResolutionDegreeTwoSimplicial.scaledHomology_const_not_rankErosion` and
`RankResolutionDegreeTwoSimplicial.scaledHomology_const_not_eRankErosion` exhibit failed tests
below `min (2 * |c - c'|) (max c c' / 2)` (the witness
`RankResolutionDegreeTwoSimplicial.scaledHomology_const_not_rankErosion_of_lt` takes the
separate strict hypotheses `ε < 2 * (c' - c)` and `2 * ε < c'`), and
`RankResolutionDegreeTwoSimplicial.rankErosionDistance_scaledHomology_const` and
`RankResolutionDegreeTwoSimplicial.eRankErosionDistance_scaledHomology_const` give both erosion
distances exactly `ENNReal.ofReal (min (2 * |c - c'|) (max c c' / 2))`. The first term comes
from the grade error (`RankResolutionDegreeTwoSimplicial.supGradeError_scaledGrading_const`
equals `Real.toNNReal (2 * |c - c'|)`); the second from the lifetime cap
`RankResolutionDegreeTwoSimplicial.scaledHomology_rankErosion_of_scaledLifetime_le` (with its
`eRankErosion` version), which holds for anisotropic scales although no distance formula is
claimed for them. For `c < c'`, the cap term is the smaller one exactly beyond the critical ratio `c'/c = 4/3`.
`RankResolutionDegreeTwoSimplicial.boundaryTetrahedronGrading_grade_mem_Icc` places every literal
face grade in `[0, 2]`, `RankResolutionDegreeTwoSimplicial.scaledGrading_grade_error` and
`RankResolutionDegreeTwoSimplicial.scaledGrading_const_grade_error` bound the grade error, and
`RankResolutionDegreeTwoSimplicial.scaledLifetime_const` gives the lifetime `c` of the uniform
scaling; `RankResolutionDegreeTwoSimplicial.scaledHomology_eRankErosion_of_scaledLifetime_le`
is the extended-rank cap.
`FiniteSimplicialErosionExamples.scaledHomology_const_not_rankErosion_threeQuarters` and
`FiniteSimplicialErosionExamples.scaledHomology_const_rankErosion_failure_certificate_threeQuarters`
record the failing radius `3/4` between the scales `1` and `2` with its failure certificate.
No equality with the interleaving distance is claimed.
Erosion attainment is supplied for finitely presented modules only (below); a
certified finite test exists for F₂ grid representations only
(`F2GridRep.runErosion`, below).

`StrictRankErosion ε M N` requires the same two inequalities only at the strict
pairs of the product order, `a ≤ b` and `a ≠ b` (`strictRankErosion_iff_lt`
restates this with `a < b`), and `strictRankErosionDistance` is its extended
infimum. `RankErosion.strict` gives the strict predicate from the weak one at
the same radius, for every `n`. For `[NeZero n]` and finite-dimensional fibers,
`StrictRankErosion.rankErosion_add` and `StrictRankErosion.rankErosion_of_lt`
give the weak predicate at every larger radius, and
`strictRankErosionDistance_eq_rankErosionDistance` equates the two distances.
The strict predicate has `symm`, `mono` (finite-dimensional fibers) and `trans`,
its distance has zero self-distance, symmetry and the extended triangle
inequality, and `strictRankErosion_zero_iff` describes radius zero. With no
coordinates there is no strict pair: `strictRankErosion_fin_zero` and
`strictRankErosionDistance_fin_zero` state that the strict predicate holds for
all modules and the strict distance is zero. For finite-dimensional fibers,
`le_rankErosionDistance_of_not_rankErosion` and
`le_strictRankErosionDistance_of_not_strictRankErosion` turn a radius at which
a predicate fails into a non-strict lower bound of its distance. The two
predicates are not equivalent at a fixed radius: the examples give a module
supported on a closed box for which the strict predicate holds and the weak one
fails at the same radius, while both distances equal that radius. For finitely
presented modules with at least one coordinate the two predicates are
equivalent at every fixed radius, as stated below. No coordinatewise-strict
predicate is supplied.

For modules `M`, `N` with original finite presentations
(`GradedFree.FinitelyPresented.{u,0,0}`), the infimum is attained.
`GradedFree.finitelyPresented_exists_pos_rankOfStructureMap_erosionUpper`
derives from the presentation that, at every weak pair, raising the target or
both grades by a small radius keeps the rank
(`erosionUpper_le_erosionUpper` supplies the comparison of the raised grades);
`GradedFree.finitelyPresented_exists_pos_not_rankErosion_add` shows that a
radius at which erosion fails is followed by an interval of such radii; and
`GradedFree.finitelyPresented_lt_rankErosionDistance_of_not_rankErosion` makes
a failed predicate a strict lower bound of the distance.
`GradedFree.finitelyPresented_rankErosionDistance_le_iff_rankErosion` states
`rankErosionDistance M N ≤ ε ↔ RankErosion ε M N`,
`GradedFree.finitelyPresented_rankErosion_at_distance` the admissibility of a
finite distance, `GradedFree.finitelyPresented_rankErosion_parameters_eq_Ici`
and `GradedFree.finitelyPresented_isClosed_rankErosion_parameters` the shape
of the admissible set, and
`GradedFree.finitelyPresented_rankErosionDistance_eq_zero_iff` identifies
distance zero with equality of all weak-pair ranks; it makes no
module-isomorphism claim. `GradedFree.finitelyPresented_zero` (the zero module
on a preordered index type) and `F2GridRep.finitelyPresented_lan_toModule` (the
Kan extension of a valid representation) supply the hypothesis for comparisons
with zero and for executed tests. Attainment fails for modules that have only
finite-dimensional fibers: with at least one coordinate, the module of the
closed box `[0, 2c]ⁿ` over `ℚ` has erosion distance `c` from zero
(`StrictRankErosionExamples.closedBox_rankErosionDistance`) while erosion fails
at radius `c` (`StrictRankErosionExamples.closedBox_not_rankErosion`). It is
therefore not finitely presented
(`RankErosionAttainmentExamples.closedBox_not_finitelyPresented`).

For finitely presented modules with at least one coordinate the two predicates
agree at every fixed radius:
`GradedFree.finitelyPresented_strictRankErosion_iff_rankErosion` (with
`[NeZero n]`). For every `n`,
`GradedFree.finitelyPresented_strictRankErosionDistance_le_iff_strictRankErosion`
states `strictRankErosionDistance M N ≤ ε ↔ StrictRankErosion ε M N` and
`GradedFree.finitelyPresented_lt_strictRankErosionDistance_of_not_strictRankErosion`
its strict lower bound. A failed predicate gives the certificate
`ε < rankErosionDistance M N ∧ rankErosionDistance M N ≤
coordinateInterleavingDistance M N`
(`GradedFree.finitelyPresented_rankErosion_failure_certificate`), hence
`ε < coordinateInterleavingDistance M N`
(`GradedFree.finitelyPresented_lt_coordinateInterleavingDistance_of_not_rankErosion`).
These take presentations in `GradedFree.FinitelyPresented.{u,0,0}` and no
finite-dimensionality instance.
`radius_lt_coordinateInterleavingDistance_of_rank_violation` reaches the last
bound from one violated inequality, for presentations in
`FinitelyPresented.{u,0,u}`, through interleaving attainment; the two universe
choices are exchanged by `GradedFree.finitelyPresented_liftIndexUniverse` and
`GradedFree.finitelyPresented_lowerIndexUniverse`. The examples show that the
equivalence fails with no coordinates and for the closed box, that with at
least one coordinate the closed box and zero are interleaved at every radius
above their interleaving distance and not at that distance, and that two
finitely presented two-parameter modules can have equal rank invariants,
erosion distance zero and nonzero interleaving distance.

For modules on two finite coordinate grids `G`, `H` and their actual Kan
extensions, the predicate is determined by finitely many grades.
`CoordinateGrid.rankOfStructureMap_lan` and `rankOfStructureMap_lan_eq_zero`
(combined in `rankOfStructureMap_lan_eq_dite`) read a rank of `G.lan.obj M` as
the rank of `M` between the two floors, or as zero where the source grade has
no lower grid point; no finite-dimensionality is assumed (ranks are
`Module.finrank` values, as elsewhere in this section).
`CoordinateGrid.erosionBreakpoints G H ε` collects, per coordinate, the values
of both grids and their shifts by `±ε`. For every finite grid `T` containing
these breakpoints, `CoordinateGrid.rankErosion_lan_iff_of_subset` proves that
`RankErosion ε (G.lan.obj M) (H.lan.obj N)` is equivalent to its two
inequalities at the comparable pairs `p ≤ q` of points of `T`, diagonal pairs
included; `rankErosion_lan_iff` is the case `T = erosionBreakpoints G H ε`.
The original grid values alone are not enough, as the examples show. The test
grades are real numbers and the statement is not an algorithm: nothing here is
executable.

Grid modules over F₂ can be given by executable data. A `RatGrid n` lists
finitely many rational values per coordinate, used as a finite set; its real
image `RatGrid.grid` is a `CoordinateGrid`, `RatGrid.ratPoint` and
`RatGrid.pointOfRat` identify its points with the rational grid grades
(`RatGrid.points`), and the executable `RatGrid.floor` of a rational grade is
the rational grade of the real floor (`RatGrid.ratPoint_floor`). An
`F2GridRep n` adds a fiber dimension for each rational grade and an F₂ matrix
for each pair of rational grades; only their values at grid grades and at
comparable pairs of them are read. `F2GridRep.Valid` is the decidable
statement that the matrices are identities on the diagonal and compose along
comparable triples of grid grades, and `F2GridRep.toModule` is the actual
module on the grid for a valid representation, with fibers
`Fin (dim a) → ZMod 2` and structure maps the stored matrices
(`F2GridRep.structureMapLinear_toModule`). `F2GridRep.rankAt x y` computes,
with `F2Matrix.rank`, the rank of the stored matrix between the floors of two
rational grades, or zero when `x` has no lower grid value;
`F2GridRep.rankAt_eq` proves that it is the rank of the actual Kan extension
of the grid module between the real grades of `x ≤ y`, and
`F2GridRep.rankAt_eq_of_eq` states the same at real grades given by equations.
Nothing is claimed for an invalid representation. Validation enumerates the
comparable triples of grid grades and each rank enumerates source vectors, so
the cost is exponential in the fiber dimension and in the number of
coordinates.

`F2GridRep.runErosion R S e` is a certified finite test of `RankErosion` for
two representations and a rational radius. It returns `invalid` when a
representation is not valid or `e < 0`; `pass` when both inequalities hold at
every comparable pair of grades of the rational breakpoint grid
(`RatGrid.erosionBreakpoints`); and otherwise `fail w`, where
`w : F2GridRep.ErosionFailure` records the direction of a violated inequality,
the pair of rational grades and the two ranks. `runErosion_eq_invalid_iff`,
`runErosion_eq_pass_iff` and `runErosion_eq_fail` characterise the outcomes for
the actual Kan extensions `R.grid.lan.obj (R.toModule hR)` and
`S.grid.lan.obj (S.toModule hS)` at the real radius `RatGrid.radius e he`:
`pass` holds exactly when the input is valid and `RankErosion` holds, and a
reported failure is a violation by those extensions with `RankErosion` false.
`erosionFailure?_eq_none_iff` is the underlying equivalence for valid input.
Which violation is reported depends on the enumeration order.

The Kan extensions of valid representations are finitely presented
(`F2GridRep.finitelyPresented_lan_toModule`), so an executed result decides
more than the predicate. For valid input and `0 ≤ e`,
`F2GridRep.runErosion_eq_pass_iff_rankErosionDistance_le` states that the test
passes exactly when the erosion distance of the two Kan extensions is at most
`e`, and `F2GridRep.runErosion_eq_pass_iff_strictRankErosion` (with
`[NeZero n]`) that it passes exactly when `StrictRankErosion` holds at `e`.
Three statements take only the executed equation and include validity in
their conclusion. `F2GridRep.runErosion_eq_pass_certificate`: after `pass`,
`RankErosion` and `StrictRankErosion` hold at `e` and both
`rankErosionDistance` and `strictRankErosionDistance` are at most `e`. The
interleaving distance need not be at most `e`: the test
`RankErosionCertificateExamples.arms_zero` passes at radius `0`, and
`RankErosionCertificateExamples.arms_nonseparation` gives the same two modules a
nonzero interleaving distance.
`F2GridRep.runErosion_eq_fail_certificate`: after `fail w`, `RankErosion`
fails at `e`, `e` is strictly below the erosion distance, and the erosion
distance is at most the interleaving distance, so `e` is strictly below the
interleaving distance. `F2GridRep.runErosion_eq_fail_strict_certificate`
(with `[NeZero n]`): after `fail w`, `StrictRankErosion` fails at `e` and `e`
is strictly below the strict distance; with no coordinates a failure says
nothing about the strict predicate. The test is restricted to F₂, minimises no
radius, and its cost grows exponentially with the number of coordinates and the
fiber dimensions.
`RatGradedInput.toF2GridRep` generates such a representation from a validated
rationally graded finite simplicial complex (`RatGradedInput.Valid`), using the
computed slice bases of `RatGradedInput.slice` and computed inclusion matrices,
and `RatGradedInput.toF2GridRep_valid` proves it valid (for an invalid input
the generated representation carries no meaning).
`RatGradedInput.toF2GridRep_lanIso` proves its Kan extension canonically
isomorphic, as a persistence module, to the actual homology
`RatGradedInput.homology`. `RatGradedInput.runErosion xs ys p e` validates
two inputs and the radius, reporting `invalidFirst`, `invalidSecond` or
`negativeRadius` separately (`RatGradedInput.runErosion_eq_invalid_iff`,
`RatGradedInput.runErosion_eq_negativeRadius_iff`). Otherwise it runs the test
on the two generated representations in degree `p`, and certifies the actual
homologies. `RatGradedInput.runErosion_eq_pass_iff`: `pass` exactly when both
inputs are valid, `0 ≤ e` and `RankErosion` holds between the actual modules.
`RatGradedInput.runErosion_eq_fail`: `fail w` records a direction, a
comparable pair of breakpoint grades and ranks equal to those of the actual
structure maps. `RatGradedInput.runErosion_eq_pass_certificate` and
`RatGradedInput.runErosion_eq_fail_certificate` give the distance consequences.
No runtime bound is claimed.

The public `TDA.Persistence` aggregator exports `RankErosion`,
`RankErosionInterleaving`, `RankErosionWitness`, `RankErosionGrid`, `F2GridRep`,
`F2GridErosion`, `StrictRankErosion`, `RankErosionAttainment`, `RankErosionCertificate`,
`F2GridHomologyInput`, `F2GridHomologyIso` and `F2GridHomologyErosion`; the
witness module includes
nonzero principal-upset
examples, diagonal and positive-radius off-diagonal tests. See
[rank erosion and its extension boundaries](math/rank-erosion.md).

## Persistent homology results and computational boundary

Finite discrete interval constructors and `barcodeModuleOfList` have executable
data paths using natural endpoint decisions. `barcodeEnumerationNatIso` executes
the existing nth-occurrence correspondence, preserving distinct coordinates for
repeated intervals. Public value laws expose forward/inverse coefficients; ℚ and
F₂ consumers check endpoints, empty modules and naturality. Proof-side classical
dependencies and arbitrary-multiset/decomposition boundaries are separate; see
[executing finite interval and list-barcode modules](math/constructive-finite-intervals.md).

The finite decomposition API takes `M : PModule.{u,0,u} k (Fin N)` with
`k : Type u`, `[Field k]`, and `[∀ i : Fin N, FiniteDimensional k (M.obj i)]`. The index
universe is `0`, and the field and module-carrier universes are both `u`; this
does not extend the decomposition theorem to independent carrier universes.
`exists_barcode_decomposition` and `nonempty_rankBarcodeIso` construct genuine natural
interval semantics. `nonempty_iso_iff_structureMapRank_eq` classifies these modules by
the ranks of all structure maps, including composites. The canonical object is
the interval multiset; the chosen summands and isomorphism are not canonical. See
[finite interval decomposition](math/finite-interval-decomposition.md).

For `t : BarcodeOccurrence N B` alive at stage `i : Fin N`,
`barcodeOccurrenceGenerator` has scalar coefficient one at `t` and zero at every other
occurrence, including other copies of the same interval. The generator belongs to the
`i`-fiber of `barcodeModule B` over a field and is nonzero by
`barcodeOccurrenceGenerator_ne_zero`.

For clients (#1252): `RealBarcode.realization_unique` is the real-line counterpart of
`barcode_decomposition_unique`: two positive diagrams whose realizations are isomorphic to
one module are equal, and `RealBarcode.diagram_eq_of_realize_iso` is the case of two
realizations. Positivity excludes endpoint pairs with empty support.
`barcode_decomposition_unique` asks for finite-dimensional fibers of the decomposed module.
`barcode_decomposition_unique_of_iso` takes two isomorphisms from the same
module to finite barcode realizations and obtains the fiber dimensions from the first
isomorphism. The resulting equality is equality of occurrence multisets.
`barcodeRankInteger_eq_zero_of_invalid` gives zero for every pair of integer indices
outside `0 ≤ i ≤ j < N`. The left sentinel at `i = -1` and right sentinel at `j = N`
are also available as simplification lemmas.
`RealIntervalDecomposition.exists_interval_decomposition` gives existence for pointwise
finite-dimensional real modules, and `scalar_crossing_card_eq_of_iso_of_le` proves that
their crossing multiplicities are isomorphism invariants. `BarcodeUniquenessClientExamples`
is a downstream regression fixture. It replays
existence and uniqueness of the barcode on a finite chain, the classification by ranks,
uniqueness of a positive real realization, equality of the diagrams of filters with
isomorphic sublevel modules, and the real interval decomposition.

Over a linearly ordered index type,
`SupportInterval.exists_smul_id` states that every endomorphism of
`SupportInterval.module S hS` is a scalar multiple of the identity, and
`SupportInterval.endRingEquiv` is the ring equivalence `End (module S hS) ≃+* k` for a nonempty
support. `SupportInterval.comp_eq_zero_of_ne` states that a composite
`module S ⟶ module T ⟶ module S'` vanishes when `S ≠ T` and `S' = S`.
`AlgebraicFamily.projection F j : familyModule F ⟶ F j` reads the coordinate at `j`, with
`inclusion_comp_projection_self` and `inclusion_comp_projection_ne`. For an isomorphism between
two algebraic sums of nonempty real interval modules indexed by `J J' : Type` of unrestricted
cardinality,
`AlgebraicFamily.mk_support_fiber_eq_of_iso` states that `Cardinal.mk {j // I j = S}` equals
`Cardinal.mk {j' // I' j' = S}` for every `S : Set ℝ`, so supports with closed, open and
half-open ends are counted separately. `AlgebraicFamily.exists_equiv_support_of_iso` gives a
bijection `σ : J ≃ J'` with `I' (σ j) = I j`, and `exists_equiv_support_of_iso_of_iso` gives the
same for two decompositions of one module. Pointwise finite-dimensionality is not assumed;
`blockMap_injective` is the injection of the block of summands with a given support behind the
cardinality statement. These follow W. L. Gan and N. Upegui Keagy, *On interval decomposition of
persistence modules*, arXiv:2507.01303 v1 (Lemma 2.1, Lemma 3.1, Lemma 3.3, Theorem 3.4). The
uniqueness part of Theorem 3.4 of M. B. Botnan and M. Lesnick, *An Introduction to Multiparameter
Persistence*, arXiv:2203.14289 v2 corresponds to the bijection theorems, here for `ℝ`.
`IntervalDecompositionUniquenessClientExamples` is a downstream regression fixture. Its inputs are
the field `ℚ`, the closed, open and half-open unit intervals listed in two orders with a
supplied isomorphism of the algebraic sums, and a pointwise finite-dimensional module with a
supplied decomposition, which is matched with the one of `exists_interval_decomposition` and
shown to have finite activity.

`FiniteLine.moduleOfAdjacent` constructs finite persistence from adjacent linear
maps, and its path-category equivalence identifies equioriented finite-line
representations with `PModule`. `MatrixSequence.toPModule` accepts rectangular
transition matrices with target rows and source columns; its morphisms extend
adjacent commuting squares to all structure maps. Supplied bases give genuine
natural coordinate isomorphisms, basis-independent barcodes, and the existing
finite decomposition. Mutually inverse matrix morphisms give a natural isomorphism
(`MatrixSequence.Hom.isoOfInverse`) and equal barcodes
(`MatrixSequence.barcode_eq_of_inverse_homs`). Over a commutative ring,
`MatrixSequence.conjugate A P Q` keeps the stage dimensions and replaces each adjacent
transition by `P j * A.step i j h * Q i`. Over a field, `MatrixSequence.barcode_conjugate`
gives the same barcode when `Q i * P i = 1` and `P i * Q i = 1` at every stage.
`MatrixSequence.barcode_ofBases_eq_rankBarcode` identifies the barcode in supplied finite
bases with the module's rank barcode, using the bases for the required fiber instances.
`MatrixSequenceClientExamples` exercises a rational shear and supplied finite bases.
For a sequence on `Fin (n + 1)` over a field, `MatrixSequence.positiveStageBarcode` gives the
rank barcode of the stages indexed by the successor embedding `Fin n ↪o Fin (n + 1)`.
`MatrixSequence.realDiagram_eq_ofIndexBars_positiveStageBarcode` relabels that barcode
along a real critical grid `c : Fin n ↪o ℝ` via `ofIndexBars c c.strictMono`.
A zero-initial padded sequence can also be extended across an explicit real critical grid,
retaining its original endpoint values and a constant final cell. The finite-line path and
explicit matrix composite data execute over concrete coefficient operations, including ℚ and F₂.
See [chronological finite computation](math/finite-line-computation.md) for the composition order,
empty cases and proof boundaries. Supplied-basis, real-grid
and decomposition contracts are described in
[finite representations](math/finite-representations.md); no executable barcode
extraction is asserted.

`FiniteBarcode.monoEmbedding` takes a natural transformation of these finite modules
whose components are injective and constructs an embedding of their canonical barcode
occurrences. It preserves each observed death and bounds the target birth by the source
birth. At each death it pairs equal ordinals in birth/index order, retaining duplicates;
the embedding respects identities and mono composition. Its count comparison uses image/kernel injections, with a separate terminal-image case. See
[finite-chain mono embeddings](math/finite-mono-matching.md) for the endpoint conventions,
proof and rank-domination boundary.

For a monotone `theta : Fin s →o Fin s` with `i ≤ theta i`, `TranslationTrivial`
means vanishing of the maps `i → theta i`. `finiteCokernel` is the categorical
cokernel; its shortness is proved equivalent to a target-image inclusion.
Under this shortness condition, the canonical mono embedding satisfies
`birth(target) ≤ birth(source) ≤ theta(birth(target))` and uniquely covers every
target bar with `theta(birth) < death`. Its shifted-prefix comparison uses vector lifts and a separate terminal-image case. See
[quantitative mono matchings](math/finite-mono-translation.md) for the general finite
translation extension and the still unformalized real-grid connection.

`FiniteBarcode.epiEmbedding` takes a componentwise surjective transformation
`p : M ⟶ N` of the same finite modules and embeds target barcode occurrences back into
source occurrences. It preserves birth, bounds the target bar's death by the corresponding
source bar's death, and pairs equal ordinals in descending-death/original-index order at
each birth. Identities and epi composition give identity and contravariant composition
laws. Its count comparison uses image-quotient surjections, with a separate
initial-stage image case. See [finite-chain epi embeddings](math/finite-epi-matching.md).

For a transformation `f : M ⟶ N` on a finite chain over a field, `finiteImage f` constructs
its range-valued module and natural epi–mono factorization. The map `finiteImagePrecomp pre f`
includes the image of `pre ≫ f` into the image of `f` and is componentwise injective
(`finiteImagePrecomp_injective`). The map `finiteImagePostcomp f post` restricts `post` to
the image of `f` and is componentwise surjective onto the image of `f ≫ post`
(`finiteImagePostcomp_surjective`). Composing with the respective image inclusions gives
`fromFiniteImage (pre ≫ f)` (`finiteImagePrecomp_comp_fromFiniteImage`) and
`fromFiniteImage f ≫ post` (`finiteImagePostcomp_comp_fromFiniteImage`).
`FiniteBarcode.inducedMatching`
embeds precisely the source occurrence labels selected by the epi embedding into the
target labels via their unique intermediate image occurrences. Its Option-valued
`inducedMap` exposes the partial injection on all labels, with exact domain/range,
qualitative endpoint order and an equivalence between image occurrences and matched pairs.
It specializes to the existing mono/epi correspondences and the identity matching;
composition laws apply to monos and epis. See
[finite induced matchings](math/finite-induced-matching.md).
`finiteKernel` is the categorical kernel, with evaluated component-kernel
fibers and finite dimensionality derived from the source. Its theta-shortness
gives shifted same-birth survival counts, canonical epi death bounds and unique
long-source coverage. These estimates and the mono/cokernel bounds transfer through
the image to the existing induced matching, with independent kernel and
cokernel translations. See
[quantitative finite induced matchings](math/finite-quantitative-induced-matching.md)
for terminal endpoint extension, hypotheses and the general finite-translation scope.

`FiniteConstructible.reconstructionIso` reconstructs a real-indexed module from a finite
chain of critical samples preceded by a zero stage. It uses left-closed/right-open strata,
a zero left tail and structure-map isomorphisms within each stratum; the
final tail may be nonzero. The reconstruction works over any ring with independent
module-carrier universe and no finite-dimensionality assumption. It supplies both natural
transformations and their inverse identities. See
[finite-stratum reconstruction](math/constructible-modules.md).

`FiniteConstructible.commonGrid` constructs a refinement from a sorted union of
critical values. Constructibility survives refinement and positive-evaluation
shift on the grid `c_i-ε`. `moduleDiagram_refinement` proves equality of real endpoint
diagrams, deriving finiteness at added critical values from the original ones and
retaining duplicate bars and essential tails. See
[common grids and diagram invariance](math/constructible-refinement.md).

`IsConstructible.kernel` and `IsConstructible.cokernel` prove constructibility of
categorical defects on a shared grid. `interleaving_critical_defects`
constructs that grid and derives finite sampled defect shortness from a real interleaving, using natural sampling comparisons and within-cell cancellation.
See [constructible defects and critical sampling](math/constructible-defects-sampling.md)
for the rounded translation, terminal observation and coefficient scope.

`moduleDiagram_shift` proves that positive evaluation translates the
native shifted-grid diagram by −ε; its refinement version derives finiteness
at added observations. Finite and essential occurrence equivalences return
shifted target labels by +ε, and the complete matching of a diagram with its
own shift is constructed with its endpoint and cost bounds proved. The target
untranslation operation is available for existing occurrence matchings. See
[real shift diagrams and occurrence untranslation](math/constructible-shift-diagrams.md)
for multiplicities, boundary conventions and the target-return operation.

`FiniteConstructible.inducedOccurrenceMatching` transports the sampled
finite induced partial injection to real finite and essential occurrence labels.
Real kernel/cokernel annihilation gives exact endpoint and unmatched-length
bounds, unique coverage of strictly long finite bars and a total essential
equivalence. `interleaving_shifted_induced_matching` derives these bounds at `2ε`
from an interleaving on possibly different grids, into the translated target
`D_N−ε`. No mesh error or supplied matching is used. See
[real induced occurrence matchings](math/real-induced-matchings.md). `interleavingMatching` returns the target labels by +ε and
`interleavingMatching_cost_le` proves cost at most ε.

`FiniteConstructible.barcodeRealizationIso` connects this reconstruction to finite
decomposition and `RealBarcode.realize`. It requires a coefficient field and carrier in
the same universe, with finite-dimensionality only at the critical fibers. The sampled
zero stage produces no bars; `Fin.succ` restriction preserves all remaining
occurrences before `ofIndexBars` assigns the real finite endpoints and essential tails.
The result is a natural isomorphism to the fixed grid's endpoint barcode, with
duplicate summands retained. See [real barcode realization](math/real-barcode-realization.md).

`RealShift` constructs real shifts and transitions over any ring, with natural unit
and composition identifications satisfying the coherence equations.
`RealInterleaving` contains natural maps and both double-shift identities;
zero-interleaving witnesses correspond to natural isomorphisms, and interleaving
with zero is equivalent to a zero double-shift structure map. Its interval examples
use nontrivial field coefficients. See [real interleaving witnesses](math/real-interleavings.md)
for the finite nonnegative parameters and witness equations.

For `η : ℝ≥0` and a field-valued real persistence module `M`,
`CenteredImageSmoothing.module η M` has fiber at `t` equal to the image of
`M_(t−η → t+η)`. `fiber η M t` and `structureMap η M hst` define its fibers and maps,
and `structureMapLinear_module` identifies those with the functor's object and map.
`projection`, `inclusion`, `projection_surjective`, `inclusion_injective`,
`inclusion_comp_projection`, `inclusion_comp_structureMap` and
`structureMap_comp_projection` give the canonical maps, factorization and squares;
`isZero_obj_iff_structureMap_eq_zero` characterizes zero fibers.
`interleaving η M` is an actual radius-`η` witness for every such `M`, and `distance_le`
proves `realInterleavingDistance M (CenteredImageSmoothing.module η M) ≤ η`.
For positive `η` and q-tame `M`, `finiteDimensional_of_qTame` gives
finite-dimensional fibers, `qTame_of_qTame` gives q-tameness of the smoothing, and
`finrank_eq_of_qTame` identifies the finite ranks of its structure-map images.
`isZero_obj_of_zero_left` transfers a zero tail below `a` to vanishing below `a+η`,
and `isLeftBounded_of_isLeftBounded` preserves left boundedness. With no finiteness,
q-tameness or left-bound hypothesis, `eRank_eq` states, for every `s ≤ t`, that the
`ℕ∞` rank of the structure map of `CenteredImageSmoothing.module η M` from `s` to
`t` equals the rank of `M_(s−η → t+η)`, including the diagonal.
`TDA.Persistence.CenteredImageSmoothing.Examples.closedIntervalModule a b`,
`rightRayModule a` and `equalityIntervalModule a η` are the fixtures on `[a,b]`,
`[a,∞)` and `[a,a+2η]`. The theorems `closedInterval_smoothed_nonzero_iff`,
`closedInterval_wide_midpoint_nonzero` and `closedInterval_narrow_smoothed_zero` give
the eroded support, the midpoint when `b-a > 2η`, and zero fibers when `b-a < 2η`.
`closedInterval_smoothed_rank_one` gives rank one within the eroded interval at
positive radius. `equalityInterval_smoothed_nonzero_iff` gives its singleton support;
at positive radius, `equalityInterval_diagonal_rank_one` and
`equalityInterval_strict_rank_zero` give diagonal rank one and strict rank zero.
`rightRay_smoothed_nonzero_iff` gives the ray support, and
`rightRay_smoothed_rank_one` gives rank one from its first smoothed grade at positive
radius.
`Examples.E` is the infinite singleton sum: `E_strict_structureMap_zero`, `E_qTame`,
and `E_not_finiteDimensional_at_zero` show that its strict maps vanish, it is q-tame,
and its grade-zero fiber is not finite-dimensional. At positive radius,
`E_smoothed_fiber_isZero` proves that all smoothed fibers vanish. `E_interleaving`
gives its actual interleaving without a pointwise finite-dimensionality hypothesis. Import
`TDA.Persistence.Examples` for these fixtures.

`TDA.Persistence.RealInterleavingRankObstruction` exposes the generic rank and zero-fibre
obstructions in `TDA.Persistence.RealInterleaving`. Over a field, an `ε`-interleaving bounds
the rank of `M(t → t + 2ε)` by `dim N(t + ε)` when this single middle fibre is finite-dimensional,
as stated by `finrank_range_structureMapLinear_le_of_realInterleaving` and its primed form. A
zero middle fibre forces the structure map to vanish by
`structureMap_eq_zero_of_realInterleaving`.
`isEmpty_realInterleaving_of_finrank_lt` and
`isEmpty_realInterleaving_of_structureMap_ne_zero` exclude a witness when the rank exceeds that
dimension or a nonzero map factors through zero. The corresponding
`le_realInterleavingDistance_of_finrank_lt` and
`le_realInterleavingDistance_of_structureMap_ne_zero` results turn such obstructions at every
finite `ε < r` into `r ≤ d(M,N)`. Over any ring,
`nonempty_realInterleaving_of_structureMap_eq_zero` constructs a witness from the zero maps when
both modules' double-shift structure maps vanish. The eight generic declarations remain available
under their original `TDA.Mapper` names as compatibility theorems.

For q-tame real modules over a field, an actual `ε`-interleaving `i` gives the
public quotient family `RealInterleaving.interpolatingModule i` on the closed
interval `[0, ε]`, with endpoints `startTime ε` and `endTime ε`.
`interpolatingModuleStartIso` and `interpolatingModuleEndIso` identify its
endpoint members with the input modules, `interpolatingModule_qTame` shows each
member is q-tame, and `interpolatingModuleInterleaving` gives every pair an actual
interleaving witness at the nonnegative distance between its parameters.
`interpolatingModule_qTame_interpolation` collects these facts for this family, and
`RealInterleaving.exists_qTame_interpolating_family` states the existential form.
This algebraic interpolation result does not assert a bottleneck or metric
stability theorem. See the
[real interleaving interpolation](math/real-interleavings.md#q-tame-algebraic-interpolation)
section for the quotient and the precise scope.

For an actual q-tame `ε`-interleaving, `RealInterleaving.exists_finite_saturating_matching`
constructs finite injective edge sets for any prescribed finite sets of finite-death
occurrences of lifetime greater than `2ε` and essential occurrences on both sides.
Every selected token is covered and every edge has cost at most `ε`. The
`FiniteSaturatingMatching` predicate states the injectivity, cost, and coverage
conditions explicitly. This finite saturation result does not assert a matching of
the full diagrams; `qTame_bottleneck_le_of_realInterleaving` supplies the global matching of the
full extracted diagrams (see the q-tame rectangle-measure section below). `Rips.exists_finite_saturating_matching_of_hausdorff_lt` applies
it to totally bounded Rips spaces embedded isometrically in a common metric space,
when `2 * hausdorffDist < ε`. See [Rips metric stability](math/rips-metric-stability.md)
for this consumer and the scope of the result.

`TDA.Persistence.ModuleScaling` defines positive scaling of real persistence modules by
reindexing along `t ↦ c⁻¹ * t`. `PModule.scaleShiftIso` compares scaling with shifts,
`RealInterleaving.scale` transports witnesses with parameter `Real.toNNReal c * ε`, and
`nonempty_realInterleaving_scale_iff` together with `realInterleavingDistance_scale` gives
the exact `ENNReal.ofReal c` distance law over every ring, including `⊤`. See [positive
scaling](math/real-interleavings.md#positive-scaling).

`RealInterleaving.kernel_transition_eq_zero` and `cokernel_transition_eq_zero`
prove that either comparison morphism has categorical kernel and cokernel
with zero `2ε`-transition, over any ring without dimension assumptions. See
[real interleaving defect shortness](math/real-interleaving-shortness.md)
for the naturality proof, the sharp threshold example and its constructible matching consumer.

`RealInterleaving.mono`, `trans` and `congr` enlarge parameters, add parameters
under composition, and transport both modules along natural isomorphisms.
`realInterleavingDistance` takes the ENNReal infimum of finite witness parameters.
It satisfies the extended pseudometric laws, including triangle with infinite
summands. Empty witness sets give `⊤`; zero distance means witnesses at every
positive parameter and need not give a zero-interleaving or an isomorphism.
The explicit ephemeral example exhibits this nonattainment. See
[distance and approximation](math/real-interleavings.md#distance-infinity-and-approximation).

`RealBarcode.matchingInterleaving` constructs a witness between the realizations
of two positive finite diagrams from an existing occurrence matching with cost at most ε.
Matched finite bars use endpoint bounds; unmatched bars have length at most `2ε`,
including equality; essential occurrences use the matching's total equivalence.
Multiplicity, structure maps and ε=0 are retained. See
[matching-induced interleavings](math/matching-interleavings.md) for the constructed
maps and exact source specialization. `RealBarcode.distance_le_bottleneck` bounds
the interleaving distance by the bottleneck, taking the infimum of the individual
matching-cost bounds without an attainment assumption. The matching type may be
empty when essential cardinalities differ, giving infinite bottleneck.
`FiniteConstructible.distance_le_bottleneck` transports the bound to modules on
independently sized critical grids using `barcodeRealizationIso`; its
`matchingInterleaving` also transports individual witnesses. These module results
retain the existing zero-left-tail, half-open strata, critical-fiber finiteness and
shared field/carrier-universe assumptions.
`FiniteConstructible.bottleneck_le_distance` proves the opposite inequality
by bounding every finite interleaving parameter before taking its infimum.
`bottleneck_eq_distance` gives extended-distance equality; `interleaving_iff_matching`
gives the witness equivalence at every finite ε, including zero.
`distance_eq_top_iff_essential_card_ne` characterizes infinity by unequal
essential multiplicities. These results allow different finite grids, zero left
tails, half-open strata and nonzero constant final tails. They require a field,
original critical-fiber finite dimensionality and the existing shared field/carrier
universe. No optimal matching or interleaving at the distance is assumed. See
[finite-constructible isometry](math/constructible-isometry.md); general infinite
or q-tame modules and arbitrary-ring isometry remain outside this scope.

`TDA.Persistence.ConstructibleScaleBarcode` transports finite critical grids and module
diagrams under positive scaling: `FiniteConstructible.scaleGrid`,
`FiniteConstructible.IsConstructible.scale`, and `FiniteConstructible.moduleDiagram_scale`
give the diagram formula, while `FiniteConstructible.bottleneck_moduleDiagram_scale` gives
its bottleneck consequence. `TDA.Persistence.SublevelScaling` identifies scaled filter
sublevel modules with `PModule.scale`, proves the ring-level distance law, and shows that
`moduleDiagram_sublevelModule_scale` agrees with `dgm_scale`; it also provides
`logModule_scale_shiftIso` for `1 ≤ c`. See [positive scaling](math/real-interleavings.md#positive-scaling).

`dgm` is the diagram of simplicial sublevel homology, with multiplicities retained,
half-open finite intervals, omitted zero-length value bars and essential deaths at `⊤`.
The graded reduction adapter reaches this diagram through homology and natural
maps; `nonempty_facePrefixHomologyIsoPivotBarcode` exposes its natural interval
isomorphism. The original boundary differential is distinct from its reduced matrix.
See [sublevel diagrams](math/finite-sublevel-diagram.md) and
[reduction](math/persistence-reduction.md).

`TDA.Persistence.Reduction.IsColumnReduction D R V` is the specification of a column
reduction over a field with decidable equality: `R = D * V`, where `V` is upper triangular with
ones on the diagonal, and `DistinctPivots R`, that is, different nonzero columns of `R` have
different pivots. The rows are indexed by `Fin m` and the columns by any finite linear order
`κ`, for instance a subtype of `Fin m`; `DistinctPivots` itself allows any column type.
`matrixReductionTrace_isColumnReduction` states that the replayed matrix and the change matrix of
`matrixReductionTrace M` satisfy it for every square `M`. For two reductions of the same `D`,
`IsColumnReduction.columnPivot_eq` gives equal pivots in every column, including `none` for the
zero columns, and `IsColumnReduction.pivotPairs_eq` gives equal sets of pivot pairs `(i, j)`.
The matrices `R` and `V` can differ between reductions. See
[uniqueness of the pivots](math/persistence-reduction.md#specification-of-a-reduction-and-uniqueness-of-its-pivots).

`TDA.Persistence.Reduction.facePivotBarcode` and `facePrefixModule` take a linear order on the
vertex type (the face boundary matrix has the signs of the ordered chain complex), a field in
the same universe, and a `CompatibleOrder`. The barcode also requires `[DecidableEq k]`,
which can be supplied by `classical`. The vertex type may be infinite, and
`CompatibleOrder` requires `[Fintype (TotalFace K)]`. For a finite vertex type, install
`letI : Fintype (TotalFace K) := Fintype.ofFinite _` before forming orders. For a `FiniteComplex`,
use its face enumeration via `CompatibleOrder.ofLex`. For `m = faceCount K`, the last
prefix object of `Fin (m + 1)` is at `m`, and essential intervals have exclusive death
coordinate `m + 1`.
`facePrefixBarcode_congr_linearOrder` and `facePivotBarcode_congr_linearOrder` (module
`TDA.Persistence.Reduction.SimplicialAdapterOrderFree`) state that the prefix barcode and the
pivot barcode agree for two linear orders on the vertex type, given as explicit arguments.
`facePrefixModuleOrderFree` and `facePivotBarcodeOrderFree` use the order chosen internally
(`IsWellOrder.linearOrder WellOrderingRel`) for an arbitrary vertex type; the fibres of the
module are `simplicialHomologyOrderFree` of the prefix complexes
(`facePrefixModuleOrderFree_obj`), `facePivotBarcodeOrderFree_eq_facePivotBarcode` identifies the
barcode with `facePivotBarcode` for every supplied order, and
`nonempty_facePrefixModuleOrderFreeIsoPivotBarcodeOrderFree` and
`nonempty_facePrefixModuleOrderFreeIsoPivotBarcode` restate
`nonempty_facePrefixHomologyIsoPivotBarcode` for the order-free module with the order-free
barcode and with the barcode of every supplied order.
The instance `facePrefixModuleOrderFree_finiteDimensional` gives finite-dimensional fibers
over the coefficient field at every stage for a compatible order on a complex with finitely
many faces.
`TDA.Persistence.SimplicialAdapterOrderFreeClientExamples` states them for finite subsets of the
Euclidean plane over `ZMod 2` and uses the local instance
`instFintypeTotalFaceNatComplexTriangle` to enumerate the six nonempty faces of the triangle
boundary on natural-number labels.

`bottleneck_dgm_le_faceSupDifference` proves finite-complex real-filter stability over a
field, including pairing changes and closed interpolation endpoints. This is the
library's finite combinatorial counterpart of the geometric stability theorem; it does
not supply a comparison with singular homology of general tame functions.

For clients (#1249): `faceSupDifference_le_iff` states that `faceSupDifference f g ≤ ε`
holds exactly when `0 ≤ ε` and every face value changes by at most `ε`;
`faceSupDifference_comm` is its symmetry. `bottleneck_dgm_le_of_abs_sub_le` is the diagram
bound from such a pointwise bound, and `exists_lt_abs_sub_of_ofReal_lt_bottleneck_dgm` is its
threshold form. Its premise is `ENNReal.ofReal ε < bottleneck (dgm k f n) (dgm k g n)`, with
zero on the left for negative real `ε`. `realInterleavingDistance_sublevel_le` takes its bound in
`NNReal` and needs no finiteness. A real bound `ε ≥ 0` enters as `ε.toNNReal`.
`FilterStabilityClientExamples` is a downstream regression fixture. It replays the pointwise diagram bound, its threshold form, the
interleaving-distance and `p`-transport bounds, and the coordinate interleaving and signed
hook bounds for multiparameter grades.

`TDA.Filtration.FilterFunction.map` reparametrizes a filter along an order embedding
φ : α ↪o β, and `TDA.Persistence.Diagram.map` maps births and finite deaths of a diagram
along φ while fixing the essential top. Sublevels correspond at every source threshold, and
at every target threshold for an order isomorphism; `dgm_map` identifies the diagram
of `f.map φ` with `(dgm k f n).map φ` for every field, degree and finite complex.
`FilterFunction.scale` and `Diagram.scale` are the cases x ↦ c x with c > 0, and
`bottleneck_scale` multiplies the bottleneck distance of any two real diagrams by c,
including the value ⊤ for unequal essential counts. The merged translations are the maps
along x ↦ x + c. See
[the conventions, proofs and fixtures](math/filter-reparametrization.md).

`TDA.Filtration.FilterFunction.mapOrderHom` changes the values of a filter along a monotone map
`φ : α →o β` between linear orders. The law `FilterFunction.mapOrderHom_value` gives
`(f.mapOrderHom φ).value s = φ (f.value s)` for each face.

`TDA.Persistence.SublevelDiagramMonotone` adds the monotone, possibly non-injective
reparametrisation law `dgm_points_map_of_monotoneOn`. It maps births and deaths through
`φ : α → β` and filters out points that become diagonal, while essential deaths remain at
`⊤`; its hypotheses are monotonicity on `Set.range f.value` and
`g.value s = φ (f.value s)`. For an ordered vertex type, a field in the universe of the
vertices and a complex with finitely many faces, `dgm_points_map_orderHom` specializes
this law to `g = f.mapOrderHom φ` in every homological degree. The same module proves
`finrank_sublevelHomology_eq_countP`, `not_isZero_sublevelHomology_of_mem_dgm` and
`dgm_points_eq_zero_of_isZero`. These are library extensions of the face-template and
rank-diagram APIs.

The `SublevelDiagramRegularity`, `SublevelLossDerivative` and `SublevelLossHessian` APIs use
ordered local representatives with explicit hypotheses on face values and loss lifts.
The full lift retains tied finite pairs, including their diagonal coordinates; the
Hessian includes both chain-rule terms. These are local results on the declared
neighborhoods, not a claim of global smoothness at arbitrary pairing changes. See
[local regularity](math/diagram-calculus.md) and
[loss Hessians](math/sublevel-loss-hessians.md).
`faceLossHessianCoefficient_symmetric` uses C² regularity through every ordered
representative of the basepoint diagram to prove symmetry of the scattered coefficients.

For general regularity, use `LocalCrDiagramLift r`, `DiagramContDiffAt r`,
`CrThroughAllRepresentatives r` and the face-template APIs `fixedFaceLift_contDiffOn_cr`
and `fixedFaceCrLift`. The C¹/C² lift structures and `fixedFaceC1Lift` /
`fixedFaceC2Lift` remain convenient inputs to derivative and Hessian theorems.
Their conversions to/from the general layer preserve the carrier, coordinates and
factorization; at orders one and two the all-representative predicates are
definitionally equivalent. These wrappers do not supply stronger regularity or new
diagram-level derivatives. See [the calculus-layer guide](math/diagram-calculus.md#regularity-layers).

`TDA.Persistence.Reduction.FiniteInput.run` is an executable certified F₂/integer path
from a finite simplex list to occurrence records. It rejects invalid input instead of
normalizing it; `outputDiagram_eq_dgm` proves semantic correctness for valid lists in
every degree. Certified here means that the reducer is formally verified: `run` takes the
list alone and computes the reduction, and it does not check a reduction trace or
certificate supplied by the caller.
Negative and tied grades, duplicate output points, empty input and
essential classes have explicit conventions. For a validated finite input,
`listEquiv` computes the original position of each actual face by finite list search;
`faceFintype`, `gradeFilter`, `positionEquiv`, `compatibleOrder` and
`sublevelFaceIndex` preserve that position, its listed grade and the input order.
Validity proofs do not affect the index or grade. Actual quotient-homology
constructions and the arbitrary-field decomposition remain noncomputable. See
[the input contract and correctness route](math/finite-ph-computation.md).

`TDA.Persistence.Reduction.DistanceTable N` is an integer distance table on the
labels `Fin N`, and the module `TDA.Persistence.Reduction.RipsInput` executes the
complete Rips simplex list of such a table in the `FiniteInput` format.
`DistanceTable.Valid` (nonnegative entries, symmetry, zero diagonal, positive distance between distinct
labels, every triangle inequality) is decidable; `ripsInput?` and `ripsRun` return
`none` for an invalid table, and nothing is repaired. `ripsInput` has one entry
`(s.map Fin.valEmbedding, diameter s)` for each nonempty set `s` of labels
(`mem_ripsInput`, `length_ripsInput`), ordered by grade, then cardinality, then
lexicographically in the increasing label lists (`ripsInput_pairwise`), and it
satisfies `FiniteInput.Valid` for every table (`ripsInput_valid`). For a valid
table, `metric` is the metric on the labels, `cast_diameter` identifies the integer
diameter with `Rips.diameter`, `complex_ripsInput` identifies the represented
complex with the image of `Rips.fullComplex (Fin N)`, and `gradeFilter_ripsFace`
identifies the listed grade of each face with the value of `Rips.filter`. `ripsRun`
returns the occurrence records of the existing reduction on the list
(`ripsRun_eq_bind_run`). The list has `2 ^ N - 1` entries and costs `O(N² 2 ^ N)`
label and integer operations; the cost of the existing reduction is separate and
not bounded. See
[Rips input from an integer distance table](math/finite-ph-computation.md#rips-input-from-an-integer-distance-table).

The module `TDA.Persistence.Reduction.RipsInputDiagram` compares the executed
list of a valid table with the Rips filtration of the table metric.
`DistanceTable.outputDiagram_ripsInput` states that `FiniteInput.outputDiagram`
of the list, mapped along `TDA.Persistence.intCastOrderEmbedding : ℤ ↪o ℝ`, is
`dgm (ZMod 2) (Rips.filter (D.metric hD))` in every degree; the caller supplies
no metric, isomorphism or certificate. `mem_sublevel_gradeFilter_ripsInput` and
`mem_sublevel_rips_filter` describe the faces of the two filtrations at a
threshold by the integer diameter. `ripsLabelMap` is the inclusion of the labels
as a vertex map from the Rips complex at an integer threshold to the sublevel
complex of the list; it induces an isomorphism in homology in every degree and
over every ring by
[`simplicialHomologyMap_ripsLabelMap_isIso`][rips-label-map-isomorphism],
compatible with raising the threshold (`simplicialHomologyMap_ripsLabelMap_naturality`).

For a valid table `D`, `TDA.Persistence.Reduction.FiniteInput.runWithRepresentatives D.ripsInput`
returns cycle supports in the original simplex list's face coordinates over F₂, with a bounding
chain for each finite occurrence. Use the inverse of the label-map isomorphism above to pass
from the list's homology classes to the Rips complex's homology at integer thresholds.

Separately, `D.ripsRunInDegree p : Option (List FiniteInput.Occurrence)` returns the occurrence
records of degree `p`. It is `none` exactly for an invalid table (`ripsRunInDegree_eq_none_iff`),
and `ripsRunInDegree_correct` identifies the returned records' points with the point multiset
of the degree-`p` Rips diagram. A permutation of the labels of a valid table gives a valid
table with the same diagram of the executed list
(`valid_of_relabel`, `outputDiagram_ripsInput_of_relabel`).

[rips-label-map-isomorphism]: ../TDA/Persistence/Reduction/RipsInputDiagram.lean#L206

`TDA.Filtration.Alpha` gives the closed squared-grade Voronoi nerve for a
site embedding into a normed additive commutative group. `Alpha.carrier`
is the full nerve of the closed cells. In a finite-dimensional real
inner-product space, `Alpha.isLeast_grade` and `Alpha.isLeast_sq_dist`
give the attained grade, and `Alpha.sublevel_eq_complex` identifies
the actual stages.

`TDA.Filtration.AlphaLabelled` gives `Alpha.labelledComplexFiltration` for
a site function, allowing coincident sites and retaining all nearest-site
ties at a common witness. It agrees with `Alpha.complexFiltration` on
embeddings. The squared-grade `Alpha.squaredCechFiltration` uses radius
`√t` at nonnegative grades, and both it and labelled α are empty below zero.
The square-root reindexing of `Alpha.filtration_le_cech` uses radius zero
below zero.

Migration (#1138): new squared-grade α–Čech results should target the canonical
`Alpha.squaredCechFiltration` (empty below zero). `Alpha.filtration_le_squaredCech` and
`Alpha.inclusion_natural_squaredCech` are the canonical counterparts of the legacy
`Alpha.filtration_le_cech` and `Alpha.inclusion_natural`, which keep their statements and
radius-zero behaviour below zero and are not yet deprecated. The two targets agree at every
`t ≥ 0` (`Alpha.reindex_radius_cech_eq_squaredCech_of_nonneg`); below zero the legacy one is
`Cech.complex sites 0` (`Alpha.reindex_radius_cech_apply_of_neg`) and contains the canonical
one (`Alpha.squaredCechFiltration_le_reindex_radius`). The α complex is the nerve of the closed
Voronoi cells cut off by closed balls, so cocircular sites give the full cocircular simplex.

For finite linearly ordered labels in a real normed vector space,
`TDA.Persistence.AlphaH0` gives `alphaH0Iso` in ordinary degree zero
over a field. Its forward map `alphaH0Comparison` is the inclusion on
the same labels at every real squared grade. `Alpha.cech_edge_reachable`
gives α paths for Čech edges at nonnegative grades, and
`TDA.Simplicial.H0EdgePaths` turns the path condition into a degree-zero
homology isomorphism, over a field and, as
`simplicialHomologyIncl_zero_isIso_of_edge_reachable_of_ring`, over any ring. See
[closed α and the degree-zero comparison](math/alpha-filtration-and-signed-coverage.md).

For a site function `sites : V → E` on a finite linearly ordered label type
(`[LinearOrder V] [Finite V]`) into a finite-dimensional real inner-product space,
`TDA.Persistence.alphaCechIso sites R n` (module `TDA.Persistence.AlphaCech`) gives the
inclusion-induced natural isomorphism
from the homology of `Alpha.labelledComplexFiltration sites` to that of
`Alpha.squaredCechFiltration sites`, in every degree over any ring. Its components are the
ordinary simplicial homology inclusions (`alphaCechIso_hom_app`) and commute with every
structure map (`alphaCechIso_naturality`). `isIso_alphaCechComparison_app` states that each
component is an isomorphism, at negative grades too, and `isIso_alphaIncl_cech` is the
statement at one grade `t ≥ 0` for the inclusion into `Cech.complex sites (Real.sqrt t)`.
For embedded sites, `isIso_alpha_filtration_le_cech` is that statement for
`Alpha.filtration_le_cech` at `t ≥ 0`, and `isIso_alpha_filtration_le_squaredCech` is the
canonical counterpart for `Alpha.filtration_le_squaredCech` at every grade. Over a field, `alphaCechIso_zero` recovers
`alphaH0Iso`. Distinct labels may have the same site, and nearest-site ties are allowed.
The proof applies `ConvexNerve.isIso_simplicialHomologyIncl_of_compact`
([nerves of nested convex families](#realizations-subdivision-mesh-and-nerves-of-nested-convex-families))
to the restricted balls `Alpha.restrictedBall`, which are compact and, at `t ≥ 0`, convex
with the same union as the closed balls of radius `Real.sqrt t`
(`Alpha.isCompact_restrictedBall`, `Alpha.convex_restrictedBall`,
`Alpha.iUnion_restrictedBall`). The five-point example
`AlphaCechExamples.fivePointH1Square` follows a nonzero F₂ class across squared grades
4 and 5, including the strict α-to-Čech inclusion at grade 4.

For two site functions `p q : V → E` on one finite linearly ordered label type
(`[LinearOrder V] [Fintype V]`) into one finite-dimensional real inner-product space,
`TDA.Persistence.bottleneck_alphaRadiusDiagram_le_displacement` (module
`TDA.Persistence.AlphaRadiusStability`) bounds the degree-`n`
radius α diagram distance by the largest matched-site displacement `Cech.displacement p q`.
The coefficient field lies in the universe of the label type (`V : Type u`, `k : Type u`).
`alphaRadiusDiagramOrderFree` is the radius α diagram of the configuration enumerated
by `Fintype.equivFin`. The sites lie in a finite-dimensional real inner product space.
The finite label type and coefficient field have independent universes, and the
construction chooses the vertex order internally. The theorem
`alphaRadiusDiagramOrderFree_eq_cech_diagram` identifies it with `Cech.diagram` in each degree.
For labels and a coefficient field in the same universe,
`alphaRadiusDiagramOrderFree_eq_alphaRadiusDiagram` identifies it with `alphaRadiusDiagram`
for every supplied linear order on the labels.
`bottleneck_alphaRadiusDiagramOrderFree_le_displacement` gives the displacement bound.
The laws `Rips.diameter_induced_equiv` and `Cech.displacement_comp_equiv` identify the corresponding
diameter and displacement on enumerated and original labels.
`alphaRadiusGrade` sends a radius `r ≥ 0` to the squared grade `r²` and fixes `r < 0`;
`alphaSquaredGradeToRadius` is the order isomorphism of `ℝ` with this inverse.
`alphaRadiusModule` is α homology reindexed along `alphaRadiusGrade`, and
`alphaRadiusCechIso` identifies it with the sublevel module of `Cech.filter p`. Its diagram
`alphaRadiusDiagram` equals the ambient Čech diagram (`alphaRadiusDiagram_eq_cech`), and
`alphaRadiusDiagramRealizationIso` recovers the entire module, including essential bars.
With embedded sites, `alphaRadiusDiagram_eq_map` takes the square root of each finite endpoint.

Squaring endpoints in `[0,R]` multiplies an endpoint error by at most `2R`
(`abs_sq_sub_sq_le_of_radius_le`). For the squares with corners at `(±7,±7)` and
`(±8,±8)`, the displacement and radius H₁ bottleneck over F₂ both equal `√2`, while
the squared-grade bottleneck equals `30` (`AlphaRadiusStabilityExamples.square_bottlenecks`).
`square_stability_attained` applies the stability theorem to these squares: the bound `√2`
holds in every degree over every field in `Type`, and over F₂ in degree one it is attained.

On the obtuse triangle, `CollapsePersistenceExamples.alphaCechIso` also gives the comparison
over every ring, through collapses; see
[homology of collapses](math/discrete-morse-matchings.md#homology-of-collapses).

For finite distinct rational planar sites, `TDA.Filtration.RationalAlpha`
supplies exact face entry grades through `entry?`, `gradedFaces`,
`cast_grade`, and `sublevel_eq_complex`. Its `Candidates` module enumerates
the sites, midpoints and circumcenters while preserving full nearest-site
ties. Its `Geometry` module proves `minimizer_mem_centers`. The `Predicates`
module gives `orient_zero_iff_collinear`, `incircle_geometry_ccw` and
`incircle_circumsphere_signs`, with the orientation and noncollinearity
hypotheses of their respective circle comparisons.

`TDA.Filtration.RationalAlpha.SignedBoundaryCoverage` supplies
`PolygonCertificate` and `rational_cover_from_signed_boundary`. The latter
gives off-edge interior multiplicity and closed hull coverage for injective
rational sites, an injective cycle whose certified convex hull contains
every site, and finitely many CCW triangles with the hull's signed boundary.
The same module also derives the certificate of a hull cycle.
`hull_polygonCertificate_hullOnly` takes noncollinearity of triples of distinct hull
positions and the real interior, frontier and left-support hypotheses. For a finite label
type, `cornerHullCheck` decides `StrictCornerCycle` (every nonincident corner strictly left
of each directed side) and `HullSitesLeft` (every site weakly left of each side) by rational
orientation. `cornerHullCheck_true_iff` identifies acceptance with a strict corner cycle
whose hull contains every site (`rational_sites_left_iff`), and `cornerHullCheck_sound`
gives the certificate (`rational_corner_certificate`) and the equality of the corner hull
with the convex hull of all sites (`siteHull_eq_all_sites`). A site on a hull side that is
not a corner passes the weak test (`HullCertificateExamples.midpoint_accepted`).
The module `TDA.Filtration.RationalAlpha.SubdividedBoundaryCoverage` proves
`rational_cover_from_subdivided_signed_boundary`. It takes the certificate of the coarse
cycle, a cut list on each side satisfying `OrderedEdgeCuts`, CCW triangles with vertices in
the hull, and equality of the triangle chain with the chain of the subdivided boundary
(`subdividedEdge`). It gives the hull coverage and the multiplicity off the segments of
`subdividedListedEdges`, so it applies to a triangle family with a vertex in the relative
interior of a hull side (`SubdividedBoundaryExamples.coverage_and_multiplicity`). With
empty cuts it gives `rational_cover_from_signed_boundary_of_triangle_sites`, the conclusions
of `rational_cover_from_signed_boundary` without injectivity of the sites or of the hull
labels and with hull membership required only for triangle labels. See
[signed coverage](math/alpha-filtration-and-signed-coverage.md#signed-coverage-of-a-certified-planar-hull).

The modules `TriangleIncidence`, `DirectedEdgeIncidence` and `TriangulationAssembly` under
`TDA.Filtration.RationalAlpha` describe the incidences of the triangle family of
`rational_cover_from_signed_boundary`. `disjoint_interiors_of_signed_boundary` states that
distinct certified pieces whose signed boundaries sum to that of a certified hull have
disjoint interiors. `rational_edge_counts` takes injective sites, an injective certified
cycle, CCW triangles and the chain equality. It states that
`occurrenceEdge tri` is injective, that each hull side has `directedMultiplicity` one and
its reverse zero, and that every other occurring ordered pair has multiplicity one in both
directions, in two different triangles. `TriangulationAssembly.labelComplex tri` has the
nonempty subfaces of the triangles as faces, and `certified_hull_face_incidence` adds that
each hull side is one of them, with its closed segment on the hull frontier. The
remaining statements also assume every site in the hull and `hgen`, the noncollinearity
of every triple of distinct sites. `triangle_inter_eq_shared_labels_of_signed_boundary`
identifies the intersection of two distinct closed triangles with the convex hull of the
sites of their shared labels (`labelVertices`). `open_site_edge_mem_frontier_iff` states
that a point of the open segment of two distinct sites is on the hull frontier exactly when
the pair is a hull side. `certifiedComplex` is a mathlib
`Geometry.SimplicialComplex ℝ Plane` on the images of the faces of `labelComplex tri`; its
space is the hull (`certified_space_eq_siteHull`), it has a facet and every facet has three
vertices (`certified_facets_pure_two`), and
`certified_nonhull_face_incidence` gives the two opposite occurrences of an edge that is
not a hull side, with its open segment in the hull interior.

`IncircleGrade` works with an embedding `site : V ↪ ℚ × ℚ` and a CCW triple whose
circumcenter `circumcenter?` returns as `o`. `checkIncircle site a b c` decides
`incircle ≤ 0` at every label of a finite label type (`checkIncircle_eq_true_iff`). These
inequalities hold exactly when the three labels have a common point of their closed cells
(`checkIncircle_eq_true_iff_commonCells_nonempty`), and every such point is `castPoint o`
(`commonCells_triangle_point_eq`); `castPoint_apply_zero` and `castPoint_apply_one` give the
two real coordinates of `castPoint o`. `triangle_mem_actual_stage_iff` states that `{a, b, c}`
is a face of `Alpha.complex (castSites site) t` exactly when the inequalities hold and
`sqDist o (site a) ≤ t`; `triangle_actual_carrier_iff` and `triangle_actual_grade` are the
carrier and grade forms. `EdgeGrade` treats two distinct labels of `p : Fin n ↪ ℚ × ℚ`.
`bisectorPoint` parametrizes the perpendicular bisector from the midpoint,
`edgeParameters p a b` is the set of parameters whose points lie in the common cells
(`bisector_mem_commonCells_iff`, `edge_commonCells_eq_image`), and
`squared_radius_on_bisector` gives the squared radius
`D / 4 + D * t ^ 2` with `D = directionSq (p a) (p b)`. `edge_actual_grade_projection`
gives the grade of a carrier edge at a feasible parameter `z` of least square, and
`edge_stage_of_parameter_min` states that the edge is in the stage at `t` exactly when
`D / 4 + D * z ^ 2 ≤ t`; `edge_carrier_iff_parameters_nonempty` and
`edge_actual_grade_eq_midpoint_iff` are the carrier and midpoint criteria.
`SuppliedEdgeGrade` defines `IncidentCenter`, `HullDual` and `InteriorDual`. For an injective
certified cycle, CCW triangles with the hull's chain and passing `checkIncircle` tests,
`supplied_hull_dual` gives a `HullDual` for each hull side when every site is in the hull:
`edgeParameters` is `Iic upper`, the common cells are the closed ray from the incident
circumcenter in the direction `outward`, and the stage threshold is
`D / 4 + D * (min 0 upper) ^ 2` (`HullDual.grade`). `supplied_interior_dual` gives an
`InteriorDual` for a supplied edge that is not a hull side: `edgeParameters` is
`Icc lower upper`, the common cells are the segment between the two incident circumcenters,
and the threshold is `D / 4 + D * (max lower (min upper 0)) ^ 2` (`InteriorDual.grade`).
`NoFourIncircleZeros p` asks for a nonzero incircle determinant on every four distinct
labels, and `GeometricNoFourCocircular p` that no point of the plane is equidistant from
four distinct sites; either gives `lower < upper` (`InteriorDual.strict`,
`InteriorDual.strict_geometric`).

For rational sites `p : Fin n → Point` and labelled triples `tri : Fin m → Fin 3 → Fin n`,
`SuppliedGradeEnumeration.suppliedGrades p tri` enumerates the rows `(s, q)` consisting of
a face `s` of `labelComplex tri` with `grade? p tri s = some q` (`mem_suppliedGrades`).
`kernelGrade?` reads the face labels through `sortedLabels` and agrees with `grade?`
(`kernelGrade?_eq_grade?`). `kernelSuppliedGrades` enumerates the same rows
(`kernelSuppliedGrades_eq_suppliedGrades`) and reduces under `decide +kernel`. The
single-triangle fixture in `SuppliedStagesExamples` evaluates its rational stage at grade 9.

`SuppliedCarrier.carrier_eq_of_signed_boundary` states
`Alpha.carrier (realSites p) = labelComplex tri` for `p : Fin n ↪ ℚ × ℚ`. Its hypotheses
are an injective hull cycle, its `PolygonCertificate`, every site in the hull, CCW
triangles, equality of the triangle chain with the chain of the hull cycle, a passing
`checkIncircle` test for every triangle, and
`GeometricNoFourCocircular p ∨ NoFourIncircleZeros p`. The two inclusions are
`labelComplex_le_alphaCarrier`, from the CCW triangles and passing tests alone, and
`alphaCarrier_le_labelComplex_of_signed_boundary`, which uses the closed cover.
`allSitesUsed_of_carrier_eq` derives that every label is used. Under the same hypotheses,
`grade_on_supplied_face` identifies each computed grade with the value of `Alpha.filter`, and
`suppliedGrades_eq_reference` states
`suppliedGrades p tri = gradedFaces p`. `SuppliedStages.realStageTable rows t` is the set of
faces with a row of grade at most the real `t` (`mem_realStageTable_iff`), and it is
`stageTable` at a rational cutoff (`realStageTable_cast`). `supplied_hasGradeTable` gives
`HasGradeTable (Alpha.complexFiltration (realSites p)) (suppliedGrades p tri)`, and
`supplied_realStage_iff` states
`s ∈ realStageTable (suppliedGrades p tri) t ↔ s ∈ Alpha.complex (realSites p) t` for every
real `t`, with `supplied_realStage_faces` the equality of the face sets and
`supplied_realStage_neg` the empty table for `t < 0`. `reference_hasGradeTable` is the table
statement for `gradedFaces p`, for every embedding `p`. In `SuppliedStagesExamples`,
`cornerHullCheck` supplies the certificate of `supplied_realStage_iff` for the trapezoid
(`trapezoid_checked_stages`) and for an input whose interior edge `{0,1}` is not Gabriel
(`inner_checked_stages`); that edge enters actual α at the squared grade `25/4`, above its
Gabriel value `4` (`inner_nonGabriel_cutoff`). These carrier, grade-row and stage
theorems compare the triangle chain with the chain of the hull cycle itself, so every hull
side is an edge of a supplied triangle (`TriangulationAssembly.certified_hull_pair_face`).
When a hull side carries site labels in its interior, the coarse triangle on that side fails
`checkIncircle`; supply the pieces that split the side instead. The chain of the ordered
subdivided hull sides is the hypothesis of `rational_cover_from_subdivided_signed_boundary`,
whose conclusions are the multiplicity and the coverage, and of
`SuppliedCarrier.carrier_eq_of_subdivided_boundary`, which states
`Alpha.carrier (realSites p) = labelComplex tri` from the strict `PolygonCertificate` of the
coarse hull, `OrderedEdgeCuts` for each side, every site in the coarse hull, CCW triangles,
the chain equality against `subdividedEdge (cycleEdges hull) cuts`, passing `checkIncircle`
tests and `GeometricNoFourCocircular p ∨ NoFourIncircleZeros p`; the hull labels need not be
injective. `alphaCarrier_le_labelComplex_of_subdivided_boundary` is the inclusion, and
`alphaCarrier_le_labelComplex_of_closed_cover` and `admitted_triangle_contact` are public
for clients with their own convex cover. `SuppliedCarrierExamples.split_carrier` (sites `splitEmb`) applies it to
a triangle whose bottom side is split at its midpoint, using `SubdividedBoundaryExamples`'s
`coarse_certificate`, `ordered_cuts` and `sites_contained`, and `split_side_faces` shows both
subedges are carrier faces and the coarse side is not.
`SubdividedStages` gives the grade rows and stages for the same inputs, with the same
hypotheses (the no-four-cocircular hypothesis only on rows and stages) and no injectivity of
the hull labels: `subdivided_hull_dual` (a `HullDual` for every refined side),
`subdivided_edge_counts` (each refined side occurs once forward and never backward),
`edge_grade_on_subdivided`, `suppliedGrades_eq_reference_of_subdivided_boundary`,
`supplied_hasGradeTable_of_subdivided_boundary` and
`supplied_realStage_iff_of_subdivided_boundary`, with `supplied_realStage_faces_of_subdivided_boundary`
and `supplied_realStage_neg_of_subdivided_boundary`. The coarse dual, row and stage theorems keep their
statements and call the hull-free cores `hull_dual_of_supporting_side`,
`interior_dual_of_opposite_occurrences`, `grade_on_face_of_edge_grades` and
`suppliedGrades_eq_reference_of_face_grades`; `subdivisionEdges_side` and the multiplicity
lemmas `multiplicity_absent`, `multiplicity_at_most_one` and `multiplicity_listed` are public.
`SubdividedStagesExamples.split_checked_stages` gives all real stages of the split triangle, with
`split_bc_cutoff` (the non-Gabriel edge BC enters at `5/2`) and `split_am_cutoff` (the refined
piece AM enters at `1/4`). The inputs of the split fixture are checked, not proved by hand:
`checkOrderedEdgeCuts` is an executable rational test with `orderedEdgeCuts_of_check`, and
`DirectedEdgeIncidence.chain_eq_of_directed_counts` reduces the chain equality to equal net
directed counts, a finite check. See
[supplied carrier and stages](math/alpha-filtration-and-signed-coverage.md#supplied-carrier-and-stages).

For finite rational planar point clouds, `TDA.Persistence.Reduction.AlphaInput.run`
computes an F₂ barcode with exact rational squared-radius endpoints. It accepts
the empty family and rejects precisely families with repeated coordinates.
`AlphaInput.run_correct` identifies the degreewise point multiset with the
diagram of actual closed α persistence; `run_correct_of_fintype` states the same
with injectivity taken from the successful run (`injective_of_run_eq_some`) and with
any `Fintype` instance on the faces. The label map identifies the sublevel
homology at any real threshold with the integer reducer sublevel, and commutes
with inclusion maps. Essential deaths and repeated occurrences are retained.
[Exact planar α barcodes](math/finite-ph-computation.md#exact-planar-α-barcodes).

The module `TDA.Persistence.SublevelDiagramVertexMap` holds the general
statements behind this comparison. `TDA.Simplicial.simplicialHomologyMap_congr`
states that vertex maps agreeing on the vertices of every face induce the same
map in homology, and `simplicialHomologyMap_comp_eq_id` that a vertex map
followed by one undoing it on those vertices induces the identity.
`TDA.Persistence.dgm_eq_of_vertexMaps` states that real filter functions on
complexes over two vertex types have the same diagram, in every degree and over
every field, when functions on the vertices in both directions preserve every
sublevel complex and are mutually inverse on the vertices of the faces. It is
stated for real grades only. See
[Diagram and homology of the Rips input](math/finite-ph-computation.md#diagram-and-homology-of-the-rips-input).

`FiniteInput.runWithRepresentatives` adds original face-index cycle supports and,
for finite occurrences, bounding supports while preserving that exact ordered
output. Its correctness API proves actual signed simplicial boundary identities,
nonzero classes at alive face prefixes and their unit normal-form coordinates.
On a valid input, `runAtGrade` returns `representedOccurrences xs` filtered by
`AliveAt a` (`runAtGrade_eq_some_iff`). This filter is a sublist for every input
(`runAtGrade_sublist`). `sublevelClass_naturality` follows the actual integer-sublevel
classes from birth onward, and `sublevelClass_nonzero_iff`
identifies finite death and essential survival. The API retains equal-grade
exclusion. `runDegreeAtGrade` selects one degree in that same order;
`sublevelBasis` proves that its returned cycle classes form a basis of the entire
actual sublevel homology. `sublevelCoordinates` gives each class its unique
coefficient vector, and `sublevelCoordinates_naturality` represents every
inclusion by the executable `basisTransition` matrix, matching original birth
indices across queries. `basisTransition_comp` composes these matrices at ordered
cuts for every input list. `runCycleCoordinates` accepts arbitrary original-face F₂
vectors, checks that they are cycles in the selected degree and sublevel, and
returns their coefficients in that query order. Its correctness theorem identifies
the actual homology coordinates; zero and equality tests detect boundaries and
equal homology classes. `runCycleFilling` constructs an original-index filling
for every admitted cycle whose coordinates vanish. Its correctness API preserves
the returned coefficients in an actual sublevel chain and proves its signed
boundary is the supplied cycle; on admitted cycles, success is equivalent to
actual boundary membership. On a valid input, `cycleInput_sub` admits the difference of two
cycles at their common degree and grade. Under those hypotheses,
`runCycleFilling_sub_exists_iff` says that execution on the difference returns a filling
exactly when the two raw coordinate vectors agree. See
[cycle representatives](math/finite-ph-representatives.md).

`runHomologyMap` computes a vertex-induced homology map between two finite inputs
in these source and target bases. It validates every admitted face image, handles
noninjective vertex functions and proves agreement with the existing actual
`simplicialHomologyMap` on every class. Its matrix laws include identity,
composition and the existing sublevel-inclusion transition. See
[computing finite homology maps](math/finite-ph-maps.md).

`runHomologyLift` accepts a target cycle and computes a source cycle together
with a target chain whose boundary is the target minus the source image.
Success is equivalent to range membership for the actual induced homology map;
source coefficients round-trip in the existing basis order. The finite F₂ search
is exponential in source Betti dimension and intended for small groups. See
[homology preimages with chain certificates](math/finite-ph-lifts.md).

`runHomologyDimensions` computes the rank and nullity of the same finite F₂
induced map. Its correctness theorem identifies the returned numbers with the
actual homology map's image and kernel dimensions; public criteria characterize
injectivity and surjectivity. It validates all admitted face images even for
zero groups, and uses enumeration exponential in source Betti dimension.
See [homology-map dimensions](math/finite-ph-map-dimensions.md).

The same enumeration is available for any rectangular F₂ matrix, independently
of simplex input. For `M : Matrix (Fin m) (Fin n) (ZMod 2)`,
`F2Matrix.imageFinset M` is the computed set of images of all `2^n` source
vectors and `F2Matrix.rank M` is the base-two logarithm of its cardinality
(namespace `TDA.Persistence.Reduction`). `F2Matrix.rank_eq_finrank_range` and
`F2Matrix.rank_eq_matrixRank` identify the executed number with the dimension
of the range of `M.mulVecLin` and with Mathlib's noncomputable `Matrix.rank M`;
`F2Matrix.rank_toMatrix'` states the same for the matrix of a linear map
between coordinate spaces. `F2Matrix.rank_add_finrank_ker`,
`F2Matrix.rank_le_width` and `F2Matrix.rank_le_height` give rank–nullity and
the two shape bounds. There is no hypothesis on `m`, `n` or `M`: with no rows
or no columns the rank is zero. Write `F2Matrix.rank M`,
since `M.rank` in dot notation is Mathlib's function. The cost is exponential
in the number of columns; this is not an elimination algorithm.

`validateGlobalVertexMap xs ys f` checks both input lists and requires every
source face image to occur in the target at no later grade. Its correctness
lemmas identify this finite condition with preservation of every integer
sublevel, including cross-threshold maps. For any monotone sampling
`t : Fin s →o ℤ`, `sampledHomologyMap` constructs the natural transformation
of actual F₂ sublevel homology modules induced by that fixed vertex function.
Repeated and negative thresholds and collapsed faces are allowed.
`sampledHomologyMap_image_rank` identifies each image structure-map rank with
the range dimension of the actual simplicial map from the earlier source
sublevel to the later target sublevel. The generic
`finiteImage_structureMapRank` requires finite-dimensional target fibers,
with no finite-dimensional-source assumption. Identity specialization
recovers the ordinary source rank.

`runImageBarcode xs ys p f t` extracts a certified image barcode for the supplied
observations `t : Fin N → ℤ`. It returns `some out` exactly when both geometries,
global face-grade preservation and monotonicity of `t` validate. Empty, negative
and repeated observations are allowed; no observations are sorted or removed.
The executable path materializes every comparable-pair `homologyMapDimensions`
rank, extends that table by zero outside `0 ≤ i ≤ j < N`, and computes the signed
integer four-term differences. Their nonnegativity is proved before interpreting
them as natural multiplicities. Output intervals are ordered by birth, then
death, and equal intervals remain separate occurrences.

`imageBarcode_multiset` identifies the output multiset with `rankBarcode` of
the actual sampled image module. The multiplicity and rank laws retain all
endpoint counts and every forward rank; `imageBarcode_nonempty_iso` gives a
genuine natural isomorphism to its barcode realization. These are proof-side
consequences: extraction executes no quotient homology, chosen basis or
decomposition. Identity input yields the ordinary sampled source barcode.
Endpoints are observation indices with `birth < death ≤ N`; death `N` means
survival through the last observation only. It asserts no lifetime beyond or
between samples. The table uses quadratic storage and at most `N(N+1)/2` rank
evaluations, each using the existing enumeration exponential in source Betti
dimension. Output replication also costs the number of interval occurrences.


### Minimal-complement cardinalities for finite grids

Here `minimalComplement p` is the set of minimal elements of `{a | ¬ a ≤ p}` in a lattice; the cardinality and maximum functions add a `Finite` assumption. `PairPoset S` is the actual subtype `{q : WithTop S × WithTop S // q.1 ≤ q.2}` with inherited coordinatewise order. The grid bounds concern an actual `G : CoordinateGrid n` with nonempty coordinate factors.

`TDA.Persistence.FiniteLatticeComplementCardinality.mem_minimalComplement_pi_iff_of_orderBot` gives the caller-bound classification for products of lattices: membership in the product's minimal complement is equivalent to one coordinate being a minimal complement in its factor and every other coordinate equaling the supplied factor bottom. It needs no finiteness or linearity; each supplied `OrderBot` already provides its factor bottom and inhabitant, so no separate `Nonempty` assumption is needed. The compatibility theorem `mem_minimalComplement_pi_iff` retains its finite index and finite nonempty linear-factor assumptions, with canonical bottoms from the private factor enumeration `Fintype.ofFinite (T i)` and its `Fintype.toOrderBot` instances. The general classification alone does not bound the number of minimal complements by the number of factors, since a lattice factor may have multiple incomparable minimal complement values; the finite-chain product count retains its original hypotheses. The module also proves the old-top singleton correction for `WithTop`, and the exact restricted-diagonal plus bottom-axis decomposition for the existing `PairPoset` subtype. It then proves the `n`, `n`, and `2*n` maximum bounds for `G.Point`, `WithTop G.Point`, and `PairPoset G.Point` when the coordinate factors are nonempty (the last two require `n ≥ 1`). The old and new tops are treated as distinct elements.

`TDA.Persistence.FiniteGridInjectiveRankDimension.hasProjectiveDimensionLE_of_coordinateGrid` derives the actual `n - 1` Hom projective-dimension bound for every pointwise finite-dimensional ordinary injective on such a grid, for an arbitrary field. Its `termAt_isZero_of_coordinateGrid` consumer proves the same high-term vanishing for each supplied certified minimal resolution. The proof uses the proved grid count and the existing finite-injective dimension theorem; no dimension bound is supplied as input. These counts and the ordinary-injective Hom corollary are representation-side ingredients; the actual finite-dimensional incidence and quotient-module bound is stated below. That module result does not give a global-dimension bound for arbitrary modules or the universal `2n−2` persistence estimate. See [minimal-complement cardinalities in finite grids](math/finite-grid-complement-cardinality.md).

### Ordinary projective dimension on finite lattices

For an arbitrary field and finite bounded lattice, `TDA.Persistence.OrdinaryFiniteLatticeDimension.hasProjectiveDimensionLE`
proves that every pointwise finite-dimensional persistence functor itself has ordinary projective
dimension at most `FiniteInjectiveRankDimension.maxComplementCard`. The module also exposes the
actual hook-inclusion monomorphism, the ordinary dimension bound for finite hooks and pfd
rank-projectives, the loose bound from any actual finite rank-projective resolution's recorded
term count, and the complement-card bound for principal-downset and ordinary injective objects.
Its grid corollaries give bounds `n` on `CoordinateGrid n` and `2*n` on the actual interval-pair
poset when `n ≥ 1`.

This is a result in the actual `PModule` representation category. It does not assume an ordinary
dimension bound on the input, and it does not estimate arbitrary modules over the incidence
algebra. The actual Hom module and its finite-grid dimension bound are handled separately below;
they do not follow from this representation-category theorem alone. See
[ordinary projective dimension on finite lattices](math/ordinary-finite-lattice-dimension.md).

### Derived vertex tensors for the interval-pair incidence algebra

For a field `k`, a finite lattice `S`, and a strict vertex `v`,
let `A` be the interval-pair incidence algebra, `I` its diagonal ideal, and `B = A/I`.
`TDA.Persistence.IncidenceVertexTensorFunctor.vertexTensor v` is the additive functor from left
modules over the interval-pair incidence algebra to `k`-modules; write `F_v` for this functor. It
takes the actual character coinvariants, is left adjoint to `characterRestriction v`, and preserves
finite colimits, hence is right exact. Its Mathlib left-derived functors use the second,
left-module argument. The `diagonalQuotientProjectiveResolution` in
`TDA.Persistence.IncidenceVertexTor` is the actual projective resolution from the short exact row
`0 → I ↪ A ↠ B → 0`, with proved projectivity and exactness of these terms and maps. Applying the
functor gives zero in every positive derived degree, including one. The
canonical degree-zero comparison identifies `((F_v.leftDerived 0).obj B) ≅ k`, hence
`F_v(B) ≅ k`; the quotient-unit class maps to `1`. These statements hold for every strict vertex
and field. See [the resolution and derived comparison](math/incidence-vertex-tor.md) and the
focused consumers in `TDA.Persistence.IncidenceVertexTorExamples`.

`TDA.Persistence.IncidenceQuotientSimple` classifies the actual simple left modules over
`C = (A/I)ᵐᵒᵖ`, equivalently simple right modules over `B = A/I`. For every simple module there
is a unique strict vertex `v` with a `C`-linear isomorphism to the actual character-restriction
module `RightVertexModule v`; `rightVertexModule_iso_iff` distinguishes the vertices. The
underlying-`k` comparison with `((F_v.leftDerived 0).obj B)` is an existence isomorphism that
depends on the classification choice, while `IncidenceVertexTor.diagonalQuotient_leftDerivedZeroIso`
is the canonical degree-zero field comparison. Positive left-derived vanishing is supplied by
`IncidenceVertexTor.diagonalQuotient_leftDerived_pos_isZero`. See
[simple right modules over the quotient](math/incidence-quotient-simple-modules.md) and the
focused consumers in `TDA.Persistence.IncidenceQuotientSimpleExamples`. Its statements need no
scope or local instance in a client: the two-sidedness of the diagonal ideal that makes
`RightQuotient` a ring is the global instance `IncidenceQuotientSimple.diagonalIdealTwoSided`,
and `IncidenceQuotientSimpleClientExamples` states each classification theorem as a client
does. This is the simple-module
classification step used in BOOS24-v3 Lemma 5.7, specialized to the interval-pair quotient; it
does not assert the global-dimension conclusion of that lemma.

When a caller already has a `C`-linear isomorphism `i : M ≅ RightVertexModule v`,
`IncidenceQuotientSimple.leftDerivedZeroIso_of_rightVertexIso` constructs the `k`-linear
degree-zero comparison directly from that selected `i`, without requiring a simplicity instance.
The compatibility entry point `simpleModule_leftDerivedZeroIso` retains its simplicity-instance
parameter, and the simple-module classification APIs use that hypothesis. For positive degrees,
the derived object vanishes at every strict vertex, independently of the classified module; the
unique-vertex theorem packages this vanishing with its simple-module classification.

The reusable scalar transport from bundled left-module coinvariants to the natural quotient-field
action is public as `TDA.Persistence.IncidenceVertexTor.diagonalQuotientVertexCoinvariantsEquiv`,
with its representative law `diagonalQuotientVertexCoinvariantsEquiv_mkQ`. The constant family of
regular right-incidence modules used by the finite-free vertex biproduct is
`TDA.Persistence.IncidenceRegularVertex.regularFamily`. The quotient-resolution statements spell
out `ModuleCat.restrictScalars (quotientHom ...)` and `extensionFunctor` directly where each
construction occurs. The existing
`TDA.Persistence.FiniteRankProjectiveEndAlgebra.PairPoset` scope supplies the canonical
interval-pair instances.

`TDA.Persistence.IncidenceQuotientBaseChange.extensionFunctor` constructs actual right-module
extension along the quotient projection `A → A/I` by quotienting each incidence module by the
action of the kernel. The actual universal property is packaged as `extensionAdjunction`; the
functor preserves projectives and finite colimits (so it is right exact). `extensionRestrictionIso`
is the natural counit, identifying the extension of any restricted quotient module with that
module, and `regularExtensionIso` sends the regular incidence module to the regular quotient
module by the actual quotient map. For each strict vertex, `rightVertexExtensionDerivedZeroIso`
gives the canonical `C`-linear degree-zero derived comparison. The
`IncidenceQuotientDerivedOne` module proves that the actual quotient kernel is idempotent, that
extension preserves short exact rows with restricted quotient-module cokernel, and that applying
extension to any projective resolution of a restricted quotient module is exact at degree one.
Consequently `extension_leftDerived_one_isZero` proves the actual first left-derived vanishing for
every restricted quotient module, with `rightVertexExtension_leftDerived_one_isZero` as its
strict-vertex specialization. `IncidenceQuotientColumnAction` constructs an auxiliary additive
column functor whose natural assembly has image equal to the actual relation submodule and is
injective on every projective incidence module. `IncidenceQuotientDerived` uses this construction
to prove that the actual extension of every projective resolution is exact at every degree `n ≥ 2`
for every incidence module, and that `extension_leftDerived_isZero_atLeastTwo` gives the actual
categorical vanishing there. For a restricted quotient module, exactness and derived vanishing hold
in every positive degree, with `rightVertexExtension_leftDerived_positive_isZero` giving the
strict-vertex case. The unaugmented mapped resolution retains its potentially nonzero degree-zero
comparison; degree-one exactness for arbitrary incidence modules and degree-zero exactness are not
claimed. No numerical dimension bound or `2n−2` persistence estimate follows here. See
[right-module base change along the diagonal quotient](math/incidence-quotient-base-change.md)
and the focused consumers in `TDA.Persistence.IncidenceQuotientBaseChangeExamples`,
`TDA.Persistence.IncidenceQuotientDerivedOneExamples`, and
`TDA.Persistence.IncidenceQuotientDerivedExamples`.

`TDA.Persistence.IncidenceQuotientProjectiveResolution.extensionProjectiveResolution` turns any
actual projective resolution of a restricted quotient module into an augmented projective
resolution of the quotient module, with complex literally given by termwise extension and
augmentation followed by the natural counit. Its computation laws expose the terms,
differentials, and representative-class formula, and it transports any supplied termwise
vanishing-above-degree condition. `extension_hasProjectiveDimensionLE_restricted` transfers each
finite projective-dimension bound from the restricted module, while
`projectiveDimension_le_restriction` proves the unconditional comparison in `WithBot ℕ∞`,
including zero objects and infinite projective dimension. These results use the actual diagonal-column
assembly and ordinary projective epimorphisms; they do not imply a numerical incidence bound or a
`2n−2` stability estimate. See
[right-module base change along the diagonal quotient](math/incidence-quotient-base-change.md)
and the focused consumers in
`TDA.Persistence.IncidenceQuotientProjectiveResolutionExamples`.

For `k : Type u`, `TDA.Persistence.IncidenceQuotientDimension` bounds the projective dimension of
finite-length right quotient modules in `ModuleCat.{u}` by the supremum of the projective
dimensions of the actual strict-vertex modules. It also gives the natural uniform-bound
equivalence and both corresponding results for modules finite-dimensional under the restricted
`k`-action. All four statements use `ModuleCat.{u}`, for example `ModuleCat.{0}` over `ZMod 2`.
The proof uses the #699 classification in a Mathlib finite-length extension induction. See
[finite-length quotient dimensions](math/incidence-quotient-finite-length-dimension.md) and the
consumers in `TDA.Persistence.IncidenceQuotientDimensionExamples`.

`TDA.Persistence.IncidenceVertexRepresentation.vertexFunctor` sends every actual right module
over the interval-pair incidence ring to its covariant representation on all diagonal-unit-fixed
vertex fibers, with the canonical restricted field action. The actual projector maps give a
linear equivalence between the module and the finite product of its fibers. An explicit
matrix-unit reconstruction proves full faithfulness and provides both Hom inverse laws.
`rightIncidenceShortExact_iff_vertexPointwise` characterizes actual categorical short exact rows
by pointwise fiber exactness, and `finiteDimensional_iff_vertexFibers` characterizes finite
dimension over the restricted field. The results apply to arbitrary modules and include
diagonal vertices; essential surjectivity, an equivalence with all persistence functors, and
projective-dimension transport by this representation theorem alone are not established here. The
separate finite-dimensional module comparison below uses the actual regular-module vertex image
and finite-free covers. See
[actual vertex representations of right incidence modules](math/incidence-vertex-representation.md)
and the Bool regular-module examples in `TDA.Persistence.IncidenceVertexRepresentationExamples`.
`IncidenceRegularVertex.regularVertexIso` identifies the regular module's actual vertex image with
the graded free module on interval-pair vertices; its public coefficient and birth laws compute
the identification on each fiber. `IncidenceRegularVertex.regular_finiteDimensional` proves
finite-dimensionality over `k` of the actual regular right-incidence module with its canonical
restricted field action. `IncidenceRegularVertex.incidence_finiteDimensional` proves
finite-dimensionality over `k` of the incidence algebra via `regularIncidenceLinearEquiv`, the
explicit `k`-linear equivalence induced by `unop`. These are vector-space dimension results, not
ordinary projective-dimension bounds.

### Canonical PairPoset instances

For incidence-algebra clients with `{k : Type u} [Field k]` and
`{S : Type} [Lattice S] [Finite S]`, use
`open scoped TDA.Persistence.FiniteRankProjectiveEndAlgebra.PairPoset` to activate the canonical
`PairPoset S` instances used by the library. The scope provides the existing finite
enumeration, order decisions, locally finite order, and two-sidedness proof for the diagonal
ideal. These transparent aliases select the producer's original data, including the filtered
subtype enumeration; they do not promise definitional equality with arbitrary caller-selected
noncanonical instances. The enumeration and locally finite order require `[Finite S]`; the
order decisions require only `[Lattice S]`, and the diagonal-ideal proof retains the field
assumption.

This scope does not provide endpoint or bounded-order structures. The incidence and quotient
projective-dimension bounds keep their `[OrderBot S] [OrderTop S]` assumptions and their
displayed `pairPosetLattice` and `pairPosetBoundedOrder` choices. Native finite instances on
`Bool` and `Fin 2` remain unchanged.

### Ordinary projective dimensions of actual incidence modules

For an arbitrary field and finite bounded lattice `S`,
`TDA.Persistence.IncidenceVertexProjectiveDimension.hasProjectiveDimensionLE` proves that every
finite-dimensional actual right module over the interval-pair incidence ring has projective
dimension at most the maximum minimal-complement count of `PairPoset S`. The module's ordinary
projective dimension is compared with that of its actual all-vertex representation by
`hasProjectiveDimensionLE_of_vertex`; the representation bound comes from
`OrdinaryFiniteLatticeDimension`. The quotient theorem
`quotient_hasProjectiveDimensionLE` gives the same bound for finite-dimensional actual right
modules over the diagonal quotient, measured with the canonical restricted `k`-action.

For an actual coordinate grid `G : CoordinateGrid n` with nonempty factors and `n ≥ 1`, the
incidence and quotient grid theorems give bound `2*n` for every such finite-dimensional module.
These are unconditional consequences for the stated finite-dimensional modules: no resolution or
projective-dimension bound is an input. The result does not establish essential surjectivity of the
vertex representation or finite projective dimension for arbitrary incidence modules. It also
does not establish the real-coordinate transfer or final stability result. See
[ordinary projective dimensions of actual incidence modules](math/incidence-projective-dimension.md)
and the focused consumers in
`TDA.Persistence.IncidenceVertexProjectiveDimensionExamples`, which apply the
complement-count bound and the incidence grid bound to zero modules and to the
nonzero regular module.

### Actual Hom modules and their cokernels

For any field `k`, finite indexing preorder `S`, and pointwise finite-dimensional
`X,Y : PModule k S`, `FiniteHomDimension.finiteDimensional_hom` proves that the
natural-transformation space `(X ⟶ Y)` is finite-dimensional over `k`. This is
the vector space of morphisms; the hook-generator persistence module
`H(M) = (homFunctor.obj M)` below is a different object, whose ordinary
projective dimension is treated separately.

Over a field and a finite partial order, `TwoInjectivePresentation.firstInjective` is the
coordinate injective of a persistence module. For a pointwise finite-dimensional module, the
first coordinate embedding is monic. Its categorical cokernel forms a pointwise short exact row
(`cokernelRow`) and embeds in the second coordinate injective. Composing the cokernel projection
with this second embedding gives the differential. `firstInjective_injective` and
`secondInjective_injective` give injectivity of the objects, and `shortComplex_exact` gives
exactness at the first injective. `TDA.Persistence.TwoInjectiveHomDimensionExamples` tests
injectivity of both coordinate objects and exactness at the first injective on a nonzero rational
constant module over a three-point fork, with `instDecidableEqForkPoint` providing decidable
equality for its index type.

For an arbitrary field and a finite bounded lattice `S`, let `P = PairPoset S` and let
`D(P) = maxComplementCard (S := P)`. Write `H(M) = (homFunctor.obj M)` and let `K(M)` be the
actual categorical cokernel of the map induced by `homFunctor` on the two-injective differential.
For every pointwise finite-dimensional `M : PModule k S`,
`FiniteRankProjectiveHomQuotientDimension.homCokernel_hasProjectiveDimensionLE` proves the
ordinary projective-dimension bound `D(P)` for `K(M)`. The proof establishes its
finite-dimensionality from `M`; neither a projective-dimension estimate nor compatible scalar
action is assumed.

For an actual `n`-coordinate grid with nonempty factors and `n ≥ 1`, the actual Hom cokernel has
ordinary projective dimension at most `2*n`, while `H(M)` has ordinary projective dimension at
most `2*n-2`. Every supplied certified
minimal finite-rank-projective resolution of such an `M` has zero `termAt j` for `j > 2*n-2`.
This concerns the highest nonzero degree and is insensitive to terminal zero padding; it is not a
bound on the raw stored length. The coefficient field remains arbitrary. Its real-coordinate
transfer is documented above; the finite signed-hook matching and squared
bound are proved in [signed hook bottleneck stability](#signed-hook-bottleneck-stability). See
[finite-grid Hom-module and Hom-cokernel dimensions](math/finite-rank-projective-hom-quotient-dimension.md)
and the rational and grid consumers in
`TDA.Persistence.FiniteRankProjectiveHomQuotientDimensionExamples`.

The standalone fixture `TDA.Persistence.FiniteRankProjectiveHomNonprojectiveExamples` exhibits
both rank nonprojectivity of a persistence module and ordinary categorical nonprojectivity of
its actual hook-generator Hom module. For every field, `bottomSimple` is the principal-downset
module at the bottom of `Square = Bool × Bool`; the actual Hom module has ordinary projective
dimension exactly one. Every certified minimal finite rank-projective resolution of
`bottomSimple` has a nonzero `termAt 1` and zero terms for `j > 1`, and a separate existential
theorem derives a certificate with those properties from the field alone. The exact dimension
claim is about the Hom module, and this finite-lattice example does not assert sharpness of the
`2*n-2` coordinate-grid bound. The fixture selects the preorder category with a public scoped
instance; consumers can use it with `open scoped TDA.Persistence.FiniteRankProjectiveHomNonprojectiveExamples`.

## Acyclic matchings for discrete Morse reduction

`TDA.Persistence.Morse.AcyclicMatching` (imported by `TDA.Persistence`) states matchings
on the faces `TotalFace K` of a preabstract simplicial complex `K` on any vertex type, as
relations `M σ τ` ("`σ` is matched with its codimension-one coface `τ`"). `IsMatching M`
requires `σ ⋖ τ` for every pair, at most one pair per lower cell and per upper cell, and no
upper cell that is also a lower cell; `TDA.Simplicial.covBy_iff_subset_card` reads `σ ⋖ τ`
as `σ ⊆ τ ∧ #τ = #σ + 1`.

`arrow M` is the modified Hasse diagram on all faces, including unmatched and isolated ones:
an unmatched cover pair `σ ⋖ τ` gives the arrow `τ → σ` (coface to face) and a matched pair
gives `σ → τ` (face to coface). `IsAcyclic M` forbids directed cycles of `arrow M`, and
`IsAcyclicMatching M` is `IsMatching M ∧ IsAcyclic M`; the empty matching satisfies it.
For a matching, `isAcyclic_iff_isMNAcyclic` proves acyclicity equivalent to the
Mischaikow–Nanda Def. 2.2 form `IsMNAcyclic` (the order generated by `mnRel` on matched
lower cells is a partial order; `isMNAcyclic_iff_irrefl` restates it as the absence of an
`mnRel` cycle).

`IsTopologicalRank M rank` asks for `rank : TotalFace K → ℕ` with `rank u < rank v` for every
arrow `u → v`; faces with no arrow between them may tie. Such a rank implies acyclicity, and
`isAcyclic_iff_exists_rank` proves the converse with finitely many faces
(`[Finite (TotalFace K)]`); that direction is a classical existence proof.

For `f : FilterFunction K α` over a linear order, `IsGradePreserving f M` requires equal
grades on every pair, and `restrictSublevel f r M` keeps the pairs inside `f.sublevel r`.
The restriction of an acyclic matching to every sublevel is an acyclic matching, and an
equal-grade pair never straddles a sublevel. `IsFilteredAcyclicMatching f M`, the
Mischaikow–Nanda Def. 4.1 form for sublevel frames, is a matching whose pairs never straddle
a sublevel and whose restriction to every sublevel is acyclic;
`isFilteredAcyclicMatching_iff` proves it equivalent to
`IsAcyclicMatching M ∧ IsGradePreserving f M`.

These are semantic predicates only. The module provides no executable checker, chain
contraction, Morse complex, persistence isomorphism, matching generation or runtime bound.
See [acyclic matchings for discrete Morse reduction](math/discrete-morse-matchings.md) and
the [MN13 source mapping](math/references.md#MN13).

`TDA.Persistence.Morse.FiniteInputMatching` (imported by `TDA.Persistence`, namespace
`TDA.Persistence.Morse.MatchingInput`) checks a matching supplied on a finite input
`xs : FiniteInput.Input`. Faces are list positions `Fin xs.length`, and a matching is a list
`pairs : Pairs xs` of ordered (lower, upper) position pairs. `IsMatching xs pairs` requires
pairwise distinct endpoints (`endpoints pairs`), a cover `IsCover xs i j` (subset with exactly
one more vertex) for every pair and equal grades. A reversed pair is rejected, not normalised,
and a pair listed twice counts as reuse. The certificate is `rank : Fin xs.length → ℕ`, and
`IsTopologicalRank xs pairs rank` asks for `rank u < rank v` along every list-level arrow
(unmatched cover pairs coface to face, listed pairs face to coface). `MatchingInput.check xs
pairs rank : Bool` decides both, and `check_eq_true_iff` proves that it returns `true` exactly
when `IsMatching xs pairs ∧ IsTopologicalRank xs pairs rank` holds. The executable predicates
need no validity proof.

For `h : Valid xs`, `toRel xs h pairs` is the induced relation on the faces of
`complex xs h`. `exists_check_iff` proves that some rank is accepted exactly when
`pairs.Nodup` holds and `toRel xs h pairs` is an acyclic matching with equal grades for
`gradeFilter xs h`, and `exists_check_iff_isFilteredAcyclicMatching` states the same with
`IsFilteredAcyclicMatching`. `pairs.Nodup` is needed because `toRel` forgets repeated pairs.
`certify? xs pairs rank` returns a `CertifiedMatching xs` (the pairs, the rank and both
proofs) exactly when `check` accepts. Its `critical` list holds the unmatched positions in
increasing order, and `criticalReport` lists each with its dimension `(xs.get i).1.card - 1`
and original grade `(xs.get i).2`; `trichotomy` and `critical_length_add` classify and count
the positions. `TDA.Persistence.Morse.FiniteInputMatchingExamples` (imported by
`TDA.Persistence.Examples`) holds accepted and rejected fixtures, including the multi-grade
square with critical faces A, AD and ACD. `check` does not search for a matching or rank, and
no runtime bound is stated; see
[checking a supplied matching](math/discrete-morse-matchings.md#checking-a-supplied-matching).

`TDA.Persistence.Morse.FiniteInputMatchingGeneration` (imported by `TDA.Persistence`, same
namespace) generates a certified matching. `MatchingInput.candidates xs` lists the same-grade
cover pairs of positions in the fixed lexicographic (lower, upper) order, and `generate xs :
CertifiedMatching xs` is one greedy pass over them from the empty matching: a candidate is
appended exactly when `certify?` accepts the extended list with the rank `candidateRank`
computes for it. `generate` is total and needs no `Valid` hypothesis.
`generate_pairs_sublist` proves that the generated pairs are a sublist of the candidates,
`generate_check` that `check` accepts them with the generated rank, and, for `h : Valid xs`,
`generate_isFilteredAcyclicMatching` that they form a filtered acyclic matching for
`gradeFilter xs h`. The result depends on the list order of `xs`. No maximality, optimality,
completeness of `candidateRank` (that it finds a rank whenever the extended list is acyclic,
so that every rejected candidate reuses a face or closes a cycle), invariance under reordering
or runtime bound is claimed.
`TDA.Persistence.Morse.FiniteInputMatchingGenerationExamples` (imported by
`TDA.Persistence.Examples`) evaluates the pass on the checker inputs; see
[generating a matching greedily](math/discrete-morse-matchings.md#generating-a-matching-greedily).

`TDA.Persistence.Morse.Optimal.Count` (imported by `TDA.Persistence`, namespace
`TDA.Persistence.Morse.Optimal`) counts the pairs of a relation `R : Rel C` on the faces
`FaceOf C` of a `C : FiniteComplex n`. `pairs C R` is the number of related pairs,
`lowerCount C R d` the number whose lower face has `d + 1` vertices, and `missed C R` the number
of triangles of `C` that are not the upper face of a pair; all three are `Nat.card` of finite
subtypes. `reaches C b` states that some acyclic matching on `C` has at least `b` pairs. For a
matching, `pairs_eq_lowerCount` splits the pairs into vertex–edge and edge–triangle pairs when
every face has at most three vertices, `lowerCount_one_add_missed` shows that the edge–triangle
pairs and the missed triangles together number the triangles, and
`critical_add_two_mul_pairs` adds the faces in no pair to twice the pair count to get the face
count. For an acyclic matching and a complex with a supported vertex,
`lowerCount_zero_add_one_le` leaves at least one supported vertex out of every vertex–edge pair.
`TDA.Persistence.Morse.Optimal.CountExamples` (imported by
`TDA.Persistence.Examples`) treats the empty complexes `emptyZero` and `emptyTwo`
(`emptyZero_reaches_iff`, `emptyTwo_reaches_iff`, `emptyTwo_card_vertices`), the isolated
vertex `point` (`point_reaches_zero`, `point_not_reaches_one`), the `segment`
(`segment_reaches_one`, `segment_not_reaches_two`), the filled `triangle`
(`triangle_reaches_three`, `triangle_not_reaches_four`, `triangle_empty_missed`) and the
three-edge `loop` (`loop_reaches_two`, `loop_not_reaches_three`).

`TDA.Persistence.Morse.Optimal.Spokes` (imported by `TDA.Persistence`, same namespace) roots a
finite complex. For `C : FiniteComplex n`, `rooted C : FiniteComplex (n + 1)` consists of the
faces of `C` relabelled along `Fin.castSucc`, a singleton for every label of `Fin (n + 1)`, and
the spokes `{Fin.castSucc i, Fin.last n}` for `i : Fin n` (`mem_rooted_faces`).
`rootedTriEquiv C : Face C.toPre 2 ≃ Face (rooted C).toPre 2` relabels the triangles
(`rootedTriEquiv_apply_val`); by `subset_rootedTriEquiv_iff` the edges of `rooted C` inside a
relabelled triangle are exactly the relabelled edges of the old triangle; `rooted_card_le` bounds
the faces of `rooted C` by three vertices when the faces of `C` have that bound;
`card_rooted_vertices` gives `n + 1` vertices. A `Peel C` assigns each triangle a `time`
and possibly a `chosen` edge inside it, such that every other triangle containing a chosen edge
has an earlier time (`Peel.chosen_injective`: no edge is chosen twice); `skipped p` counts the
triangles with no chosen edge. `lift_peel p` states that some acyclic matching `R` of
`rooted C` has `pairs (rooted C) R + skipped p = n + Nat.card (Face C.toPre 2)`.
`TDA.Persistence.Morse.Optimal.SpokesExamples` (imported by `TDA.Persistence.Examples`) roots
the empty complex (`rooted_emptyC_faces`, `rooted_emptyC_vertices`, `emptyPeel_lift`), lifts the
filled triangle with a chosen edge to four pairs (`trianglePeel_lift`), and treats two triangles
sharing an edge on `Fin 5` (`twoTri_no_shared_choice`, `rooted_twoTri_label_four`,
`rooted_twoTri_triangles`, `twoPeel_skipped`, `twoPeel_lift`), and the full simplex on `Fin 5`
with every triangle skipped (`simplexPeel_lift`).

## Unit cancellation of filtered based complexes

`TDA.Persistence.Morse.UnitCancellation` (imported by `TDA.Persistence`, namespace
`TDA.Persistence.Morse.Cancellation`) cancels one unit pair of a finite based complex. The
carrier is a finite type `ι` with `D : Matrix ι ι k` over a commutative ring `k`, in the column
convention of `FiniteInput.boundary`: `D r c` is the coefficient of `r` in `d c`, and matrix
product is composition. `Cancellation.IsBasedDifferential degree D` asks for `D * D = 0` and
`D r c ≠ 0 → degree c = degree r + 1`; `Cancellation.IsFilteredDifferential degree grade D`
adds `GradeNonincreasing grade grade D` (`D r c ≠ 0 → grade r ≤ grade c`) for an integer grade.
No basis order, triangularity or free-face condition is assumed. `isFilteredDifferential_boundary`
proves that the boundary of every valid `FiniteInput` is a filtered differential for
`FiniteInput.degree` and the list grades.

`IsUnitPair D a b` is a structure with fields `ne : a ≠ b` and `coeff : D a b = 1`. The
survivors `PairSurvivor a b` are the subtype of generators other than `a` and `b`, with their
original IDs. `reducedDifferential D a b`, `projection D a b`, `inclusion D a b` and
`homotopy a b` (`H a = b`, zero elsewhere) are computable entry formulas, for instance
`reducedDifferential D a b r s = D r s - D r b * D a s`;
`reducedDifferential_eq_projection_mul_inclusion` gives `d' = p D i` when `D a b = 1`.
`reducedDifferential_eq`, `projection_eq` and `inclusion_eq` identify them with
`Q (D - D H D) J`, `Q (1 - D H)` and `(1 - H D) J` for every `D`. Under `D * D = 0` and
`IsUnitPair D a b`, the five contraction identities are `reducedDifferential_sq_zero`
(`d' d' = 0`), `projection_mul` (`p D = d' p`), `mul_inclusion` (`D i = i d'`),
`projection_mul_inclusion` (`p i = 1`, which needs only `a ≠ b`) and
`one_sub_inclusion_mul_projection` (`1 - i p = D H + H D`). `homotopy_mul_homotopy`,
`projection_mul_homotopy` and `homotopy_mul_inclusion` give `H H = 0`, `p H = 0` and `H i = 0`
from `a ≠ b` alone.

For a based differential and a unit pair, the degree theorems relate the degrees on the
supports of the four maps, and `isBasedDifferential_reduced` makes `d'` a based differential
for the inherited degree. If `D` is grade-nonincreasing and `grade a = grade b`, then `d'`,
`p`, `i` and `H` are grade-nonincreasing (`reducedDifferential_gradeNonincreasing`,
`projection_gradeNonincreasing`, `inclusion_gradeNonincreasing`,
`homotopy_gradeNonincreasing`), and
`GradeNonincreasing.mulVec_sublevelSupported` shows that such matrices preserve vectors
supported in grades `≤ t`. `isFilteredDifferential_reduced` proves that `d'` is a filtered
differential for a filtered differential, a unit pair and equal grades.
`TDA.Persistence.Morse.UnitCancellationExamples` (imported by `TDA.Persistence.Examples`)
evaluates the filled triangle, a pure unit pair, an unequal-grade pair with no
grade-nonincreasing contracting homotopy, and a tie-order example over `ZMod 2`. These modules
provide no iteration, homology or persistence isomorphism, chosen ordering of survivors to
`Fin`, rescaling by a general unit or runtime bound; see
[unit cancellation of a filtered chain complex](math/discrete-morse-cancellation.md).

## Filtered contractions of based complexes

`TDA.Persistence.Morse.FilteredContraction` (imported by `TDA.Persistence`, namespace
`TDA.Persistence.Morse.Cancellation`) bundles a contraction of based complexes as data.
`FilteredContraction degree grade D degree' grade' D'` takes finite carriers `ι` and `κ` with
decidable equality, a commutative ring `k`, the large complex `(degree, grade, D)` on `ι` and
the small complex `(degree', grade', D')` on `κ`, all as parameters. Its data are
`proj : Matrix κ ι k`, `incl : Matrix ι κ k` and `htpy : Matrix ι ι k`; its fields are the
chain-map equations `proj * D = D' * proj` and `D * incl = incl * D'`, `proj * incl = 1`,
`1 - incl * proj = D * htpy + htpy * D`, the side conditions `htpy * htpy = 0`,
`proj * htpy = 0` and `htpy * incl = 0`, degree support (`proj` and `incl` preserve degree and
`htpy` raises it by one on their supports) and `GradeNonincreasing` for all three matrices.
`D * D = 0` is not a field.

`FilteredContraction.refl` is the identity contraction. `c₁.trans c₂` composes in
diagrammatic order, with projection `c₂.proj * c₁.proj`, inclusion `c₁.incl * c₂.incl` and
homotopy `c₁.htpy + c₁.incl * c₂.htpy * c₁.proj`. `c.reindex e` transports the small complex
along `e : κ ≃ μ` by `submatrix`, and `c.copy hdeg hgr hD` keeps the matrices while rewriting
the small complex's degree, grade and differential along equalities. `ofUnitPair hD hp hg`
packages the cancellation of an equal-grade unit pair of a filtered differential as a
contraction onto `(degree ∘ Subtype.val, grade ∘ Subtype.val, reducedDifferential D a b)`.
Each construction has `@[simp]` `rfl` lemmas for its three matrices. `differential_eq` proves
`D' = proj * D * incl`; `sq_zero_target` derives `D' * D' = 0` from `D * D = 0`; and
`isBasedDifferential_target` and `isFilteredDifferential_target` transfer the based and
filtered differential properties to `D'`. `proj_mulVec_incl_mulVec` and
`sub_incl_mulVec_proj_mulVec` are the vector forms `proj (incl y) = y` and
`x - incl (proj x) = D (htpy x) + htpy (D x)`. `GradeNonincreasing.add` closes grade bounds
under sums. `TDA.Persistence.Morse.FilteredContractionExamples` (imported by
`TDA.Persistence.Examples`) composes two cancellations on the filled triangle and transports
the result to a flat subtype of critical cells, over `ZMod 2`. This module provides no
iteration, homology or persistence isomorphism; homology and the isomorphism induced by a
contraction are in
[sublevel homology of filtered based complexes](#sublevel-homology-of-filtered-based-complexes).
See
[filtered contractions and their composition](math/discrete-morse-cancellation.md#filtered-contractions-and-their-composition).

## Iterated cancellation along pivot schedules

`TDA.Persistence.Morse.IteratedCancellation` (imported by `TDA.Persistence`, namespace
`TDA.Persistence.Morse.Cancellation`) cancels a supplied list of unit pairs head first and
composes the single cancellations into one filtered contraction onto the generators that are
not cancelled. A schedule is a list `l : List (ι × ι)` of (lower, upper) pairs, and
`scheduleEndpoints l` lists its `2·|l|` endpoints in order. `IsPivotSchedule grade D l` asks
that the endpoints are distinct, that every pair `(a, b)` has `D a b = 1` and
`grade a = grade b`, and that `l.Pairwise fun p q => D p.1 q.2 = 0`: the lower generator of a
pair is never a face of the upper generator of a later pair. The instance
`IsPivotSchedule.decidable` decides it when equality of generators and of coefficients is
decidable, and `isPivotSchedule_iff_get` gives the indexed form: `D (a i) (b j) ≠ 0` with
`i ≠ j` forces `j < i`, so the matched block is unit lower triangular in schedule order.

`cancelStep D a b r s = D r s - D r b * D a s` is the entry formula of
`reducedDifferential D a b` on all of `ι`, and `scheduleMatrix l D` applies it along `l`,
head first. `cancelStep_apply_of_eq_zero` leaves every column `s` with `D a s = 0` unchanged,
and `IsPivotSchedule.cancelStep_apply_snd` applies this to the upper generators of the tail of
a pivot schedule. `IsPivotSchedule.cancelStep` proves that the tail is a pivot schedule for
`cancelStep D p.1 p.2`, `IsPivotSchedule.head_not_mem` that the two generators of the head
pair are distinct and are not endpoints of the tail, and `IsPivotSchedule.isUnitPair_reducedDifferential`
that every later pair is an `IsUnitPair` of `reducedDifferential D a b`.

`scheduleSurvivors l S` removes the endpoints from a Finset pair by pair
(`mem_scheduleSurvivors`), `criticalSet l = scheduleSurvivors l Finset.univ` consists of the
generators that are not endpoints (`mem_criticalSet`), and `Critical l` is the subtype of
original generators in `criticalSet l`, with
`Fintype.card (Critical l) = Fintype.card ι - 2 * l.length` for distinct endpoints
(`card_critical`). `criticalDifferential D l` is `scheduleMatrix l D` restricted to
`Critical l`; it takes no hypothesis.

For `hD : IsFilteredDifferential degree grade D` and `hl : IsPivotSchedule grade D l`,
`FilteredContraction.ofSchedule hD hl` is a `FilteredContraction` of `(degree, grade, D)` onto
`(degree ∘ Subtype.val, grade ∘ Subtype.val, criticalDifferential D l)` on `Critical l`. It is
`FilteredContraction.toUniv`, which restates the complex on `{x // x ∈ Finset.univ}`, followed
by `FilteredContraction.ofScheduleOn`, which composes with `trans` the steps
`FilteredContraction.cancelOn`: `ofUnitPair` on a Finset-indexed carrier, transported by
`reindex` along the concrete `FilteredContraction.survivorEquiv` and restated by `copy`.
`criticalDifferential_eq` proves `criticalDifferential D l = proj * D * incl`,
`isFilteredDifferential_criticalDifferential` that `criticalDifferential D l` is a filtered
differential for the inherited degree and grade, and `ofSchedule_congr` that the three
matrices depend on `D` only through its value. All data are computable.
`TDA.Persistence.Morse.IteratedCancellationExamples` (imported by `TDA.Persistence.Examples`)
evaluates the schedule contraction of the multi-grade square of
`TDA.Persistence.Morse.FiniteInputMatchingExamples` and of the regraded filled triangle, and
records that no order of the cyclic pairs on the hollow triangle is a pivot schedule, over
`ZMod 2` by `decide +kernel`. This module provides no derivation of a schedule from a
matching, no explicit path formula for the matrices, no order independence and no homology
statement for `ofSchedule`; see
[iterated cancellation along a pivot schedule](math/discrete-morse-cancellation.md#iterated-cancellation-along-a-pivot-schedule).
A schedule derived from a certified matching is in
[pivot schedules of certified matchings](#pivot-schedules-of-certified-matchings).

## Sublevel homology of filtered based complexes

`TDA.Persistence.Morse.FilteredHomology` (imported by `TDA.Persistence`, namespace
`TDA.Persistence.Morse.Cancellation`) forms the homology of the grade sublevels of a based
complex `(degree, grade, D)` on a finite carrier `ι : Type u` over a commutative ring
`k : Type v`, with `degree : ι → ℕ` and `grade : ι → ℤ`. `DegreeSupported degree p x` says that
`x` vanishes outside degree `p`. `sublevelChains degree grade p t` is the submodule of vectors
with `DegreeSupported degree p x` and `SublevelSupported grade t x`, `sublevelCycles` adds
`D.mulVec x = 0`, `sublevelBoundaries` is the image under `D` of the degree-`p + 1` sublevel
chains, and `sublevelHomology degree grade D p t` is the quotient of the cycles by the
boundaries that lie among them. The definitions take no hypothesis on `D`;
`sublevelBoundaries_le_sublevelCycles` proves that every sublevel boundary is a sublevel cycle
when `IsFilteredDifferential degree grade D` holds. `sublevelHomologyMap` is induced by the
inclusion of cycles for `t ≤ t'`, and `sublevelHomologyPModule degree grade D p` is the
persistence module `PModule.{v, 0, max u v} k ℤ` with these structure maps.

For `c : FilteredContraction degree grade D degree' grade' D'` with carriers `ι κ : Type u`,
`c.homologyProj p t` and `c.homologyIncl p t` are induced by `proj` and `incl`.
`c.sublevelHomologyEquiv p t` is a `LinearEquiv` with forward map `homologyProj` and inverse
`homologyIncl`, and `c.sublevelHomologyIso p` is the natural isomorphism
`sublevelHomologyPModule degree grade D p ≅ sublevelHomologyPModule degree' grade' D' p` from
the large complex to the small one, whose `hom` components are `homologyProj`
(`sublevelHomologyIso_hom_app`). `c.finrank_sublevelHomology_eq p t` equates the
`Module.finrank` of the two sublevel homologies. None of these results about `c` assumes
`D * D = 0`. The maps, the persistence module and the isomorphisms are `noncomputable`.
`TDA.Persistence.Morse.FilteredHomologyExamples` (imported by `TDA.Persistence.Examples`)
computes the sublevel homology dimensions of the critical complex of the filled triangle with
the grade `cGrade` over `ZMod 2`, and transports them to the triangle through the contraction.
These modules provide no bridge from `sublevelHomologyPModule` to `sublevelModule` or
`simplicialHomologyPModule`; see
[sublevel homology and the induced isomorphism](math/discrete-morse-cancellation.md#sublevel-homology-and-the-induced-isomorphism).
For the boundary complex of a valid `FiniteInput`, the bridge is in
[the simplicial bridge and the Morse persistence theorem](#the-simplicial-bridge-and-the-morse-persistence-theorem).

## Pivot schedules of certified matchings

`TDA.Persistence.Morse.MatchingSchedule` (imported by `TDA.Persistence`, namespace
`TDA.Persistence.Morse.MatchingInput`) connects a certified matching `c : CertifiedMatching xs`
on a finite integer-graded input to
[iterated cancellation along pivot schedules](#iterated-cancellation-along-pivot-schedules).
Over `ZMod 2`,
`coverIncidence xs i j` is `1` exactly when `IsCover xs i j` holds and the face at position
`i` is nonempty; `boundary_eq_coverIncidence` proves `FiniteInput.boundary xs = coverIncidence xs`
for every input. `isCover_of_boundary_ne_zero` shows that a nonzero boundary entry is a cover,
and, on a valid input, `boundary_eq_one_of_isCover` gives every cover the coefficient `1` and
`boundary_ne_zero_iff` identifies the nonzero entries with the covers.

`CertifiedMatching.schedule` is `c.pairs.insertionSort fun p q => c.rank p.1 ≤ c.rank q.1`,
the certified pairs sorted stably by non-decreasing rank of the lower face. `schedule_perm`
proves that it is a permutation of `c.pairs`, `schedule_pairwise_rank_le` that it is sorted,
and `scheduleEndpoints_perm` that its endpoints are those of `c.pairs`, reordered.
`rank_lt_of_boundary_ne_zero` proves `c.rank q.1 < c.rank p.1` for certified pairs `p ≠ q`
with `FiniteInput.boundary xs p.1 q.2 ≠ 0`, through the arrows `q.1 → q.2 → p.1`, and
`isPivotSchedule_schedule` that, for `h : Valid xs`, `c.schedule` is an `IsPivotSchedule` for
`FiniteInput.boundary xs` with the list grade `fun i => (xs.get i).2`.

`mem_criticalSet_schedule` identifies `criticalSet c.schedule` with the critical positions
`c.critical`, and `card_critical_schedule` counts `Critical c.schedule` as
`c.critical.length`. `CertifiedMatching.morseDifferential` is
`criticalDifferential (FiniteInput.boundary xs) c.schedule`; it takes no validity hypothesis
and is computable. For `h : Valid xs`, `CertifiedMatching.morseContraction` is
`FilteredContraction.ofSchedule` of the boundary complex `(degree xs, list grade, boundary)`
onto `(degree xs ∘ Subtype.val, list grade ∘ Subtype.val, morseDifferential)`,
`isFilteredDifferential_morseDifferential` proves that the Morse differential is a filtered
differential for these inherited degrees and grades, and `CertifiedMatching.morseHomologyIso`
is the `noncomputable` isomorphism `sublevelHomologyIso` of the contraction in each degree `p`.
`TDA.Persistence.Morse.MatchingScheduleExamples` (imported by `TDA.Persistence.Examples`)
evaluates the schedules, critical positions and Morse differentials of three certificates on
the multi-grade square, including a tie in the rank, by `decide +kernel`; each such `decide`
on a goal that mentions `FiniteInput.boundary` runs after rewriting with
`boundary_eq_coverIncidence`. This module provides no bridge from
`sublevelHomologyPModule` to `sublevelModule` or `simplicialHomologyPModule`, no main theorem
of #1041, no gradient-path formula for `morseDifferential`, no independence of it from the
rank or the tie order, no reducer adapter, ordering of the critical generators or `Equiv` to
`Fin`, and no homology computation by evaluation; see
[the pivot schedule of a certified matching](math/discrete-morse-cancellation.md#the-pivot-schedule-of-a-certified-matching).
The bridge and the main theorem of #1041 are in
[the simplicial bridge and the Morse persistence theorem](#the-simplicial-bridge-and-the-morse-persistence-theorem).
An order of the critical generators in which the Morse differential satisfies the input
conditions of the column reducer is in
[the reducer order of filtered based complexes](#the-reducer-order-of-filtered-based-complexes).

## The simplicial bridge and the Morse persistence theorem

`TDA.Persistence.Morse.SimplicialBridge` (imported by `TDA.Persistence`) works over `ZMod 2`
on a finite input `xs` with `h : Valid xs`. In namespace
`TDA.Persistence.Morse.SimplicialBridge`, `sublevelSupported_iff_prefixSupported` identifies
grade-sublevel support with support before `sublevelStage xs a`; it and the reducer version in
`ReducerDiagram` are instances of `Cancellation.sublevelSupported_iff_prefixSupported_of_iff`,
which needs only that the grades `≤ a` are the indices before the prefix length.
`cycleInput_iff_mem_sublevelCycles` identifies `FiniteInput.CycleInput` with the sublevel cycles
of the boundary complex `(degree xs, fun i => (xs.get i).2, FiniteInput.boundary xs)`.
`boundaryCycleCoordinates` is the computable restriction of `rawCycleCoordinates` to these
cycles; `boundaryCycleCoordinates_eq_zero_iff` and `ker_boundaryCycleCoordinates` identify its
kernel with the sublevel boundaries among the cycles, and `boundaryCycleCoordinates_surjective`
proves it surjective. The `noncomputable` `boundaryHomologyEquiv h p a` is a `LinearEquiv` from
`sublevelHomology` of the boundary complex to
`simplicialHomology ((gradeFilter xs h).sublevel a) (ZMod 2) p`; `boundaryHomologyEquiv_mk`
sends the class of a sublevel cycle to its `vectorSublevelClass`, and
`boundaryHomologyEquiv_naturality` gives naturality in the grade. `boundaryHomologyIso h p` is
the natural isomorphism
`sublevelHomologyPModule (degree xs) (fun i => (xs.get i).2) (FiniteInput.boundary xs) p ≅ sublevelModule (ZMod 2) (gradeFilter xs h) p`,
with components `boundaryHomologyIso_hom_app` and `boundaryHomologyIso_inv_app`, and
`finrank_sublevelHomology_boundary` equates dimensions.

In namespace `TDA.Persistence.Morse.MatchingInput.CertifiedMatching`, for
`c : CertifiedMatching xs`, `c.morseSublevelModuleIso h p` is
`(boundaryHomologyIso h p).symm ≪≫ c.morseHomologyIso h p`, a natural isomorphism from
`sublevelModule (ZMod 2) (gradeFilter xs h) p` to the grade-sublevel homology persistence
module of `c.morseDifferential` on the critical generators. This differential is
`scheduleMatrix c.schedule (FiniteInput.boundary xs)` restricted to the critical generators:
the iterated Schur complement of the boundary matrix at the unit entries of the schedule,
one `cancelStep` per pair. `morseSublevelModuleIso_hom_app`
and `morseSublevelModuleIso_inv_app` identify its components,
`morseSublevelModuleIso_hom_vectorSublevelClass` sends the class of a sublevel cycle vector `v`
to the class of `proj v`, and `finrank_simplicialHomology_eq` and
`rankOfStructureMap_sublevelModule_eq` equate dimensions and structure-map ranks. The bridge
and the isomorphisms are `noncomputable`.

`TDA.Persistence.Morse.SimplicialBridgeExamples` (imported by `TDA.Persistence.Examples`) has
fixtures M1–M7 on the multi-grade square. M1 evaluates the critical generators A, AD, ACD of
`sqCert` and its Morse differential `d ACD = AD` by `decide +kernel`; M2 proves the Morse
sublevel homology dimensions, and M3 transports them to the simplicial sublevel complexes
through `finrank_simplicialHomology_eq`; M4 proves the rank invariants of `[1,2)` in degree 1
and `[0,∞)` in degree 0; M5 shows that the loop AB + BC + CD + AD has a nonzero class at grade
1 that is filled at grade 2; M6 reads off the Morse complex of `genCert` through the main
theorem; and M7 proves that the square's diagram `dgm` is `{(1, 2)}` in degree 1 and
`{(0, ⊤)}` in degree 0, by `rank_sublevelHomologyMap`, not from the reducer. These modules
provide no interval decomposition over `ℤ`, no barcode statement other than M7, no agreement
with the reducer's barcode (it is in
[the reducer run on the Morse complex of a certificate](#the-reducer-run-on-the-morse-complex-of-a-certificate)),
no chain-level isomorphism with `simplicialChainComplex`,
no independence of the Morse complex from the certificate, no gradient-path formula and no
coefficient ring other than `ZMod 2`; see
[the simplicial bridge and the Morse persistence theorem](math/discrete-morse-cancellation.md#the-simplicial-bridge-and-the-morse-persistence-theorem).

## The reducer order of filtered based complexes

`TDA.Persistence.Morse.ReducerOrder` (imported by `TDA.Persistence`) orders the generators of
a filtered based complex `(ι, degree, grade, D)` whose finite carrier has a `LinearOrder`, for
the column reducer of `TDA.Persistence.Reduction`. `key degree grade x` is
`toLex (grade x, toLex (degree x, x))`; `key_injective` and `key_lt` hold, and
`key_lt_of_ne_zero` gives `key r < key c` for a nonzero entry `D r c` of a filtered
differential. `sortList` is `List.insertionSort` by `key`, with `sortList_perm`,
`pairwise_sortList_le`, `pairwise_sortList` and `sortList_eq_of_perm`. `sortedGenerators` sorts
`Finset.univ` through `Quotient.liftOn`; `sortedGenerators_eq` equates it with `sortList` of
any duplicate-free complete enumeration, and `mem_sortedGenerators`,
`pairwise_sortedGenerators`, `nodup_sortedGenerators` and `length_sortedGenerators` follow.
`reducerEquiv : Fin (sortedGenerators degree grade).length ≃ ι` is
`List.Nodup.getEquivOfForallMemList` of the sorted list (`reducerEquiv_apply`), with
`key_strictMono`, `lt_iff_key_lt` and `monotone_grade`.

`reducerMatrix degree grade D` is `D.submatrix (reducerEquiv …) (reducerEquiv …)`. For a
filtered differential, `reducerMatrix_sq_zero` and `isFilteredDifferential_reducerMatrix` hold
over a commutative ring; over a field, `strictBoundary_submatrix` (for any `e : Fin m ≃ ι`
along which `key` is strictly increasing), `strictBoundary_reducerMatrix` and
`lowersDegree_reducerMatrix` give the reducer's input conditions, and
`reducerMatrix_normalForm_input` is the existing `matrixReductionTrace_normalForm_input`
applied to the reducer matrix. `reducerContraction` is the identity filtered contraction
reindexed along the reducer order (`reducerContraction_proj`, `reducerContraction_incl`,
`reducerContraction_htpy`), and `reducerHomologyIso` (for `ι : Type`) is its
`sublevelHomologyIso`. `key`, `sortList`, `sortedGenerators`, `reducerEquiv`, `reducerMatrix`
and `reducerContraction` are computable; `reducerHomologyIso` is `noncomputable`.

`TDA.Persistence.Morse.ReducerOrderExamples` (imported by `TDA.Persistence.Examples`) has
fixtures R1–R3 over `ZMod 2`: R1, the survivors of the tie-order cancellation F4, on which the
reduced differential is not strictly upper triangular in the inherited order and the reducer
order is `r, s`; R2, a path
with a certified matching whose Morse differential `d AB = A + C` fails strict triangularity in
the inherited order A, AB, C and has reducer order A, C, AB; and R3, the reducer orders of the
certificates `sqCert` and `genCert` on the multi-grade square. The sorts and the reordered
matrices are evaluated by `decide +kernel`. These modules run no reduction and state no barcode
or diagram agreement with the reducer; see
[the reducer order of a filtered based complex](math/discrete-morse-cancellation.md#the-reducer-order-of-a-filtered-based-complex).
The reducer output on that order and its rank semantics are in
[the graded reducer output of filtered based complexes](#the-graded-reducer-output-of-filtered-based-complexes).

## The graded reducer output of filtered based complexes

`TDA.Persistence.DiagramRankUniqueness` (imported by `TDA.Persistence`) proves, over any
`LinearOrder α`, that two finite multisets of positive points in `α × WithTop α` with equal
slice counts are equal (`multiset_eq_of_sliceCounts_eq`), and the same for positive diagrams
(`Diagram.eq_of_sliceCounts_eq`). The slice count at `a ≤ b` counts the points `(b', d)` with
`b' ≤ a` and `b < d`, the predicate of `rank_sublevelHomologyMap`.

`TDA.Persistence.Morse.ReducerDiagram` (imported by `TDA.Persistence`) reads the output of the
column reducer of `TDA.Persistence.Reduction` on `D : Matrix (Fin m) (Fin m) k` over a field
with decidable equality, with `degree : Fin m → ℕ` and `grade : Fin m → ℤ`. `reduced` is
`replay D (matrixReductionTrace D)`; `pivotPairs` and `essentialIndices` list its pivot pairs
and essential indices (`mem_pivotPairs`, `mem_essentialIndices`); `pairOccurrence` gives
`none` for an equal-grade pair; `occurrences` lists `FiniteInput.Occurrence`s and
`diagram … p : Diagram ℤ` collects the degree-`p` points. On `FiniteInput.boundary xs` they
are `FiniteInput.occurrences` and `FiniteInput.outputDiagram` by `rfl` (`occurrences_boundary`,
`diagram_boundary`). The instances `decidableStrictBoundary` and `decidableLowersDegree` decide
the reducer's input conditions entrywise.

`stage grade a` counts the indices of grade `≤ a` (`stage_le`, `stage_mono`); for monotone
grades, `grade_le_iff_lt_stage`, `sublevelSupported_iff_prefixSupported`,
`sublevelCycles_eq_originalCycleSpace` and `mem_sublevelBoundaries_iff_originalBoundary`
identify grade sublevels with the reducer's prefixes. `prefixHomologyEquiv` identifies
`sublevelHomology … a` with the reducer's `originalHomology` at `stage grade a`
(`prefixHomologyEquiv_mk`, `prefixHomologyEquiv_naturality`,
`finrank_range_sublevelHomologyMap_eq`). For monotone grades, `countP_diagram` equates the slice
count of `diagram` with the right side of `matrixReductionTrace_originalHomologyMap_rank_formula`
at the stages. Under `D * D = 0`, `StrictBoundary D`, `LowersDegree degree D` and
`Monotone grade`, `rankOfStructureMap_eq_countP` states that the rank of the structure map
`a ≤ b` of `sublevelHomologyPModule degree grade D p` is that slice count.
`eq_diagram_of_rankCounts` gives uniqueness among positive diagrams with these slice counts
under the same hypotheses. `diagram_isPositive` uses `StrictBoundary D` and `Monotone grade`.
Both `Reduction.originalHomologyMap_rank_formula` and
`Reduction.matrixReductionTrace_originalHomologyMap_rank_formula` apply at any natural
prefix cuts `s ≤ t`, including cuts beyond the final face.

For a finite linearly ordered carrier `ι : Type`, `reducerOccurrences` and `reducerDiagram` are
the output on `reducerMatrix` with the transported degree and grade. For a filtered
differential over a field, `rankOfStructureMap_eq_countP_reducerDiagram` gives the ranks of the
original complex's `sublevelHomologyPModule` as slice counts of `reducerDiagram`, through
`reducerHomologyIso`; `reducerDiagram_isPositive` and `eq_reducerDiagram_of_rankCounts`
follow. The builders, `stage`, `reducerOccurrences`, `reducerDiagram` and the two instances are
computable; `prefixHomologyEquiv` is `noncomputable`.

`TDA.Persistence.Morse.ReducerDiagramExamples` (imported by `TDA.Persistence.Examples`) has
fixtures P1–P3 over `ZMod 2` on written-out matrices: P1, a hollow triangle with staggered
edge grades, with its pivot pairs, essential indices, occurrences, diagrams and four ranks; P2,
the reducer matrix of the path R2, whose only pivot pair has equal grades and is dropped; and
P3, the reducer matrix of the square R3, with degree-1 diagram `{(1, 2)}` and two ranks.
These modules run no reducer on the Morse complex of a certificate and state no agreement with
`dgm`; see
[the graded reducer output and its rank semantics](math/discrete-morse-cancellation.md#the-graded-reducer-output-and-its-rank-semantics).
That run and its agreement with `dgm` are in
[the reducer run on the Morse complex of a certificate](#the-reducer-run-on-the-morse-complex-of-a-certificate).

## The reducer run on the Morse complex of a certificate

`TDA.Persistence.Morse.MorseDiagram` (imported by `TDA.Persistence`) runs the reducer output on
the Morse complex of a certified matching. In namespace
`TDA.Persistence.Morse.MatchingInput.CertifiedMatching`, for a finite input `xs` and
`c : CertifiedMatching xs`, `c.morseOccurrences : List FiniteInput.Occurrence` and
`c.morseDiagram p : Diagram ℤ` are `reducerOccurrences` and `reducerDiagram` of
`c.morseDifferential`, with the degrees and list grades inherited by the critical positions;
they take no validity hypothesis and are computable. On a valid input (`h : Valid xs`), over
`ZMod 2`, `rankOfStructureMap_sublevelModule_eq_countP` states that the ranks of
`sublevelModule (ZMod 2) (gradeFilter xs h) p` are the slice counts of `c.morseDiagram p`,
`morseDiagram_isPositive` holds, `morseDiagram_eq_dgm` states
`c.morseDiagram p = dgm (ZMod 2) (gradeFilter xs h) p` under `letI := faceFintype xs h`,
`morseDiagram_eq_outputDiagram` states `c.morseDiagram p = FiniteInput.outputDiagram xs p`,
the diagram of the ordinary run on the boundary matrix, and `morseDiagram_eq_morseDiagram`
states that two certified matchings give the same diagrams. `morseOccurrences_perm` and
`morseOccurrences_perm_of_run_eq_some` state that `c.morseOccurrences` is a permutation of
`FiniteInput.occurrences xs` and of the `L` in `FiniteInput.run xs = some L`.
The guarded runners `morseOccurrences?` and `morseDiagram?` return `none` exactly when `¬ Valid xs`.

For kernel evaluation of a concrete `morseDiagram`, expose the reducer, the Morse differential
and its cover-incidence boundary. For example, the following proof computes the degree-one
diagram of a triangle whose last edge enters at grade 1 and whose face enters at grade 3.

```lean
import TDA.Persistence

open TDA.Persistence.Reduction.FiniteInput
open TDA.Persistence.Morse.MatchingInput

private def triangle : Input :=
  [({0}, 0), ({1}, 0), ({2}, 0), ({0, 1}, 0), ({0, 2}, 0),
   ({1, 2}, 1), ({0, 1, 2}, 3)]

private def matched : CertifiedMatching triangle := generate triangle

example : (matched.morseDiagram 1).points = {(1, 3)} := by
  rw [CertifiedMatching.morseDiagram, CertifiedMatching.morseDifferential,
    boundary_eq_coverIncidence]
  decide +kernel
```

In namespace `TDA.Persistence.Morse.ReducerDiagram`, `perm_of_degreePoints_eq` states that
occurrence lists with the same degree-`p` points in every degree `p` are permutations of each
other. For `ι : Type` with `[Fintype ι]`, two linear orders `o` and `o'` of `ι` and a filtered
differential over a field, `reducerDiagram_eq_of_linearOrder` states that `reducerDiagram` is
the same for `o` and `o'`, and `reducerOccurrences_perm_of_linearOrder` that the two occurrence
lists are permutations of each other: the reducer output is independent of the tie order of the
reducer order, the lists up to permutation.

`TDA.Persistence.Morse.MorseDiagramExamples` (imported by `TDA.Persistence.Examples`) has
fixtures Q1–Q6 over `ZMod 2`: Q1 and Q2, the Morse runs of `sqCert` and `genCert` on the
multi-grade square, with occurrences `[⟨1, 1, .finite 2⟩, ⟨0, 0, .essential⟩]`, degree-1 diagram
`{(1, 2)}` and degree-0 diagram `{(0, ⊤)}`; Q3, the ordinary run `FiniteInput.run square`, equal
to `some` of both Morse runs, and the square's `dgm` read off Q1 through `morseDiagram_eq_dgm`;
Q4, the path R2 with `pathCert`, whose Morse run is `[⟨0, 0, .essential⟩]` and whose ordinary
run `FiniteInput.run path` is `some` of it; Q5, the reducer runs on the tie-order complex F4
and its cancellation, both empty; and Q6, the path in the reversed order `dualOrder` of its
critical positions, with another essential generator and the same occurrence list. `morseOccurrences` and `morseDiagram` are computable;
the fixtures evaluate them by `decide +kernel` after rewriting the Morse differential to its
written-out form, and evaluate the ordinary run only after rewriting the boundary matrix with
`boundary_eq_coverIncidence`. These modules provide no interval decomposition over `ℤ`, no
list-order independence of `reducerOccurrences` or `morseOccurrences` from the tie order or the
certificate, no lifting of representatives to the input and no runtime claim; see
[the reducer run on the Morse complex of a certificate](math/discrete-morse-cancellation.md#the-reducer-run-on-the-morse-complex-of-a-certificate).

## Elementary collapses and a Čech-to-α collapse

`TDA.Simplicial.Collapse` (imported by `TDA.Simplicial`) defines, in namespace
`TDA.Simplicial`, for `K : PreAbstractSimplicialComplex V` and `σ τ : Finset V`, the predicate
`IsFreePair K σ τ` (both faces in `K`, `σ ⋖ τ`, and `τ` the only face of `K` strictly containing
`σ`) and the subcomplex `deletion K σ` of the faces of `K` not containing `σ` (`mem_deletion`,
`deletion_le`). `IsFreePair.mem_deletion_iff` states that on a free pair the deletion removes
exactly `σ` and `τ`. `ElementaryCollapsesTo K L` states that `L` is the deletion of the free face
of a free pair of `K`; `IsFreePair.elementaryCollapsesTo` gives it from a free pair, and
`ElementaryCollapsesTo.lt` states `L < K`. `CollapsesTo` is its reflexive transitive closure, a
finite, possibly empty, sequence of elementary collapses, and `CollapsesTo.le` states `L ≤ K`.
This module makes no homotopy or homology statement; the homology isomorphism of a collapse is
in `TDA.Simplicial.CollapseHomology`.

`TDA.Simplicial.Link` (imported by `TDA.Simplicial`) defines, in namespace `TDA.Simplicial`,
for `[DecidableEq V]`, `K : PreAbstractSimplicialComplex V` and `v : V`, the link `link K v`:
its faces are the nonempty `σ : Finset V` with `v ∉ σ` and `insert v σ ∈ K` (`mem_link`).
`link_le_deletion` states `link K v ≤ deletion K {v}`.
`finsum_faces_eq_deletion_add_one_sub_link` states that, when `K.faces.Finite` and `{v} ∈ K`,
the alternating face count `∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card - 1)` of `K` equals that of
`deletion K {v}`, plus `1`, minus that of `link K v`.

`TDA.Filtration.AlphaCollapseExamples` (imported by `TDA.Filtration.Examples`) works on
`RationalAlpha.Examples.obtuse`, the sites `(0,0)`, `(4,0)` and `(1,1)` with labels `0, 1, 2`,
and on the two stages `Alpha.squaredCechFiltration (realSites obtuse) t` and
`Alpha.labelledComplexFiltration (realSites obtuse) t` under the same labels, for `t : ℝ` a
squared grade, written `cech t` and `alpha t` below (local notation in the module).
`cechGrades` is the squared Čech grade table: the vertices 0, `{0,2}` 1/2, `{1,2}` 5/2,
`{0,1}` and `{0,1,2}` 4. `mem_cech_iff` states that a face is in the Čech stage
exactly when its grade in `cechGrades` is at most `t`, and `mem_alpha_iff` reads the α stage off
`gradedFaces obtuse`, where `{0,1}` and `{0,1,2}` have grade 5. `cechGrades_sdiff` states that
the two tables differ exactly in `({0,1}, 4)`, `({0,1,2}, 4)` against `({0,1}, 5)`,
`({0,1,2}, 5)`. For `4 ≤ t`, `isFreePair_long_edge` states that `({0,1}, {0,1,2})` is a free
pair of the Čech stage. For `t < 5`, `mem_alpha_iff_of_lt_five` states that the α stage is the
Čech stage without `{0,1}` and `{0,1,2}`, and `alpha_eq_deletion` that it is
`deletion (cech t) {0,1}`; `alpha_eq_deletion_iff` states that this equality holds exactly for
`t < 5`. `alpha_eq_cech` states that the two stages are equal for `t < 4 ∨ 5 ≤ t`, including the
empty stages below 0, and `alpha_eq_cech_iff` that they are equal exactly then.
`elementaryCollapsesTo_iff` states that the Čech stage collapses to the α stage in one
elementary collapse exactly for `4 ≤ t ∧ t < 5`, and `collapsesTo` that it collapses to the α
stage at every `t`, by the empty sequence outside `[4, 5)`. `not_exists_fixed_faces` states that
no fixed set `C` of faces has `s ∈ alpha t ↔ s ∈ cech t ∧ s ∈ C` for all `t` and `s`. The
labelled inclusion of the α stage into the Čech stage is the existing
`Alpha.labelledComplexFiltration_le_squaredCech`.

`TDA.Simplicial.CollapseHomology` (imported by `TDA.Simplicial`) has, in the same namespace,
`IsFreePair.card_upper` (`τ.card = σ.card + 1`), the retraction chain map
`IsFreePair.collapseRetraction R hp` onto the chain complex of `deletion K σ` with
`IsFreePair.simplicialChainIncl_comp_collapseRetraction` (inclusion, then retraction, is the
identity), and the chain homotopy equivalence `IsFreePair.collapseHomotopyEquiv R hp`, whose
forward map is `simplicialChainIncl R (deletion_le K σ)` (`_hom`) and whose inverse is the
retraction (`_inv`). `IsFreePair.isIso_simplicialHomologyIncl`,
`ElementaryCollapsesTo.isIso_simplicialHomologyIncl` and
`CollapsesTo.isIso_simplicialHomologyIncl` state that the homology inclusion of a free-face
deletion, of an elementary collapse and of a finite collapse sequence is an isomorphism, in every
degree `n : ℕ` and over every ring `R` (`[Ring R]`, not necessarily commutative), for ordinary
unaugmented homology; the last two take any inclusion proof `hle : L ≤ K`.
`CollapsesTo.simplicialHomologyIso` is the isomorphism, with forward map
`simplicialHomologyIncl R h.le n` (`_hom`). `TDA.Persistence.CollapsePersistence` (imported by
`TDA.Persistence`) has, for simplicial filtrations `F G` over a preorder with
`hle : ∀ p, F p ≤ G p` and `h : ∀ p, CollapsesTo (G p) (F p)`,
`isIso_inclusionHom_of_collapsesTo` (`IsIso (inclusionHom R n hle)`) and
`collapseInclusionIso R n hle h`, whose forward map is `inclusionHom R n hle`
(`collapseInclusionIso_hom`). Naturality is that of the inclusions; no compatibility of the
retractions at different indices is used. `TDA.Persistence.CollapsePersistenceExamples`
(imported by `TDA.Persistence.Examples`) applies these on the obtuse triangle, in every degree
and over every ring: `isIso_deletion_long_edge` (deleting `{0,1}` from the Čech stage at grade
4), `isIso_alpha_cech_four` (the labelled inclusion at grade 4), `isIso_inclusionHom` (the
inclusion morphism over all real grades, negative grades included), and
`CollapsePersistenceExamples.alphaCechIso`, the
natural isomorphism from α persistence to squared-grade Čech persistence of the obtuse
triangle, with forward map the `inclusionHom` of the labelled inclusions
(`CollapsePersistenceExamples.alphaCechIso_hom`). It is a different declaration from the
general `TDA.Persistence.alphaCechIso`. Over a field `k`,
`CollapsePersistenceExamples.alphaCechIso_zero_hom` states
`(CollapsePersistenceExamples.alphaCechIso k 0).hom = alphaH0Comparison (realSites obtuse) k`.
See [homology of collapses](math/discrete-morse-matchings.md#homology-of-collapses).

`TDA.Simplicial.CollapseCertificate` (imported by `TDA.Simplicial`) has, in namespace
`TDA.Simplicial`, for `[DecidableEq V]`, face tables `F T : Finset (Finset V)` and certificates
`steps : List (Finset V × Finset V)`: `IsFreePairTable F σ τ` (`σ ∈ F`, `τ ∈ F`, `σ ⊆ τ`,
`(τ \ σ).card = 1`, and every `ω ∈ F` with `σ ⊂ ω` is `τ`) with the decidability instance
`instDecidableIsFreePairTable`; `collapseTable F σ τ`, which erases `σ` and `τ`;
`runSteps F steps : Option (Finset (Finset V))`, which applies the steps in order and is `none`
at the first step that is not free; and `checkSteps F steps T : Bool`, which accepts exactly when
the run ends at `T` itself (`checkSteps_eq_true_iff`, `eq_of_checkSteps`, `checkSteps_nil`,
`checkSteps_cons`). For complexes `K`, `L` with `∀ s, s ∈ K ↔ s ∈ F` and
`∀ s, s ∈ L ↔ s ∈ T`, `isFreePair_iff_isFreePairTable` identifies the table test with
`IsFreePair`, `mem_deletion_iff_mem_collapseTable` identifies `collapseTable` with the deletion
on a free pair, `collapsesTo_of_checkSteps` (soundness) gives `CollapsesTo K L` from an accepted
certificate, `exists_checkSteps_of_collapsesTo` (completeness) gives an accepted certificate from
`CollapsesTo K L`, and `collapsesTo_iff_exists_checkSteps` combines the two.
`FiniteComplex.collapsesTo_of_checkSteps` is soundness for `C D : FiniteComplex m`, with face
tables `C.faces` and `D.faces`. No check is made that `F` is the face set of a complex.
`TDA.Simplicial.CollapseCertificateExamples` (imported by `TDA.Simplicial.Examples`) has the
tables `triangle`, `alphaTable`, `tetrahedron`, `simplex4` and `twoTriangles` and fourteen
fixtures, each decided by `decide +kernel` except `top_collapsesTo_vertex`. Accepted:
`checkSteps_triangle_alphaTable` (the obtuse step, ending exactly at `alphaTable`),
`checkSteps_triangle_vertex`, `checkSteps_tetrahedron_vertex`, `checkSteps_simplex4_vertex` (to
the vertex `{0}`) and `checkSteps_triangle_spine` (onto an edge and onto the spine). Rejected,
each with a conjunct stating its reason: `checkSteps_twoTriangles_extra_coface` (an extra coface
`{0,1,3}`), `checkSteps_alphaTable_not_mem` (`{0,1,2} ∉ alphaTable`),
`checkSteps_triangle_reversed` (reversed pair), `checkSteps_triangle_codim_two` (not a cover),
`checkSteps_triangle_wrong_order` (`{1}` is not free while `{1,2}` is present),
`checkSteps_triangle_wrong_endpoint` (the run ends at `alphaTable`, which is none of three
targets) and `checkSteps_triangle_repeated` (the faces of the repeated step have been erased).
`checkSteps_triangle_nil` accepts the empty certificate to `triangle` and rejects it to
`alphaTable`. `top_collapsesTo_vertex` is soundness on the actual full tetrahedron `⊤`.
`TDA.Filtration.AlphaCollapseCertificateExamples` (imported by `TDA.Filtration.Examples`) has, at
grade 4 only, `mem_cech_four_iff` (the faces of `cech 4` are `triangle`), `mem_alpha_four_iff`
(the faces of `alpha 4` are `alphaTable`) and `collapsesTo_four`
(`CollapsesTo (cech 4) (alpha 4)` through the checker). See
[checking supplied collapse sequences](math/discrete-morse-matchings.md#checking-supplied-collapse-sequences).

`TDA.Simplicial.DeletedFaceValues` (imported by `TDA.Simplicial`) works in namespace
`TDA.Simplicial` with `[LinearOrder V]` and `K : PreAbstractSimplicialComplex V`.
`deletedFace_val` gives the underlying finset of `deletedFace K n s i` as
`s.val.erase (s.val.orderEmbOfFin _ i)`, and `SimplexAttachment.oldDeletedFace_val` gives that
of `A.oldDeletedFace i` as `A.simplex.erase (A.simplex.orderEmbOfFin A.card_simplex i)`. For
`a < b`, `orderEmbOfFin_pair_zero` and `orderEmbOfFin_pair_one` evaluate the enumeration of
`{a, b}` at positions `0` and `1`; `deletedFace_val_pair_zero` and `_one` give the deleted faces
`{b}` and `{a}` of an edge `s` with `s.val = {a, b}`, and
`SimplexAttachment.oldDeletedFace_val_pair_zero` and `_one` give the same for an attachment
`A : SimplexAttachment K L 1` with `A.simplex = {a, b}`.
`forall_mem_deletedFace_zero_iff_one` states that a vertex predicate `Q` that is constant along
every edge of `K` satisfies `(∀ v ∈ (deletedFace K 0 σ 0).val, Q v) ↔ ∀ v ∈ (deletedFace K 0 σ 1).val, Q v`
for every edge `σ`. With it, `SimplexAttachment.attachingHomologyClass_ne_zero_of_separated_edge`
and `quotientIncl_injective_of_separated_vertices` restate
`SimplexAttachment.attachingHomologyClass_ne_zero_of_separated_vertices` and
`quotientIncl_injective_of_two_vertices_separated` for such a `Q`: the first takes `a < b`,
`A.simplex = {a, b}`, `¬ Q a` and `Q b`; the second takes `∀ w ∈ u.val, Q w` and
`∃ w ∈ v.val, ¬ Q w` for the two source vertices `u` and `v`.
`TDA.Simplicial.SimplexAttachmentClientExamples` (imported by `TDA.Simplicial.Examples`) is a
downstream regression fixture (#1277): it joins the two vertices of `Fin 2` by the edge `{0, 1}`,
evaluates the two deleted faces with `SimplexAttachment.oldDeletedFace_val_pair_zero` and `_one`
as `(attach.oldDeletedFace 0).val = {1}` and `(attach.oldDeletedFace 1).val = {0}`, and proves the
attaching class nonzero over every field with
`SimplexAttachment.attachingHomologyClass_ne_zero_of_separated_vertices` and with
`SimplexAttachment.attachingHomologyClass_ne_zero_of_separated_edge`.

The face condition of a vertex map and the image-complex criterion take a decidable equality on
the target vertex type. `TDA.Simplicial.map_le_iff` and `TDA.Simplicial.VertexMap.map_le_iff`
(`PreAbstractSimplicialComplex.map K r ≤ L ↔ ∀ s ∈ K, s.image r ∈ L`) take `[DecidableEq J]` as an
instance argument. The field `VertexMap.map_face` states its image with a classical decidable
equality. `VertexMap.map_face_image` is its form for any `[DecidableEq J]`.
`VertexMap.ofFaceImage f hf` constructs a vertex map from `f : I → J` and
`hf : ∀ s ∈ K, s.image f ∈ L` using the caller's `[DecidableEq J]`.
`VertexMap.ofFaceImage_apply` evaluates it at a vertex. With the same instance,
`contiguous_iff_faceImage_union` characterizes `Contiguous a b` by
`∀ s ∈ K, s.image a ∪ s.image b ∈ L`. In `TDA.Simplicial.VertexMapClientExamples`,
kernel-checked face images give a contraction of a path on `Fin 3` to an edge.
The union check in a filled triangle gives the induced homology square.

`TDA.Filtration.CollapseCertificateFamily` (imported by `TDA.Filtration`) works in namespace
`TDA.Filtration` with real-indexed filtrations `F G : SimplicialFiltration ℝ V` and rational
grade tables `g : Finset (Finset V × ℚ)`. `HasGradeTable K g` is
`∀ s t, s ∈ K t ↔ ∃ q, (s, q) ∈ g ∧ (q : ℝ) ≤ t`, so grades are closed. `stageTable g c` is the
face table of the rows of grade at most `c` (`mem_stageTable`), and at a rational grade it is the
face table of the stage (`HasGradeTable.mem_cast_iff`). `criticalGrades gF gG : Finset ℚ` is the
set of all grades of both tables (`mem_criticalGrades`). The regime lemmas are
`HasGradeTable.notMem_of_lt` and `HasGradeTable.mem_iff_mem_stageTable` for one table, and
`stages_of_lt_criticalGrades` (below the least critical grade both stages are empty),
`stages_eq_stageTable` (if `c ≤ t` and no critical grade lies in `(c, t]`, the stages at `t`
have the stage tables at `c`), its cases `stages_eq_stageTable_of_mem_Ico` (on `[c, d)` with no
critical grade in `(c, d)`) and `stages_eq_stageTable_of_le_of_forall_le` (on the tail `[c, ∞)`
with `c` at least every critical grade), and `stages_eq_of_regime` (`F t = F c ∧ G t = G c`).
For a supplied family `cert : ℚ → List (Finset V × Finset V)`, the Boolean
`checkCertificates gF gG cert` accepts exactly when `checkSteps (stageTable gG c) (cert c) (stageTable gF c) = true` at
every critical grade `c` (`checkCertificates_eq_true_iff`). For filtrations with these tables,
`collapsesTo_of_checkCertificates` (soundness) gives `CollapsesTo (G t) (F t)` at every real `t`,
`le_of_checkCertificates` gives `F t ≤ G t`, `exists_checkCertificates_of_collapsesTo`
(completeness) gives an accepted family from levelwise collapses, and
`collapsesTo_iff_exists_checkCertificates` combines the two. No filtration is constructed from a
table, and no closure check of a table is made. `TDA.Persistence.CollapseCertificatePersistence`
(imported by `TDA.Persistence`) has, for `[LinearOrder V]`, any `hle : ∀ t, F t ≤ G t`, every
ring `R` and every degree `n`, `isIso_inclusionHom_of_checkCertificates`
(`IsIso (inclusionHom R n hle)` after acceptance), `certificateInclusionIso` (the natural
isomorphism) and `certificateInclusionIso_hom` (its forward map is `inclusionHom R n hle`).
`TDA.Filtration.AlphaCollapseFamilyExamples` (imported by `TDA.Filtration.Examples`) has 12
declarations on the obtuse triangle: `hasGradeTable_cech` and `hasGradeTable_alpha` (the actual
squared-grade Čech and α filtrations have the tables `cechGrades` and `gradedFaces obtuse`),
`criticalGrades_obtuse` (`{0, 1/2, 5/2, 4, 5}`), `stageTable_four_five` (at 4 the stage tables
are `triangle` and `alphaTable`, at 5 both are `triangle`), the family `obtuseCertificate`
(`[({0,1}, {0,1,2})]` at 4, empty elsewhere), `checkCertificates_obtuse` (accepted),
`checkCertificates_nil` (the empty family is rejected; the stage tables at 4 differ),
`checkCertificates_removal_from_four` (the family removing the long edge at every grade from 4
on is rejected; at 5 the pair is still free in the Čech table, the run ends at `alphaTable`, and
`alphaTable` is not the α table at 5), `stages_of_neg` (no faces for `t < 0`),
`stages_of_mem_Ico_four` (on `[4, 5)` the α stage has the face table `alphaTable` and the Čech
stage `triangle`), `stages_of_five_le` (on `[5, ∞)` both have the face table `triangle`) and `collapsesTo_of_certificate`
(`CollapsesTo (cech t) (alpha t)` at every real `t` through the verifier).
`TDA.Persistence.CollapseCertificatePersistenceExamples` (imported by
`TDA.Persistence.Examples`) has `isIso_inclusionHom_of_certificate`, `alphaCechCertificateIso`,
`alphaCechCertificateIso_hom` and `alphaCechCertificateIso_eq` (the isomorphism is
`CollapsePersistenceExamples.alphaCechIso`). See
[certificates across critical grades](math/discrete-morse-matchings.md#certificates-across-critical-grades).

The collapse modules `TDA.Simplicial.Collapse`, `TDA.Simplicial.CollapseHomology`,
`TDA.Simplicial.CollapseCertificate`, `TDA.Filtration.CollapseCertificateFamily`,
`TDA.Persistence.CollapsePersistence`, `TDA.Persistence.CollapseCertificatePersistence` and their
example modules provide no general-position theorem, Delaunay–Čech stage, producer of collapse
certificates or source result; see
[elementary collapses and the obtuse triangle](math/discrete-morse-matchings.md#elementary-collapses-and-the-obtuse-triangle),
[homology of collapses](math/discrete-morse-matchings.md#homology-of-collapses),
[checking supplied collapse sequences](math/discrete-morse-matchings.md#checking-supplied-collapse-sequences)
and
[certificates across critical grades](math/discrete-morse-matchings.md#certificates-across-critical-grades).

## Compatible lifts and algebraic sums over the reals

The [real interval decomposition note](math/real-interval-decomposition.md)
explains the cut, compatible-lift and finite-observation constructions in
prerequisite order. The decomposition endpoints use a field `k : Type u` and
`M : PModule.{u,0,u} k ℝ` with finite-dimensional fibers. Their occurrence
indices are in `Type`, with no countability restriction.

`CompatibleSections` separately proves evaluation surjectivity for compatible
sections on real subsets when every transition there is surjective. This result
is for a ring `R` and `PModule.{u,0,w} R ℝ`, with arbitrary carrier universe
`w`, and needs no finite-dimensionality assumption. `CutSubspaces` derives the
required surjectivity and quotient transport from cut subspaces of the
finite-dimensional fibers in the decomposition endpoint, then uses one global
compatible-section complement to build an interval-supported subfunctor.
`CutDecomposition.sumIso` is oriented from the algebraic sum of these
intermediate, possibly higher-dimensional cut subfunctors to `M`.
`RealIntervalDecomposition.scalarIso` has the same orientation after choosing
bases and refining to scalar interval summands; the existence theorem states
the inverse orientation, from `M` to the scalar sum. Neither endpoint theorem
has a wider carrier-universe interface than `PModule.{u,0,u} k ℝ`.

`AlgebraicFamily` compares algebraic sums with the existing product-based
`RealBarcode.familyModule` when only finitely many summands are nonzero at each
parameter. The decomposition proves this finite activity from finite-dimensional
fibers; it is pointwise finite overlap, not topological local finiteness. The
public `FiniteObservation.locallyFinite_family_finiteDimensional` criterion gives
the forward implication: for any field `k : Type u` and occurrence type
`J : Type 0`, convex real supports with only finitely many active occurrences at
each parameter give finite-dimensional fibers of the algebraic family, with
fiber universe `u` (`PModule.{u,0,u}`). Infinite occurrence types are allowed;
the criterion assumes no interval decomposition. The
finite-observation results show that only finitely many occurrences meet a
strict finite sample list and identify its rank barcode with the sampled
interval multiset, retaining repeated occurrences. Finite samples do not
determine unsampled support or infinite real lifetimes.

`TDA.Persistence.RealIntervalObservation` (namespace
`TDA.Persistence.RealIntervalDecomposition`) counts the occurrences of the scalar
decomposition by structure-map ranks. For `s ≤ t`,
`persistenceImage_finrank_eq_scalar_crossing_of_le` states that the `finrank` of the image of
the structure map from `s` to `t` is the number of occurrences whose `scalarSupport` contains
both `s` and `t`; `persistenceImage_finrank_eq_scalar_crossing` is its strict case `s < t`.
`scalar_crossing_finite` states that this set of occurrences is finite, and
`scalar_crossing_card_eq_of_iso_of_le` (strict case `scalar_crossing_card_eq_of_iso`) that
naturally isomorphic modules have the same count, although their chosen index types may
differ. See
[crossing counts from structure-map ranks](math/real-interval-decomposition.md#crossing-counts-from-structure-map-ranks).

`TDA.Persistence.PositiveScalarWidth M j` means that the support of the selected scalar
occurrence `j` contains two real parameters `s < t`. `PositiveScalarOccurrence M p` is the
subtype of those occurrences with exact decorated cut pair `p`, retaining their basis indices.
For every pointwise finite-dimensional real module, `positiveScalarOccurrence_finite` proves
each exact fibre finite, `PositiveScalarOccurrence.finite` is the corresponding `Finite`
instance of `PositiveScalarOccurrence M p`, and `positiveScalarOccurrences_countable` proves
countability of the whole positive-width family.
`not_positiveScalarWidth_of_subsingleton_support` excludes singleton supports from the
positive-width family. `scalarCrossing M s t` is the set of selected scalar occurrences whose
support contains both `s` and `t`, with membership lemma `mem_scalarCrossing`;
`scalarCrossing_finite` proves it finite for a pointwise finite-dimensional real module.
`multiset_filter_map_card_eq_ncard` counts the elements of the multiset image of a finite set
`s` under `f` that satisfy `P` by the `Set.ncard` of `{x | x ∈ s ∧ P (f x)}`.

For a pointwise finite-dimensional real module over a field and real times `a < b < c < d`,
`persistenceMeasureValue_eq_card_scalarRectangle` counts the selected scalar occurrences
whose decorated cut pairs lie in `rectangleCell a b c d`. For the same class of modules and a pair
`p ∈ rectangleCell a b c d` with `b < c`,
`moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence` identifies the canonical
multiplicity with `Nat.card (PositiveScalarOccurrence M p)`. Distinct basis indices with the
same cut pair contribute separately. For `b ≤ c`, `scalarRectangle_finite` proves the set of
selected scalar occurrences whose decorated cut pairs lie in `rectangleCell a b c d` finite.

In `RectangleMeasure`, `persistenceTailMeasureValue_eq_ncard_scalarBirthStrip` counts the
selected scalar occurrences with cut pairs in `tailRectangleCell a b c` for `a ≤ b < c`, and
`scalarBirthStrip_finite` proves this set of occurrences finite for every `b ≤ c`. For every
real persistence module over a field and `a ≤ c`, `persistenceTailMeasureValue_self` gives
zero for equal birth edges. For a pointwise finite-dimensional real module over a field,
any birth edges `a, b` and any starting target `c₀`, `scalarTail_eventually_eq_infiniteDeaths`
gives `C ≥ c₀` such that at every `c ≥ C` the survivors in the strip are exactly the selected
occurrences in `cutCell a b` with infinite death.
`essentialScalarBirthStrip_finite` proves finite the set of selected scalar occurrences with
birth cut in `cutCell a b` and death cut `infinityCut`, and
`essentialMeasureValue_eq_essentialScalarCount` identifies their number with the canonical
essential strip content for `a ≤ b`. For a pointwise finite-dimensional real persistence module
over a field and a decorated birth cut `ℓ ∈ cutCell a b`,
`moduleEssentialMultiplicity_eq_card_occurrences` identifies the canonical essential multiplicity
with `Nat.card (PositiveScalarOccurrence M (ℓ, infinityCut))`. The q-tameness proof for
`moduleEssentialMultiplicity` comes from `PModule.qTame_of_finiteDimensional`.

`PModule.IsLeftBounded M` states that the fibres of a real persistence module `M` are zero below
some real parameter. `PModule.isLeftBounded_of_forall_isZero` covers a module with zero fibres,
`PModule.IsLeftBounded.of_iso` transports the property along a natural isomorphism, and
`FiniteConstructible.IsConstructible.isLeftBounded` derives it from finite constructibility on
any grid, the empty grid included. For a pointwise finite-dimensional real module over a field,
`not_mem_scalarSupport_of_isZero` excludes every occurrence of the selected scalar decomposition
from a parameter with zero fibre. If the fibres vanish below `T`,
`birthCut_mem_cutCell_of_zero_left` places the birth cut of an occurrence of the selected scalar
decomposition supported at `s` in `cutCell a s` for every `a < T`. For a left-bounded module,
`exists_cutCell_birth_of_isLeftBounded` places the birth cut of every occurrence of the selected
scalar decomposition in a finite decorated cell, and
`exists_rectangleCell_of_positiveScalarWidth` places the exact decorated cut pair of a
positive-width occurrence whose death cut differs from `infinityCut` in a strict rectangle cell.
`RectangleMeasure.upper_nonempty_of_ne_infinityCut` supplies a real parameter in the upper part
of a real cut other than `infinityCut`.

`leftBounded_pfd_multiplicity_eq_card` is the identification at every decorated cut pair
`p : Cut ℝ × Cut ℝ`: for a left-bounded pointwise finite-dimensional real module `M` over a
field, the canonical finite-birth multiplicity
`moduleExtendedDiagramMultiplicity M (PModule.qTame_of_finiteDimensional M _) p` equals
`Nat.card (PositiveScalarOccurrence M p)`, the number of positive-width occurrences of the
selected scalar decomposition whose exact decorated cut pair is `p`. This occurrence type is
finite by `PositiveScalarOccurrence.finite`. At a pair `(ℓ, infinityCut)` with
`ℓ ∈ cutCell a b`, the identification follows from
`moduleEssentialMultiplicity_eq_card_occurrences`.
For `p ∈ rectangleCell a b c d` with `b < c`, it follows from
`moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence`. At every other pair both sides
are zero. `leftBounded_pfd_multiplicity_pos_iff` characterises positive canonical finite-birth
multiplicity at `p` by the existence of a positive-width occurrence of the selected scalar
decomposition with exact decorated cut pair `p`. If the fibres vanish below `T`,
`le_cutEndpoint_birth_of_positiveScalarOccurrence` gives `T ≤ cutEndpoint p.1` for every
decorated cut pair `p` that is the exact pair of a positive-width occurrence.

For a left-bounded pointwise finite-dimensional real module `M` over a field `k`, let `D` be
`LocallyFiniteDecoratedDiagram.ofQModule
(PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))`.
`finiteOccurrenceScalarEquiv` and `essentialOccurrenceScalarEquiv` identify the finite and
essential occurrence tokens of `D` with positive-width scalar indices.
`finiteOccurrenceScalarEquiv_preserves_cuts` and
`essentialOccurrenceScalarEquiv_preserves_cuts` retain the exact decorated cut pair.
`support_subset_Icc_cutEndpoint_of_mem_cutCell` and
`Ioo_cutEndpoint_subset_support_of_mem_cutCell` bound finite-death supports by their numeric
cut endpoints; `support_subset_Ici_cutEndpoint_of_mem_cutCell` and
`Ioi_cutEndpoint_subset_support_of_mem_cutCell` give the corresponding bounds for infinite
death. For two such modules `M` and `N`, `matchingDatum_of_occurrenceMatching` turns any
occurrence matching of their canonical `ofQModule` diagrams with global cost strictly below
`(ε : ℝ≥0∞)`, for `ε : ℝ≥0`, into matching data for the full scalar support families.
`realInterleaving_of_occurrenceMatching` gives an actual `ε`-interleaving of the modules from
that matching, and
`realInterleavingDistance_le_bottleneck_of_leftBounded_pfd` bounds their extended-real
interleaving distance by the bottleneck of the same canonical diagrams. The zero-module example
`LeftBoundedPfdInterleavingExamples.zero_bottleneck_bound` applies this capstone.

For a pointwise finite-dimensional left-bounded module presented as an algebraic family of
nonempty `SupportInterval.module`s, `leftBounded_pfd_multiplicity_eq_card_family` identifies
the canonical multiplicity at `(l, r)` with the `Nat.card` of family indices whose support is
`Cut.support l r` and contains two strictly ordered points. The index type may be infinite;
pointwise finite-dimensionality makes each selected cut-pair family finite, and the positive-width
condition excludes singleton supports. For any index type, `familyModule_isLeftBounded` shows
that the algebraic family of `SupportInterval.module`s over a field whose supports all lie in
`[a, ∞)` is left bounded.
`LocallyFiniteDecoratedDiagram.matchingCost_le_of_pointwise_bounds`
combines upper bounds on every source, target and essential term of one occurrence matching into
an upper bound on that matching's cost.

The checked examples in `LeftBoundedPfdInterleavingAcceptanceExamples`,
`LeftBoundedPfdInterleavingInfiniteExamples`,
`LeftBoundedPfdInterleavingEndpointExamples` and
`LeftBoundedPfdInterleavingEssentialMultiplicityExamples` apply these results to canonical
diagrams of actual interval-family modules. They include repeated bars, unmatched finite tokens,
a singleton summand, finite-birth essential intervals, an infinite pfd family, the endpoint pair
`[0,1]` and `(0,1]`, and unequal essential multiplicities.

In `TDA.Persistence.ScalarOccurrencePresentation`, `cutPair_eq_of_support_eq` shows that two
decorated cut pairs with the same nonempty support are equal. Let a pointwise finite-dimensional
real module over a field be presented as a direct sum of nonempty interval modules indexed by
`J : Type`. For any support predicate `P`, `scalarIndex_card_eq_card_family` equates the
`Nat.card` of selected occurrences satisfying `P` and the `Nat.card` of supplied summands
satisfying `P`. This function returns zero on infinite types. Use
`AlgebraicFamily.exists_equiv_support_of_iso_of_iso` to match the occurrences by a
support-preserving bijection. For an exact decorated cut pair `p`,
`positiveScalarOccurrence_card_eq_card_family` equates the `Nat.card` of selected positive-width
occurrences at `p` and the `Nat.card` of supplied summands with support `Cut.support p.1 p.2`
containing two parameters `s < t`. The selected fibre is finite by
`PositiveScalarOccurrence.finite`. `positiveScalarOccurrence_card_eq_of_iso` equates the counts
at each exact decorated cut pair for naturally isomorphic pointwise finite-dimensional real
modules over a field.

In `TDA.Persistence.ScalarSingletonRank`, for a pointwise finite-dimensional real module `M`
over a field and `t : ℝ`, `persistenceImage_finrank_add_eq_add_card_singleton` gives
`s₀ < t < u₀` such that for all `s₀ ≤ s < t < u ≤ u₀` the ranks of the structure maps satisfy
`r(t,t) + r(s,u) = r(s,t) + r(t,u) + m({t})` in `ℕ`, where `r(a,b)` is
`Module.finrank k (persistenceImage M _)` for `a ≤ b` and `m({t})` is
`Nat.card {j : ScalarIndex M // scalarSupport M j = {t}}`, the number of occurrences of the
selected scalar decomposition whose support is exactly `{t}`. The diagonal rank `r(t,t)` is the
dimension of `M` at `t`. `scalarSupport_eq_singleton_finite` proves that set of occurrences
finite, and `scalarSupport_eq_singleton_iff` identifies support `{t}` with the decorated cut
pair `(minusCut t, plusCut t)`. `ScalarSingletonRankExamples` evaluates the five numbers at
`t = 0`, `s = -1/2`, `u = 1/2` on the direct sum of the rational interval modules on `{0}`,
`[-1,0]`, `[0,1]` and `[-1,1]` as `r(0,0) = 4`, `r(-1/2,0) = 2`, `r(0,1/2) = 2`,
`r(-1/2,1/2) = 1` and `m({0}) = 1`, and recovers `m({0}) = 1` from the theorem and the ranks;
at `t = 2`, where no summand is active, it recovers `m({2}) = 0` the same way.

In `TDA.Persistence.ScalarWholeLineRank`, for a pointwise finite-dimensional real module `M`
over a field and `t : ℝ`, `persistenceImage_finrank_eq_card_support_univ` gives `s₀ < t < u₀`
such that for all `s ≤ s₀` and `u ≥ u₀` the rank `Module.finrank k (persistenceImage M _)` of the
structure map of `M` from `s` to `u` is
`Nat.card {j : ScalarIndex M // scalarSupport M j = Set.univ}`. The tail inequalities supply
the order proof for the map. This count is the number of occurrences of the
selected scalar decomposition whose support is all of `ℝ`. `scalarSupport_eq_univ_finite` proves
that set of occurrences finite, and `exists_scalarCrossing_eq_support_univ` gives `s₀ < t < u₀`
such that for all `s ≤ s₀` and `u ≥ u₀` the crossing set `scalarCrossing M s u` is that set.
`ScalarWholeLineRankExamples` evaluates the theorem on the direct sum of two copies of the
constant rational interval module on `ℝ` and the rational interval modules on `(-∞,0]`, `[0,∞)`
and `[-1,1]`: the rank from `s` to `u` is `2` for all `s ≤ -2` and `u ≥ 2`, all five occurrences
are active at `0`, exactly two have support `ℝ`, and the theorem at `t = 0` recovers that count
from the ranks; the number `4` of occurrences with support unbounded below or above and the number
`5` of occurrences active at `0` both differ from the rank `2` from `-2` to `2`.

`LeftBoundedMultiplicityExamples` evaluates `leftBounded_pfd_multiplicity_eq_card` on the zero
module and, for every left-bounded pointwise finite-dimensional real module, at the decorated
cut pairs with equal cuts, with reversed numeric endpoints, with equal numeric endpoints and
different cuts, with a birth cut whose lower or upper part is empty, and with a death cut whose
lower part is empty. Its `constant_not_isLeftBounded` shows that the constant scalar module on
the whole real line is not left bounded, and `constant_multiplicity_ne_card` gives a decorated
cut pair at which the canonical finite-birth multiplicity of that module differs from the number
of positive-width occurrences of its selected scalar decomposition.
`EssentialBirthStripExamples` evaluates the canonical finite-birth multiplicity of a left-bounded
infinite locally finite direct sum of interval modules at every decorated cut pair, as the number
of summands with the support of the pair and two parameters `s < t`.
`FiniteConstructibleExamples.twisted_nonidentity_positiveOccurrence_card_eq` shows that
`stepModule` and `twistedStep`, which are related by a nonidentity natural isomorphism, have
equally many positive-width occurrences of their selected scalar decompositions at every exact
decorated cut pair, with a positive count at some pair.

`IntervalCompatibility` gives natural isomorphisms with the existing half-open
interval modules and finite diagram realizations. Its `constructibleIso` result
additionally assumes the existing constructibility predicate and
finite-dimensionality at the supplied sample levels.
`IntervalCompatibility.ephemeralIso` applies specifically to
`PModule.{0,0,0} ℚ ℝ` and retains all real singleton occurrences. Examples cover
empty families, endpoints, singleton supports, both
left-tail conventions, nonidentity maps and an infinite family with pointwise
finite activity accumulating at zero. The q-tame class has a different
hypothesis from finite-dimensional fibers.

## Metric input and Rips diagrams

`TDA.Filtration.Rips` takes explicit metrics on a fixed finite labelled vertex type,
using the full complex of nonempty faces and their diameters. Singletons have value
zero, the empty face is excluded, and stages below zero are empty. Sublevels are closed
Rips complexes with diameter time. `pairwiseDiscrepancy` is the maximum absolute
distance-matrix difference, with empty maximum zero.

`TDA.Persistence.Rips.bottleneck_dgm_le_pairwiseDiscrepancy` bounds the diagrams
in every degree by that discrepancy. For V : Type u it requires `LinearOrder V`,
`Fintype V`, and a coefficient field k : Type u, retaining existing multiplicity and
essential-bar semantics. This noncomputable consumer of finite-face stability covers
the fixed labelled carrier. See [the construction, proof and source scope](math/rips-metric-stability.md).
`RipsRelationInterleaving` compares different genuine metric label types using a native
relation and transpose total on both ambient sets. An absolute pairwise distortion bound ε
gives canonical homology maps forming `RealInterleaving ε` over any ring, with
exact forward/backward field formulas and an interleaving-distance bound. The geometric
finite-face theorem requires no totality or finite image; same-antecedent pairs remain
in the distortion premise. For finite ordered label types and a field, each Rips
filter supplies its own critical grid, giving a full sublevel-diagram bottleneck bound ε.
`RipsGromovHausdorff` selects a closed Hausdorff correspondence from isometric finite
images and uses mathlib's optimal GH coupling. It proves the full sublevel-diagram bound
`dB ≤ 2 dGH`, ambient Hausdorff sampling bounds and convergence to a fixed finite
target. The
order-free `Rips.diagram` accepts finite metric spaces and a field in independent
universes; `diagram_eq_dgm` identifies it with the existing diagram for every
auxiliary order. `Rips.totalPersistence_diagram_le` is the face-count total-persistence bound
for `Rips.diagram`. `Cech.diagram` is the Čech diagram of a finite labelled configuration in a
pseudometric space for labels and a field in independent universes; `Cech.diagram_eq_dgm`
identifies it with the existing diagram for every auxiliary order, and
`Cech.totalPersistence_diagram_le_diameter` is its total-persistence bound by the label
diameter. Finite samples of a common possibly infinite target are compared
through their finite diagrams by this finite API. `RipsQTameDiagram` below
provides decorated multiplicities for totally bounded targets.
`RipsQTameFiniteCompatibility` proves that on finite
metric spaces its point multiplicities agree with the existing finite diagram,
using `(minusCut birth, minusCut death)` for finite bars and
`(minusCut birth, infinityCut)` for essential bars. This Lean compatibility
theorem currently requires the coefficient field and vertex type in the same
universe because the rank-to-diagram bridge has that universe restriction; the
mathematical statement is field-independent. See
[metric-input stability](math/rips-metric-stability.md).

`TDA.Persistence.IntegerBottleneck.run` computes the exact bottleneck for finite
ordered integer endpoint lists, with a doubled `WithTop ℕ` value and an optimal
occurrence witness when finite. Original list positions and multiplicities are
preserved; essential-count mismatch gives infinity. The exhaustive search is
connected to the existing real diagram bottleneck by `run_correct` and
`solve_cost_eq`. See [integer bottleneck computation](math/integer-bottleneck.md)
for costs, witness extraction and the exhaustive search bound.
`IntegerBottleneck.Presentation.ofPoints` presents a list of integer diagram points, and
`bottleneck_eq_of_points_of_twiceDistance` reads the search on two such lists as the
bottleneck distance of any two real diagrams with those points
(`bottleneck_eq_top_of_points_of_twiceDistance` in the infinite case). For two distance
tables, `Reduction.DistanceTable.bottleneck_rips_dgm_eq_of_twiceDistance` composes this
with `ripsRunInDegree_correct`. When both runs return lists in the same degree, apply
`IntegerBottleneck.twiceDistance` to their `recordPresentation`s. If the result is a finite
doubled value `q`, the theorem supplies validity proofs for the two tables and identifies
the bottleneck distance between the corresponding F₂ Rips diagrams as `q / 2`.
If the search returns `⊤`,
`bottleneck_rips_dgm_eq_top_of_twiceDistance` supplies validity proofs and identifies the
distance as `⊤` in the same degree.
`Reduction.RipsInputBottleneckExamples` is a downstream regression fixture that computes
three such distances by kernel evaluation (#1268).

`RationalPresentationInput.RawInput` stores two finite rectangular F₂ matrices with rational
generator and relation grades in two coordinates; their `Fin` indices preserve repeated
occurrences. `validateInput` checks every raw nonzero entry against both grade coordinates
and returns a validation error before any module semantics are constructed when support
fails. Each `ValidatedPresentation` converts to
`MatrixPresentation (ZMod 2) (Fin 2 → ℝ) g r` and its presented module. Reindexing its rows
and columns gives an isomorphic module and preserves each positive-slice barcode and the
matching distance.

`RationalBottleneck.RationalDiagram` stores finite bars and essential births as rational
lists, retaining duplicates. `exactBottleneck` uses one positive denominator for both
diagrams, invokes the integer occurrence search, and returns the doubled search cost divided
by twice the denominator, or `⊤` exactly when essential counts differ
(`exactBottleneck_top_iff`). The `Candidate` returned by `RationalBottleneck.run`
provides the finite and essential assignments; `run_witness_cost` proves their cost is the
reported value. `exactBottleneck_correct` identifies that exact rational value with the
bottleneck distance of the corresponding real diagrams. `integerPresentation_finite_length`
and `integerPresentation_essential_length` preserve the finite and essential occurrence-list
lengths; `rationalFiniteAt_eq_offDiagonalBars_get` and
`rationalEssentialAt_eq_essentialBirths_get` identify each rescaled witness coordinate with the
original rational occurrence at the transported list index.

`TDA.Persistence.ThresholdMatching` defines a finite `CostTable` on occurrence positions.
`CostTable.edgeAt` connects pairs at their pair cost, connects each occurrence only to its
own deletion dummy at its deletion cost, and connects every dummy pair. The perfect-matching
and partial-injection conversions preserve the occurrence witness and its threshold bound;
`PartialMatching.toPerfect.toPartial` recovers the original finite occurrence pair map.
The reverse conversion extracts the occurrence pair map induced by a perfect matching;
dummy-to-dummy partners are not part of that map. `perfectMatchingCheck` is a Boolean
checker for a supplied optional assignment of every left vertex: it checks the edges,
injectivity and coverage of every right vertex. Its correctness theorem identifies accepted
assignments with the partner map of a perfect matching. `noPerfectMatching_of_small_neighborSet`
excludes a perfect matching for an arbitrary bipartite relation when finite vertex sets
`S` and `Rset` satisfy `Rset.card < S.card` and every neighbor of `S` lies in `Rset`.
`sorted_bijection_threshold_iff` characterizes essential-birth matching by the two sorted
lists, including repeated values.

For `RationalBottleneck.RationalDiagram`, `rationalFiniteCostTable` drops diagonal bars,
keeps repeated occurrences distinct, uses the maximum of absolute birth and death
differences for pair costs, and uses half the absolute bar length for deletion costs.
Reversed bars remain in the occurrence lists and use the same absolute-value costs.
`rationalThresholdList` includes zero, all finite pair and deletion costs, and all essential
birth-pair costs in sorted order. `feasibleAt_iff_exactBottleneck_le` characterizes
feasibility at every rational threshold, and `leastFeasibleThreshold_eq_exactBottleneck`
identifies the least feasible listed threshold with the exact rational bottleneck, including
top exactly when essential counts differ.

`treeGrowthCounted` runs threshold-free tree growth on a finite dummy matching graph and
returns the partner map together with its operation counter. `treeGrowth` is its first
projection, and `treeGrowth_value_eq_leastFeasibleThreshold` identifies its value with the
least feasible threshold for every ordered cost table, including negative costs. Dummy–dummy
edges are free below every costed edge. By `treeGrowth_correct`, the returned partner map
passes the perfect-matching checker at its reported value. `treeGrowthDecision` returns
either a checked perfect matching or a checked Hall obstruction (`treeGrowthDecision_correct`,
with `hallCertificateCheck_sound`); `treeGrowthCounted_count_le` bounds its counter by
`64 * (p + q + 1)^3`. The counter charges one operation per loop iteration and cost comparison,
and one operation per table access; array access is counted as one operation in the stated
compiled-code model, not as a claim about kernel reduction.

`thresholdBottleneckCounted` runs this matcher on the finite rational cost table and
insertion-sorts essential births before taking their bottleneck value; `thresholdBottleneck`
is its first projection. It returns `⊤` exactly when essential occurrence counts differ
(`thresholdBottleneck_top_iff`), and otherwise returns the maximum of the finite and essential
values. For equal essential counts, `thresholdBottleneck_essential_spec` shows that an
essential bijection attains the sorted essential value and that this value is the least
nonnegative threshold admitting one. `thresholdBottleneck_value_eq_exactBottleneck`
identifies the result with
`RationalBottleneck.exactBottleneck` for every diagram pair;
`thresholdBottleneck_witness_cost` gives a finite matching from the returned partner map and
an essential bijection at the combined value when the essential occurrence counts agree. The
combined counter, including the essential sort, is bounded by
`8192 * (D.finiteBars.length + D.essentialBirths.length +
E.finiteBars.length + E.essentialBirths.length + 1)^3` as stated by
`thresholdBottleneck_count_le`. This counter follows the table-access model of
`treeGrowthCounted`: each read of `rationalFiniteCostTable D E`, which indexes the filtered
off-diagonal bar lists and performs rational operations, counts as one table access. The
polynomial slice-matching evaluator instead uses
`RationalSliceMatching.polynomialThresholdBottleneckCounted`, which charges building array
copies of the off-diagonal bar lists and multiplies each tree-growth tick by seven, so that
the array reads and rational operations of every cost read are charged; it returns the same
value (`polynomialThresholdBottleneck_value_eq`) and its counter is bounded by `16777216`
times the same cube (`polynomialThresholdBottleneck_count_le`).

`TDA.Persistence.DiagramBottleneckTopology` gives `Diagram ℝ` its extended
bottleneck metric and Borel topology. `TDA.Persistence.RipsSamplingMeasure`
defines `Rips.sampleLawMeasure` as the actual Borel probability law of an iid
sample diagram from a compact metric probability space. The sample map has
Lipschitz constant 2 and is continuous; its range is compact and has full law.
In positive degree, the law has finite `p`th moment from the empty diagram
for every real `p > 0`. Isometric embeddings preserve the law after pushforward,
and finite `PMF` inputs agree with the existing atomic `sampleLaw` after
`toMeasure`.
`RipsSamplingMeasureStability` proves that, for compact Borel probability
inputs, the actual diagram laws satisfy
`W_p ≤ 2 * choose(n,2)^(1/p) * GW_p` for real `p ≥ 1` and `n ≥ 2`, in every
natural degree, including full H₀ at degree zero
(`Rips.wasserstein_sampleLawMeasure_le_measureGromovWasserstein_allDegrees`). The Wasserstein cost is over couplings of whole diagrams with
`bottleneck` as its ground metric; the input distortion GW infimum ranges over
all probability couplings and needs no optimizer. The same module proves
`Rips.wassersteinInfinity_sampleLawMeasure_le_measureGromovWassersteinInfinity_allDegrees`:
for every sample size and degree, the whole-diagram bottleneck
`W_∞` distance between the laws is at most `2 * measureGromovWassersteinInfinity`.
This uses essential suprema directly, with the factor `2` from the half-distortion
GW convention; it assumes no optimal coupling or finite-`p` limit. See
[sampled Rips diagram laws](math/sampled-rips-laws.md).

For a finite metric population, `FiniteTotalVariation` constructs the common-mass
coupling of two atomic input laws and measures its exact mismatch probability
(`maximalCoupling_mismatch`); `finiteTotalVariation_eq_half_sum_abs` identifies
the normalization with the usual finite total variation.
`FiniteGromovWassersteinTV` bounds half-normalized distortion GW by a diameter
bound `D` and finite total variation `δ`:
`2 GW_p ≤ D (2δ)^(1/p)` for `p > 0`
(`two_mul_gromovWasserstein_le_finiteTotalVariation`). `RipsSamplingEmpirical`
combines this with the atomic sampled-law bound to give
`W_p ≤ D * choose(s,2)^(1/p) * (2δ)^(1/p)` for `p ≥ 1`, resample size
`s ≥ 2`, and every degree, including full H₀
(`Rips.wasserstein_sampleLaw_le_finiteTotalVariation`). Its empirical PMF counts repeated
training observations among `m ≥ 1` indices. The training size `m` is independent of `s`.
For a tuple `u : Fin m → X`, a proof `hm : 1 ≤ m`, and an atom `x : X`,
`empiricalPMF_apply_of_decidableEq` expresses `empiricalPMF u hm x` as the number of
indices satisfying `u i = x`, divided by `m` in `ℝ≥0∞`. The filter uses the caller's
`[DecidableEq X]`. See
[finite-population total variation](math/sampled-rips-laws.md#finite-population-total-variation).

`RipsSamplingConfidence` bounds the probability that an iid sample's canonical
q-tame diagram differs from the diagram of its compact support. For a finite
open `r/2`-net with `N` centers and minimum ball probability `β`, the bound
is `P[dB(D(sample), D(support)) > 2r] ≤ N * (1 - β)^n`, for `n ≥ 1`, every
coefficient field and every degree. `qTameSampleDiagram` uses the existing
`Rips.Sample` range, identifying repeated draws while retaining essential bars.
The inequalities bound the measure of the strict exceedance set by the missed-cover estimate.
For a positive sample size, `Rips.measurableSet_bottleneck_qTameSampleDiagram_gt` proves
measurability against any fixed diagram. Second countability and the Borel metric structure
identify the finite product σ-algebra with the Borel σ-algebra of the tuple topology, so
two-Lipschitz stability gives measurability of the distance statistic.
The order-free bounds use `qTameSampleDiagramOrderFree` for the sample. Their targets are
`qTameLocallyFiniteDiagramOrderFree` on the whole space or the conull carrier, and
`qTameCompactCarrierDiagramOrderFree` on compact support. These diagrams agree with their
ordered counterparts for any supplied linear order. The whole-space and conull-carrier
inequalities use `[MetricSpace X] [MeasurableSpace X] [BorelSpace X]`. They require
total boundedness and nonemptiness of the whole space and the carrier subtype, respectively.
The conull-carrier bound takes measurability and full measure of the carrier. The
compact-support bound and the event measurability API also require
`[SecondCountableTopology X]`. In the compact-support bound, second countability
gives conull support and the nonempty center family gives a point of the support.
All versions use a field and a finite nonempty center index type. The ordered versions
and the named measurability theorem use `[LinearOrder X]`. The order-free inequalities
are `Rips.measure_bottleneck_qTameSampleDiagramOrderFree_gt_le`,
`Rips.measure_bottleneck_qTameSampleDiagramOrderFree_carrier_gt_le` and
`Rips.measure_bottleneck_qTameSampleDiagramOrderFree_support_gt_le`.
See [finite-sample Rips confidence](math/rips-sampling-confidence.md) for the
cover hypotheses and the distinction from offset-diagram confidence results.

`TDA.Persistence.QTame` defines `PModule.QTame`: every structure map across
`a < b` has finite-dimensional image over the coefficient field.
`TDA.Persistence.RipsQTame` proves `Rips.qTame_of_totallyBounded` for the
existing closed diameter Rips homology of any totally bounded metric space,
over every field and in every degree. A finite net and the relation-interleaving
law give the actual factorization through finite-dimensional homology.
Empty spaces and negative source times are included. The auxiliary vertex
order is arbitrary; `sublevelModuleIsoOfIsometryEquiv` supplies natural
isomorphisms under isometric relabelling without order preservation.
The infinite compact unit interval is a checked example: its strict maps have
finite-dimensional images, while its unreduced H₀ fiber at zero is
infinite-dimensional. `RipsQTameDiagram` consumes this q-tameness to extract
decorated finite and essential occurrences with exact rectangle, essential-strip
and tail counts. Their support is countable and locally finite even for this
infinite-fiber example. On finite metric spaces,
`Rips.qTameDiagramMultiplicity_eq_diagramOccurrenceCount` identifies every
decorated point multiplicity with its occurrence count in the existing finite
`Rips.diagram`, including essential bars. The coefficient field and vertex
type must currently share a Lean universe for this theorem because the existing
rank/barcode bridge has that restriction; the mathematical compatibility holds
over every field. Isometric relabelling preserves the complete decorated diagram
even when the auxiliary linear orders are unrelated, by proving equality of the
finite-death rectangle contents and essential birth-strip contents.
`LocallyFiniteDiagramBottleneck` constructs a countably
supported, locally finite decorated occurrence diagram from any q-tame real
module and defines its extended matching-cost infimum. `Diagram.toLocallyFinite`
embeds a finite diagram only with an explicit `Diagram.IsPositive` proof, and
`bottleneck_toLocallyFinite` proves finite bottleneck compatibility on that
positive domain. `RipsQTameBottleneck` uses the Rips multiplicity theorem to
prove the corresponding finite Rips statement between two finite metric spaces.
`RipsQTameInfiniteMetricStability` passes the strict-slack Hausdorff interleaving
bound to the exact factor-two bound for the complete locally finite diagrams of
nonempty totally bounded spaces. The carrier types share a universe, while the
coefficient and ambient spaces may use independent universes. The compact
Gromov–Hausdorff consumer has the same carrier-universe restriction and needs no
order-preserving optimal-coupling isometries. The restriction exists because Rips homology of
a carrier in `Type u` lives in `ModuleCat.{max u v}`; no cross-universe isometry invariance is
stated, so a client puts both carriers in one universe from the start (for a finite sample
`ULift.{u} (Fin m)`) rather than lifting afterwards. Client-facing forms (#1206) need no sign
condition on the threshold and, in the order-free forms, no auxiliary order.
`half_lt_ghDist_of_ofReal_lt_qTameLocallyFiniteDiagram_bottleneck` turns
`ENNReal.ofReal ε < bottleneck` into `ε / 2 < ghDist X Y`, and
`qTameLocallyFiniteDiagram_bottleneck_le_ofReal_of_ghDist_le_half` is its contrapositive.
`qTameLocallyFiniteDiagram_congr_linearOrder` shows the diagram is independent of the vertex
order. `qTameLocallyFiniteDiagramOrderFree X k hX n` takes the space explicitly and chooses the
order classically; `qTameLocallyFiniteDiagramOrderFree_eq` identifies it with every ordered
diagram and `qTameLocallyFiniteDiagramOrderFree_eq_of_isometryEquiv` gives isometry invariance.
`qTameLocallyFiniteDiagramOrderFree_bottleneck_le_two_mul_ghDist` and
`half_lt_ghDist_of_ofReal_lt_qTameLocallyFiniteDiagramOrderFree_bottleneck` are the bound and the
threshold form for compact nonempty spaces with no `LinearOrder` instance. The event inclusions
`setOf_ofReal_lt_bottleneck_subset_setOf_half_lt_ghDist` (a family `X : Ω → Type u` of compact
spaces) and `setOf_ofReal_lt_bottleneck_subset_setOf_half_lt_ghDist_of_finite` (one finite
nonempty carrier with outcome-dependent metrics `d : Ω → MetricSpace S`, installed with `letI`)
need no measurability, so `measure_mono` transfers a Gromov–Hausdorff tail estimate to the
diagrams. `RipsGHClientExamples` is a downstream regression fixture that opens no scope and
declares no instance. It replays these inferences in `orderFree_bottleneck_le`,
`half_lt_ghDist_of_lt_bottleneck`, `half_lt_ghDist_of_lt_bottleneck_ordered`,
`bottleneck_le_of_ghDist_le_half`, `unitInterval_diagram_reversed_order`,
`orderFree_eq_unitInterval_diagram`, `diagramErrorEvent_subset`,
`diagram_tail_le_of_gh_tail_le`, `one_sub_le_measure_compl_diagramErrorEvent`,
`fin_diagram_tail_le_of_gh_tail_le` and `ulift_fin_diagram_tail_le_of_gh_tail_le`, with the
event definitions `diagramErrorEvent` and `ghErrorEvent`.
Variable finite samples converge
to any nonempty totally bounded target when their ambient Hausdorff distances tend
to zero. `RipsQTameInfiniteMetricStabilityExamples` checks this with increasing
finite samples of the genuinely infinite compact set `{0} ∪ {1/(n+1) | n ∈ ℕ}`.
Endpoint decorations remain in multiplicity while only real endpoints enter
matching costs. See
[the finite-net proof](math/rips-metric-stability.md#totally-bounded-spaces).

`TDA.Persistence.RipsHausdorffInterleaving` compares the actual Rips homology
modules of arbitrary isometric images in a common metric space, over every
ring and in every degree. Finite Hausdorff distance r gives an actual
ε-interleaving whenever ε > 2r and hence a module-distance bound of 2r.
Near points with positive slack replace closest-point selection, so the
images may be nonclosed. An extended-Hausdorff-distance bound handles
arbitrary images; nonempty totally bounded images give the real-valued
bound without compactness or completeness. The infinite open and closed
unit intervals provide a nonclosed fixture at zero module distance.
These results make no infinite-diagram claim. See
[the construction and scope](math/rips-hausdorff-interleaving.md).

## Ambient Čech complexes

`TDA.Filtration.Cech` defines the closed Čech complex of labelled points p : V → X in a
pseudometric space as the nerve of closed balls, with ball radius as time. It proves
Rips_r ⊆ Čech_r ⊆ Rips_{2r} in pairwise form for arbitrary labels, and in Rips-sublevel
form for a label metric agreeing with the ambient distances. The radius filter on the full
complex satisfies rips/2 ≤ čech ≤ rips. Its sublevels contain the Čech complexes, with
equality when X is proper. See [the conventions, proofs and fixtures](math/cech-rips-sandwich.md).

`TDA.Persistence.SublevelInterleaving` turns pointwise inclusions of simplicial filtrations
into morphisms of homology persistence modules, `inclusionHom`, whose components are the
homology inclusions. Real filtrations with F t ⊆ G (t + ε) and G t ⊆ F (t + ε)
give a `RealInterleaving ε`, `inclusionInterleaving`, with both double-shift
equations proved. For filters within ε face by face, `sublevelInterleaving` interleaves the
sublevel modules, and `realInterleavingDistance_sublevel_le_faceSupDifference` bounds their
distance by the largest face difference. `TDA.Persistence.CechRipsInterleaving` reindexes
along exp. A sandwich g ≤ f ≤ c · g with 1 ≤ c gives a `logParam c`-interleaving of the
log-scale modules. The resulting bound `realInterleavingDistance_log_le` applies in every
degree, including degree zero. For labels `p : V → X` in a pseudometric ambient space and a
label metric `d` with `∀ v w, d.dist v w = dist (p v) (p w)`, `Cech.ripsCechLogInterleaving`
gives the log 2 interleaving over any ring. At radius level, `Cech.ripsToCech` and
`Cech.cechToRips` use the same metric compatibility to factor the doublings
Rips_r ⊆ Rips_{2r} and Čech_r ⊆ Čech_{2r} for every real r, with structure maps for r ≥ 0. See
[the proofs, fixtures and scope](math/cech-rips-interleaving.md).

`TDA.Persistence.SublevelConstructible` proves that the sublevel module of a real filter on a
finite complex is finite-constructible on the critical values of the filter, over every ring,
`sublevelModule_isConstructible`. Over a field its critical fibers are finite-dimensional, and
`moduleDiagram_sublevelModule` identifies its module diagram on that grid with `dgm k f n` by
definition; `sublevelModuleRealizationIso` realizes the module from the diagram. For
filters on two finite complexes, with unrelated vertex types and critical grids,
`bottleneck_dgm_eq_realInterleavingDistance` equates the bottleneck distance of their
diagrams with the interleaving distance of their sublevel modules,
`bottleneck_dgm_le_of_sublevelInterleaving` bounds it by the parameter of an interleaving,
and `nonempty_sublevelInterleaving_iff` is the witness equivalence at every finite
parameter. On one complex, `bottleneck_dgm_le_faceSupDifference_algebraic`
rederives finite-filter stability from the inclusion interleaving, independently of the
face-order proof, and essential multiplicities agree. `InterleavingIsometryClientExamples` is
a downstream regression fixture; it replays the
bound, its converse and threshold forms for finite-constructible modules, the two-complex
bound and the triangle inequality for diagrams (#1259). The scaling bridge in
`TDA.Persistence.SublevelScaling` adds the corresponding module and diagram identities.
The scaling bridge's log-scale statement is `logModule_scale_shiftIso` for `1 ≤ c`, and
`TDA.Persistence.LogScaleScaling` adds the `logDgm` translation formula
`logDgm_scale` for every `0 < c` in positive degree for an edge-positive filter, as well
as the module shift for `0 < c ≤ 1`. `bottleneck_logDgm_scale` and
`realInterleavingDistance_logModule_scale` give invariance under a common factor `c > 0`
for two edge-positive filters on one finite complex in degree `n ≥ 1`. See
[the proofs, fixtures and scope](math/sublevel-constructibility.md).

`TDA.Persistence.LogScaleDiagram` defines `logDgm k f n` over a field by sampling the log
module on `logGrid f`, the logarithms of the positive critical values of the finite filter.
`logDgm_isPositive` gives positivity in every degree. `PositiveOnEdges f` means every face
of cardinality at least two has positive value. For `n ≥ 1` and `PositiveOnEdges f`,
`logModule_isConstructible` proves constructibility on this grid over a ring. Over a field
the diagram realizes the log module and `logDgm_map_exp` gives
`(logDgm k f n).map expEmb = dgm k f n`.

In degree `n ≥ 1`, `bottleneck_logDgm_eq_realInterleavingDistance` equates log-diagram
bottleneck and log-module interleaving distances for two edge-positive filters on one finite
complex. In the same degree range, `bottleneck_logDgm_le_log` bounds the bottleneck for
two filters on one finite complex by `ENNReal.ofReal (Real.log c)` when
`1 ≤ c`, `g.value s ≤ f.value s ≤ c * g.value s` for every face `s`, and
`PositiveOnEdges g`. `Cech.bottleneck_logDgm_rips_cech_le` gives the `log 2` bound
in positive degree when the finite label metric agrees with the distances between the
labelled points in the pseudometric ambient space.

A singleton with nonpositive grade obstructs finite-grid constructibility of the degree-zero
log module (`not_isConstructible_logModule_zero`) and thus its realization by the sampled
diagram. See [log-scale diagrams](math/log-scale-diagrams.md).

`TDA.Persistence.LogScaleDiagramComparison` contains the supporting
`moduleDiagram_reindex_map`, which identifies module diagrams after reindexing along an order
embedding when the transported fibers are finite-dimensional; the exponential embedding `expEmb`
(with `expEmb_apply` and `expEmb_toOrderHom`); and the positive grid `positiveGrid` (with
`positiveGrid_apply`, `mem_range_positiveGrid_iff` and `refines_positiveGrid`). It proves
`sublevelModule_isConstructible_positiveGrid`,
`logDgm_map_exp`, `logDgm_points_eq_map_log`, `dgm_birth_pos` and `dgm_death_pos`; the latter
four results require `1 ≤ n` and `PositiveOnEdges f`, while constructibility on the positive
grid has the same hypotheses and works over a ring. The comparison and fixture results are
library extensions with no cited source theorem.

`TDA.Persistence.TriangleCechRipsExamples` computes the explicit triangle Čech and Rips
diagrams in degrees 0 and 1 at radius scale and in degree 1 at log scale over `ZMod 2`, the
exact bottleneck values including `triangle_logBottleneck_one` = `¼ log (5/4)`, and the
right-triangle negative control; see [the triangle fixtures](math/log-scale-diagrams.md).

`TDA.Filtration.CechDisplacement` compares two labelled families p, q : V → X in one
ambient space label by label. Moving the points of a face by at most ε changes its Čech
value by at most ε; the closed-ball radius estimate also needs ε ≥ 0 for the empty set.
For a finite V, `displacement` is the largest label-wise distance with empty maximum
zero, and the Rips pairwise discrepancy of distance-compatible label metrics is at most
twice it. `TDA.Persistence.Cech.bottleneck_dgm_le_displacement` bounds the Čech
diagrams in every degree by `ENNReal.ofReal (Cech.displacement p q)`. If every
label-wise distance is at most a real budget `ε`, `Cech.bottleneck_dgm_le_of_dist_le`
bounds the bottleneck distance by `ENNReal.ofReal ε`. For a negative budget that bound is
zero. `bottleneck_rips_dgm_le_two_mul_displacement` gives the bound at twice the displacement
for the distance-compatible Rips diagrams. See [the proofs, attained constants and source
scope](math/cech-displacement-stability.md).

`TDA.Filtration.CechRelation` compares different label types through a native relation
whose related coordinates are within ε in one ambient space. It proves shifted-face
geometry for both infimum-radius sublevels and exact closed-ball nerves, without
assuming an optimal center. `TDA.Persistence.CechRelationInterleaving` supplies their
canonical homology interleavings over arbitrary rings and the full finite-diagram
relation bound over fields. For nonempty finite label types,
`Cech.bottleneck_dgm_le_hausdorffDist` bounds the bottleneck distance by
`ENNReal.ofReal (hausdorffDist (range p) (range q))`. Either label type may be empty in
`Cech.bottleneck_dgm_le_hausdorffEDist`, whose bound is the extended Hausdorff distance between
the ranges. `Cech.bottleneck_dgm_le_of_hausdorffEDist_le` uses one budget on that distance, while
`Cech.bottleneck_dgm_le_sampling_errors` adds two budgets on distances from the ranges to a common
target set. The target may be infinite or empty. Unequal label counts and repeated coordinates
are allowed. Configurations with equal ranges have equal full diagrams.
See [ambient Čech Hausdorff stability](math/cech-hausdorff-stability.md).

For clients (#1245): `Cech.dgm_eq_of_linearOrder` states that the diagram does not depend on
the auxiliary label order, as the two-orders case of `Cech.dgm_eq_of_range_eq`.
`Cech.exists_lt_dist_of_ofReal_lt_bottleneck_dgm` and
`Cech.lt_hausdorffDist_of_ofReal_lt_bottleneck_dgm` are the threshold forms of the same-label
and Hausdorff bounds, with premise `ENNReal.ofReal ε < bottleneck …` for real `ε`. The real
Hausdorff threshold form requires nonempty label types. Labels and the coefficient field share one
universe; lift the labels with `ULift` for a field in a higher universe.
`CechClientExamples` is a downstream regression fixture. It replays the noise bound, its threshold and event forms with the measure tail
transfer, the resampling bound, finite subsets of an unordered space, relabelling and the
`ULift` route.

`TDA.Persistence.CechSamplingMeasure` applies `Cech.diagram` to labelled samples
`Fin n → X` in a pseudometric space, with coefficients in a field of any universe.
`Cech.lipschitzWith_sampleDiagram` gives Lipschitz constant 1 from the finite product
sup pseudometric to the extended bottleneck metric on `Diagram ℝ`.
`Cech.continuous_sampleDiagram` gives continuity on the whole sample space. Both hold in
every degree, including for empty samples and coincident labelled points.
`Cech.measurable_sampleDiagram` uses any sample σ-algebra containing the open sets of the
sup topology (`OpensMeasurableSpace`), and the Borel σ-algebra of the same bottleneck metric
used for Rips diagrams. This applies to the product σ-algebra, for example, when the
ambient space is second countable and its measurable sets include its open sets.
With the same sample σ-algebra, `Cech.measurableSet_bottleneck_sampleDiagram_gt`
gives measurability of the event `a < bottleneck (Cech.diagram k p degree) D`
for a fixed diagram `D : Diagram ℝ` and threshold `a : ℝ≥0∞`.
`CechClientExamples.fairCoin_sampleDiagram_law` pushes a fair coin forward to the two
distinct degree-zero diagrams of the samples `(0, 0)` and `(0, 2)` on the real line.

`TDA.Filtration.CechWitness` compares Čech complexes over a witness space W mapped into X
by f. An isometry can only add faces and lower values; a 1-Lipschitz g : X → W fixing the
labelled points reverses both, so with both maps the complexes and values agree. The
subspace and intrinsic complexes are the cases of a subtype inclusion.
`TDA.Filtration.CechSupNorm` works in the sup-metric product ι → ℝ for a finite ι, not
in `EuclideanSpace`. There a nonempty label set is a Čech face at r exactly when its
points are pairwise within 2r, so Čech_r = Rips_{2r}, every Čech value is half the Rips
value, and the two filters are ordering-equivalent; no properness is assumed. The line
ℝ follows through `Fin 1 → ℝ`. See [the proofs, fixtures and source
scope](math/cech-supnorm-witness.md).

`TDA.Persistence.CechSupNormDiagram` turns that value identity into diagram identities. The
sup-norm Čech filter is the Rips filter scaled by 2⁻¹, so the Čech diagram is the
Rips diagram with every finite coordinate halved, in every degree and over every
field, and the Čech bottleneck distance is half the Rips one. With Rips metric stability the
Čech diagrams are within half the pairwise discrepancy. The hypotheses are the merged
distance-compatibility conditions, with any finite ι and no properness; the line ℝ has the
same identities. See [the scaling law and fixtures](math/filter-reparametrization.md).

`TDA.Persistence.CechRipsAdditive` proves `bottleneck_self_scale_le`, the critical-value
coordinate lemmas `mem_criticalValues_of_mem_finitePart_dgm` and
`mem_criticalValues_of_mem_essentialPart_dgm`, and
`TDA.Filtration.Rips.filter_value_le_diameter_univ`. It then proves
`Cech.bottleneck_rips_cech_dgm_le_half_diameter` in the sup-norm product and
`Cech.bottleneck_rips_cech_dgm_le_half_diameter_real` on the line, together with the
embedding, kernel-value and finite-part image consequences in the product.
`TDA.Persistence.DiagramBoundsOrderFree` states the half-diameter bound on the line for the
order-free diagrams `Rips.diagram` and `Cech.diagram`
(`Cech.bottleneck_rips_cech_diagram_le_half_diameter_real`), with labels and field in
independent universes. See [Rips versus
Čech of one configuration](math/cech-weighted-kernel-images.md#rips-versus-čech-of-one-configuration).

`TDA.Persistence.CechRipsLogScaleConsumers` composes the log-scale bottleneck bounds with the
weighted-kernel and persistence-image consumers, including exact-bottleneck and `log 2` bounds
in a general pseudometric ambient.

`TDA.Persistence.TotalPersistence` and `TDA.Persistence.TotalPersistenceRipsCech` define total
persistence, finite-bar face-count bounds, and size-dependent Rips and Čech consequences; their
worked fixtures are in `TDA.Persistence.TotalPersistenceRipsCechExamples`.
`totalPersistence_le_card_mul_pow` bounds the sum of the `p`-th powers by the finite
occurrence count times `M ^ p` for a real cap `M` on every absolute finite bar length.
`TDA.Persistence.TotalPersistenceRegularity` gives total persistence on an ordered
presentation (`totalPersistence_orderedQ`, for a nonzero exponent) and proves that for an even
positive exponent it is `Cʳ` through every ordered presentation
(`totalPersistence_crThroughAllRepresentatives`, with `C¹` and `C²` forms). These are the loss
hypotheses of `sublevelDiagramScalarLoss_c1_neighborhood` and of the second-order calculus;
`TotalPersistenceLossClientExamples` uses degree-two total persistence
`D.totalPersistence 2`, the sum of squared finite bar lengths, as the loss for a `C¹` filter family.
`TDA.Simplicial.Cone` proves apex-cone acyclicity, and `TDA.Persistence.EssentialVanishing` proves
the essential-count identity, vanishing in degree `n ≥ 1` on the full complex, and size-uniform
consumers; their fixtures are in `TDA.Simplicial.ConeExamples` and
`TDA.Persistence.EssentialVanishingExamples`.

## Finite first-order PD matching cost

`TDA.Persistence.FiniteMatchingCost` defines `finiteFirstOrderMatchingCost` from the
existing real `OccurrenceMatching.totalFiniteCost`: paired points use the birth–death
L∞ norm, and every unmatched occurrence costs |death−birth|/2. Finite occurrence types
retain repeated values; the PD interpretation uses points with birth < death and
works with the finite part. `OccurrenceMatching.norm_featureSum_sub_le` bounds the
difference of two additive feature sums by `L` times the matching cost from the
pair and diagonal estimates on positive finite points.

The feasible matching family is finite and nonempty. The API proves attainment,
nonnegativity, candidate upper bounds, universal lower bounds, exact empty-input
formulas and invariance under finite occurrence equivalences.
`TDA.Persistence.FiniteMatchingCostLaws` proves self cost zero, symmetry and the triangle
inequality using the existing partial-matching reversal and composition. For positive
lifetimes, `finiteFirstOrderMatchingCost_eq_zero_iff` identifies zero cost exactly with
an occurrence bijection preserving birth–death values, including multiplicities.
Raw presentations can differ by a permutation at zero cost; diagonal occurrences are
excluded from this separation result. No quotient metric instance is supplied.
See [the matching minimum and its scope](math/finite-first-order-matching.md).

`TDA.Persistence.FiniteBoundaryTransport` admits every nonnegative real matrix with
row and column sums at most one. Residual unit mass goes to or comes from the boundary.
`finiteFirstOrderBoundaryTransportCost_eq_matchingCost` identifies this finite real
optimization with the existing matching minimum, using cost-preserving boundary
augmentation and the pinned mathlib Birkhoff decomposition. An incidence plan attains
the minimum; fractional optima can coexist with it. Empty formulas and reindexing are
included. For unit masses, `BoundaryTransport.boundaryTransportPowerValue_ofIndexed_unit`
identifies the infimum over all Borel boundary plans between the atomic measures with the
powered finite matching minimum `finitePowerMatchingCost p` for `p ≥ 0`. No identification
with an ordinary Wasserstein coupling API is provided; in particular the library's own
`TDA.Probability.measureWasserstein` (exact probability marginals, used for the sampled Rips
laws) is a separate definition not identified with the boundary-transport value.
See [finite boundary transport](math/finite-boundary-transport.md).

## Finite real-exponent matching and transport costs

`FinitePMatchingCost` and `FinitePBoundaryTransport` extend the finite optimization to
real matching exponents p≥1 with fixed maximum ground norm. Distances are powered
before summing; real transported and residual masses stay linear. Powered and rooted
matching/transport optima agree and are attained; empty formulas, occurrence reindexing
and p=1 compatibility are included. `FinitePMatchingCostLaws` proves sharp rooted
composition, self cost, symmetry, triangle inequality and positive-lifetime separation
by value-preserving occurrence equivalences. `FinitePBoundaryTransportLaws` transfers
these laws to the real-plan optimum. For `p ≥ 1` and `D E : Diagram ℝ`,
`Diagram.finitePBoundaryTransportCost p D E` applies the rooted boundary transport cost to
the coordinate projections of `D.finiteOccurrences` and `E.finiteOccurrences`, retaining
repeated finite bars. `FinitePMatchingCostBottleneck` bounds finite-part
real-p matching and boundary transport by N^(1/p) times a finite full bottleneck,
where N counts both finite occurrence sets. Explicit radius and cardinality-budget forms
are included. `FinitePFilterStability` applies these bounds to sublevel diagrams
using face-value perturbations, without a fixed pairing; essential bars remain outside
the finite-part transport cost. For unit masses,
`BoundaryTransport.boundaryTransportDistance_ofIndexed_unit` identifies the rooted all-Borel
boundary-plan value with `finitePMatchingCost` for `p ≥ 1`; quotient/metric instances and an
ordinary-coupling identification remain outside this API. `FinitePBottleneckLimit` proves the reverse
bottleneck comparison and convergence of both optimized costs as the real exponent
tends to infinity, for fixed diagrams with empty essential parts. It includes the
empty-input case and both real and extended nonnegative real limits.
`FinitePBottleneckUniformLimit` proves a common error bound
|dₚ−B|≤((max(1,m))^(1/p)−1)R when both essential parts are empty, the total
finite count is at most m and the full bottleneck B is at most R≥0.
Both rooted optima converge uniformly in real p to B on that entire budget
class, including empty inputs and R=0, with no topology on diagrams required.
`FinitePCommonEssentialBottleneck` gives the same error and uniform limits when
the entire essential-birth multisets agree, retaining values and multiplicities.
The common multiset may vary across pairs without a count or birth-range budget.
These remain the existing finite-part costs; no essential p-cost is introduced.
Equal essential cardinalities alone do not suffice.
`CechFinitePBottleneckUniformLimit` derives the corresponding bounds and uniform
limits for `dgm k (Cech.filter a) n`, n≥1, on a fixed finite label type
under a same-label displacement budget `R`. The two pointwise error bounds derive
`0 ≤ R` from the displacement premise. The uniform-limit theorems take `0 ≤ R` as a
premise for the budget class. The total finite count is bounded by twice choose(card V,n+2),
and both essential parts vanish. The ambient
pseudometric space may be arbitrary; these are infimal-radius sublevel diagrams,
with the existing proper-space specialization identifying closed Čech nerves.
Empty and repeated labels remain allowed.
`CechEssentialBirth` identifies the entire essential multiset of a nonempty Čech H₀ diagram as `{0}`, through the nonzero rank of a vertex
inclusion. `CechFinitePBottleneckAllDegrees` then supplies both error bounds
and both literal input-uniform limits for every natural degree, including H₀.
The error bounds derive equality of the essential multisets, the finite-count
bound and the full bottleneck bound from the displacement premise alone.
The uniform-limit theorems take a nonnegative budget for the whole class.
The bounds and limits include empty labels and `R = 0`. The birth-zero argument uses the
library's empty negative tail. The proper-space closed-nerve comparison is for nonnegative
radii. These real-parameter results leave the H₀ logarithmic left-tail obstruction intact.
`FinitePMatchingCostComparison` proves, for real 1≤r≤s,
dₛ≤dᵣ≤N^(1/r−1/s)dₛ for both optimized matching and real-plan costs, and
their antitonicity on [1,∞). N counts both occurrence families, including empty
ones; separate minimizers are used at the two exponents. These finite library
derivations use unnormalized unit masses and keep the maximum ground norm fixed.
`FinitePCostContinuity` proves continuity on [1,∞) in the real exponent of the
powered and rooted matching and real-plan optima, for fixed families.
The finite-minimum proof includes empty and zero-distance inputs and permits
optimizer changes. Exponent zero remains outside the public continuity domain.
`FinitePCostJointContinuity` proves joint continuity of the same four optimized
values in the exponent and both coordinate families, with fixed finite label
types and the ordinary product/Pi topology. Continuous parameter families with
p≥1 therefore give continuous optimized costs, including through zero costs,
coordinate collisions and changes of minimizing matching.
`FinitePCostSimilarity` proves invariance under
common diagonal translation and homogeneity under nonnegative coordinate scaling,
including zero scaling on raw coordinate families. See
[real-exponent finite transport](math/finite-p-boundary-transport.md).

## Finite real-weight boundary transport

`FiniteWeightedBoundaryTransport` allows arbitrary nonnegative real marginal
masses and splitting between finite labels, retaining both boundary
residuals at the existing maximum ground norm. The full feasible matrix set is
compact, and powered and rooted optima are attained at each real p≥1. Constant
unit masses recover the existing transport API exactly. Symmetry, equivalent
relabelling and weighted diagonal-moment formulas for empty inputs are included.
`FiniteWeightedDiagram` is a finitely supported mass function on the strict
upper half-plane; its transport consumers inherit these results.
`FiniteWeightedCoalescing` forms such a diagram from finite indexed strict bars
by summing masses at equal coordinates. Feasible matrices aggregate along the
coordinate fibers and split back by explicit proportional kernels. These maps
preserve the full geometric powered boundary cost and carry optimizers in both
directions, including zero weights and repeated coordinates. The powered and
rooted value identities hold for every real exponent; rooted minimization uses
p≥1. Unit weights recover the existing
unit-occurrence transport and matching values.
`BoundaryTransportAtomic` identifies its native matrix optima with boundary
transport over all Borel plans between the associated atomic measures, as
described below. A weighted exponent limit remains outside this API. See
[finite real-weight boundary transport](math/finite-weighted-boundary-transport.md).

## Gaussian persistence images

`TDA.Persistence.GaussianKernel` proves normalization and L¹ translation estimates for
the product Gaussian at positive bandwidth σ. `TDA.Persistence.PersistenceImage`
integrates its weighted surface over a fixed finite family of measurable pairwise
disjoint pixels. The target `PiLp 1` carries the pixel vector ℓ¹ norm. A nonnegative
weight bounded by B, maximum-norm Lipschitz with constant A, and zero at persistence zero
uses birth–persistence coordinates `(b,d−b)`.

`norm_image_sub_le_matching` bounds the difference of image sums by
`(2A + 3B sqrt(2/π)/σ)` times every finite partial matching's total birth–death L∞ cost,
including diagonal charges for unmatched occurrences. Real pairs satisfy birth < death;
multiplicities and empty inputs are retained, and essential bars are excluded.
`norm_image_sub_le_finiteFirstOrderMatchingCost` applies it to an attained minimizer,
giving the same coefficient times the finite first-order matching cost. No measure
boundary-transport or RKHS identification is asserted.
The Gaussian and pixel-integral definitions are noncomputable analytic APIs.
See [the construction, analytic proof and source correspondence](math/persistence-images.md).

## Weighted Gaussian kernel embedding

`TDA.Persistence.GaussianGram` proves mathlib `Matrix.PosSemidef` over arbitrary index
types for Hadamard powers, the entrywise exponential, real inner-product kernels,
diagonal rescaling and the Gaussian Gram matrix `exp(-‖v i - v j‖² / (2σ²))` at every
real σ. The birth–death kernel `kernel σ` uses the Euclidean squared distance through
`WithLp 2 (ℝ × ℝ)`, not the library's maximum norm on `ℝ × ℝ`.

`TDA.Persistence.WeightedKernel` builds mathlib's RKHS `RKHS.OfKernel` of that kernel as
`Space σ`. It embeds an occurrence family as `Σ i, w (T (x i)) • featureAt σ (x i)` with
the persistence-image `Weight` in birth–persistence coordinates. `diagramEmbedding` is the
same embedding of a diagram's finite occurrences, keeping multiplicity and omitting
essential bars. The evaluation formula, `inner_embedding` (the linear kernel) and
`norm_embedding_sub_sq` are statements about the RKHS inner product and norm.
Linear and Gaussian diagram Gram matrices are positive semidefinite for any family of
diagrams. The RKHS norm is not the pixel ℓ¹ norm above; no identification or computable
kernel evaluation is supplied.

`TDA.Persistence.WeightedKernelInjectivity` factors the Gaussian kernel through exponential
characters and Dedekind's linear-independence lemma, proving strict positive definiteness
for injective point families through `posDef_kernel` and `posDef_kernel_family`. It gives
the finite-support `measureEmbedding` and its injectivity and distance-zero
characterization, together with the diagram `weightedMeasure` and the equality theorem
`diagramEmbedding_eq_measureEmbedding`. The diagram characterization
`diagramEmbedding_eq_iff`, its positive-diagram corollary and whole-diagram recovery
identify finite parts with multiplicity under σ ≠ 0 and pointwise positivity of the
finite-point weights. `eq_of_diagramEmbedding_eq` recovers the whole diagram only when
the essential parts are also assumed equal. The hypotheses are σ ≠ 0, not 0 < σ, and
pointwise positivity of the weight at the finite points.

`TDA.Persistence.WeightedKernelIsometry` constructs `KernelWeight.weightIsometry`,
a real linear isometry equivalence for any scalar PSD kernel and nowhere-zero real
weight. Its action on all functions is multiplication by the weight; its inverse
is pointwise division. `upperWeightIsometry` specializes KFH18 Proposition 7 to the
Gaussian on `UpperPoint` (birth < death), with positive weights and every real σ,
including zero. The arctan specialization requires C > 0, with no uniform positive
lower bound on the weight. `weightedUpperDiagramEmbedding` uses the weighted-kernel
RKHS on that domain; its finite-part inner products and pair norms agree with the
existing full-plane `diagramEmbedding`, even without weight positivity. Multiplicity
is retained and essential bars are omitted. No full-plane restriction isomorphism
or pixel-norm identification is asserted.

`TDA.Persistence.GaussianFeature` proves that unit vectors with inner product
`exp(-r² / (2s²))` are at distance at most `|r| / |s|`. It also builds the Gaussian RKHS
`GaussianSpace τ E` of any real inner product space with kernel functions
`gaussianFeature`. `TDA.Persistence.WeightedKernelStability` bounds
`‖featureAt σ p - featureAt σ q‖` by the Euclidean distance over `|σ|` and by `√2 / |σ|` times the maximum
norm. The embedding difference is bounded by `stabilityConstant σ A B = 2A + √2·B/|σ|`
times the total finite cost of every partial matching and times
`finiteFirstOrderMatchingCost`. For positive diagrams with finite bottleneck, it is
bounded by `stabilityConstant σ A B` times the occurrence count times the bottleneck
distance. `gaussianDiagramKernel` is the `(k,w)`-Gaussian kernel. Its feature map
`diagramGaussianFeature` and its kernel values are `1/|τ|`-Lipschitz in the embedding,
with matching-cost and count-times-bottleneck corollaries. No bandwidth hypothesis is
assumed. See
[the conventions, proof route and source mapping](math/weighted-kernel-embedding.md).

`TDA.Persistence.Enclosure.Exp` computes rational enclosures of the scalar exponential
that the kernel needs. For a rational `x ≤ 0` and a rational `δ > 0`, `expEnclosure x δ`
is a pair of rational numbers, computed by rational arithmetic, with
`lo ≤ Real.exp x ≤ hi` (`expEnclosure_mem`) and `hi - lo ≤ δ` (`expEnclosure_width`).
`expEnclosure?` returns it for such a request and `none` for a positive argument or a
nonpositive tolerance; `expEnclosure?_spec` states containment and width for every
returned interval. The argument is halved until it lies in `[-1, 0]`, a Taylor
polynomial is bounded by mathlib's `Real.exp_bound`, and the result is squared back with
outward rounding to a dyadic grid; `expHalvings`, `toleranceBits`, `expTerms`,
`expTaylor`, `roundDown`, `roundUp` and `expSquare` are the public steps of this
schedule. The width is absolute, not relative: the lower endpoint can be `0`. The cost
grows with the logarithm of `-x`, the digits of `1/δ` and the denominator of `x`, and is
documented, not proved. `TDA.Persistence.Enclosure.ExpExamples` holds the kernel-checked
fixtures. See [the algorithm, statements and limits](math/kernel-enclosure.md).

`TDA.Persistence.Enclosure.Gram` encloses the Gram sum and the squared RKHS distance of
two lists `x`, `y` of rational birth–death pairs, for a rational bandwidth `σ`, cap `c`
and tolerance `δ`. `capWeight c hc` is the weight `min c (max 0 persistence)` in
`Weight 1 c` for a rational `0 ≤ c`, `realPoints x` is the occurrence family indexed by
the positions of `x`, and `pointWeight` and `gaussExponent` are the executed rational
weight and exponent, identified with the library weight and with the exponent of
`kernel` by `capWeight_realPoint` and `kernel_realPoint`. `gramEnclosure σ c δ x y`
contains `linearKernel σ (capWeight c hc) (realPoints x) (realPoints y)`
(`gramEnclosure_mem`, for `0 ≤ c`) and has width at most `δ` (`gramEnclosure_width`, for
`0 ≤ c` and `0 < δ`). `sqDistEnclosure σ c δ x y` does the same for
`‖embedding σ w (realPoints x) - embedding σ w (realPoints y)‖ ^ 2`
(`sqDistEnclosure_mem`, `sqDistEnclosure_width`), through `norm_embedding_sub_sq`.
`gramEnclosure?` and `sqDistEnclosure?` return the intervals for `0 < σ`, `0 < c` and
`0 < δ` and `none` otherwise, with `gramEnclosure?_spec` and `sqDistEnclosure?_spec`.
`gramTerm` and `gramSum` are the public steps: each term is a product of two weights
times a scalar enclosure at tolerance `δ / max 1 (W x * W y)`, with `W = totalWeight c`,
and terms of zero weight compute no exponential. The width bounds hold for all lists,
including empty lists, zero total weight, repeated pairs and pairs with death at most
birth. `diagramEmbedding_eq_embedding_realPoints` transfers the statements to
`diagramEmbedding` of a diagram whose finite part is listed by `x`; essential bars play
no role, and a list containing a pair with death equal to birth is not the finite part
of a diagram. The widths are absolute, an enclosure decides no equality, and only the
capped weight is covered. The RKHS distance itself, pixel integrals and the `PiLp 1`
image norm are not enclosed. The cost, `m n` scalar enclosures for a Gram sum and at
most `m² + n² + m n` for a squared distance, is documented, not proved.
`TDA.Persistence.Enclosure.GramExamples` holds the kernel-checked fixtures and consumers
for `linearKernel`, `embedding` and `diagramEmbedding`. See
[Gram sums and the squared RKHS distance](math/kernel-enclosure.md#gram-sums-and-the-squared-rkhs-distance).

`TDA.Persistence.ArctanWeight` defines `PersistenceImage.arctanWeight C hC`, the weight
`arctan (C · max pers 0)` in `Weight C (π / 2)` for `0 ≤ C`. It equals KFH18's
`arctan (C · pers)` when birth ≤ death. `WeightedKernel.stabilityConstant_arctan` evaluates
the constant as `2C + √2·π/(2|σ|)`. The arctan corollaries give the embedding bounds against
the finite first-order matching cost and count-times-bottleneck, and the same two bounds
for `(k,w)`-Gaussian kernel values. See
[the weight, constant and boundaries](math/arctan-weight-rips-kernel.md).

`TDA.Persistence.ArctanPersistenceImage` evaluates the persistence-image constant at the
arctan weight as `PersistenceImage.stabilityConstant_arctan`, `2C + 3·√(π/2)/σ`. It gives the
arctan image bounds against the finite first-order matching cost and count-times-bottleneck,
`PersistenceImage.finiteDiagramImage_eq_sum` and the arctan Rips image consumer
`Rips.norm_finiteDiagramImage_sub_le_pairwiseDiscrepancy_arctan`. The image items keep
`0 < σ`. See [the constant and boundaries](math/cech-weighted-kernel-images.md).

## Distance matrices to finite Rips images

`PersistenceImage.finiteDiagramImage` applies the Gaussian image to a diagram's finite
occurrences, retaining multiplicity and omitting essential bars. For positive diagrams
with finite full bottleneck β, its pixel ℓ¹ error is at most C (N_D+N_E) β, where N_D,N_E
count finite occurrences and C is the existing PI coefficient.
`PersistenceImage.norm_finiteDiagramImage_sub_le_card_mul_bottleneck` uses positive
bandwidth, a bundled weight, and measurable, pairwise disjoint pixels.
`WeightedKernel.norm_diagramGaussianFeature_sub_le_finiteFirstOrderMatchingCost` uses
a bundled weight and positive diagrams to bound the second-level feature distance by
the finite first-order matching cost times `stabilityConstant σ A B / |τ|`.

`Rips.norm_finiteDiagramImage_sub_le_pairwiseDiscrepancy` specializes this to Rips
diagrams in every degree: error ≤ C (N_D+N_E) δ for maximum pairwise metric discrepancy δ.
It inherits the same finite ordered carrier and field assumptions as the Rips API, with
no new cardinality/genericity hypothesis. These noncomputable APIs give a count-dependent
certificate, with essential bars still present in the bottleneck comparison. See
[the definitions, bridge and exact scope](math/rips-persistence-images.md).

`TDA.Persistence.RipsWeightedKernel` proves `Rips.bottleneck_dgm_lt_top` and
`Rips.toReal_bottleneck_dgm_le_pairwiseDiscrepancy` for Rips diagrams. It bounds
the weighted-kernel embedding difference by `stabilityConstant σ A B (N_d+N_e) δ`, and
the second-level Gaussian feature difference and kernel-value change against an arbitrary
fixed diagram by the same quantity over `|τ|`. Arctan specializations carry the explicit
constant. No bandwidth sign hypothesis is assumed. See
[the composition](math/arctan-weight-rips-kernel.md).

`TDA.Persistence.CechWeightedKernel` and `TDA.Persistence.CechPersistenceImage` give the
same consumers for Čech diagrams of labelled configurations `p q : V → X` in one
pseudometric space. `Cech.bottleneck_dgm_lt_top` and
`Cech.toReal_bottleneck_dgm_le_displacement` bound the full bottleneck by the same-label
displacement δ. `Cech.norm_diagramGaussianFeature_sub_le_displacement` takes a bundled
weight and bounds the second-level Gaussian feature difference by
`stabilityConstant σ A B / |τ|` times `(N_p+N_q) δ`. The embedding, kernel-value and
finite-part image differences use their corresponding constants times `(N_p+N_q) δ`, with
arctan specializations for the embedding, kernel-value and image bounds. No label metric or
distance compatibility is assumed; only the image items carry `0 < σ`. See
[the Čech compositions](math/cech-weighted-kernel-images.md).

`TDA.Persistence.CechSupNormWeightedKernel` and
`TDA.Persistence.CechSupNormPersistenceImage` give the sup-norm consumers for any finite
ι and distance-compatible label metrics d, e. With the nonnegative weight bounds
`0 ≤ A`, `0 ≤ B` and a `PersistenceImage.Weight A B`, the embedding, feature, kernel-value
and image bounds use the corresponding constant times `(N_p+N_q)` times half the pairwise
discrepancy; the image items alone additionally require `0 < σ`, measurable pixels and
pairwise disjoint pixels. The line has the bottleneck form
`Cech.bottleneck_dgm_le_half_pairwiseDiscrepancy_real` only. See
[Sup-norm consumers](math/cech-weighted-kernel-images.md#sup-norm-consumers).

## Reeb component and graph formulas

### Rational finite layers on a common grid

`TDA.Reeb.Complexity.Grid n` stores a strictly increasing list of `n + 1` rational heights;
`Grid.real` casts those heights to `ℝ` as `CriticalValues n`. `Layers n` stores the finite number
of vertex labels at each level, the finite number of arc labels in each gap, and the left and
right endpoint maps. `Layers.data` represents each label block by `Fin` and preserves the
endpoint maps definitionally.

For `g : Grid n` and `L N : Layers n`, `IsoYes g L N` states that the two realizations over the
common grid are isomorphic in the real slice category. `isoYes_iff` identifies this with
`Nonempty (L.data ≅ N.data)`, and `isoYes_iff_bijective` characterizes it by a finite-data
map whose vertex and arc components are all bijections. For `ε : ℝ≥0`,
`ReebAt g L N ε` states that the associated component cosheaves admit an interleaving at that
specified radius;
`reebAt_iff` identifies this with a geometric interleaving of the realized graph objects at
the same `ε`. These are existence statements at the supplied radius and make no claim about
attainment of an infimum.

`TDA.Reeb.Complexity.Examples.oneLevel_isoYes_iff_eq` and
`oneLevel_reebAt_zero_iff_eq` check the zero, one and two vertex cases on the one-level grid
at height `0`, with no gap labels. The two-level fixtures identify the regular-gap component
sets with `Fin 2` and `Fin 1` in `parallel_gap_components` and `single_gap_components`, and show
in `parallel_not_iso_single` and `parallel_not_reebAt_single` that the parallel-arc diagram and
the single-arc diagram are neither isomorphic nor zero-radius interleaved. `parallelSwap_square`
and `parallelSwap_ne_id` exhibit the nonidentity involution of the parallel arcs.

### Subdivision of independently graded Reeb layers

Import `TDA.Reeb.Complexity.Subdivision`. For rational grids `g : Grid n` and `t : Grid m`,
`unionGrid g t` enumerates the sorted union with rational duplicates identified.
`unionGrid_range` specifies its exact range, `unionGrid_extends_left` and
`unionGrid_extends_right` give the two inclusions, and `unionGrid_length_le` bounds the
number of levels by `n + m + 2`. For any `h : Extends g t`, `Extends.real` gives the
inclusion of the real ranges.

`splitLayers g t h L` copies old vertex blocks, inserts one vertex per old arc at each
new interior level, and copies each arc occurrence across its refined gaps. The exterior
blocks are empty. `splitLayers_verts_le` and `splitLayers_arcs_le` bound each output block
by the original total vertex and arc count. `splitDataIso h L` compares the computed finite
data with `RGraph.refineData h.real L.data`, and `splitIso h L` compares the computed and
original realizations over the real line.

For any common extending grid `u`, `splitIsoYes_iff` identifies `IsoYes` on the two
subdivisions over `u` with slice isomorphism of the original realizations.
`splitReebAt_iff` identifies `ReebAt` on those subdivisions at a supplied radius with
existence of an interleaving of the original component cosheaves at that radius.

### Two-level flags for finite simple graphs

`TDA.Reeb.Complexity.Adj n` is a loopless symmetric Boolean adjacency table on `Fin n`.
`SameAdj a b` means that an equivalence of the two carriers preserves the Boolean adjacency
values. `edgePairs A` is the executable lexicographic list of positions `i < j` whose bit in
`A` is true. `mem_edgePairs` characterizes its entries, `edgePairs_nodup` proves they are
unique, and `edgePairs_length_le` bounds its length by `n * n`. `flagPairEquiv` decodes the
`2 * d` flag positions as `Fin d × Fin 2`, including the empty case `d = 0`.

`levels01` has rational heights `0` and `1`, with `levels01_q_zero` and `levels01_q_one`
stating the two values. For `d = (edgePairs A).length`, `flags A` puts `n` vertices and `d`
edge labels at the two levels and uses `2 * d` flags in the gap; `flags_verts_zero`,
`flags_verts_one` and `flags_arcs` state these counts. `flagIndex A k s` represents flag
`2 * k.val + s.val`; `flagIndex_val`, `flags_left_eq` and `flags_right_eq` state its value
and exact endpoints. `flagsHomOfEquiv` constructs the incidence map induced by a position
equivalence preserving adjacency, and `flagsHomOfEquiv_bijective` proves its components
bijective. `edgeIndexEquiv` transports the enumerated edge indices, while `sideEquiv` accounts
for a transported pair whose endpoint order reverses; `flagsHomOfEquiv_flagIndex` states the
resulting action on each encoded flag. `flags_iff` identifies isomorphism of the two-level
realizations with `SameAdj A.bit B.bit`.

The fixtures in `TDA.Reeb.Complexity.FlagsExamples` check the empty and singleton graphs, the
three-vertex edge reversal with exact sizes and both endpoint commutations, and the path versus
triangle. The path fixture names two distinct flags and checks that each has low endpoint `1`.
The fixture theorems are `emptyGraph_sizes`, `singletonGraph_sizes`,
`empty_not_iso_singleton`, `reversal_adj`, `reversal_sameAdj`, `reversal_sizes`,
`reversal_flag_swap`, `reversal_left_comm_zero`, `reversal_right_comm_zero`,
`reversal_left_comm_one`, `reversal_right_comm_one`, `path_edge_count`, `triangle_edge_count`,
`path_sizes`, `triangle_sizes`, `path_repeated_low_endpoint` and `path_not_iso_triangle`.

### Pendant-leaf graphs for common-grid Reeb data

Import `TDA.Reeb.Complexity.Leaves`. For `L : Layers n`, `Token L` is the sum of vertex labels
indexed by level and arc labels indexed by gap. `color` assigns colors `2*i` and `2*e+1`
to level `i` and gap `e`. `incident` joins each arc token to its two endpoint tokens.
`Node L` is the sum of those tokens as centers and `color L x + 2` leaves for each center
`x`. `plain` keeps the incidence edges and joins each leaf to its center.
`incident_symm`, `incident_loopless`, `plain_symm` and `plain_loopless` state symmetry and
irreflexivity. For `g : Grid n` and `L N : Layers n`, `plain_iff` identifies
`SameAdj (plain L) (plain N)` with `IsoYes g L N` on the common grid. The forward proof
recovers both endpoint maps from center adjacency and the colors determined by the
pendant leaves.

`tokens` lists vertices by level and position, then arcs by gap and position. `nodes` lists
centers in token order, then leaves by center and leaf position. `mem_tokens`, `tokens_nodup`,
`mem_nodes` and `nodes_nodup` give exhaustive, duplicate-free lists. `nodeEquiv` identifies
positions in `nodes` with `Node L`, using list lookup by `nodeEquiv_apply`. `plainEdges` lists
edges in upper-triangle order. `mem_plainEdges` equates membership of `(i, j)` with `i < j`
and the adjacency bit being true at `nodeEquiv L i` and `nodeEquiv L j`.
`plainEdges_nodup` proves edge pairs occur once. `nodes_length_le` bounds the node count
by `(2*n+3)` times the token count, including when the input has no tokens.

### Finite merge trees as set-valued functors

`TDA.Reeb.Complexity.Merge n` stores the number of labels `size i` at each of the `n + 1`
levels, a map `step e` from the labels at level `e` to those at level `e + 1`, and the equation
`size (Fin.last n) = 1`. `Merge.layers` is the corresponding `Layers n` with one arc for each
label below the last level, the identity as left endpoint map and `step` as right endpoint map.
`width X : Fin (n + 2) → ℕ` prepends the empty level (`width_zero`, `width_succ`), `hop X e` is
the empty map out of the empty level and `step` afterwards (`hop_succ`), and for `i ≤ j`
`advance X h` composes the hops from `i` to `j`: `advance_refl`, `advance_of_eq` (the cast along
an equality of indices), `advance_hop`, `advance_trans` and `advance_succ`.

For `g : Grid n`, the cut `b : Cut` is `Cut.strict` or `Cut.closed`; `Cut.Below b x t` states
`x < t`, respectively `x ≤ t` (`Cut.below_strict`, `Cut.below_closed`), and is monotone in `t`
(`Cut.Below.mono`). `stage g b t` counts the grid heights `x` with `Cut.Below b x t`
(`stage_val`, `stage_strict_val`, `stage_closed_val`); `stage_mono` states that it is monotone
in `t`. `tree g X b : ℝ ⥤ Type` has
the fibre `Fin (width X (stage g b t))` at `t` (`tree_obj`, definitionally) and
`(tree g X b).map (homOfLE h) x = advance X (stage_mono g b h) x` (`tree_map`); `tree_map_cast`
expresses the maps through given stage indices.

`setFlow` is `TDA.Stability.Flow.ofTranslation TDA.Stability.realTranslation Type`, the strong
flow of translation `t ↦ t + a` on `ℝ ⥤ Type`, and `SetInterleaving ε F G` is
`setFlow.Interleaving ε F G`; symmetry, composition, enlargement of `ε` and the identification
of `0`-interleavings with isomorphisms are those of `TDA.Stability.Flow.Interleaving`.
`SetInterleaving.toFun i t : F.obj t → G.obj (t + ε)` and `invFun` are the components of the two
maps. `toFun_naturality` and `invFun_naturality` are their naturality squares, and
`invFun_toFun` and `toFun_invFun` state that the composites at `t` are the maps of `F`, resp.
`G`, from `t` to `t + ε + ε` (`SetInterleaving.le_add_add`). `SetInterleaving.ofPointwise`
builds an interleaving from two families of maps of fibres satisfying these four equations, and
`ofPointwise_toFun`, `ofPointwise_invFun` recover the families. `TreeAt g X Y b ε` states that
`tree g X b` and `tree g Y b` admit an `ε`-interleaving.

The fixtures in `TDA.Reeb.Complexity.Examples` use the grids `heightGrid n` with heights
`0, …, n` (`heightGrid_q`), whose stage counts for `n = 0, 1` are `heightGrid0_stage_val` and
`heightGrid1_stage_val`. `point_width_at_zero` gives the widths `0` and `1` of a single point at its height
for the strict and the closed cut. For the two-level tree with sizes `0, 1`,
`bornLate_empty_at_half` and `bornLate_width_at_one` give the empty fibre at `1 / 2` for both
cuts and the widths `0` and `1` at the birth height. For sizes `2, 1`, `pair_width_at_one` gives
the widths `2` and `1` at the merge height, and `pair_map_half_threeHalves` shows that for both
cuts the map from `1 / 2` to `3 / 2` sends both labels to `0`. For the four-level tree
`swapMerge` with sizes `1, 2, 2, 1`, `swap_map_half_fiveHalves` evaluates a composite of two hops
into a fibre with two labels. `ofIso_refl_toFun` and `ofIso_refl_invFun` identify both
components of the zero-radius interleaving `ofIso (Iso.refl F)` with the transport of fibres
along `t = t + ↑(0 : ℝ≥0)`; `treeAt_zero_iff`, `treeAt_symm` and `treeAt_trans` apply the flow laws
to tree witnesses. `stayBornLate` is a radius-one interleaving of the trees with sizes `1, 1` and
`0, 1` built by `ofPointwise`; `stayBornLate_toFun`, `stayBornLate_invFun` and
`stay_bornLate_treeAt` record its components and the interleavings in both orders.

### Changing the cut of finite merge trees

For `g : Grid n`, `t : ℝ` and `ε : ℝ≥0`, `TDA.Reeb.Complexity.stage_window` gives `δ > 0` such
that for every `d` with `0 < d ≤ δ` and every `u ∈ {t, t + ε, t + ε + ε}`,
`stage g .closed u = stage g .strict (u + d)` and `stage g .strict u = stage g .closed (u - d)`.
`treeAt_cut_iff g X Y ε : TreeAt g X Y .strict ε ↔ TreeAt g X Y .closed ε` holds for every
radius `ε`, including `0`; both directions construct an interleaving at the same radius by
moving the times of the given one by such perturbations.

In `TDA.Reeb.Complexity.Examples`, on `heightGrid 1`, `window_at_levels` checks the perturbed
counts at the grid heights `0, 1` and at `2` on the terminal ray (`t = 0`, radius `1`),
`window_near_level` the counts at `1 - η` for every `0 < η < 1 / 2` at radius `0`, and
`window_terminal` the counts on the terminal ray `1 < t`. `stay_bornLate_cuts` applies
`treeAt_cut_iff` in both directions to a radius-one interleaving of the trees with sizes `1, 1`
and `0, 1` (which has an empty level), and `stay_pair_cuts` to the radius-one interleaving
`stayPair` of the trees with sizes `1, 1` and `2, 1`, in which the birth at the lower height `0`
and the merge at the upper height `1` are tied after the shift. On `heightGrid 0`,
`point_treeAt_zero_cuts` moves the zero-radius self-interleaving of a single point between
the two cuts.

### Four-level bucket diagrams

Import `TDA.Reeb.Complexity.Buckets`. In `TDA.Reeb.Complexity`, `Buckets` assigns each of its
`Fin atoms` positions to a position in `Fin groups`. `Fits A B` asserts that a bijection of the
atom positions and a function on the group positions commute with the two group assignments.
On the rational grid `levels0345` with heights 0, 3, 4, and 5, `early A` takes sizes
`[A.atoms, A.groups, A.groups, 1]` and `late B` takes sizes
`[B.atoms, B.atoms, B.groups, 1]`. The first early step and second late step are the respective
group assignments. The other nonterminal step is the identity, and the final step sends each group to the sole root.

For real times, `levels0345_stage_val` counts strictly passed heights.
`stage_levels0345_of_le_zero`, `stage_levels0345_atoms`, `stage_levels0345_three_four`,
`stage_levels0345_four_five`, and `stage_levels0345_of_five_lt` give the stages in order.
`emptyEquiv` and `rootEquiv` identify the strict fibres with `Fin 0` at times at most 0 and
`Fin 1` at times above 5. `earlyAtoms` and `earlyGroups` read the early strict fibres in
`(0, 3]` and `(3, 5]`. `lateAtoms` and `lateGroups` read the late strict fibres in
`(0, 4]` and `(4, 5]`. The maps within these four regions preserve coordinates by
`earlyAtoms_map`, `earlyGroups_map`, `lateAtoms_map`, and `lateGroups_map`, respectively.
The maps from atoms to groups are the group assignments by `earlyGroups_map_earlyAtoms`
and `lateGroups_map_lateAtoms`. `empty_map` gives empty elimination from times at most 0.
`root_map` gives the constant map to label 0 for any
structure map ending at a time above 5.

`fits_of_treeAt` derives `Fits A B` from `TreeAt levels0345 (early A) (late B) .strict 1`.
The `BucketsExamples` fixtures check the strict endpoint and identity-hop formulas,
apply the theorem to three obstructions, and apply it to a radius-one witness for empty
bucket data.

Import `TDA.Reeb.Complexity.BucketMaps` for the converse on `Filled` bucket data, where each
bucket has a positive atom count and every group position has an atom. At positive times,
`earlyEval` and `lateEval` send each atom to its label. The formulas `earlyEval_atoms`,
`earlyEval_groups`, `earlyEval_root`, `lateEval_atoms`, `lateEval_groups`, and `lateEval_root`
give the atom, group, and root labels in the respective time regions. The structure-map
equations are `earlyEval_map` and `lateEval_map`. For filled bucket data the evaluations are
surjective by `earlyEval_surjective` and `lateEval_surjective`.

Given two filled buckets and a bijection `p` and group function satisfying the square of
`Fits A B`, `ofFits` gives a radius-one interleaving of the strict trees of `early A` and
`late B` on `levels0345`. On positive-time atom evaluations, the components send the labels
of atoms to the labels of `p i` or `p.symm j` one unit later, by `ofFits_toFun` and
`ofFits_invFun`. For two filled buckets, `treeAt_of_fits` derives
`TreeAt levels0345 (early A) (late B) .strict 1` from `Fits A B` and `bucket_iff` gives
the equivalence. The `BucketMapsExamples` fixtures check fitting and nonfitting four-atom
assignments, empty sources at time 0, the group map at time 7/2, both roundtrips at times
3 and 4, and both shifts from groups to the root at time 5.

### Normal intervals on a critical grid

In `TDA.Reeb.Complexity.Cells`, `Cell n` codes the empty interval and open intervals
between distinct positions on a grid of `n + 1` levels. `cellEndpoint_zero`,
`cellEndpoint_level`, and `cellEndpoint_last` describe the negative-infinity sentinel,
the finite levels, and the positive-infinity sentinel of `cellEndpoint`.
`cellEndpoint_strictMono` orders these positions. The semantic map `view` is injective
(`view_injective`), its intervals are fixed by the envelope (`view_normal`), and every
envelope has a representative (`envelope_cell`). `cellLE_spec` identifies the Boolean
test `cellLE` with inclusion on any fixed semantic grid. `cells` enumerates bottom
followed by pairs in lexicographic order, with membership (`mem_cells`), uniqueness
(`cells_nodup`), and the bound `1 + (n + 3)^2` (`cells_length_le`).

For a rational `Grid` and `Radius`, `around` sorts the distinct original and shifted
levels. Its real range is their union (`around_range`). On an original grid of
`n + 1` levels, one and two applications at the same radius have at most `3 * (n + 1)`
and `5 * (n + 1)` levels (`around_count_le`, `around_around_count_le`).
`eps_doubleRadius` identifies the real cast via `eps` of the rational `doubleRadius`
with the sum of two copies of the cast radius.

`envelope_refine` absorbs the envelope on a grid containing the original levels.
`envelope_shift` absorbs the inner envelope before thickening at radius `ε` when the
inner grid contains every outer level shifted by `±ε`. `envelope_shift_twice` absorbs
the inner envelope before thickening at `ε + ε` under consecutive shifted-level
inclusions. On rational grids,
`roundCell` thickens a source code and scans the target levels using rational
comparisons. `roundCell_spec` identifies its view with the envelope of the thickened
source interval, including at radius zero.

### Common-grid wire for Reeb and merge problems

Import `TDA.Reeb.Complexity.Wire`. An `IsoCode` holds a raw list of heights and two
diagrams. The reader requires a nonempty strictly increasing common height list.
A `FractionCode` stores a negative flag, a numerator magnitude and a denominator. The reader accepts unreduced fractions with positive
denominators, rejects negative zero, and compares adjacent heights by signed cross products.
In each `DiagramCode`, false markers give the vertex count at each level and zero-based
endpoint pairs give the arcs in each gap. Repeated endpoint pairs specify separate arcs.
A `DecisionCode` prepends a nonnegative rational radius to the pair.

`readPair` returns the grid and the two validated layer diagrams. `readR` also returns
the radius. `readM` requires both diagrams to have a single last-level vertex and each
gap's left endpoints to list the lower vertices in order. The right endpoints give the
merge steps. The executable bit `validMerge` is `(readM x).isSome`
(`validMerge_eq_isSome`), and `readR_of_readM` recovers the underlying layers at the same
radius.

The sets `isoProblem`, `reebProblem` and `mergeProblem` require successful parsing and,
respectively, `IsoYes`, `ReebAt` at the specified radius and `TreeAt` at that radius with
the strict cut. Their membership lemmas are `mem_isoProblem_iff`, `mem_reebProblem_iff`
and `mem_mergeProblem_iff`. The writers `writePair` and `writeDecision` preserve the grid
and incidence order and encode rationals canonically. The lemmas `readPair_writePair`,
`readR_writeDecision` and `readM_writeDecision` recover the written pair or decision data.
For each successful decode, `readPair_counts`, `readR_counts` and `readM_counts` identify
the level, vertex and arc totals with the corresponding raw list lengths or sums of those
lengths.

The component APIs are `WireFraction.write`, `readGrid` and `readRadius`, with
`WireFraction.readGrid_write` and `readRadius_write`, and `WireDiagram.read`, `write` and
`asMerge`. `WireDiagram.read_write` and `read_counts` give the diagram round trip and exact
counts. `WireDiagram.layers_of_asMerge` recovers the layer diagram after successful merge
validation, and `WireDiagram.asMerge_layers` recovers a merge tree from its layer diagram.

### Geometric smoothing and distance formulas

For every finite real graph `A` and every radius `ε ≥ 0`,
`RGraph.bijective_cosheafFunctor_map_geometricSmoothingUnit_app_top` gives a bijection on the
component values over the whole real line induced by the geometric smoothing unit of `A`.

On the grid of distinct values among `a ± ε` and `d ± ε` for `a < d` and `ε ≥ 0`,
`Thickening.pairThickHomeomorph_realize_pairBotIncl` and
`Thickening.pairThickHomeomorph_realize_pairTopIncl` give the coordinate formulas for the
realized bottom and top strip inclusions. If the corresponding vertex strip homeomorphism
sends a point to `(y, t)`, then `pairThickHomeomorph` sends its image under the inclusion to
`(y, a, t)` or `(y, d, t)`, respectively, in `E × [a, d] × [-ε, ε]`.

For a constructible real space with height map `f`, an open interval `I`, and a point
`(x, t)` of the thickening with `f(x) + t ∈ I`,
`constructibleThickeningValueEquiv_apply_mk` sends the interval component represented by
`(x, t)` to the component of `x` over the thickened interval `I^ε`.
`constructibleThickeningQuotientValueEquiv_apply_mk` has the same target and starts with
the interval component represented by the Reeb class of `(x, t)`.

`IsConstructibleCosheaf.finite_obj` gives `Finite (F.obj I)` at any interval `I` for a
constructible cosheaf `F : OpenInterval ⥤ Type u`. The cosheaf condition uses covers indexed
in universe zero. For two universe-zero constructible cosheaves,
`RGraph.geometricInterleavingDistance_ofCosheafFunctor` equates the geometric
interleaving distance of their reconstructed graphs with the interleaving distance
of the underlying precosheaves.

For a simple graph with vertex heights `h` and a dart `d`,
`GraphPL.edgeActive_dartEdge_ioo_iff` characterizes activity of its unoriented edge over
`(a, b)` by `a < b`, `a < max (h d.fst) (h d.snd)`, and
`min (h d.fst) (h d.snd) < b`.

For a continuous height `f : C(X, ℝ)`, `heightPathOscillation f γ` is the maximum height minus
the minimum height along a path. `heightPathDistance f x x'` is the `ℝ≥0∞` infimum of these
oscillations. An absent path has distance `⊤` by the empty infimum. `HeightBandPath` and
`heightPathBandDistance` give the equivalent infimum over closed height bands containing a path
(`heightPathDistance_eq_heightPathBandDistance`); the strict-bound lemmas extract a path or
band below any strict radius. These definitions and lemmas require no global
path-connectedness assumption.

For continuous maps `φ : C(X, Y)` and `ψ : C(Y, X)`,
`functionalDistortionCorrespondence φ ψ` is the union of the graph of `φ` and the swapped graph
of `ψ`. `functionalDistortionConditions` imposes both `2r` path-distance inequalities on every
pair of points in this union, and `FunctionalDistortionWitness` also requires both pointwise
height errors to be at most `r`. The ENNReal inequalities imply the infinite-distance rule:
both distances may be infinite, while exactly one infinite distance violates the inequalities.
For a fixed pair of maps whose corresponding path distances are finite,
`functionalDistortionConditions_iff_abs_difference_of_finite` identifies these inequalities
with the bound `|d_f - d_g| ≤ 2r`. This is the fixed-map form corresponding to the source's
`½ sup |d_f − d_g|` formula ([BauerMW15-SoCG](math/references.md#BauerMW15-SoCG), Definitions 1
and 4).

`RGraph.dFD` is the `ℝ≥0∞` infimum of finite radii with a `FunctionalDistortionWitness` on
the two graph-object carriers and heights. For arbitrary topological spaces,
`FunctionalDistortionWitness.toHeightMapPair` turns a witness at `r` into a `HeightMapPair`
with the same maps at every radius `r'` with `r < r'`.
`RGraph.geometricInterleavingDistance_le_dFD` bounds the geometric interleaving distance by
`dFD`, and `RGraph.dFD_le_three_mul_geometricInterleavingDistance` bounds `dFD` by three
times that distance for every pair of `RGraphCat` objects. Together these hold in `ℝ≥0∞`,
including empty objects and pairs with no finite interleaving. The general theorem
`FunctionalDistortionWitness.ofHeightMapPair` turns a `HeightMapPair f g ρ` on arbitrary
topological spaces into a witness at `3ρ`, using the same maps. The path comparison uses closed
height bands and adds a band width of `6ρ`. The diagonal and isomorphism laws give distance
zero, including for two empty carriers; an empty and a nonempty carrier have distance `⊤`.
The translated single-edge fixture has distance exactly `|c|`, with separate upper and lower
bounds. The path fixtures include a peak path of oscillation `1` between equal-height endpoints
and its path-distance infimum. A disconnected pair has path distance `⊤`, while the comparison
point has distance `0`; the infinite-distance rule then excludes every finite-radius witness.

For any `X Y : RGraphCat`, an actual `i : GeometricInterleaving ε X Y` and `0 < σ` give
`RGraph.exists_heightMapPair_of_geometricInterleaving i σ hσ` with radius exactly `ε + σ`.
The single `HeightMapPair` contains both height bounds and both centred return paths; no
connectedness or nonemptiness assumption is needed. The proof uses the open-interval component
interleaving, finite-realization followers and height-preserving transport. The arbitrary-space
transport theorem is `followsWithin_comp_homeomorph_symm`. See the
[geometric-interleaving digest](math/reeb-geometric-interleaving.md) for the construction and
the factor-three comparison.

## Categorical Mapper and Reeb approximation

`categoricalMapperData` retains components of every nonempty cover intersection.
`categoricalMapperIsColimit` identifies its selected-simplex colimit over a test interval
with `categoricalMapperAssembly`, and `categoricalMapperCocone_map` characterizes the
inclusion-induced interval maps. Finite bounded interval families with finite pullback
component sets give a constructible cosheaf; `categoricalMapperReconstruction` applies the
existing finite real-graph reconstruction equivalence.

Finite images and pairs of component indices in the ordinary and multinerve Mapper statements
take a decidable equality on the index type as an instance argument:
`mapperOneSkeleton_adj_iff`, `mem_mapper_iff_supported_singleton_or_adjacent_pair`
(`[DecidableEq (ComponentIndex f U)]`), `GraphPL.mem_mapper_iff_incidenceMapper_image`
(`[DecidableEq (GraphPL.IncidenceComponentIndex G h U)]`),
`GraphPL.mem_incidenceMapper_iff_mapper_image_symm` and
`support_multiNerveMapperMap`, `multiNerveMapper_projection_multiNerveMapperMap`
(`[DecidableEq (ComponentIndex f V)]` for the target family `V`), and
`componentCover_interMember_subset_preimage` (`[DecidableEq I]` for the label type `I`).
`TDA.Mapper.ComponentIndexClientExamples` (imported by `TDA.Mapper.Examples`) is a downstream
regression fixture (#1286): the client holds a decidable equality on the component indices and
proves each of these statements by direct application.

For a selected refinement `R : Refinement U V`,
`refinementFaceMapWithDecidableEq` and `multiNerveMapWithDecidableEq` use the caller's
`[DecidableEq J]` for the image in the target index type. They apply the existing inclusion
`interMember_image_subset` directly; their representative, face-commutation
(`refinementFaceMapWithDecidableEq_faceMap`), support and represented-cell
(`multiNerveMapWithDecidableEq_mk`) formulas are available with that instance. Their
classical comparison uses the component map of the identity inclusion between the two image
intersections, at representatives and as an equality of maps after transport.

For a component cover, `interMemberPreimageMapWithDecidableEq` uses the caller's
`[DecidableEq I]` on target-family labels and has the same representative formula as the
classical map. Its injectivity (`interMemberPreimageMapWithDecidableEq_injective`) also holds
for the empty component-label finset. Clients can
call these caller-instance operations without installing a local `Classical.decEq` instance
or casting a path-component type through the classical image-intersection type.

For endpoints `a b : ι → ℝ` indexed by a finite label type `ι : Type`,
`coverResolution_le_iff` equates `coverResolution a b ≤ r` for `r : ℝ≥0` with the
width bounds `b i - a i ≤ (r : ℝ)` for every label `i`.

For a finite graph-PL input covered on its attained height range,
`geometricInterleavingDistance_mapperReeb_le_retained` bounds the geometric interleaving
distance from `graphPLMapperReconstruction` to the `GraphPL.graphPLReebGraph` by
`retainedCoverResolution`. Empty pullbacks may be removed through
`coverComponentsRetainedIso`; retained intervals contribute their full widths.
`clippedCoverResolution` separately defines the attained-range diameter maximum; it is not
the resolution used by this bound.
`tendsto_geometricInterleavingDistance_mapperReeb` and its `_retained` form permit varying
finite index types and prove convergence for vanishing full or retained resolutions.
`exists_graphPLMapperCover_resolution_le` retains the finite cover and resolution witness;
`exists_graphPLMapperReconstruction_error_le` gives its geometric estimate at every positive error;
for a vertex type `V : Type u` and an equivalence `e : V ≃ W` with `W : Type`,
`exists_graphPLMapperReconstruction_error_le_of_equiv` gives it for the graph `G.comap e.symm` with
heights `h ∘ e.symm`. Horizontal edges, repeated
heights and disconnected graphs are allowed. The construction is abstract theory, with
geometric reconstruction in universe zero; the ordinary Mapper simple graph and executable
algorithms have separate contracts. See [categorical Mapper approximation](math/mapper-reeb-approximation.md).

For a constructible ℝ-space `A : ConstructibleSpaceCat` in universe zero and any finite label
type, possibly empty, `finite_intervalComponents_constructibleSpace` discharges the finiteness
hypothesis, and `constructibleMapperReconstruction A a b` is the categorical reconstruction
(`constructibleMapperReconstruction_eq`, counit `constructibleMapperReconstructionIso`).
`geometricInterleavingDistance_constructibleMapperReeb_eq` identifies its geometric distance to
`quotientRGraphFunctor.obj A` with the interleaving distance from `coverComponents` to
`intervalComponents`, with no coverage assumption. Under coverage of the attained heights,
`geometricInterleavingDistance_constructibleMapperReeb_le_retained` and `_le` bound it by the
retained and full resolutions, `retainedCoverResolution_le_coverResolution` compares them, and
`tendsto_geometricInterleavingDistance_constructibleMapperReeb` and its `_retained` form give
convergence along any filter of finite covers with varying label types. No Hausdorff, graph-PL or
nonempty-input hypothesis is used. `constructibleMapperReconstruction_graphPLSpace` identifies
the graph-PL reconstruction definitionally, so the graph-PL results are specializations.
Positive-error cover existence for arbitrary constructible input is not provided. See
[constructible ℝ-spaces](math/mapper-reeb-approximation.md#constructible-ℝ-spaces).

## Vertex-height stability of graph-PL Reeb quotients

For a simple graph `G` and vertex heights `h g : V → ℝ` with `|h v - g v| ≤ ε` at every vertex,
`GraphPL.abs_plHeight_sub_le` bounds `|plHeight G h x - plHeight G g x|` by `ε` at every
realization point, for `V` in any universe and without finiteness. `GraphPL.edist_ofFun_plHeight`
identifies the `UniformFun` extended distance of the two piecewise-linear heights with that of the
vertex heights, and `GraphPL.edist_ofFun_plHeight_eq_edist` with the product extended distance
`edist h g` for `[Fintype V]`, which is `0` for empty `V`. `GraphPL.vertexHeightInterleaving` is
`perturbationInterleaving` for that bound, with representative-level maps given by inclusion of
inverse images. For `V : Type` and `[Finite V]`,
`GraphPL.geometricInterleavingDistance_graphPLReebGraph_le` bounds the geometric interleaving
distance of `graphPLReebGraph G h` and `graphPLReebGraph G g` by `ε`,
`GraphPL.geometricInterleavingDistance_graphPLReebGraph_le_edist_ofFun` by the `UniformFun`
distance of the vertex heights, and `GraphPL.geometricInterleavingDistance_graphPLReebGraph_le_edist`
by `edist h g` for `[Fintype V]`. For `V : Type u`, `e : V ≃ W` with `W : Type` and `[Finite W]`,
`GraphPL.graphPLReebGraph_le_of_equiv` and `GraphPL.graphPLReebGraph_le_edist_of_equiv` give the
bounds by `ε` and by the `UniformFun` distance of `h` and `g` for the graph `G.comap e.symm` with
heights `h ∘ e.symm` and `g ∘ e.symm`. Without an equivalence, for `V : Type u` and `[Finite V]`,
`GraphPL.isConstructibleHeight_plHeight` makes `plHeight G h` a constructible height;
`GraphPL.constructibleHeightDistance_plHeight_le` bounds `RGraph.constructibleHeightDistance` of
the two graph-PL heights by `ε` under the vertex budget `|h v - g v| ≤ ε` at every vertex, and
`GraphPL.constructibleHeightDistance_plHeight_le_edist` by the `UniformFun` distance of `h` and
`g` (fixtures `GraphPLConstructibleHeightExamples.pathUp`, `lowHeights`, `highHeights`,
`pathUp_le_one` and `pathUp_le_edist` on `ULift.{1} (Fin 3)`); for `V : Type`
the distance is that of `graphPLReebGraph G h` and `graphPLReebGraph G g`
(`GraphPL.constructibleHeightDistance_plHeight`, `GraphPL.reebGraphOfHeightPlHeightIso`). The heights may cross, merge or separate, and horizontal edges
may appear or disappear; the graph is fixed. The bound is not an equality: reversing the endpoint
heights of a single edge gives distance `0` with `edist h g = 1`. For finite nonempty `V`,
`GraphPL.sSup_range_plHeight` and `GraphPL.sInf_range_plHeight` identify the extremes of the
attained range with `Finset.univ.sup' _ h` and `Finset.univ.inf' _ h`, and
`GraphPL.ofReal_abs_sup'_sub_le_geometricInterleavingDistance_graphPLReebGraph`, its `inf'` form
and its `max` form bound the distance below by the displacement of the extremal vertex heights
(`RGraph.ofReal_abs_sInf_sub_le_hausdorffEDist` is the real-line step). The distance equals
`edist h g` when `edist h g` equals one extremal displacement
(`GraphPL.geometricInterleavingDistance_graphPLReebGraph_eq_edist_of_sup'`, `_of_inf'`); in
particular `GraphPL.geometricInterleavingDistance_graphPLReebGraph_add_const` gives
`ENNReal.ofReal |c|` for the translate `fun v => h v + c` on a finite nonempty vertex type.
The graph may be disconnected or contain cycles. For empty `V` the distance is `0`
(`GraphPL.geometricInterleavingDistance_graphPLReebGraph_of_isEmpty`). The translate is
exact already for interval components: `interleavingDistance_intervalComponents_add_const` gives
`‖c‖₊` for every continuous height on a nonempty space with range bounded below, and with
`GraphPL.plHeight_add_const` it rederives the graph-PL value. For finite graphs `G` on `V` and `G'` on `V'` in `Type`,
every `HeightMapPair (plHeight G h) (plHeight G' h') ε` bounds the geometric interleaving
distance of `graphPLReebGraph G h` and `graphPLReebGraph G' h'` by `ε`
(`GraphPL.geometricInterleavingDistance_graphPLReebGraph_le_of_heightMapPair`), through the
identification of that distance with the interval-component distance; no map of graph objects is
constructed, and `HeightMapPair.ofUniformBound` recovers the fixed-graph vertex budget. See
[height-controlled maps](math/reeb-graph-pl.md#height-controlled-maps-between-graph-pl-spaces).
For the merge tree
`GraphPL.mergeY` with heights `GraphPL.mergeHeights a M = (0, 0, a, M)` and
`0 < a < b ≤ 2a`, `b ≤ M`, `GraphPL.geometricInterleavingDistance_mergeY` gives the exact
distance `ENNReal.ofReal (b - a)`, which is `edist` of the heights (`GraphPL.edist_mergeHeights`),
while both extremal displacements are `0` (`GraphPL.max_ofReal_abs_sub_mergeHeights_eq_zero`).
The lower bound is the cardinality obstruction
`le_interleavingDistance_of_forall_exists_card_lt` (with `_symm`,
`Interleaving.card_range_map_le`, `Interleaving.card_le_of_injective` and
`Interleaving.isEmpty_of_card_lt_card_range`) applied to the component counts
`GraphPL.card_cellComponents_eq_card_activeEdges` and `GraphPL.card_cellComponents_eq_one`;
`interleavingDistance_eq_top_of_card_ne`, `RGraph.geometricInterleavingDistance_eq_top_of_card_ne`
and `GraphPL.geometricInterleavingDistance_graphPLReebGraph_eq_top_of_card_ne` give distance `⊤`
for different top counts, in particular for finite graphs with different numbers of connected
components. For `0 < a < b ≤ M`, `GraphPL.geometricInterleavingDistance_mergeY_eq_min` proves the exact
merge-tree distance `ENNReal.ofReal (min (b-a) (b/2))`. The continuous section `mergeSection`,
its height identity `plHeight_mergeSection`, and path theorem `exists_mergeSection_path` construct
the fold; the path at `c = M` runs along the horizontal edge `2 — 3` to vertex `2` at constant
height. `mergeFoldHeightMapPair` gives the `b/2` map-pair bound. The formula recovers `b-a` for
`b ≤ 2a`, and equals `b/2 < b-a` for `2a < b` (`GraphPL.geometricInterleavingDistance_mergeY_eq_half`
for `2a ≤ b`, and `GraphPL.geometricInterleavingDistance_mergeY_lt_vertex_budget` for the strict
inequality below the vertex budget when `2a < b`). Reflection proves the same exact value for the
split tree (`GraphPL.geometricInterleavingDistance_splitY_eq_min`). No converse to the map-pair
bound or formula for other tree shapes is claimed.
Common nonzero affine changes multiply graph-PL Reeb distances by the absolute slope
(`GraphPL.geometricInterleavingDistance_graphPLReebGraph_smul`, `_neg`, `_affine`), including
across different finite graphs. Exact values for other perturbations are not claimed. The vertex-height
bound does not extend to continuous functions that agree with the heights only at the vertices. See [graph-PL heights](math/reeb-graph-pl.md#vertex-height-perturbations-of-a-fixed-graph).

For categorical Mapper reconstructions of two vertex-height functions on one finite graph, with
finite bounded covers of the two attained ranges and resolutions `res`, `res'`,
`interleavingDistance_coverComponents_le_add` bounds the assembled precosheaves of any
continuous `f, g` at pointwise distance `ε` by `r + ε + r'` (and `_edist`, `_le_two_mul_add`).
`geometricInterleavingDistance_mapperReeb_le_add_edist` bounds the reconstructions by
`res + edist h g + res'` for `[Fintype V]`; `geometricInterleavingDistance_mapperReeb_le_add` is
the vertex-budget form, `_retained` forms use retained resolutions and
`geometricInterleavingDistance_mapperReeb_le_two_mul_add_edist` is the one-cover form.
`geometricInterleavingDistance_graphPLReebGraph_le_mapperReeb_add` and
`geometricInterleavingDistance_mapperReeb_le_graphPLReebGraph_add` compare the Mapper and Reeb
distances up to `res + res'`; `ofReal_abs_sup'_sub_le_geometricInterleavingDistance_mapperReeb_add`
and its `inf'` form give lower bounds for finite nonempty `V`.
`tendsto_geometricInterleavingDistance_mapperReeb_pair` (and `_retained`) prove convergence to
`d_geo(ℛ(h), ℛ(g))` along covers with vanishing resolutions, and
`exists_graphPLMapperReconstruction_pair_le` gives finite covers with distance at most
`edist h g + 2 r`. Every cover must cover the attained range of its own height; the empty cover
of a nonempty graph is at distance `⊤` from the Reeb quotient. The bounds are not sharp in
general, and reconstructions over different graphs are not compared. For a vertical translate
with the translated cover the distance is exact:
`geometricInterleavingDistance_graphPLMapperReconstruction_add_const` gives `ENNReal.ofReal |c|`
at every finite cover with a member of nonempty inverse image (`_of_covers` under coverage on a
nonempty vertex type), through `coverComponentsTranslateIso` and
`interleavingDistance_coverComponents_add_const`. Without such a member it fails: reconstructions
over empty covers are at distance `0`
(`geometricInterleavingDistance_graphPLMapperReconstruction_of_isEmpty`, from
`RGraph.geometricInterleavingDistance_eq_zero_of_isEmpty`), while the Reeb quotients of `h` and
`h + 1` are at distance `1`. See
[categorical Mapper approximation](math/mapper-reeb-approximation.md#two-inputs).

## Alexandrov sheaves of persistence modules

`TDA.Sheaf.Alexandrov` identifies covariant diagrams on a preorder with sheaves on its upper
Alexandrov topology. The core takes Mathlib's parameters: `X : TopCat.{v}` with
`[Preorder X] [Topology.IsUpperSet X]` (open sets are the upper sets) and a complete category
`C : Type u` with `[Category.{v} C] [HasLimits C]`. Write `L := Alexandrov.principals X`,
sending `p` to its principal open `↑p = {y | p ≤ y}`; `p ≤ q` gives `↑q ⊆ ↑p`.

- `principalSections X C : X.Sheaf C ⥤ (X ⥤ C)` is `TopCat.Sheaf.forget C X` followed by
  precomposition with `L`. `principalSections_obj_obj` gives `F(↑p)` at `p`, and
  `principalSections_obj_map` gives the restriction along `↑q ⊆ ↑p` for `p ≤ q`.
- `kanSheaf X C : (X ⥤ C) ⥤ X.Sheaf C` has underlying presheaf
  `L.pointwiseRightKanExtension M` (`kanSheaf_obj_presheaf`), a sheaf by Mathlib's
  `Alexandrov.isSheaf_principalsKanExtension`; on morphisms it is the
  `liftOfIsRightKanExtension` lift (`kanSheaf_map_hom`), acting componentwise on limits
  (`kanSheaf_map_hom_app_π`).
- `counitIso X C : kanSheaf X C ⋙ principalSections X C ≅ 𝟭 _` is the limit projection at
  `(p, 𝟙)` (`counitIso_hom_app_app`); `principalSections_kanSheaf_map_comp_counit` and
  `principalSections_kanSheaf_map` identify the transition of `Γ(A M)` with `M.map`, and
  `principalSections_kanSheaf_map_app` the action on morphisms.
- `unitIso X C : 𝟭 _ ≅ principalSections X C ⋙ kanSheaf X C` is, on an open `U`, the lift of
  the restrictions `F(U) ⟶ F(↑p)` for `↑p ⊆ U` (`unitIso_hom_app_hom_app`,
  `unitIso_hom_app_hom_app_π`); on `↑p` its inverse is the projection at `(p, 𝟙)`
  (`unitIso_inv_app_hom_app_principalOpen`). It is invertible for every sheaf, because the
  principal opens form a basis (`isBasis_principalOpen`).
- `equivalence X C : X.Sheaf C ≌ (X ⥤ C)` has these functors and isomorphisms
  (`equivalence_functor`, `equivalence_inverse`, `equivalence_unitIso`,
  `equivalence_counitIso`). `restrictionConeIsLimit` states that the restrictions to the
  principal opens inside any open form a limit cone, and `isPointwiseRightKanExtension` that
  every sheaf is the pointwise right Kan extension of its principal sections.

For an unbundled preorder `P : Type v`, `upperSpace P` is `TopCat.of (Topology.WithUpperSet P)`;
the topology of `P` itself is unchanged. `upperSetEquivalence P C : (P ⥤ C) ≌ (upperSpace P).Sheaf C`
composes `equivalence` with the order isomorphism `WithUpperSet.toUpperSetOrderIso`.
`upperSetSectionsIso M p` identifies the sections over `↑p` with `M.obj p`;
`upperSetSectionsIso_hom_naturality` identifies the restriction along `↑q ⊆ ↑p` with
`M.map (homOfLE h)` for `h : p ≤ q`, and `upperSetEquivalence_map_app_sectionsIso` the action
of a morphism `α` with `α.app p`. For `PModule.{0,0,0} K ℝ` over a field `K : Type`, take
`C = ModuleCat.{0} K`.

For `h : s ≤ t` on `ℝ`, the inclusion of the principal open at `t` into the
principal open at `s` is

```lean
_root_.Alexandrov.principalOpen_le (X := upperSpace ℝ)
  (x := WithUpperSet.toUpperSet (α := ℝ) s)
  (y := WithUpperSet.toUpperSet (α := ℝ) t) h
```

The attached sheaf's presheaf applies `map` to the opposite of `homOfLE` of this inclusion.

`TDA.Sheaf.AlexandrovExamples` checks the chain `0 ⟶ ℚ` on `Fin 2`, whose sections over the
whole space are zero and whose restriction to `↑1` is the noninvertible map into `ℚ`, a
morphism of chains that is invertible only over `↑1`, the empty open, the whole two-point
antichain `Unit ⊕ Unit` (not principal; `antichainIsProduct` gives a binary product for every
sheaf by `restrictionConeIsLimit`) and real-indexed modules over `ℚ` and `ZMod 2`.
See [Alexandrov sheaves](math/alexandrov-sheaves.md).

### Real Alexandrov shifts

`TDA.Sheaf.AlexandrovTranslation` translates sheaves on `X := upperSpace ℝ` with values in
`C : Type u` with `[Category.{v} C]`. For `ε : ℝ≥0`, `translate ε : X ⟶ X` is `x ↦ x - ε`,
`WithUpperSet.map` of the monotone `downTranslation ε`.
Its preimage of an open `U` is the translate `U + ε` (`coe_map_translate`, `mem_map_translate`),
and `↑t` pulls back to `↑(t + ε)` (`map_translate_principalOpen`).

- `sheafShift C ε := TopCat.Sheaf.pushforward C (translate ε)`, with
  `(S ε F)(U) = F(U + ε)` (`sheafShift_obj_presheaf_obj`, and
  `sheafShift_obj_presheaf_obj_principalOpen` on principal opens) and morphisms by
  `TopCat.Sheaf.pushforward_map` (`sheafShift_map_hom`).
- `sheafShiftLE C h : sheafShift C ε ⟶ sheafShift C δ` for `h : ε ≤ δ`,
  `sheafTransition C ε : 𝟭 _ ⟶ sheafShift C ε`, `sheafZeroIso C : sheafShift C 0 ≅ 𝟭 _`,
  `sheafCompIso C ε δ : sheafShift C δ ⋙ sheafShift C ε ≅ sheafShift C (ε + δ)` and
  `sheafCongrIso C h` for `h : ε = δ`. Every component is a restriction along an inclusion or
  equality of preimage opens (`map_translate_antitone`, `map_translate_le`,
  `map_translate_zero`, `map_translate_comp`); the coherence laws `sheafShiftLE_refl`,
  `sheafShiftLE_comp`, `sheafTransition_comp_shiftLE`, `sheafTransition_zero`,
  `sheafTransition_zero_eq`, `sheafTransition_add`, `sheafTransition_congr`,
  `sheafCongrIso_refl`, `sheafCompIso_zero_left`, `sheafCompIso_zero_right` and
  `sheafCompIso_assoc` mirror those of `RealShift`.
- For `[Category.{0} C]`, `realSections C : X.Sheaf C ⥤ (ℝ ⥤ C)` reads
  `principalSections` along `WithUpperSet.toUpperSetOrderIso`. With `[HasLimits C]`, it is
  `(upperSetEquivalence ℝ C).inverse` (`realSections_eq`) and is fully faithful
  (`realSectionsFullyFaithful`), with instances `realSections_full` and `realSections_faithful`.
- `shiftComparison R ε : sheafShift ε ⋙ realSections ≅ realSections ⋙ RealShift.shift ε` for
  `C = ModuleCat.{0} R`, `R : Type u` a ring, has components the restrictions along
  `↑t + ε = ↑(t + ε)`. `shiftComparison_shiftLE`, `shiftComparison_transition`,
  `shiftComparison_zeroIso` and `shiftComparison_compIso` identify the sheaf order map,
  transition, zero and addition isomorphisms with `RealShift.shiftLE`, `RealShift.transition`,
  `RealShift.zeroIso` and `RealShift.compIso`.
- `SheafInterleaving ε F G` has arrows `φ : F ⟶ S ε G`, `ψ : G ⟶ S ε F` and the equations
  `φ ≫ S ε ψ ≫ (sheafCompIso C ε ε).hom.app F = (sheafTransition C (ε + ε)).app F` and its
  mirror, the orientation of `RealInterleaving`. For `ModuleCat.{0} R`,
  `SheafInterleaving.equivRealInterleaving : SheafInterleaving ε F G ≃ RealInterleaving ε (Γ F) (Γ G)`
  applies `Γ` and the comparison; its inverse composes with the inverse comparison and lifts
  along `Γ` (`map_equivRealInterleaving_symm_φ`, `map_equivRealInterleaving_symm_ψ`).
  `SheafInterleaving.zeroEquivIso : SheafInterleaving 0 F G ≃ (F ≅ G)` has
  `hom = φ ≫ (sheafZeroIso _).hom.app G` (`zeroEquivIso_apply_hom`, `zeroEquivIso_apply_inv`).
- `sheafInterleavingDistance F G` is the extended infimum of the radii with a sheaf witness;
  for `ModuleCat.{0} R` over a ring, `sheafInterleavingDistance_eq` equates it with
  `realInterleavingDistance (Γ F) (Γ G)`, and
  `sheafInterleavingDistance_upperSet` with `realInterleavingDistance M N` on the sheaves
  attached to `M` and `N` (`nonempty_sheafInterleaving_upperSet_iff` for witnesses).
  `sheafInterleavingDistance_self`, `sheafInterleavingDistance_comm` and
  `sheafInterleavingDistance_triangle` give zero self-distance, symmetry and the triangle
  inequality on all `ModuleCat.{0} R`-valued sheaves on `upperSpace ℝ`.
  `SheafInterleaving.equivUpperSet M N` identifies witnesses of the attached sheaves with
  `RealInterleaving ε M N`, by `equivRealInterleaving` and the unit of `upperSetEquivalence ℝ`.

The restriction identities used by both translation modules are in
`TDA.Sheaf.PresheafRestriction`, for a presheaf `P : (Opens X)ᵒᵖ ⥤ C` on any `X : TopCat`: any
two restrictions between the same opens agree (`presheaf_map_eq`), likewise composites
(`presheaf_map_comp_map`, `presheaf_map_comp_map_eq`, `presheaf_map_comp_map_eq_comp`), and
`restrictIso P h` is the restriction along `h : U = V` as an isomorphism.
`TDA.Sheaf.AlexandrovTranslation.restrictIso` is this isomorphism on `upperSpace ℝ`.

`TDA.Sheaf.AlexandrovTranslationExamples` evaluates the shift on the empty open, the whole line
and the non-principal open ray `(t, ∞)` (`sheafShift_bot`, `sheafShift_top`,
`sheafShift_openRay`), and checks the upper rays `[0, ∞)` and `[r, ∞)` over a field for
`0 ≤ r`: a module witness exists if and only if `r ≤ ε` (`rays_nonempty_iff`, with the
obstruction `rays_isEmpty` at `t = 0` and the comparison witness `rayInterleaving`, whose
arrows are nonzero), likewise a sheaf witness (`raySheaves_nonempty_iff`,
`raySheafInterleaving_φ_ne_zero`), and the sheaf distance is `r` (`raySheaves_distance`).

### Coordinate Alexandrov shifts

`TDA.Sheaf.AlexandrovCoordinateTranslation` translates sheaves on `X := upperSpace (Fin n → ℝ)`
with values in `C : Type u` with `[Category.{v} C]`. The space has the upper Alexandrov topology
of the product order for every `n` including `n = 0`. For `ε : ℝ≥0`, `translate ε : X ⟶ X` is
`x ↦ x - ε · 1`, that is `(translate ε x)_i = x_i - ε`, given by `WithUpperSet.map` of
`downTranslation ε`. Its preimage of an open `U` is the image of `U` under
`CoordinateShift.translation ε` (`coe_map_translate`, `mem_map_translate`), and `↑a` pulls back to
`↑(CoordinateShift.translation ε a)` (`map_translate_principalOpen`); inclusions and equalities of
preimages are proved coordinatewise (`map_translate_antitone`, `map_translate_le`,
`map_translate_zero`, `map_translate_comp`). Diagrams on `Fin n → ℝ` use the coordinatewise preorder
category `TDA.Persistence.realCoordinatePreorderCategory`, selected by
`open scoped TDA.Persistence`; outside that scope `Category (Fin n → ℝ)` is Mathlib's product
category `CategoryTheory.pi`, and the maps of a `PModule` on `Fin n → ℝ` are written through
`TDA.Persistence.structureMap`.

- `sheafShift C ε := TopCat.Sheaf.pushforward C (translate ε)`, with
  `(S ε F)(U) = F(U + ε · 1)` (`sheafShift_obj_presheaf_obj`,
  `sheafShift_obj_presheaf_obj_principalOpen`) and morphisms by `TopCat.Sheaf.pushforward_map`
  (`sheafShift_map_hom`). `sheafShiftLE`, `sheafTransition`, `sheafZeroIso`, `sheafCompIso` and
  `sheafCongrIso` are restrictions along preimage opens and satisfy the coherence laws of
  `CoordinateShift` under the same names as in `TDA.Sheaf.AlexandrovTranslation`.
- For `[Category.{0} C]`, `coordinateSections C : X.Sheaf C ⥤ ((Fin n → ℝ) ⥤ C)` reads
  `principalSections` along `WithUpperSet.toUpperSetOrderIso`. With `[HasLimits C]`, it is
  `(upperSetEquivalence (Fin n → ℝ) C).inverse` (`coordinateSections_eq`) and is fully faithful
  (`coordinateSectionsFullyFaithful`).
- `shiftComparison R ε : sheafShift ε ⋙ coordinateSections ≅ coordinateSections ⋙
  CoordinateShift.shift ε` for `C = ModuleCat.{0} R` over a ring has components given by
  the restrictions along `↑a + ε · 1 = ↑(a + ε · 1)`; `shiftComparison_shiftLE`,
  `shiftComparison_transition`,
  `shiftComparison_zeroIso` and `shiftComparison_compIso` identify the sheaf order map,
  transition, zero and addition isomorphisms with `CoordinateShift.shiftLE`,
  `CoordinateShift.transition`, `CoordinateShift.zeroIso` and `CoordinateShift.compIso`.
- `SheafInterleaving ε F G` has the orientation of `CoordinateInterleaving`. For
  `ModuleCat.{0} R` over a ring,
  `SheafInterleaving.equivCoordinateInterleaving : SheafInterleaving ε F G ≃
  CoordinateInterleaving ε (Γ F) (Γ G)` applies `Γ` and the comparison
  (`equivCoordinateInterleaving_apply_φ_app`: at `a`, the arrow over `↑a` followed by the
  comparison restriction), and `SheafInterleaving.equivUpperSet M N` composes it with the unit of
  `upperSetEquivalence` to `CoordinateInterleaving ε M N` for the sheaves attached to `M` and
  `N` (`equivUpperSet_apply_φ_app`, `equivUpperSet_apply_ψ_app`).
  `SheafInterleaving.zeroEquivIso : SheafInterleaving 0 F G ≃ (F ≅ G)` has
  `hom = φ ≫ (sheafZeroIso _).hom.app G`.
- For `ModuleCat.{0} R` over a ring, `sheafInterleavingDistance_eq` equates
  `sheafInterleavingDistance F G` with `coordinateInterleavingDistance (Γ F) (Γ G)`, and
  `sheafInterleavingDistance_upperSet` equates the distance of the attached sheaves with
  `coordinateInterleavingDistance M N`; `_self`, `_comm` and `_triangle` are transported.

`TDA.Sheaf.AlexandrovCoordinateTranslationExamples` checks three dimensions. For `n = 0` the
space is one point and every translation is the identity (`translate_eq_id_zero`,
`zeroDimShiftIso`); a witness at any radius gives an isomorphism (`isoOfSheafInterleaving`,
`zeroDim_nonempty_iff`), so the sheaf distance and `coordinateInterleavingDistance` are `0`
exactly for isomorphic objects and `∞` otherwise (`zeroDim_distance_eq_zero_iff`,
`zeroDim_distance_eq_top_iff`, `zeroDim_coordinateDistance_eq_zero_iff`,
`zeroDim_coordinateDistance_eq_top_iff`). For `n = 1`, `linePushforward` is the pushforward
along the homeomorphism `lineHomeomorph : upperSpace (Fin 1 → ℝ) ≃ₜ upperSpace ℝ` of the order
isomorphism `Fin 1 → ℝ ≃o ℝ`; it carries the coordinate shift to the real shift
(`linePushforward_sheafShift`), and `lineWitness` pushes both arrows of a witness forward. The
square commutes (`line_square`): `interleavingEquiv (equivRealInterleaving (lineWitness i))` is
`equivCoordinateInterleaving i` transported along `lineSectionsIso`, the restrictions along
`↑a = lineMap⁻¹ ↑(a 0)`. So `lineWitness` is bijective (`lineEquiv`) and the distances agree
(`line_sheafDistance_eq`, `line_distance_eq`). For `n = 2`, the upper set
`mixedUpset s = {x | s < x₀ ∧ s ≤ x₁}` pulls back to `mixedUpset (s + ε)`
(`map_translate_mixedUpset`), and for `0 < ε ≤ c` the point `(ε, c)` leaves it under the shift
while its second coordinate stays at `c` (`mixedUpset_status_change`).

### Real Alexandrov and upper ray sheaves

`TDA.Sheaf.RaySheaf` compares the upper Alexandrov line with the ray topology. `raySpace` is
`TopCat.of (WithUpper ℝ)`, Mathlib's upper topology, whose basic opens are the rays
`ray t = (t, ∞)` (`isBasis_ray`); `isOpen_ofUpper_preimage_iff` identifies its open sets with
the ordinary open upper sets of `ℝ`. `rayId : upperSpace ℝ ⟶ raySpace` is the continuous
identity. The value category `C : Type u` has `[Category.{0} C]`. The functor `rayQ`,
its adjunction, limit description and counit also require `[HasLimits C]`.

- `rayQ C : (ℝ ⥤ C) ⥤ raySpace.Sheaf C` is `(upperSetEquivalence ℝ C).functor` followed by
  `TopCat.Sheaf.pushforward C rayId`; `rayB C : raySpace.Sheaf C ⥤ (ℝ ⥤ C)` is
  `B(F)(t) = F(ray t)` with the restrictions of `F` (`rayB_obj_obj`, `rayB_obj_map`).
- `rayProj M h : BQ(M)(t) ⟶ M(s)` for `h : t < s` is the Kan-extension projection at
  `↑s ⊆ (t, ∞)`. `rayConeIsLimit` and `rayLimitIso M t : BQ(M)(t) ≅ limit (rayDiagram M t)`
  identify `BQ(M)(t)` with `lim_{s > t} M(s)` (`rayLimitIso_hom_π`,
  `rayLimitIso_inv_rayProj`); `rayProj_comp_map`, `map_rayProj`, `map_app_rayProj` and
  `rayProj_ext` are the projection equations and extensionality, and `rayLift` builds maps into
  `BQ(M)(t)` from compatible families.
- `rayUnit C : 𝟭 ⟶ rayQ C ⋙ rayB C` has `η ≫ rayProj M h = M(t ≤ s)`
  (`rayUnit_app_app_rayProj`). `rayCounitIso C : rayB C ⋙ rayQ C ≅ 𝟭` compares `F(V)` with the
  limit of `F(ray p)` over the points `p` of `V`, by the sheaf condition for the ray cover
  (`iSup_ray`, with the empty cover of `⊥`, and `ray_inf`); on rays
  `rayCounitIso_inv_app_hom_app_rayProj`. `rayB_faithful` follows.
- `rayTranslation : SpaceTranslation raySpace` packages `rayTranslate ε : x ↦ x - ε`
  (`map_rayTranslate_ray`). Its `shift`, `transition` and `compIso` are `rayShift C ε`,
  `rayTransition` and `rayCompIso`; `rayTransition_add` is the translation law.
  `pushforward_map_sheafShift_map`, `pushforward_map_sheafTransition` and
  `pushforward_map_sheafCompIso` match them with `sheafShift`, `sheafTransition` and
  `sheafCompIso` of `TDA.Sheaf.AlexandrovTranslation` at the same radius
  (`translate_comp_rayId`). For `ModuleCat.{0} R`,
  `rayShiftComparison R ε : rayShift ε ⋙ rayB ≅ rayB ⋙ RealShift.shift ε` carries them to
  `RealShift.transition` and `RealShift.compIso` (`rayShiftComparison_transition`,
  `rayShiftComparison_compIso`).
- `RaySheafInterleaving ε F G` has the orientation of `RealInterleaving`, with `symm`, `refl`
  and `congr`; `raySheafInterleavingDistance` is the extended infimum of radii with a witness
  (`raySheafInterleavingDistance_congr`). An `ε`-witness bounds it by `ε`
  (`RaySheafInterleaving.distance_le`). For `ModuleCat.{0} R` over a ring,
  `RaySheafInterleaving.toRealInterleaving` (for `B`)
  and `RaySheafInterleaving.ofRealInterleaving` (for `Q`, through
  `SheafInterleaving.equivRealInterleaving` and `ofSheafInterleaving`) transport witnesses at
  the same radius.
- Over `ModuleCat.{0} R` for a ring `R`, the replacement witness
  `unitInterleaving M hε : RealInterleaving ε M (BQ M)` for `hε : 0 < ε` has forward arrow
  `M(t ≤ t + ε) ≫ η` (`unitInterleaving_φ_app`) and reverse arrow the projection to
  `M(t + ε)` (`unitInterleavingψ`); hence `realInterleavingDistance_rayB_rayQ`.
  `raySheafInterleavingDistance_rayQ` equates the ray-sheaf distance of `Q M, Q N` with
  `realInterleavingDistance M N`, and `realInterleavingDistance_rayB` the real distance of
  `B F, B G` with the ray-sheaf distance of `F, G`.
- For `ModuleCat.{0} R` over a ring, `isZero_rayQ_iff` gives `IsZero (Q M)` exactly when
  `M(s ≤ t) = 0` for all `s < t`. The same coefficients apply to `isZero_iff_isZero_rayB`,
  which reduces zero sheaves to their values on rays.

`TDA.Sheaf.RaySheafExamples` checks the empty open (`rayCover_bot_isEmpty`,
`rayQ_obj_bot_isZero`), the singleton module `pointModule` over a field, nonzero with
`Q (pointModule) = 0`, at distance zero from `BQ(pointModule)` with no radius-zero witness
(`pointModule_distance`, `pointModule_isEmpty_zero`), and the constant module `constModule`,
whose unit is an isomorphism (`isIso_rayUnit_constModule`, `constModule_zeroInterleaving`).

### Ray sheaves as a Serre localization

`TDA.Sheaf.RayLocalization` continues in the namespace `TDA.Sheaf.RaySheaf`, for
`C : Type u` with `[Category.{0} C]`. The adjunction, its consequences involving `rayQ`
and the limit and counit isomorphisms use `[HasLimits C]`.

- `rayAdjunction C : rayQ C ⊣ rayB C` is `Adjunction.mkOfUnitCounit` with unit `rayUnit C` and
  counit `(rayCounitIso C).hom` (`rayAdjunction_unit`, `rayAdjunction_counit`). A map
  `φ : Q M ⟶ F` corresponds to `rayUnit ≫ B φ` (`rayAdjunction_homEquiv_apply`) and
  `ψ : M ⟶ B F` to `Q ψ ≫ rayCounitIso.hom` (`rayAdjunction_homEquiv_symm_apply`).
- The ray adjunction, exactness, ephemeral class and Serre localization statements are the
  `StrictBasisLocalization` constructions at `rayStrictBasis`.
- `rayBFullyFaithful C : (rayB C).FullyFaithful`, with the instance `rayB_full`.
- `rayQ_isLocalization`: `(rayQ C).IsLocalization ((isomorphisms _).inverseImage (rayQ C))`,
  from Mathlib's `Adjunction.isLocalization`.
- `rayQ_preservesLimits : PreservesLimits (rayQ C)` and
  `rayQ_preservesColimits : PreservesColimits (rayQ C)`; hence `Q` preserves finite limits and
  finite colimits.
- With `[HasZeroMorphisms C]`, `rayEphemeral C : ObjectProperty (ℝ ⥤ C)` holds when
  `M.map (homOfLE h.le) = 0` for all `h : s < t`. With `[HasLimits C]`, `rayEphemeral_iff`:
  `rayEphemeral C M ↔ IsZero ((rayQ C).obj M)`, so `rayEphemeral_eq_kernel :
  rayEphemeral C = (rayQ C).kernel`; `isZero_rayB_iff : IsZero ((rayB C).obj F) ↔ IsZero F`.
- With `[Abelian C] [HasLimits C]`, `raySheafAbelian C : Abelian (raySpace.Sheaf C)` is
  `abelianOfAdjunction` for `rayAdjunction` and `rayCounitIso`. `rayEphemeral_isSerreClass` is the
  instance `(rayEphemeral C).IsSerreClass`. `rayEphemeral_isoModSerre :
  (rayEphemeral C).isoModSerre = (isomorphisms _).inverseImage (rayQ C)`, through Mathlib's
  `Abelian.isoModSerre_kernel_eq_inverseImage_isomorphisms`; `isIso_rayQ_map_iff f :
  IsIso ((rayQ C).map f) ↔ rayEphemeral C (kernel f) ∧ rayEphemeral C (cokernel f)`.
- `rayQ_isLocalization_isoModSerre` is the instance
  `(rayQ C).IsLocalization (rayEphemeral C).isoModSerre`.
  `rayLocalizationEquivalence C : (rayEphemeral C).isoModSerre.Localization ≌ raySpace.Sheaf C`
  is `Localization.uniq`, and `rayLocalizationEquivalenceCompIso C` identifies
  `(rayEphemeral C).isoModSerre.Q ⋙ (rayLocalizationEquivalence C).functor` with `rayQ C`.

`TDA.Sheaf.RayLocalizationExamples` works over a field `k`. `setModule S` is `k` on an
order-connected `S ⊆ ℝ` (`setFiber`, `setMap`, `setModule_map_eq_zero`, `setModule_map_apply`),
and `setInclusion` is the inclusion for `I ⊆ J` when every point of `J` above a point of `I` lies
in `I` (`setFiber_mono`, `mono_setInclusion`, `epi_setInclusion_app`). The endpoint
alteration `alteration : setModule (Ioo 0 1) ⟶ setModule (Ico 0 1)` is not an isomorphism
(`not_isIso_alteration`), its cokernel is ephemeral (`rayEphemeral_cokernel_alteration`) and
`Q` inverts it (`isIso_rayQ_map_alteration`). `not_isZero_rayQ_setModule_Ico`: `Q` of the
positive interval `[0, 1)` is nonzero. `rayEphemeral_pointModule`: the singleton module of
`TDA.Sheaf.RaySheafExamples` is ephemeral.

### Sheaves on a strict basis and orthant sheaves

`TDA.Sheaf.StrictBasis` states the comparison of persistence modules with sheaves once, for a
basis of opens indexed by points. `S : StrictBasis P X` (namespace `TDA.Sheaf`), for a
join-semilattice `P : Type v` (`[SemilatticeSup P]`) and `X : TopCat.{v}`, consists of a continuous
map `ι : upperSpace P ⟶ X` and opens `U p`, antitone in `p`. The relation
`S.ι (WithUpperSet.toUpperSet s) ∈ S.U t` defines `S.Strict t s` and gives `t ≤ s`
(`le_of_strict`). It is compatible with the order (`strict_of_strict_of_le`,
`strict_of_le_of_strict`) and interpolates (`exists_strict_strict`).
The field `S.U_le` gives `S.U p ≤ V` whenever `S.ι (WithUpperSet.toUpperSet p) ∈ V` for an
open `V`. Every point of `V` lies in some `U p` with `S.ι (WithUpperSet.toUpperSet p) ∈ V`,
and `U s ⊓ U t ≤ U (s ⊔ t)`. The value category is `C : Type u` with `[Category.{v} C]`.
The functor `Q` and the limit and counit isomorphisms use `[HasLimits C]`. The ray and
orthant bases have `v = 0`.

- `iSup_U` covers each open by the basic opens at its points (the empty open by the empty
  family), and `isBasis_U` makes them a basis; `principalOpen_le_map_U`.
- `S.B C : X.Sheaf C ⥤ (P ⥤ C)` is `F ↦ (t ↦ F(U t))` along `basisFunctor`
  (`B_obj_obj`, `B_obj_map`, `B_map_app`); `S.Q C : (P ⥤ C) ⥤ X.Sheaf C` is
  `(upperSetEquivalence P C).functor` followed by pushforward along `ι` (`Q_obj_presheaf_obj`,
  `Q_map_hom_app`).
- `S.proj M h : BQ(M)(t) ⟶ M(s)` for `h : S.Strict t s`, with `proj_comp_map`, `map_proj`,
  `map_app_proj` (each with `_assoc`) and `proj_ext`; `S.cone M t` (`cone_pt`, `cone_π_app`)
  over `S.diagram M t : {s // S.Strict t s} ⥤ C` (`diagram_obj`) is a limit (`coneIsLimit`),
  and `S.limitIso M t : BQ(M)(t) ≅ limit (S.diagram M t)` has `limitIso_hom_π` and
  `limitIso_inv_proj`. `S.lift` lifts compatible families (`lift_proj`).
- `S.unit C : 𝟭 ⟶ S.Q C ⋙ S.B C` lifts the maps `M(t ≤ s)` (`unit_app_app_proj`).
- `S.counitIso C : S.B C ⋙ S.Q C ≅ 𝟭 (X.Sheaf C)`, by the sheaf condition for the basic cover
  (`counitIso_inv_app_hom_app_proj`, `counitIso_hom_app_hom_app_map`); `B_faithful`.
- Reassociated forms: `proj_comp_map_assoc`, `map_proj_assoc`, `map_app_proj_assoc`,
  `limitIso_hom_π_assoc`, `limitIso_inv_proj_assoc`, `lift_proj_assoc`,
  `unit_app_app_proj_assoc`, `counitIso_inv_app_hom_app_proj_assoc`,
  `counitIso_hom_app_hom_app_map_assoc`.

`TDA.Sheaf.SpaceTranslation` does the same for shifts. `τ : SpaceTranslation X` is a family of
continuous maps `T ε : X ⟶ X`, `ε : ℝ≥0`, with `T ε⁻¹(V) ≤ V` and
`T δ⁻¹(T ε⁻¹(V)) = T (ε + δ)⁻¹(V)`, for `X : TopCat.{w}` and `C : Type u` with
`[Category.{v} C]`. At radius zero, `map_comp` gives an idempotent preimage operation.
The normalization `(Opens.map (τ.T 0)).obj V = V` for every open `V` is additional. It holds
for the real and coordinate Alexandrov shifts and for `rayTranslation` and `orthantTranslation`.
Without it, a radius-zero witness can relate nonisomorphic sheaves.

`τ.shift C ε` is pushforward along `T ε`, `τ.transition C ε` restricts along `T ε⁻¹(V) ≤ V`, and
`τ.compIso C ε δ : τ.shift C δ ⋙ τ.shift C ε ≅ τ.shift C (ε + δ)` (`shift_obj_presheaf_obj`,
`shift_map_hom_app`, `transition_app_hom_app`, `compIso_hom_app_hom_app`, `compIso_hom_naturality`,
`transition_naturality`, `transition_add`, and `compIso_hom_naturality_assoc`,
`transition_naturality_assoc`). `τ.Interleaving ε F G` has the orientation of
`CoordinateInterleaving` (`Interleaving.ext`, `Interleaving.ext_iff`, `Interleaving.symm`,
`Interleaving.refl`, `Interleaving.congr`); `τ.interleavingDistance` is the extended infimum of
radii. The bound `interleavingDistance_le`, the self-distance law `interleavingDistance_self`
and isomorphism invariance `interleavingDistance_congr` apply to any `SpaceTranslation`.
For sheaves of modules over a ring,
`AlexandrovTranslation.SheafInterleaving.zeroEquivIso` and
`AlexandrovCoordinateTranslation.SheafInterleaving.zeroEquivIso` identify radius-zero witnesses
with sheaf isomorphisms for the normalized real and coordinate Alexandrov shifts, using the
corresponding `sheafZeroIso`.

`TDA.Sheaf.OrthantSheaf` (namespace `TDA.Sheaf.OrthantSheaf`) applies both to `Fin n → ℝ`, for every
`n : ℕ`. Diagrams on `Fin n → ℝ` use the coordinatewise preorder category
`TDA.Persistence.realCoordinatePreorderCategory`, selected by `open scoped TDA.Persistence`; outside
that scope `Category (Fin n → ℝ)` is Mathlib's product category `CategoryTheory.pi`, and the maps of
a `PModule` on `Fin n → ℝ` are written through `TDA.Persistence.structureMap`.

- `WithOrthant n` is the type synonym of `Fin n → ℝ` (`WithOrthant.toOrthant`,
  `WithOrthant.ofOrthant`, `toOrthant_ofOrthant`, `ofOrthant_toOrthant`) with the instance
  `orthantTopology`: a set is open when it is `IsOrthantOpen`, an upper set in which every point
  `s` has `s - δ · 1` inside for some `δ > 0` (`isOpen_iff`, `isUpperSet_opens`).
  `orthantSpace n := TopCat.of (WithOrthant n)`. `isOpen_ofOrthant_preimage_iff`: the open sets
  are exactly the upper sets of `Fin n → ℝ` that are open for the product topology.
- `orthant x = {s | ∀ i, x i < s i}` (`mem_orthant`, `orthant_antitone`). The common finite diagonal
  step `exists_diagonal_step` gives `δ > 0` with `x i < s i - δ` for all `i` when `x i < s i` for
  all `i`; `exists_orthant_mem` covers a point `x` of an open by the orthant at `x - δ · 1`;
  `orthant_le`; `orthant_inf : orthant x ⊓ orthant y = orthant (x ⊔ y)` (the coordinatewise
  maximum); `isBasis_orthant`; `eq_generateFrom : orthantTopology n = generateFrom …`: the topology
  is generated by the orthants, and `rw [eq_generateFrom]` rewrites the topology of `WithOrthant n`.
- `orthantId : upperSpace (Fin n → ℝ) ⟶ orthantSpace n` (`orthantId_apply`) and
  `orthantBasis n : StrictBasis (Fin n → ℝ) (orthantSpace n)` (`orthantBasis_ι`,
  `orthantBasis_U`); `strict_orthantBasis_iff : (orthantBasis n).Strict x y ↔ ∀ i, x i < y i`,
  and `strict_translation` for `t` and `t + ε · 1` with `ε > 0`. The functors are
  `(orthantBasis n).B C` and `(orthantBasis n).Q C`, with the projections, limit comparison,
  unit and counit of `TDA.Sheaf.StrictBasis`.
- `orthantTranslate ε : x ↦ x - ε · 1` (`orthantTranslate_apply`) and
  `orthantTranslation n : SpaceTranslation (orthantSpace n)` (`orthantTranslation_T`);
  `map_orthantTranslate_orthant`: `orthant t` pulls back to `orthant (t + ε · 1)`.
  `translate_comp_orthantId`, `pushforward_map_sheafShift_map`,
  `pushforward_map_sheafTransition` and `pushforward_map_sheafCompIso` match the coordinate
  Alexandrov shift at the same radius, and `orthantOfSheafInterleaving` pushes its witnesses
  forward.
- For `ModuleCat.{0} R`, `orthantShiftComparison R ε : (orthantTranslation n).shift _ ε ⋙ B ≅
  B ⋙ CoordinateShift.shift ε` (`orthantShiftComparison_hom_app_app`,
  `orthantShiftComparison_hom_naturality`, `orthantShiftComparison_transition`,
  `orthantShiftComparison_compIso`, `orthantB_map_doubleShift`, and
  `orthantShiftComparison_hom_naturality_assoc`, `orthantShiftComparison_transition_assoc`,
  `orthantShiftComparison_compIso_assoc`). Witnesses at the same radius:
  `orthantToCoordinateInterleaving` for `B` and `orthantOfCoordinateInterleaving` for `Q`.
- For `ModuleCat.{0} R` over a ring and `hε : 0 < ε`,
  `orthantUnitInterleaving M hε : CoordinateInterleaving ε M (B (Q M))` has
  forward arrow `CoordinateShift.transition ε M` followed by the shifted unit
  (`orthantUnitInterleaving_φ`) and reverse arrow `orthantUnitInterleavingψ`, the projection
  to `M(t + ε · 1)` (`orthantUnitInterleavingψ_app`, `orthantUnitInterleaving_ψ`).
  `coordinateInterleavingDistance_orthantB_orthantQ`: `M` and `B (Q M)` are at distance zero.
  `coordinateInterleavingDistance_orthantB_le`, `interleavingDistance_orthantQ_le`,
  `interleavingDistance_orthantQ : (orthantTranslation n).interleavingDistance (Q M) (Q N) =
  coordinateInterleavingDistance M N` and `coordinateInterleavingDistance_orthantB :
  coordinateInterleavingDistance (B F) (B G) = (orthantTranslation n).interleavingDistance F G`.

### Convolution by a closed coordinate box

In `TDA.Sheaf.ClosedBoxConvolution`, let `V = Fin n → ℝ` and `r : ℝ≥0`.
The displacement belongs to `box n r = [-r,r]^n` exactly when its negative-diagonal
gauge is at most `r` (`mem_box_iff_gauge_le`). Thus the band contains `(x,y)` precisely
when `y-x` belongs to the box (`mem_band_iff_sub_mem_box`). The isomorphism `shear`
sends `(x,y)` to `(y-x,x)` in the cylinder `box n r × V`. The endpoint identities
`shear_input` and `shear_output` identify the two projections with input and addition.
The shear commutes with inclusion of nested cubes (`incl_shear`).

For a field `k`, `convolution n k r` applies the external tensor with the closed-box
scalar kernel and takes derived direct image with proper support along addition.
Addition on its support cylinder is proper (`isProperMap_output`).
`convolutionIsoCylinder` expresses the convolution by pullback along the input and
derived pushforward along the output. The shear gives `bandIsoConvolution`, a natural
isomorphism from `NormedBand.T k V r` to this convolution on bounded-below complexes.

In `TDA.Sheaf.ClosedBoxRadius`, `convolutionRestr` applies the scalar kernel restriction
for nested boxes, and `convolutionZeroIso` identifies the zero-box convolution with the
identity using its equal input and output legs. The equalities `bandIsoConvolution_restr`,
`bandIsoConvolution_unit` and `bandIsoConvolution_aug` identify the band restriction, diagonal
unit and augmentation with these closed-box maps. The radius maps satisfy the identity and
composition laws (`convolutionRestr_refl`, `convolutionRestr_trans`) and commute with augmentation
(`convolutionRestr_aug`). Transport of the band compositor gives `convolutionComp`, with comparison
square `bandIsoConvolution_comp`.

For a correspondence with input `p` and output `q`,
`BandConvolution.corrRestr_postcompose_app` commutes restriction past postcomposition of `q`.
`BandConvolution.corrRestrAlong_comp_eq` identifies restrictions along two equal composites
when the endpoint maps are presented by equalities.

### Lower-corner evaluation on closed boxes

In `TDA.Sheaf.ClosedBoxCorners`, `corner n r` selects the point `lower n r y = y - r • 1`
in the box over `y`. Its two projections are `corner_p` and `corner_q`. Restriction along
this section defines `cornerEvaluation` on all bounded-below inputs. At radius zero the
section and evaluation are isomorphisms (`isIso_corner_zero`, `isIso_cornerEvaluation_zero`).

For successive radii `r,s`, `cornerChain_forgetMiddle` identifies the endpoint of the two
lower corners with the corner at `r + s`. The intermediate point is uniquely determined
by the two distance bounds (`middle_eq_lower`). On each complex,
`iteratedCornerEvaluation_eq` expresses evaluating twice as the band compositor followed
by evaluation along the endpoint of this chain. In dimension two these maps specialize
to the lower-corner maps of a strict plane birth.

### Lower-corner evaluation on Euclidean inverse images

For continuous maps `f, g : X ⟶ Y` with `g x ⤳ f x` at every point,
`pushforwardSpecializes` restricts sections and `pullbackSpecializes` gives the
corresponding map of inverse images. Both preserve reflexive and transitive
specializations. `pullbackSpecializesPlus` gives the bounded-below derived map.
`pullbackSpecializes_comp` and `pullbackSpecializesPlus_comp` identify these maps after
composition with another inverse image. The restriction maps satisfy
`pushforwardSpecializes_refl`, `pushforwardSpecializes_trans`,
`pullbackSpecializes_refl`, `pullbackSpecializes_trans`,
`pullbackSpecializesPlus_refl` and `pullbackSpecializesPlus_trans`.
`conjugate_leftAdjointUniq` identifies the mate of the canonical isomorphism between
left adjoints.

In a correspondence with fixed output, `specializeInput` specializes its input leg.
`isIso_restrict_section` applies to a deformation from projection to the graph of a section
to the identity. The deformation fixes outputs, the input moves by specialization,
and the parameter projection has invertible derived unit. Under these hypotheses restriction
to the section is invertible. If all inputs specialize to the lower graph,
`restrict_section_factors` computes restriction to another section through the lower graph.
`isIso_restrictAlong` transports invertibility across identified legs.
`corrPullbackInputIso` composes an inverse image with the input leg.
`corrRestr_pullbackInput_app` and `corrRestrAlong_pullbackInput_app` give its compatibility
with restriction. `corrRestrAlong_comp` composes restrictions along identified legs, and
`corrRestrAlong_congr` identifies restrictions along equal maps.

Over a field, the closed box contracts to its lower corner along the coordinatewise affine
segment. `ClosedBoxConvolution.isIso_lower_restriction` gives an invertible restriction for
the correspondence with orthant input. `specializes_toOrthant` states the coordinatewise
specialization relation; `upperInput` and `specializes_lower` give it for the band input
and lower graph. `isIso_cornerEvaluation_inverseImage` gives the component on the Euclidean
inverse image of any ordinary orthant sheaf.
`isIso_cornerEvaluation_of_mem_essImage` transports it to each object isomorphic to the
degree-zero Euclidean inverse image of an orthant quotient.

### Morphisms and shifts of Euclidean inverse images

`TDA.Sheaf.exists_pullback_section_representative` represents each section of an
inverse image locally by a section near the image point. For an ordinary orthant sheaf of
modules over a ring, `EuclideanOrthantImage.fullyFaithfulPullback` recovers a sheaf map from
its Euclidean inverse image. `fullyFaithfulInverseImage` gives the same result in the
bounded-below derived category for degree-zero inverse images. The proof uses
`germAtGeneralization` to transport germs of a pullback section to a fixed target stalk;
`isLocallyConstant_germAtGeneralization` states its local constancy on continuous families
whose images specialize from that point. On coordinate order intervals,
`germ_eq_zero_of_le` propagates vanishing, and `exists_lower_mem` supplies a strictly lower
point inside a Euclidean open set.

Over a field, `bandSourceShiftIso` identifies the band of radius `r` on a Euclidean inverse
image with the inverse image of the orthant source shift at `r`. `bandSourceShiftIso_aug`
states that this identification carries the orthant source transition to the band
augmentation. `bandSourceShiftIso_zero` specializes it at radius zero to the diagonal
unit isomorphism `T0Iso`.

### Euclidean images of orthant sheaves

For a ring `k`, `EuclideanOrthantImage.toOrthant` is the identity from Euclidean coordinate
space to the orthant topology. The functor `inverseImage` takes ordinary sheaf inverse image
and places the result in degree zero. The functor `ofModule` first applies the orthant quotient.
The bounds in `isGE_isLE_of_mem_essImage` therefore hold for each object in its essential image.

The `closedSupport` is the closure of the locus where a cohomology sheaf has a nonzero stalk.
An object has a proper image presentation when it is isomorphic to the image of a coordinate
module and addition on its closed support times the positive orthant is proper.
For a given module `M` and derived object `X`, `Presentation n k M X` has two fields.
The field `iso` is an isomorphism `(ofModule n k).obj M ≅ X`. The field `proper` gives
properness of addition on `closedSupport n k X ×ˢ Set.Ici 0`. The equivalence
`hasProperImagePresentation_iff_nonempty` forgets the choice of presentation and module.
By `hasProperImagePresentation_iff`, the support condition is equivalent to compactness of every
coordinatewise lower clipping.

For example, with `open CategoryTheory DerivedCategory` and `open TDA.Sheaf.EuclideanOrthantImage`,
the following constructs a rational presentation in the plane from its two fields.

```lean
section
attribute [local instance] HasDerivedCategory.standard
open scoped TDA.Persistence

example (M : TDA.Persistence.PModule.{0,0,0} ℚ (Fin 2 → ℝ))
    (X : Plus ((TopCat.of (Fin 2 → ℝ)).Sheaf (ModuleCat.{0} ℚ)))
    (e : (ofModule 2 ℚ).obj M ≅ X)
    (h : IsProperMap (TDA.Sheaf.OrthantClipping.addOn (closedSupport 2 ℚ X) (Set.Ici 0))) :
    Presentation 2 ℚ M X :=
  ⟨e, h⟩
end
```

For the plane line module and zero, `EuclideanOrthantImageExamples.closedSupports_lineModule_zero`
gives two empty closed supports. The map `imageWitness_lineModule_zero` gives a Euclidean band
witness at every radius. The raw modules admit no radius-zero coordinate witness
(`no_zero_coordinateWitness_lineModule`).

### Band and coordinate interleaving distances on proper image presentations

For a ring `k`, `nonempty_sourceInterleaving_iff` identifies a fixed-radius source translation
on orthant sheaves, as an existence condition, with a coordinate interleaving of their sections
over strict orthants. Fix a finite radius `r : ℝ≥0` and a field of coefficients. Given
`a : EuclideanOrthantImage.Presentation n k M X` and `b : Presentation n k N Y`,
`witness_iff_localized` identifies existence of a band witness for `X`, `Y` with existence of a
coordinate interleaving for `B (Q M)`, `B (Q N)`, where `Q` is the orthant quotient and `B` is its
fully faithful right adjoint. `coordinate_iff_witness_of_unitIso` compares the raw
representatives at that radius when both localization units are invertible. For arbitrary
representatives with proper image presentations,
`iInf_witness_eq_coordinateInterleavingDistance` identifies the extended infimum of band radii
with the raw coordinate interleaving distance.

### Proper addition on a coordinate orthant

`TDA.Sheaf.OrthantClipping` uses the usual product topology on `Fin n → ℝ`.
For closed `A`, `isProperMap_addOn_iff` characterizes properness of addition on
`A ×ˢ Ici 0` by compactness of every clipping `A ∩ Iic b`.
`fst_image_addOn_fibre` identifies this clipping with the first projection of the fibre over `b`.
For `A = Ici a`, the clipping is `Icc a b` and `isProperMap_addOn_Ici` gives properness.
For `0 < n`, the diagonal ray over `a` gives `not_isCompact_addOn_Iic_fibre` and
`not_isProperMap_addOn_Iic` for addition on `Ici a ×ˢ Iic 0`.

### Inverse translation on orthant sheaves

`TDA.Sheaf.OrthantInverseTranslation` extends the namespace `TDA.Sheaf.OrthantSheaf`.
For the negative diagonal, `diagonal_gaugeBody_eq_Icc` identifies the intersection of
the two translated cones with the unit cube. Its gauge is the sup norm (`gauge_diagonal_cube`).

The forward map of `inverseTranslationIso r` adds the radius in every coordinate.
Its preimage of the open orthant at `x` is the orthant at `x − r • 1`
(`map_inverseTranslation_orthant`). Pushforward along this map is `sourceShift C r`.
The inverse point map is `orthantTranslate r`, whose pushforward evaluates at `x + r • 1`.
`inverseTranslationAdjunction` takes a source-shift arrow to a target-shift arrow.
`inverseTranslationAdjunction_homEquiv_app` gives its component on any open.
It sends the restriction `sourceTransition` to the target transition
(`homEquiv_sourceTransition`). At zero this is restriction along equality of opens
(`sourceTransition_zero_app`). For `r ≤ s`, precomposition with `sourceRadiusMap`
corresponds to postcomposition with `targetRadiusMap` (`homEquiv_radiusMap`).

`homEquiv_sourceComposite` computes the adjoint of a composite, and
`sourceComposite_eq_iff` tests it against the double-radius transition.
`sourceInterleavingEquiv` applies the test in both directions to identify
`SourceInterleaving r F G` with an orthant interleaving at `r`.
`iInf_sourceInterleaving_orthantQ` gives the coordinate distance as the infimum of
the source-witness radii between the two orthant images.

### Principal births and box restrictions on the plane

In `TDA.Sheaf.OrthantBirthFixture`, let `k` be a field and `a b : Fin 2 → ℝ`.
The principal coordinate modules born at `a` and `b` admit an interleaving at
`r : ℝ≥0` precisely when `‖a - b‖ ≤ r` (`coordinateWitness_iff`). For the
diagonal births zero and one the threshold is one (`zero_one_coordinateWitness_iff`).

`birthImageIsoOpenBirth` identifies the Euclidean inverse image of the orthant sheaf
of a principal module with the constant scalar sheaf on its strict orthant extended by zero.
`nonzero_stalk_locus` gives the strict orthant and `closedSupport_openBirth` gives its
closure. `birthHomEquiv` identifies maps out of the image with sections over the strict open.
The map `inclusionMap` restricts the constant generator and composes by `inclusionMap_comp`.
A nonzero map between open extensions exists exactly when `b ≤ a` (`exists_nonzero_hom_iff`).

`TDA.Sheaf.OrthantBoxBand` evaluates the derived sup-norm band at its lower-corner section.
`corner_zero` identifies the radius-zero corner with the diagonal. The intermediate point of a
chain with the extreme source is unique (`middle_eq_lower`). Its projection to the sum band
is the sum-radius corner (`cornerChain_forgetMiddle`). The equality
`iteratedCornerEvaluation_eq` compares the two restrictions through `NormedBand.TComp`.

`TDA.Sheaf.OrthantBoxArrows` identifies ordinary inverse image along the lower-corner
translation with the positively shifted birth (`cornerPullbackIso`). At the coordinate
bound, `boxGeneratorPair` gives arrows between each convolved birth and the other birth
by evaluating at the corner and applying the constant-generator map.

In `TDA.Sheaf.OrthantBoxFibre`, `omitted` is the closed complement of the birth open in
a box fibre. It contains a point exactly when it contains the lower corner. For a nonempty
complement, `isIso_derivedUnit_omitted` identifies derived sections of a constant complex on
the complement with its coefficients. The proof projects the complement onto a compact interval
with nonempty compact convex vertical slices.

In `TDA.Sheaf.OrthantBoxRelative`, the scalar inclusion `intoScalar` sends the birth generator
to one (`intoScalar_generator`). It is monic (`intoScalar_mono`) and invertible on interior
stalks (`isIso_stalk_intoScalar`).
If the box meets the omitted part, its derived sections with coefficients in the open extension
vanish (`isZero_box_sections_of_omitted`). On a box contained in the birth open, `fullBoxScalar`
identifies the inverse image with constant coefficients, and `boxCornerRestriction_generator`
computes the restriction of a constant section. Restriction to `boxCornerPoint` is invertible
in both cases (`isIso_boxCornerRestriction`). Proper base change identifies the resulting
lower-corner comparison on the plane as an isomorphism (`isIso_cornerEvaluation`).
The isomorphism `boxBirthIso` identifies the convolved birth with the birth at `a + r·1`.
Its forward arrow is `boxGenerator` at that birth (`boxBirthIso_hom`).
In these coordinates, `boxBirthIso_inv_generator` identifies each generator arrow with
the degree-zero inclusion of open extensions. The radius map for `r ≤ s` is the inclusion from
the birth at `a + s·1` to the birth at `a + r·1` (`boxBirthIso_inv_restr`).
For fixed radius, the band transform sends the inclusion from the birth at `b` to the
birth at `a ≤ b` to the inclusion between their translates (`boxBirthIso_hom_inclusion`).
A nonzero arrow from the convolved birth to the birth at `b` exists exactly when
`b ≤ a + r·1` (`exists_nonzero_boxHom_iff`). Both arrows of a witness must be nonzero,
so `norm_sub_le_of_boxWitness` gives `‖a-b‖ ≤ r`. For the births at zero and one,
`one_le_of_zero_one_boxWitness` gives `1 ≤ r`. Evaluating along two successive lower corners
gives the birth at `a + (r+s)·1` (`iteratedCornerBirthIso`). Its forward map is the band
compositor followed by the single-corner isomorphism (`iteratedCornerBirthIso_hom`).
Applying the second band to the first birth isomorphism and then identifying the shifted
birth gives this same map after reassociating the shifts (`boxBirthIso_comp`).
For two graphs, `corrCompToChain_graph_singleComparison` relates their derived composition
on a sheaf in degree zero to the ordinary inverse-image compositor. The comparison
`pairedSingleComparison` is natural in the sheaf and invertible for two exact functors.
After inclusion into the plane scalar sheaf, a box generator into any allowed target agrees
with the box generator into the original birth (`boxGenerator_intoScalar`).
The zero-band and lower-corner identifications give the invertible endomorphism `thetaInv`.
In shifted birth coordinates the augmentation is inclusion followed by this inverse correction
(`aug_boxBirth`). Each box generator intertwines the band transform of the inverse source
correction with the inverse target correction (`boxGenerator_correction`).
For the two coordinate inequalities, `exists_boxWitness_corrected` constructs a band witness
whose forward arrow is the box generator and whose return arrow is the reverse generator
followed by `thetaInv` at the original birth. Thus a witness between derived strict plane births
exists exactly when their sup-norm distance is at most the radius (`nonempty_boxWitness_iff`).
At radius one this includes the births at `(0, 0)` and `(1, 1)`.
At zero, inverse corner evaluation followed by the band diagonal is the inclusion
of the shifted orthant (`boxBirthIso_inv_zero`). Thus `thetaInv` is the identity
(`thetaInv_eq_id`). Both composites of `boxGeneratorPair` are the augmentations
at twice the radius (`boxGeneratorPair_witness_equations`).
For a nonnegative radius bounding the sup-norm distance of two births,
`boxGeneratorWitness` gives a witness between their derived strict plane births.
`boxGeneratorWitness_maps` identifies its forward and return arrows with the canonical
box generator pair.

### Strict-basis and orthant sheaves as a localization

`TDA.Sheaf.StrictBasisLocalization` continues `TDA.Sheaf.StrictBasis` for
`S : StrictBasis P X` (`P : Type v` with `[SemilatticeSup P]`, `X : TopCat.{v}`) and
`C : Type u` with `[Category.{v} C]`. The adjunction and localization at the maps
inverted by `S.Q C` use `[HasLimits C]`.

- `S.adjunction C : S.Q C ⊣ S.B C` with unit `S.unit C` and counit `(S.counitIso C).hom`
  (`adjunction_unit`, `adjunction_counit`, `adjunction_homEquiv_apply`,
  `adjunction_homEquiv_symm_apply`); `S.BFullyFaithful C` with the instance `B_full`;
  `Q_isLocalization`; `Q_preservesLimits` and `Q_preservesColimits`.
- With `[HasZeroMorphisms C]`, `S.ephemeral C : ObjectProperty (P ⥤ C)` holds when
  `M.map (homOfLE (le_of_strict h)) = 0` for all `h : S.Strict s t`. With `[HasLimits C]`,
  `ephemeral_iff : S.ephemeral C M ↔ IsZero ((S.Q C).obj M)`, `ephemeral_eq_kernel`
  and `isZero_B_iff` give the zero-object comparisons.
- With `[Abelian C] [HasLimits C]`, `S.sheafAbelian C : Abelian (X.Sheaf C)` by
  `abelianOfAdjunction`. The Serre results are `ephemeral_isSerreClass`, `ephemeral_isoModSerre :
  (S.ephemeral C).isoModSerre = (isomorphisms _).inverseImage (S.Q C)`, `isIso_Q_map_iff`,
  `Q_isLocalization_isoModSerre`, `S.localizationEquivalence C :
  (S.ephemeral C).isoModSerre.Localization ≌ X.Sheaf C` and `localizationEquivalenceCompIso`.
- For `hS : ∀ t, S.Strict t t`, `isIso_unit_app_app_of_strict_refl` and
  `Q_isEquivalence_of_strict_refl : (S.Q C).IsEquivalence` use `[HasLimits C]`.
  The law `ephemeral_iff_isZero_of_strict_refl : S.ephemeral C M ↔ IsZero M` uses
  `[HasZeroMorphisms C]`.
- Comparison: `sheafPushforwardEquivalence C h : X.Sheaf C ≌ Y.Sheaf C` for `h : X ≅ Y` in
  `TopCat` (`sheafPushforwardEquivalence_functor`, `sheafPushforwardEquivalence_inverse`:
  pushforward along `h.hom` and `h.inv`), for `C : Type u` with `[Category.{v} C]`.
  `e : S.Iso S'` consists of `e.orderIso : P ≃o P'` and `e.homeo : X ≅ X'` with
  `e.homeo.hom ∘ S.ι = S'.ι ∘ e.orderIso` and `(Opens.map e.homeo.hom).obj (S'.U (e.orderIso p))
  = S.U p`. Then `Iso.strict_iff`, `e.BIso C : S.B C ≅ (sheafPushforwardEquivalence C e.homeo).functor ⋙
  S'.B C ⋙ (whiskeringLeft P P' C).obj e.orderIso.monotone.functor` (`Iso.BIso_hom_app_app`),
  `e.QIso C : S.Q C ⋙ (sheafPushforwardEquivalence C e.homeo).functor ≅
  (whiskeringLeft P' P C).obj e.orderIso.symm.monotone.functor ⋙ S'.Q C` (by uniqueness of left
  adjoints of `S.B C`, with `[HasLimits C]`) and `Iso.ephemeral_iff`.

`TDA.Sheaf.OrthantLocalization` applies this to `orthantBasis n`. Diagrams on `Fin n → ℝ` use
the coordinatewise preorder category, selected by `open scoped TDA.Persistence`.
The value category has `[Category.{0} C]`. The kernel criterion uses
`[HasLimits C] [HasZeroMorphisms C]`. The equivalence for `n = 0` and
`orthantOneRayQIso` use `[HasLimits C]`.

- With `[HasZeroMorphisms C]`, `ephemeral_orthantBasis_iff` says that
  `(orthantBasis n).ephemeral C M` holds when `M.map (homOfLE fun i => (h i).le) = 0` for all
  `h : ∀ i, x i < y i`. With `[HasLimits C]`, `isZero_orthantQ_iff` identifies this condition
  with `IsZero (((orthantBasis n).Q C).obj M)`.
- `RaySheaf.rayStrictBasis : StrictBasis ℝ raySpace` is the ray basis, with
  `rayStrictBasis_strict_iff` (`<`) and, by definition, `rayStrictBasis_B`, `rayStrictBasis_Q`,
  `rayStrictBasis_proj`, `rayStrictBasis_unit` and `rayStrictBasis_ephemeral` (equal to
  `rayB`, `rayQ`, `rayProj`, `rayUnit` and `rayEphemeral`).
- `n = 1`: `orthantOneRayHomeo : WithOrthant 1 ≃ₜ WithUpper ℝ` (`x ↦ x 0`),
  `orthantOneRayIso : orthantSpace 1 ≅ raySpace` (`orthantOneRayIso_hom_apply`) and
  `orthantOneRayBasisIso : (orthantBasis 1).Iso rayStrictBasis` along
  `OrderIso.funUnique (Fin 1) ℝ`. `orthantOneRayBIso C : (orthantBasis 1).B C ≅
  TopCat.Sheaf.pushforward C orthantOneRayIso.hom ⋙ rayB C ⋙ (whiskeringLeft _ ℝ C).obj
  (OrderIso.funUnique (Fin 1) ℝ).monotone.functor` (`orthantOneRayBIso_hom_app_app`);
  `orthantOneRayQIso C : (orthantBasis 1).Q C ⋙ TopCat.Sheaf.pushforward C orthantOneRayIso.hom ≅
  (whiskeringLeft ℝ _ C).obj (OrderIso.funUnique (Fin 1) ℝ).symm.monotone.functor ⋙ rayQ C`;
  `orthantOne_ephemeral_iff : (orthantBasis 1).ephemeral C
  ((OrderIso.funUnique (Fin 1) ℝ).monotone.functor ⋙ M) ↔ rayEphemeral C M`.
- `n = 0`: `strict_orthantBasis_zero` (every pair is all-strict, as `Fin 0` is empty),
  `orthantQ_zero_isEquivalence : ((orthantBasis 0).Q C).IsEquivalence` and, with
  `[HasZeroMorphisms C]`, `ephemeral_orthantBasis_zero_iff : (orthantBasis 0).ephemeral C M ↔
  IsZero M`. For `0 < n`,
  `not_strict_orthantBasis_self`.

`TDA.Sheaf.OrthantLocalizationExamples` works over a field `k` on `Fin 2 → ℝ`. `lineModule` is
`k` on the horizontal line `{x | x 1 = 0}`, the singleton module read through `secondCoord`
(`pointModule_map_ne_zero`): its maps along the line are nonzero (`lineModule_map_ne_zero`,
`not_isZero_lineModule`), its all-strict maps vanish (`lineModule_map_strict`), it is ephemeral
(`ephemeral_lineModule`) and `Q` kills it (`isZero_orthantQ_lineModule`). `halfPlaneModule`,
`k` on `{x | 0 ≤ x 1}`, is not killed (`not_isZero_orthantQ_halfPlaneModule`).

## Finite alternating diagrams

An orientation `o : Fin n → Bool` of the path with vertices `Fin (n + 1)` points arrow `a` from
`a.castSucc` to `a.succ` when `o a = true` and backwards otherwise (`src`, `tgt`, `Arrow`). A
diagram is a functor `Diagram k o := Paths (Vertex o) ⥤ ModuleCat.{u} k` from the free
category, i.e. one linear map per arrow; `ofArrows`, `homMk` and `isoMk` build objects,
morphisms and isomorphisms from generators (`gen`), and `arr M i j` is the map along an arrow
or zero. Intervals are `FiniteInterval (n + 1)` read as segments `[birth, death - 1]`;
`interval o J` has the field on the segment, and `intervalSum o xs` (`barcodeDiagram o B` for a
multiset) is the iterated biproduct.

- `TDA.Sheaf.AlternatingDiagram`: subdiagrams `sub` and the internal direct sum
  `isoBiprodOfIsCompl` of stable complementary subspaces; `intervalIso`, a diagram with
  compatible spanning vectors nonzero exactly on `J` is `interval o J`; dimension vectors
  `finrank_intervalSum_obj` and arrow ranks `finrank_range_intervalSum_map` count the intervals
  containing one vertex, respectively both ends of the arrow.
- `TDA.Sheaf.KernelQuotientRank` gives the basis-free formula in
  `AlternatingDiagram.KernelQuotient`. For linear maps δ from P to Q, e from P to S and β
  from R to S over a field, with P and R finite-dimensional, `induced` sends x in ker δ to
  the class of e(x) modulo range β. Its rank plus the ranks of δ and β equals the rank of
  `block`, which sends (x,y) to (δ(x), e(x) + β(y)) (`rank_add`, `rank_le`, `rank_eq`).
  Over F₂, `matrixOf` takes source and target coordinate equivalences. `execRank` reindexes
  both axes to use `F2Matrix.rank` (`execRank_eq`, `execRank_matrixOf`, `matrix_rank_add`).
- `TDA.Sheaf.AlternatingRank` presents any oriented path by `AlternatingDiagram.PathData o`
  with dimensions `dim` and F₂ matrices `mat` acting on columns (`model`, `model_map_gen`).
  `finiteDimensional_model` supplies the instance for `barcode`. The inclusion of the
  restricted path takes each generating arrow to its original generator (`inclusion_step`).
  For `A : PathData o` and `h : i ≤ j`, `A.rank i j h` computes the limit-to-colimit rank
  on the closed interval `[i,j]` (`rank_correct`). For a `FiniteInterval` J, `A.rankAt J t ht`
  uses any live vertex t in `[J.birth, J.death - 1]` (`rankAt_ok`).
  In the restricted path diagram, `D` encodes target minus mapped source and the columns of
  `B` identify each source with its image in the vertex sum. The kernel cone and quotient
  cocone are universal (`isLimit`, `isColimit`). Projecting to a vertex and including back
  by `E` induces their canonical comparison (`induced_eq`), independent of the vertex
  (`comparison_eq`). `rankThrough` subtracts the ranks of `D` and `B` from the rank of
  `[[D,0],[E,B]]` (`diagonal_le`, `rankThrough_correct`, `rankThrough_eq`). This exhaustive
  procedure is for small inputs. The block calculation enumerates all vectors on the vertex
  coordinates together with one copy of the source coordinates per internal arrow.
- `TDA.Sheaf.AlternatingRecovery` gives the rank of the canonical comparison from limit
  to colimit on a closed subpath of any pointwise finite-dimensional F₂ diagram.
  In `AlternatingDiagram.Recovery`, `crossRank_biproduct` and `crossRank_biprod` give
  additivity. A cone surjecting and a cocone injecting at the chosen vertex give full
  rank there (`crossRank_of_split`). An interval contributes one exactly when it contains
  the subpath (`crossRank_interval`), so `crossRank_eq_countP` counts covering occurrences.
  For small matrix diagrams `A`, `rho A J` computes this rank on the live span of `J`
  through its first vertex (`rho_eq_crossRank`, `rho_ok`). The upper triangle of
  `rankTable A` stores all these ranks, with zeros below the diagonal (`rankTable_apply`).
  For endpoints `b < d`, `delta` computes
  `r(b,d-1) - r(b-1,d-1) - r(b,d) + r(b-1,d)` in ℤ, where `r(i,j)` uses closed indices
  and vanishes outside the triangle. The result equals the interval multiplicity
  (`delta_ok`, `delta_nonneg`). The list `recover A`, ordered by birth then death, gives
  exactly `barcode A.model` as a multiset (`recover_ok`).
  `AlternatingRecoveryExamples` checks two identical bars on one vertex (`twice_recovery`).
  On the span `0 ← 1 → 2`, `span_no_path` proves that neither endpoint reaches the other,
  although the comparison has rank two. `span_ranks`, `span_multiplicities` and `span_recovery`
  verify the six ranks, selected signed counts and the full list of four occurrences.
- `TDA.Sheaf.AlternatingReflection`: for a sink `p` (`IsSink`) and an orientation `o'`
  reversing exactly the arrows at `p` (`IsFlipAt`), `reflectSink o' hs hf` replaces the space
  at `p` by the kernel of the signed sum of the incoming maps (`sinkSum`, sign `+1` from the left
  and `-1` from the right, i.e. the fibre product), with the coordinate projections as the new
  arrows. All reflected spaces are subspaces of the product of the vertex spaces (`sinkSpace`).
  It is an additive functor; `reflectSinkIntervalIso` and `isZero_reflectSink_singleton`
  compute it on intervals through `reflectInterval p`, which moves the endpoint next to `p`
  across `p` and removes `{p}`; `reflectInterval_reflectInterval` inverts it away from `{p}`.
- `TDA.Sheaf.AlternatingSourceReflection`: for a source `p`, `reflectSource o' hs hf M` replaces
  the space at `p` by the cokernel of the signed outgoing map (`srcDelta`, the pushout), as
  quotients of the product (`srcSpace`). When the outgoing maps are jointly injective
  (`OutInjective`), `reflectSourceUnitIso` identifies `M` with the sink reflection of its source
  reflection; otherwise `exists_singleton_summand` splits off `interval o (singletonInterval p)`
  with smaller total dimension.
- `TDA.Sheaf.AlternatingDecomposition`: `chainToDiagram` sends a module on the chain
  `Fin (n + 1)` to the all-forward diagram (`fwd n`), with `diagramToChain`,
  `isoChainToDiagram` and `chainIso`; `exists_decomposition_fwd` and
  `multiset_eq_of_iso_fwd` are `exists_list_interval_decomposition` and
  `barcode_decomposition_unique` read through it. For every orientation,
  `exists_decomposition o M` gives a list `xs` with `M ≅ intervalSum o xs`, by source
  reflections after the last backward arrow (`exists_source_step`, weight `weightE`) and
  singleton splitting, and `multiset_eq_of_iso` shows that isomorphic interval sums have the
  same multiset, by sink reflections at the first backward arrow (`exists_sink_step`, weight
  `weightU`) and the dimension at the sink. `barcode M` is that multiset, `barcodeIso M` a
  chosen isomorphism, `barcode_eq_of_iso` its characterization,
  `nonempty_iso_iff_barcode_eq` the classification, `barcode_interval` (the barcode of
  `interval o J` is `{J}`), and `barcode_barcodeDiagram` recovers any multiset `B` of intervals
  from its sum `barcodeDiagram o B`. The count `intervalMultiplicity M J` gives the invariant
  multiplicity, and `finrank_obj_eq_countP_barcode` gives each vertex dimension.
- `TDA.Sheaf.AlternatingHeredity`: `pathTensor k o i`, the left adjoint
  `evaluationLeftAdjoint` of evaluation at `i`, sends `V` to `P_i ⊗ V`; `pathSlot i V p` is the
  copy of `V` at a path `p : i ⟶ t`, `pathSlot_map` composes paths, and
  `pathTensorObjEquiv_pathSlot` and `pathTensorObjEquiv_map` identify `(P_i ⊗ V)_t` with
  `(vtx o i ⟶ t) →₀ V`. `representable k o i` is `P_i = k[paths i → −]`, with the Yoneda
  equivalence `representableHomEquiv`. `pathTensorAdjunction` is the evaluation Hom adjunction
  `Hom(P_i ⊗ V, X) ≃ Hom(V, X_i)`, and `projective_pathTensor` makes `P_i ⊗ V` projective for
  every vector space `V`, as are the finite sums `sumTensor σ V`. `resolution M` is the short
  complex `resolutionLeft M ⟶ resolutionMiddle M ⟶ M`, i.e.
  `⊕_(a : i → j) P_j ⊗ M_i ⟶ ⊕_i P_i ⊗ M_i ⟶ M` with arrows indexed by `Edge o`:
  `leftSlot_resolutionDifferential_app` sends `u` in the slot of `a` and `q : j ⟶ t` to `u` in
  the slot of the path `a ≫ q` minus `M(a) u` in the slot of `q`, so with `q = 𝟙` to its own
  path slot and `-M(a) u` in the main slot of `j`; `middleSlot_resolutionAugmentation_app` is
  `M(p)` on the slot of `p`. `resolutionSplitting M t` splits it at every vertex through the
  contracting map `resolutionLift`, `resolution_map_evaluation_shortExact` is pointwise
  exactness and `resolution_shortExact` exactness in the diagram category. Hence
  `enoughProjectives_diagram`, the instance `hasProjectiveDimensionLT_two`, and `ext_eq_zero`
  and `subsingleton_ext` for `Ext^m(M, N)` with `2 ≤ m`, for every diagram, finite-dimensional
  or not, and every `HasExt` universe.

`TDA.Sheaf.AlternatingDiagramExamples` uses the fork `0 → 1 ← 2`: `[0, 2] + {1}` and
`[0, 1] + [1, 2]` have the same dimensions and arrow ranks but different barcodes, so they are
not isomorphic (`not_nonempty_iso_crossing_split`); a repeated summand has multiplicity two, the
zero diagram has the empty barcode, and the sink reflection at `1` keeps only `[0, 2]`.
`TDA.Sheaf.AlternatingHeredityExamples` resolves `[0, 2]` on the same fork
(`resolution_whole_shortExact`, `projective_resolution_whole`), shows
`Ext²([0, 2], {1}) = 0` and that the Yoneda product of two `Ext¹` classes vanishes
(`ext_one_comp_ext_one_eq_zero`), and that the path `0 → 1` gives a nonzero vector of `P_0` at
the sink.

## Degree-zero singular homology of interval preimages

For `f : C(X, ℝ)` with `X : Type u` and a ring `k : Type u`, `TDA.Reeb.intervalPreimageTopCat f :
OpenInterval ⥤ TopCat.{u}` sends `I` to the subspace `f ⁻¹ I` and `I ≤ J` to the actual
`preimageInclusion f` through `toOpensFunctor`. `intervalSingularHomology k n f` composes it with
`(AlgebraicTopology.singularHomologyFunctor (ModuleCat k) n).obj k₀`, `k₀ = ModuleCat.of k k`, and
`linearizedIntervalComponents k f = intervalComponents f ⋙ sigmaConst.obj k₀` is the free
`k`-module on the path-component precosheaf, both in `ModuleCat.{u} k`.

- `intervalSingularHomologyIso₀ k f : intervalSingularHomology k 0 f ≅ linearizedIntervalComponents k f`
  has components `TopCat.singularHomology₀Iso`; `_hom_app` and `_inv_app` are `rfl`. No
  compactness, tameness or local assumption is made, and `k` is any ring.
- For any space `X : TopCat.{w}` and `R` in a preadditive category with homology and coproducts of
  size `w`, `singularHomology₀Class X R x : R ⟶ H₀(X; R)` is the class of the point `x`.
  `singularHomology₀Class_comp_singularHomology₀Iso_hom` sends it to the coproduct injection
  indexed by `ZerothHomotopy.mk x`, `singularHomology₀Class_comp_map` sends it to the class of
  the image point under a continuous map, and `singularHomology₀Iso_hom_naturality` and
  `singularHomology₀ε_naturality` state naturality of `TopCat.singularHomology₀Iso` and of the
  augmentation for the map `componentMap` of path components. The proof tests on point
  representatives rather than on the chain-level epimorphism.
- Map rule: for `i : I ⟶ J` and `x : f ⁻¹ I`, `intervalClass_comp_map_comp_intervalSingularHomologyIso₀_hom_app`
  and `intervalClass_comp_intervalSingularHomologyIso₀_hom_app_comp_map` both send the class of `x`
  to the injection indexed by `ZerothHomotopy.mk` of the included point, along the homology square
  and the linearized component square (`intervalComponents_map_mk`).
- `isZero_intervalSingularHomology₀_obj_bot` and `isZero_linearizedIntervalComponents_obj_bot`: the
  empty interval has zero value.

`TDA.Reeb.IntervalSingularHomologyExamples` covers the empty interval, an empty source, the
identity of `ℝ` (path connected preimages, `id_map_isIso`) and `f t = t²`, where the inclusion of
the band `(1, 4)` into `(-1, 4)` merges the two path components `(-2, -1)` and `(1, 2)` of the
preimage and induces the fold `k ⊕ k ⟶ k` (`fold`). This is a degree-zero comparison only: it forgets
higher homology and is not a derived equivalence; see
[interval singular homology](math/reeb-interval-singular-homology.md).

### Perturbation stability of interval singular homology

`TDA.Reeb.IntervalSingularHomologyStability` (#1173): for `f g : C(X, ℝ)` and
`h : ∀ x, |f x - g x| ≤ ε`, in every degree `n` and over every ring `k`,
`intervalSingularHomologyInterleaving h : Interleaving ε (intervalSingularHomology k n f)
(intervalSingularHomology k n g)` is built by `Interleaving.ofApp` from
`intervalSingularHomologyPerturbation`, singular homology applied to
`perturbationInclusion h I` (as `perturbationTopHom h I`) and to the inclusions of the swapped bound
`perturbationBound_symm h`. The two triangles are functoriality, because the composed inclusions are
the same subtype inclusions as `thickenUnit` (`intervalPreimageTopCat_hom_ext`). The category-polymorphic
`smoothing`, `Interleaving` and `interleavingDistance` are reused. No compactness, tameness or
finiteness assumption is made.

- Laws: `intervalSingularHomologyInterleaving_self` (`f = g` is `Interleaving.refl`),
  `_symm`, `_mono` and `_trans`, as for `perturbationInterleaving`; `_φ`, `_ψ` and
  `nonempty_interleaving_intervalSingularHomology` are the projections and existence form.
  Call `intervalSingularHomologyInterleaving_self f` with the default bound
  `∀ x, |f x - f x| ≤ ε`, or pass that proof as the last argument.
  Call `intervalSingularHomologyInterleaving_trans hfg hgh` with the default triangle bound
  `∀ x, |f x - h x| ≤ (ε + δ : ℝ≥0)` derived from `hfg` and `hgh`, or pass that proof as
  the last argument.
- Distances: `interleavingDistance_intervalSingularHomology_le` is the radius inequality
  `d(H_n f, H_n g) ≤ ε`; `interleavingDistance_intervalSingularHomology_le_edist` is the extended
  supremum bound `d(H_n f, H_n g) ≤ edist (UniformFun.ofFun f) (UniformFun.ofFun g)` with the
  extended distance of mathlib's uniform structure, `⊤` allowed.
- Degree zero: `linearizedPerturbationInterleaving k h` is the existing path-component witness
  `perturbationInterleaving h` post-composed with `sigmaConst.obj (ModuleCat.of k k)`
  (`Interleaving.postcomp`). `intervalSingularHomologyPerturbation_zero` shows that the degree-zero
  witness equals the linearized one conjugated by `intervalSingularHomologyIso₀`, from the naturality
  `singularHomology₀Iso_hom_naturality` of the isomorphism for the inclusion
  (`intervalSingularHomologyPerturbation_app_comp_iso₀`), and `intervalSingularHomologyInterleaving_zero`
  states it for the interleaving, transported by `Interleaving.isoRight` and `symm`.
  `intervalClass_comp_intervalSingularHomologyPerturbation_app` sends the class of a point to the
  class of the same point.

`TDA.Reeb.IntervalSingularHomologyStabilityExamples` covers an empty source (every parameter, distance
`0`), parameter `0` (an isomorphism of interval functors, and `f = g` is the identity witness), empty
preimages (`isZero_obj_of_preimage_empty`), and constant maps from a point at heights `a` and `b` over
a nontrivial ring: the distance is exactly `|a - b|` (`interleavingDistance_const`). For the lower
bound (`isEmpty_interleaving_const`), if `ε < |a - b|`, a small open interval around `a` has an
`ε`-thickening omitting `b`; the first composite then factors through the zero value at that
thickening, while the transition on `H₀` of the point is the identity on `k`.

### Mayer–Vietoris sequences of interval squares

`TDA.Reeb.IntervalMayerVietoris` (#1190, part E3b, imported by `TDA.Reeb`) specialises the generic
singular Mayer–Vietoris sequence of `TDA.Topology.SmallChainsQuasiIso` and
`TDA.Topology.MayerVietorisSequence` to interval preimages.

- Intervals and squares: `intervalAB a b = (-a, b)` (`coe_intervalAB`, `intervalAB_mono`). For
  `a ≤ a'` and `b ≤ b'`, `coe_intervalAB_inter` gives `I_(a',b) ∩ I_(a,b') = I_(a,b)` and, when
  `0 < a + b`, `coe_intervalAB_union` gives `I_(a',b) ∪ I_(a,b') = I_(a',b')`; `thicken_intervalAB`
  is `thicken ε I_(a,b) = I_(a+ε,b+ε)`. An `IntervalMVSquare` has corners `sw`, `left`, `right`,
  `ne` with `inter_eq : left ∩ right = sw` and `union_eq : left ∪ right = ne` as sets
  (`sw_le_left`, `sw_le_right`, `left_le_ne`, `right_le_ne`). `IntervalMVSquare.ofEndpoints` is the
  endpoint square, `IntervalMVSquare.thickenEndpoints` its thickening with corners literally
  `thicken ε` of the corners (`thickenEndpoints_eq`: it is the endpoint square of the shifted
  endpoints), and `IntervalMVSquare.Hom` (fields `sw`, `left`, `right`, `ne`) a componentwise
  inclusion; `hom_ofEndpoints` gives one for independent endpoint increases.
- The cover: `Q.coverSet f J = {y ∈ f ⁻¹ ne | f y ∈ J}` (`isOpen_coverSet`), whose left and right
  pieces cover `f ⁻¹ ne` by interiors (`interior_coverSet_union`). `coverSetIso` identifies such a
  piece with the preimage `f ⁻¹ J`, the identity on points (`coverSetIso_hom_apply_val`), with the
  instances `leftIso`, `rightIso` and `swIso`.
- The sequence: `intervalMVδ f Q k n : H_{n+1}(f ⁻¹ ne) ⟶ H_n(f ⁻¹ sw)` is `mayerVietorisδ` of the
  cover followed by `swIso`; `intervalMVInterMap` is `(inc, -inc)` and `intervalMVSumMap` the sum of
  the inclusions. Their types are written with `singularHomologyFunctor` applied to
  `intervalPreimageTopCat f`, definitionally the values of `intervalSingularHomology k n f`. The
  composites vanish (`intervalMVδ_comp_intervalMVInterMap`,
  `intervalMVInterMap_comp_intervalMVSumMap`, `intervalMVSumMap_comp_intervalMVδ`), and the
  sequence is exact at the three places (`intervalMV_exact_inter`, `intervalMV_exact_sum`,
  `intervalMV_exact_ne`), transported from the generic exactness along the homeomorphisms.
- Naturality: `intervalPreimageMap h : f ⁻¹ I ⟶ g ⁻¹ J` is the identity on points when
  `f x ∈ I → g x ∈ J` (`intervalPreimageMap_apply_val`); the maps of `intervalPreimageTopCat` and
  E2's `perturbationTopHom` are instances (`intervalPreimageTopCat_map_eq`, `perturbationTopHom_eq`).
  If `f x ∈ Q.left → g x ∈ Q'.left` and `f x ∈ Q.right → g x ∈ Q'.right` (hence for `sw` and `ne`:
  `mapsTo_sw`, `mapsTo_ne`), the three maps commute with the induced maps
  (`intervalMVδ_comp_map`, `intervalMVInterMap_comp_map`, `intervalMVSumMap_comp_map`), the first
  by `mayerVietorisδ_naturality`. In `(a, b)`, for `h : IntervalMVSquare.Hom Q Q'`:
  `intervalMVδ_naturality`, `intervalMVInterMap_naturality`, `intervalMVSumMap_naturality`, with the
  maps of `intervalSingularHomology k n f`.
- Thickening witness: for `|f - g| ≤ ε`, the components of `intervalSingularHomologyPerturbation`
  at the corners of `ofEndpoints a b a' b'` map the sequence of `f` to the sequence of `g` on
  `thickenEndpoints a b a' b' ε` (`intervalMVδ_comp_perturbation_app`,
  `intervalMVInterMap_comp_perturbation_app`, `intervalMVSumMap_comp_perturbation_app`); for the
  two witnesses of `intervalSingularHomologyInterleaving`: `intervalMVδ_comp_interleaving_φ` and
  `intervalMVδ_comp_interleaving_ψ` (from `g` to `f`, by `perturbationBound_symm`).

`TDA.Reeb.Examples.IntervalMayerVietoris` (imported by `TDA.Reeb.Examples`): `exampleSquare`, the
endpoint square of `(1, 1)` and `(2, 3)` with corners `(-1, 1)`, `(-2, 1)`, `(-1, 3)`, `(-2, 3)`
(`exampleSquare_corners`); exactness of its sequence for the identity of `ℝ` over `ℚ`
(`exampleSquare_exact`); naturality for the increase of `b` to `2` (`exampleSquare'`,
`exampleSquare_hom`, `exampleSquare_intervalMVδ_naturality`); and, for `shiftHalf x = x + 1/2`
(`abs_sub_shiftHalf_le`), the thickened square (`exampleSquare_thickenEndpoints`) and compatibility
with `φ` (`exampleSquare_intervalMVδ_comp_interleaving_φ`).

Paths and functionals on `H₀` (#1190, part E3c): `TDA.Reeb.SingularHomologyZero` (imported by
`TDA.Reeb`) complements the point classes `singularHomology₀Class X R x` of
`TDA.Reeb.IntervalSingularHomology`, for any space `X` and coefficients `R` in a preadditive
category with coproducts and homology. `singularHomology₀Class_eq_of_path` states that the two
endpoints of a path have the same class. A locally constant `g : X → (R ⟶ T)` induces the
functional `singularHomology₀Desc X R g hg : H₀(X; R) ⟶ T` (through `TopCat.singularHomology₀Iso`,
`g` on the summand of each path component), with value `g x` on the class of `x`
(`singularHomology₀Class_comp_singularHomology₀Desc`,
`singularHomology₀Class_comp_singularHomology₀Desc_assoc`).

Exchanging the pieces (#1190, part E3c): `IntervalMVSquare.swap` (reducible) exchanges `left` and
`right` and keeps `sw` and `ne` (`swap_corners`), so both connecting maps have the same source and
target, and
`intervalMVδ_swap` states `intervalMVδ f Q.swap k n = -intervalMVδ f Q k n` (from
`mayerVietorisδ_flip`).

`TDA.Reeb.Examples.CircleMayerVietoris` (#1190, part E3c, imported by `TDA.Reeb.Examples`) is the
circle test, on Mathlib's `Circle` with `circleHeight = Im` (`circleHeight_apply`) over `ℚ`.
`circleSquare = ofEndpoints (1/2) (1/2) 2 2` has corners `(-1/2, 1/2)`, `(-2, 1/2)`, `(-1/2, 2)`,
`(-2, 2)` (`circleSquare_corners`), and `f ⁻¹ ne` is the whole circle (`circleHeight_mem_ne`).
On the overlap `Overlap = f ⁻¹ sw`: `re_ne_zero_of_mem_overlap`, and
`circle_overlap_two_components` states that `overlapPos = {Re > 0}` and `overlapNeg = {Re < 0}`
are open, disjoint, cover the overlap, are nonempty (`pointPos = 1`, `pointNeg = -1`) and are
preconnected. The class `overlapClassDiff = [1] - [-1]` is killed by `intervalMVInterMap`
(`overlapClassDiff_comp_intervalMVInterMap`) and is nonzero (`overlapClassDiff_ne_zero`, by the
functional of the indicator of `{Re > 0}`); by exactness, `circle_intervalMVδ_ne_zero` states that
the connecting map `H₁(S¹; ℚ) ⟶ H₀(overlap; ℚ)` is nonzero, and `circle_intervalMVδ_swap_ne` that
the connecting map of the swapped square differs from it.

### Graded Mayer–Vietoris distance

`TDA.Reeb.IntervalMayerVietorisDistance` compares the interval singular homology of two
continuous real heights, with coefficients in a ring. The heights may have different domains.
`IntervalMVInterleaving k ε f g` gives one interleaving in each degree at the common radius
`ε`. Its two maps commute with the signed connecting maps for every ordered interval
cover `Q` and its cornerwise thickening `Q.thicken ε` (`comm_φ` and `comm_ψ`).
The windows include empty intervals, rays and the full line. Two nonempty open pieces
of an interval cover intersect, which ensures their thickened intersection is the intersection
of their thickenings. The four corner formulas are `IntervalMVSquare.thicken_sw`,
`thicken_left`, `thicken_right` and `thicken_ne`. The map `IntervalMVSquare.thickenHom`
is the componentwise inclusion for an increase of radius.

Witnesses are determined by their degreewise interleavings (`IntervalMVInterleaving.ext`).
They admit identities, symmetry, composition with sum of radii, and enlargement of the
radius (`refl`, `symm`, `trans`, `mono` in `IntervalMVInterleaving`).
`intervalMVDistance k f g` is the extended infimum of witness radii.
`le_intervalMVDistance_iff` characterizes its lower bounds.
`intervalMVDistance_self`, `intervalMVDistance_comm` and `intervalMVDistance_triangle`
give the extended pseudometric laws. Infinite distance is equivalent to the absence
of a witness at every radius (`intervalMVDistance_eq_top_iff`).
The graded distance bounds each degree's ordinary interleaving distance
(`interleavingDistance_le_intervalMVDistance`). A homeomorphism over the real line gives
distance zero (`intervalMVDistance_eq_zero_of_homeomorph`) and preserves distances to a
third height (`intervalMVDistance_congr_of_homeomorph`).

For two heights on the same space, `intervalMVInterleavingOfPerturbation` constructs a
witness from a uniform pointwise displacement bound. The distance bounds are
`intervalMVDistance_le_of_abs_sub_le` for a nonnegative real bound and
`intervalMVDistance_le_edist` for the extended supremum of pointwise displacements.

`TDA.Reeb.IntervalMayerVietorisDistanceExamples` proves the exact translation distance
`ENNReal.ofReal |t|` on a nonempty compact space over a nontrivial ring
(`intervalMVDistance_add_const`). A constant point and circle at the same height have
naturally isomorphic degree-zero systems (`intervalSingularHomology₀CircleIsoPoint`) and
degree-zero interleaving distance zero (`interleavingDistance₀_point_circle_const`).
Their graded distance is infinite over a nontrivial ring
(`intervalMVDistance_point_circle_const`). The obstruction uses the nonzero circle
connecting map `circle_intervalMVδ_ne_zero_of_nontrivial` in degree one.

## The algebraic core of singular Mayer–Vietoris

`TDA.Topology.SmallChains`, `TDA.Topology.SingularMayerVietoris` and
`TDA.Topology.QuasiIsoOfIterate` (#1190, imported by `TDA.Topology`, namespace `TDA.Topology`)
work with the singular simplicial set `TopCat.toSSet.obj Y` of a space `Y : TopCat.{u}` and with
chains `SSet.chainComplex` and `singularChainComplexFunctor` with coefficients `R` in a category
with coproducts.

- Small chains, for arbitrary subsets `s t : Set Y`: `simplicesIn s` is the subcomplex of singular
  simplices with image in `s` (`mem_simplicesIn_iff`), the range of `toSSet` applied to
  `subsetIncl s`; `simplicesIn_mono`, `simplicesIn_inter` and `simplicesIn_univ` are its lattice
  rules. `smallSimplices s t = simplicesIn s ⊔ simplicesIn t` (`mem_smallSimplices_iff`: image in
  `s` or in `t`), `smallChains s t R` its chains and `smallChainsι s t R` the inclusion into all
  singular chains, a monomorphism (`mono_smallChainsι`). `toSSetSubsetIso s` and
  `singularChainsSubsetIso s R` identify the subspace with `simplicesIn s`, and for an embedding
  `g`, `range_toSSet_map_eq_simplicesIn` identifies the range of `toSSet.map g` with
  `simplicesIn (Set.range g)`.
- Short exactness, in any abelian category with coproducts: `isPushout_chainComplex` sends a
  bicartesian square of subcomplexes `SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄` to a pushout square of
  chain complexes. For a pushout square `t, l, r, b`, `mvShortComplex h` is the reducible short
  complex `X₁ ⟶ X₂ ⊞ X₃ ⟶ X₄` with maps `biprod.lift t (-l)` and `biprod.desc r b`, and
  `shortExact_mvShortComplex` proves it short exact when `t` is a monomorphism.
  `shortExact_smallChains R s t` is `0 → C(s ∩ t) → C(s) ⊞ C(t) → C^small(s, t) → 0`, with maps
  `(inc_s, -inc_t)` and the sum, and `shortExact_of_bicartSq` the same for any bicartesian square.
- Connecting map: `bicartδ R sq n : H_{n+1}(A₄) ⟶ H_n(A₁)` is the connecting map of this sequence.
  Its sign is `bicartδ_eq` (generally `mvShortComplex_δ_eq`): if a cycle of `A₄` is `a + b` with
  `a` a chain of `A₂` and `b` a chain of `A₃`, and `x` is the chain of `A₁` with image `∂a` in `A₂`,
  then `bicartδ` sends the class of `a + b` to the class of `x`. `bicartδ_flip` (generally
  `mvShortComplex_δ_flip`) states `bicartδ R (bicartSq_flip sq) n = -bicartδ R sq n` for all
  coefficients, and `bicartδ_naturality` is naturality for simplicial maps `φᵢ : Aᵢ ⟶ Aᵢ'` commuting
  with the four inclusions.
- Iteration criterion: for complexes of modules over a ring `k : Type u` in `ModuleCat.{u} k`,
  indexed by any `ComplexShape`, `quasiIso_of_iterate_mem` proves `QuasiIso i` for a monomorphism
  `i : A ⟶ B`, a chain map `S : B ⟶ B` and a homotopy `T : Homotopy S (𝟙 B)` such that `S` and the
  components of `T` carry the image of `i` into the image of `i`, and every chain of `B` is
  carried into the image of `i` by some iterate of `S`, the number of iterations depending on the
  chain. The proof uses the composite homotopies `S^N ≃ 𝟙`.

`TDA.Topology.SingularMayerVietorisExamples` (imported by `TDA.Topology.Examples`) covers the
open rays `(-∞, 1)` and `(0, ∞)` of `ℝ`, which cover the line (`lowerRay_union_upperRay`): constant
simplices at `1/2` and `2` lie in the intersection and in the upper ray only, the affine segment
from `2` to `-1` is not small (`segmentSimplex_not_mem_smallSimplices`), and the sequence of
small chains is short exact over `ℚ` with first map `(inc, -inc)` (`shortExact_rays`). Over `ℚ`,
`bicartδ_flip_ne` shows that the flipped connecting map differs from a nonzero connecting map,
and `quasiIso_zero_of_homotopy` applies the iteration criterion with `S = 0` and the zero
subcomplex to a complex with a homotopy `0 ≃ 𝟙`.

## Closed-band functors on `D⁺(Sh(ℝ; k))`

`TDA.Sheaf.DerivedPlus` works with sheaves of modules `X.Sheaf (ModuleCat k)` over a ring `k` on
`X : TopCat` and their bounded below derived categories `DerivedCategory.Plus`. Its sheaf statements
use one universe `u`: `k : Type u`, values in `ModuleCat.{u} k` and spaces in `TopCat.{u}`; the band
modules below use `u = 0`. Each derived category structure is an instance argument
`[HasDerivedCategory (X.Sheaf (ModuleCat k))]`; the fixtures use Mathlib's
`HasDerivedCategory.standard` as a local instance.

- `pullbackPlus k f` is the right derived functor of the exact inverse image `f⁻¹`
  (`pullback_preservesFiniteLimits`, `pullback_additive`); its comparison maps are invertible
  (`isIso_rightDerivedFunctorPlusUnit_of_exact`, `isIso_rightDerivedFunctorPlusUnith_of_exact`).
  `pushforwardPlus k f` is the derived direct image `Rf_*`.
- `pushforwardPlusComp k f g : R(f ≫ g)_* ⟶ Rf_* ⋙ Rg_*` is invertible
  (`isIso_pushforwardPlusComp`, `pushforwardPlusCompIso`), and `pullbackPlusCompIso k f g :
  g⁻¹ ⋙ f⁻¹ ≅ (f ≫ g)⁻¹` comes from the underived `pullbackCompIso`. Both are associative
  (`pushforwardPlusComp_assoc_app`, `pullbackPlusCompHom_assoc_app`,
  `pullbackPlusCompIso_hom_assoc_app`; underived `pullbackCompIso_assoc`), with
  characterizations on `Q K` (`pushforwardPlusComp_fac_app`, `pullbackPlusCompHom_fac_app`,
  `pullbackPlusCompIso_hom_fac_app`).
- `derivedUnit k f : 𝟭 ⟶ pullbackPlus k f ⋙ pushforwardPlus k f` is the termwise sheaf
  adjunction unit followed by the comparisons (`derivedUnit_app_Q`). It is invertible along a
  homeomorphism (`isIso_derivedUnit`, via `pushforwardEquivalence`) and coherent with
  composition (`derivedUnit_comp_app`, `derivedUnit_comp_app'`).
- `corrRestr k j p q : p⁻¹ ⋙ Rq_* ⟶ (j ≫ p)⁻¹ ⋙ R(j ≫ q)_*` restricts a correspondence
  transform along `j` (`corrRestr_app`); `corrRestr_id`, `corrRestr_comp` and `isIso_corrRestr`
  give identity, composition and invertibility along an isomorphism;
  `isIso_corrRestr_of_isIso_derivedUnit` gives invertibility along any `j` whose derived unit is
  invertible.

`TDA.Sheaf.BandConvolution` specializes to the closed bands `D a = {(x, y) | dist x y ≤ a}` with
projections `p a`, `q a`, both proper (`isProperMap_p`, `isProperMap_q`), closed inclusions `incl h`
for `h : a ≤ b` (`isClosedEmbedding_incl`, `incl_p`, `incl_q`) and the shear homeomorphism
`shear a : band a ≃ₜ Set.Icc (-a) a × ℝ` (`shear_snd`, `shear_add`). The derived categories of the
real line and of every band are instance arguments. The ring is `k : Type`, sheaves take values in
`ModuleCat.{0} k`, and all spaces are in `TopCat.{0}`. The real line is `TDA.Sheaf.realLine`.

- `T k a := pullbackPlus k (p a) ⋙ pushforwardPlus k (q a)`, the functor `F ↦ R(q_a)_* p_a⁻¹ F`.
- `restr k h : T k b ⟶ T k a` is `corrRestr` along `incl h` (`restr_app`), with
  `restr_refl : restr k (le_refl a) = 𝟙 _` and
  `restr_trans : restr k hbc ≫ restr k hab = restr k (hab.trans hbc)`.
- `T0Iso k : T k 0 ≅ 𝟭 _` uses `p_zero_eq_q_zero` and the homeomorphism `q 0` (`isIso_q_zero`,
  inverse `diagonalZero`); `T0Iso_inv` identifies its inverse with the derived unit of `q 0`.
- `aug k h : T k a ⟶ 𝟭 _` for `h : 0 ≤ a` is `restr k h ≫ (T0Iso k).hom`, with `aug_zero` and
  `restr_comp_aug`.

`TDA.Sheaf.BandConvolutionExamples` checks `a = 0` (`T0Iso`, `aug_zero`) and `a = b`
(`restr_refl`) over `ℚ` and `ZMod 2`, the chain `0 ≤ 1 ≤ 2` for `restr_trans` and
`restr_comp_aug`, and that `q 1` identifies `(0, 0)` with `(1, 0)`, so it is not an isomorphism.

## Stratifications of the real line

`TDA.Sheaf.RealStratification` works on `realLine := TopCat.of ℝ` with strictly increasing
breakpoints `p : Fin m → ℝ` and their set `breakpoints p`. The strata are numbered by the
vertices of `Vertex (orient m)` from `TDA.Sheaf.AlternatingDiagram`: the even vertex `2j` is the
open cell `(p_{j-1}, p_j)` (with `p_{-1} = -∞` and `p_m = +∞`) and the odd vertex `2i+1` is the
point `p_i`.

- `orient m` points every arrow from a point to an adjacent cell (`arrow_orient_iff`), so the
  free category is thin: the instance `paths_hom_subsingleton`.
- `IsBasicOpen S U` for a finite `S : Finset ℝ`: `U` is a nonempty order-connected open set and
  `U ∩ S` is a subsingleton. These opens form a basis (`isBasis_basicOpen`,
  `isBasis_range_basicOpen`) closed under nonempty intersections (`IsBasicOpen.inf`); a basic
  open for `S'` is basic for every `S ⊆ S'` (`IsBasicOpen.anti`).
  `Basic S` is their type, `BasicCat S` the full subcategory of `Opens realLine`
  (`basicCat_hom_subsingleton`), `basicIncl S` the inclusion, cover-dense by
  `basicIncl_isCoverDense`, and `basicTopology S` the induced Grothendieck topology.
- `star p v` is the cell `2j` itself or the open star `(p_{i-1}, p_{i+1})` of the point `2i+1`
  (`mem_star`, `apply_mem_star_iff`, `apply_mem_star`); every star is basic
  (`isBasicOpen_star`), and an arrow `v → w` gives `star p w ≤ star p v`
  (`star_le_star_of_arrow`). Membership in the breakpoints: `mem_breakpoints`,
  `apply_mem_breakpoints`.
- With `StrictMono p`, `tau p U = v` for a basic open `U` exactly when `U ≤ star p v`
  and `star p v ∩ breakpoints p = U ∩ breakpoints p` (`tau_eq_iff`). Its laws are `le_star_tau`,
  `star_tau_inter`, `tau_star`, `tau_eq_of_le_of_inter_eq` and `tau_eq_or_arrow` (an inclusion
  keeps the stratum or follows one arrow from a point to a cell); `exists_star_tau` collects
  them. `tauFunctor hp : (BasicCat (breakpoints p))ᵒᵖ ⥤ Paths (Vertex (orient m))` has
  `tauFunctor_obj` and sends inclusions with the same breakpoints to isomorphisms
  (`isIso_tauFunctor_map`).
- `isSheaf_basic_of_isIso_sameStratum`: a presheaf `P : (BasicCat S)ᵒᵖ ⥤ A`, in any category
  `A`, that inverts every inclusion `U ⊆ V` with `U ∩ S = V ∩ S` satisfies
  `Presheaf.IsSheaf (basicTopology S) P`. Hence `isSheaf_tauFunctor_comp`: `tauFunctor hp ⋙ M`
  is a sheaf for every `M : Paths (Vertex (orient m)) ⥤ A`.
- `basisEquiv S k : Sheaf (basicTopology S) (ModuleCat.{0} k) ≌
  Sheaf (Opens.grothendieckTopology realLine) (ModuleCat.{0} k)` for a ring `k : Type` is
  Mathlib's `Functor.sheafInducedTopologyEquivOfIsCoverDense` for this basis; its functor is
  the right Kan extension along `basicIncl S`.

`TDA.Sheaf.RealStratificationExamples` checks zero breakpoints (`star_fin_zero`,
`isBasicOpen_top_fin_zero`, `tau_fin_zero`) and the breakpoint `p₁ = 0` with strata
`0 ← 1 → 2`: the stars `(-∞, 0)`, `ℝ`, `(0, ∞)` (`coe_star_p₁_zero`, `coe_star_p₁_one`,
`coe_star_p₁_two`) and the strata of `(-2, -1)`, `(-1, 1)`, `(-1, 3)` and `(1, 2)` (`tau_left`,
`tau_center`, `tau_wide`, `tau_right`, via `tau_ioo_eq`). The constant presheaf is a sheaf on
the basis (`isSheaf_const`) and extends to `constLineSheaf` with the field as sections over
every basic open (`constLineSheafSectionsIso`). The point diagram `pointDiagram`, the field on
`pointSegment = {1}`, read through `tauFunctor` is a sheaf (`isSheaf_point`); its extension
`pointLineSheaf` has sections `pointLineSheafSectionsIso` of dimension one over `(-1, 1)`
(`finrank_pointLineSheaf_center`) and zero over `(1, 2)` (`finrank_pointLineSheaf_right`).

## Interval-local constancy on the real line

[local-constancy]: #interval-local-constancy-on-the-real-line
[constructibility]: #constructible-sheaves-on-the-real-line

`TDA.Sheaf.LocalSystem` treats sheaves `F : TopCat.Sheaf (ModuleCat.{0} k) realLine` for a ring
`k : Type`. A convex open is an open `V` with `(V : Set ℝ).OrdConnected`.

- `IsLocallyConstantOn F U` requires every `x ∈ U` to have an ambient open neighbourhood
  `N ⊆ U` on which `F(W) ⟶ F(V)` is an isomorphism for all nonempty convex opens
  `V ⊆ W ⊆ N`. The neighbourhoods cover `U`, so the predicate implies `IsOpen U`.
  `IsLocallyConstantOn.mono` passes it to open subsets.
- `isLocallyConstantOn_iff_locally_iso_constantSheaf` gives the equivalent formulation in
  which each `x ∈ U` has an open neighbourhood `N ⊆ U` on which `F` is isomorphic to a
  Mathlib `constantSheaf`. Restriction to `N` is pullback along `N.inclusion'`.
  If `N` is convex and `F` is locally constant on it, `isoConstantSheafOfIsLocallyConstantOn`
  identifies that restriction with the constant sheaf of value `F(N)`.
- `restrict_isIso_of_isLocallyConstantOn`: if `F` is locally constant on a convex open `W`,
  then `F(W) ⟶ F(V)` is an isomorphism for every nonempty convex open `V ⊆ W`. The proof glues
  along the binary sheaf square (`TopCat.Sheaf.isLimitPullbackCone`), propagates along `W` with
  `IsPreconnected.induction₂'`, and concludes with `TopCat.Sheaf.existsUnique_gluing'` and
  `TopCat.Sheaf.eq_of_locally_eq'`. The gluing step is public as `isIso_map_of_le_sup`: for
  opens `A, B ⊆ D ⊆ A ∪ B` in any topological space and any coefficient category, if
  `F(B) ⟶ F(A ∩ B)` is an isomorphism then so is `F(D) ⟶ F(A)`.
- `transportIso F hWc hF h₁ h₂ … : F(V₁) ≅ F(V₂)` for nonempty convex `V₁, V₂ ⊆ W` is the
  inverse restriction to `V₁` followed by restriction to `V₂`. `map_comp_transportIso_hom`
  states its compatibility with restriction from `W`, `transportIso_hom_eq_map` that it is
  restriction when `V₂ ⊆ V₁`, and `transportIso_trans` that it composes.
- `isIso_germ_of_isIso_map`: for a presheaf of `k`-modules on `realLine`, if `F(T) ⟶ F(V)` is an
  isomorphism for every convex open neighbourhood `V ⊆ T` of `x`, the germ `F(T) ⟶ F_x` is an
  isomorphism. `isIso_germ_of_isLocallyConstantOn` applies it: if `F` is locally constant on a
  convex open `W`, then `F(W) ≅ F_x` for every `x ∈ W`.

`TDA.Sheaf.ConstantSheaf` supplies the comparison with constant sheaves of modules on a
topological space.

- `isIso_constSh_unitRes` identifies the sections of `constSh k X N` over a nonempty
  preconnected open with the global sections of `N` on the point.
- `isIso_restrict_constSh` and `isIso_restrict_constantSheaf` give restriction isomorphisms
  between nested nonempty preconnected opens.
- `pullbackConstantSheafIso` identifies the pullback of a Mathlib constant sheaf with
  the constant sheaf of the same value. `constShIsoConstantSheaf` identifies `constSh k X N`
  with Mathlib's constant sheaf on the global sections of `N`.
- `isIso_constantSheaf_counit_of_isIso_Γgerm` identifies a sheaf with the constant sheaf on
  its global sections when their germ maps to every stalk are isomorphisms.

`TDA.Sheaf.LocalSystemConstantExamples` checks the equivalence on the constant sheaf with
value `ℚ` and on the closed left ray sheaf restricted to the punctured line. The ray sheaf
has stalks of dimensions one and zero on the two components, so it is locally constant there
and admits no global constant-sheaf isomorphism there.

`TDA.Sheaf.RealStratification.isIso_map_basisEquiv` reads restriction isomorphisms of a sheaf
extended by `basisEquiv` off its basis presheaf, and `RealStratification.isBasicOpen_empty` says
nonempty convex opens are basic without breakpoints.
`TDA.Sheaf.LocalSystemExamples` uses the sheaves of `TDA.Sheaf.RealStratificationExamples`. The constant sheaf `constLineSheaf k ∅` is locally constant on the whole line
(`isLocallyConstantOn_constLineSheaf`); the trivialisation gives `isIso_constLineSheaf_map_ioo`
and one-dimensional stalks (`finrank_stalk_constLineSheaf`). The point sheaf `pointLineSheaf` is
locally constant on the cell `(0, ∞)` (`isLocallyConstantOn_pointLineSheaf_Ioi`), with zero stalk
at `3/2` (`finrank_stalk_pointLineSheaf_right`), but not on the whole line
(`not_isLocallyConstantOn_pointLineSheaf_univ`): the trivialisation would identify its
one-dimensional sections over `(-1, 3)` (`finrank_pointLineSheaf_wide`) with its zero sections
over `(1, 2)`.

## Constructible sheaves on the real line

`TDA.Sheaf.RealConstructible` works with sheaves `F : TopCat.Sheaf (ModuleCat.{0} k) realLine`
for `k : Type`, strictly increasing breakpoints `p : Fin m → ℝ` (`hp : StrictMono p`) and the
strata, stars and basic opens of `TDA.Sheaf.RealStratification`, with `S = breakpoints p`.

- `IsConstructible S F` for a division ring `k`: `IsLocallyConstantOn F (↑S)ᶜ` and every stalk
  `F.presheaf.stalk x` is finite-dimensional.
  By `isLocallyConstantOn_iff_locally_iso_constantSheaf`, local constancy on `(↑S)ᶜ` amounts to
  having an open neighbourhood of each point in `(↑S)ᶜ` where the restriction is isomorphic
  to a constant sheaf.
- `isIso_res_sameStratum` (a ring `k` suffices): if `F` is locally constant on `(↑S)ᶜ`, then
  `F(V) ⟶ F(U)` is an isomorphism for basic opens `U ⊆ V` with `U ∩ S = V ∩ S`. Without a
  breakpoint this is `restrict_isIso_of_isLocallyConstantOn`; with a breakpoint `s` two binary
  gluings (`isIso_map_of_le_sup`) extend across `s` from `V ∩ (-∞, s)` and `V ∩ (s, ∞)`.
- `isConstructible_iff`: `IsConstructible S F` holds exactly when `F` inverts these inclusions
  and `F(U)` is finite-dimensional for every basic open `U`. The stalk at `x` is read on a basic
  open meeting `S` at most in `x`, through `isIso_germ_of_isIso_map`; for a constructible sheaf
  this germ is an isomorphism (`isIso_germ_of_isConstructible`). `isConstructible_of_iso`:
  constructibility is invariant under isomorphism of sheaves; `IsConstructible.mono`: a sheaf
  constructible for `S` is constructible for every finite `S' ⊇ S`.
- The section functor `sections k p : TopCat.Sheaf (ModuleCat.{0} k) realLine ⥤
  Diagram k (orient m)` for a field `k` is restriction along `starFunctor p`. Pinned equations:
  `sections_obj_obj`, `(Γ F)(v) = F(star p v)`; `sections_map_gen`, `(Γ F)(gen h)` is the
  restriction `F(star p v) ⟶ F(star p w)` along `star_le_star_of_arrow`.
- The extension functor
  `extension k hp : Diagram k (orient m) ⥤ TopCat.Sheaf (ModuleCat.{0} k) realLine` is
  `basisSheaf k hp` (the diagram composed with `tauFunctor hp`, a sheaf on the basis by
  `isSheaf_tauFunctor_comp`) followed by the functor of `basisEquiv`.
  `extensionBasicIso : (Φ M)(U) ≅ M(tau p U)` for basic `U`, and
  `extensionStarIso : (Φ M)(star p v) ≅ M v`. `isConstructible_extension`: `Φ M` is constructible
  when every `M.obj X` is finite-dimensional; `finiteDimensional_sections`: `Γ F` has
  finite-dimensional values when `F` is constructible. The instance
  `finiteDimensional_sections_extension` gives this for `Γ (Φ M)` when `M` has finite-dimensional
  values, so `barcode (Γ (Φ M))` elaborates directly.
- The counit `extensionSectionsIso : extension k hp ⋙ sections k p ≅ 𝟭 _` has components
  `extensionStarIso` (`extensionSectionsIso_app_app`). The unit
  `sectionsExtensionIso : ObjectProperty.ι _ ≅ ObjectProperty.ι _ ⋙ sections k p ⋙ extension k hp`
  on constructible sheaves is built from the counit of `basisEquiv` and the restrictions
  `F(star p (tau p U)) ⟶ F(U)` on basic opens, which are isomorphisms by
  `isIso_res_sameStratum`.
- `Constructible k p` and `FinDiagram k m` are the full subcategories of constructible sheaves
  and of diagrams with finite-dimensional values; `sectionsFin` and `extensionFin` are `Γ` and
  `Φ` between them, and `equivalence k hp : Constructible k p ≌ FinDiagram k m`
  (`Equivalence.mk` of the unit and counit above). `equivalence_functor_obj_obj` and
  `equivalence_inverse_obj_obj` identify its functors with `Γ` and `Φ`, and
  `equivalence_functor_obj_map_gen` gives the map equation through the equivalence.

The adjunction `Φ ⊣ Γ` on all sheaves, of which `equivalence k hp` is the restriction, and `Ext`
out of `Φ` of projectives are in
[The extension–sections adjunction](#the-extensionsections-adjunction).

`TDA.Sheaf.RealConstructibleExamples` covers three cases. The one-breakpoint sheaves are built
with `Φ` from interval diagrams; only the zero-breakpoint constant sheaf and Mathlib's skyscraper
are sheaves defined independently of `Φ`.

- No breakpoints (`p₀`, `p₀_strictMono`, `breakpoints_p₀`, `star_p₀`): constructible means
  locally constant on `ℝ` with finite-dimensional stalks (`isConstructible_p₀_iff`), `Γ F` is
  `F(ℝ)` (`sections_p₀`), and two constructible sheaves with isomorphic global sections are
  isomorphic (`nonempty_iso_of_iso_top`). The extension `constSheaf₀` of the one-vertex
  interval is constructible (`isConstructible_constSheaf₀`) with one-dimensional global
  sections (`finrank_constSheaf₀_top`).
- One breakpoint `p₁ = 0`, strata `0 ← 1 → 2` (`arrow_one_zero`, `arrow_one_two`): for every
  interval `J`, `intervalSheaf k J = Φ (interval J)` is constructible
  (`isConstructible_intervalSheaf`), `Γ (intervalSheaf k J) ≅ interval J`
  (`sectionsIntervalSheafIso`), its sections over the star of `v` have dimension one exactly on
  `J` (`finrank_intervalSheaf_star`), and restriction from the star of the point to a cell
  outside `J` is not invertible (`not_isIso_intervalSheaf_map`). The segments `segLeft = [0, 1]`
  and `segRight = [1, 2]` give `leftClosed` (the field on `(-∞, 0]`, dimensions `1, 1, 0`,
  `finrank_leftClosed`) and `rightClosed` (the field on `[0, ∞)`, `finrank_rightClosed`), with
  one noninvertible restriction each, on opposite sides (`not_isIso_leftClosed_right`,
  `not_isIso_rightClosed_left`); `pointSheaf` for `[1, 1]` has two
  (`not_isIso_pointSheaf`).
- Mathlib's skyscraper `sky k = skyscraperSheaf 0 (ModuleCat.of k k)` has sections `k` over
  opens containing `0` (`skyObjIso`) and zero sections elsewhere (`isZero_sky_obj`); it is
  constructible for `{0}` (`isConstructible_sky`), `Γ (sky k) ≅ interval [1, 1]`
  (`sectionsSkyIso`), and hence it is isomorphic to `pointSheaf` as a constructible sheaf
  (`skyIsoPointSheaf`).

## The extension–sections adjunction

`TDA.Sheaf.RealConstructibleAdjunction` works with strictly increasing breakpoints
`p : Fin m → ℝ` (`hp : StrictMono p`), a field `k : Type`, `Φ = extension k hp` and
`Γ = sections k p`, for **all** sheaves `F : TopCat.Sheaf (ModuleCat.{0} k) realLine`.

- `starBasic hp` is `starFunctor p` factored through the basic opens, and
  `starTauAdjunction hp : starBasic hp ⊣ tauFunctor hp` (both categories are thin; the unit is
  `tau_star`, the counit is `le_star_tau`).
- `extensionAdjunction k hp : Φ ⊣ Γ`: precomposition with `tauFunctor hp` is left adjoint to
  precomposition with the stars (`Adjunction.whiskerLeft`), and `basisEquiv` transports this to
  sheaves on `ℝ`. Its unit is the inverse of `extensionSectionsIso` (`extensionAdjunction_unit`).
  Its counit at `F` is `basisEquiv` applied to the restrictions `toBasis` from the stars of the
  strata (`toBasis_app_hom_app`), followed by the counit of `basisEquiv`
  (`extensionAdjunction_counit_app_eq`); on a constructible `F` it is the inverse of
  `sectionsExtensionIso` (`extensionAdjunction_counit_app`).
- `equivalence k hp` is the restriction of `extensionAdjunction`: the inverse of its counit at a
  finite diagram is the unit (`equivalence_counitIso_inv_app_hom`), and the inverse of its unit at
  a constructible sheaf is the counit (`equivalence_unitIso_inv_app_hom`).
- `Φ` is fully faithful (`extensionFullyFaithful`, `extension_full`, `extension_faithful`),
  preserves finite colimits and finite limits (`preservesFiniteColimits_extension`,
  `preservesFiniteLimits_extension`) and is additive (`extension_additive`, from
  `sections_additive`).
- The universal property of `Φ P_v` on the open star `star p v`:
  `homExtensionRepresentableEquiv k hp v F : (Φ P_v ⟶ F) ≃ F(star p v)` evaluates at the
  generator `starGenerator k hp v` (`homExtensionRepresentableEquiv_apply`), natural in `F`
  (`homExtensionRepresentableEquiv_comp`) and additive (`homExtensionRepresentableEquiv_add`,
  `homExtensionRepresentableEquiv_zero`); `homExtensionPathTensorEquiv k hp v V F :
  (Φ (P_v ⊗ V) ⟶ F) ≃ (V ⟶ F(star p v))` (`homExtensionPathTensorEquiv_apply`,
  `homExtensionPathTensorEquiv_comp`). Here `P_v = representable k (orient m) v` and
  `P_v ⊗ V = (pathTensor k (orient m) v).obj V` are D2's projectives.
- `hasExt_sheaf_realLine` and `hasExt_diagram`: `HasExt.{0}` for sheaves of `k`-modules on `ℝ` and
  for `Diagram k o`. Both are theorems; a client installs them for `Abelian.Ext` with
  `attribute [local instance] hasExt_sheaf_realLine hasExt_diagram` or with `haveI`.
- For an injective resolution `R` of a sheaf `Y`: `ext_extension_eq_zero_of_lift`,
  `Ext^{q+1}(Φ M, Y) = 0` when every `M ⟶ Γ(R^{q+1})` killed by `Γ(d)` factors through
  `Γ(d) : Γ(R^q) ⟶ Γ(R^{q+1})`; `ext_extension_representable_eq_zero` (for `P_v`) and
  `ext_extension_sumTensor_eq_zero` (for `⊕_j P_(σ j) ⊗ V_j`, the terms of D2's `resolution`)
  read this off exactness in degree `q + 1` of the sections of `R` over the stars.
- `extStarEquiv k hp v R q : starCohomology k p v R q ≃+ Ext^{q+1}(Φ P_v, Y)`, where
  `starCohomology` is the cocycles `starCocycles` modulo the coboundaries `starCoboundaries` of
  the complex of sections of `R` over `star p v`. The map is `extOfStarCocycle`
  (`extOfStarCocycle_apply`, `homExtensionRepresentableEquiv_symm_comp_d`), built from Mathlib's
  `InjectiveResolution.extMk`; `extOfStarCocycle_surjective` and `extOfStarCocycle_eq_zero_iff`
  give the bijection, and `extStarEquiv_mk` its value on a class.

`TDA.Sheaf.RealConstructibleAdjunctionExamples` uses one breakpoint `p₁ = 0` and Mathlib's
skyscraper `skyOne k` at `1` with value `k` (sections `k` over opens containing `1`,
`skyOneObjIso`, zero elsewhere, `isZero_skyOne_obj`). It is not constructible for `{0}`
(`not_isConstructible_skyOne`): the restriction from `(1/2, 2)` to `(1/2, 3/4)` goes from `k` to
`0`. Through the universal property, `Hom(Φ P_2, skyOne k)` is nontrivial
(`nontrivial_hom_extension_skyOne`) and `Hom(Φ P_0, skyOne k)` is trivial
(`subsingleton_hom_extension_skyOne`).

## The `Ext` comparison on the real line

`TDA.Sheaf.RealConstructibleExt` works with strictly increasing breakpoints `p : Fin m → ℝ`
(`hp : StrictMono p`), a field `k : Type` and `Φ = extension k hp`, for all diagrams `M`, `N`
on `orient m`.

- `germ_extension_surjective`: `Φ N` is germ-surjective on every open `W` of `ℝ` containing no
  breakpoint. A germ at `y` comes from a section over a basic open in the cell of `y`, on which
  `Φ N` is constant (`isIso_map_basisEquiv`); it extends over the part of `W` in that cell and by
  zero over the rest of `W` (`exists_glue₂`).
- `exists_forall_mem_star_breakpoints_eq`: every breakpoint in `star p v` is one point `c`.
  `germ_pullback_extension_star_surjective`: with `ι = (star p v).inclusion'` and such a `c`,
  `ι⁻¹ (Φ N)` is germ-surjective on every open of the star avoiding `c`
  (`germ_pullback_surjective`), the hypothesis of `sections_exact_ordConnected` on `star p v`.
- `sections_exact_star k hp N R v q`: for every injective resolution `R` of `Φ N`, every
  section of `R^{q+1}` over `star p v` with zero differential is the differential of a section
  of `R^q` over `star p v`. The inverse image `ι⁻¹ R` is exact, its global sections are those of
  `R` over the star (`pullbackOpenSectionsIso`), and `sections_exact_ordConnected` on the
  order-connected star applies with first term `ι⁻¹ (Φ N)` in degree `1` and `ι⁻¹ R^{q-1}`
  (germ-surjective, `germSurjective_pullback_of_isFlasque`) in degrees `q + 1 ≥ 2`. This is the
  hypothesis `hR` of `ext_extension_representable_eq_zero` and `ext_extension_sumTensor_eq_zero`,
  so `Ext^{q+1}(Φ P_v, Φ N) = 0` (`ext_representable_extension_eq_zero`) and
  `Ext^{q+1}(Φ (⊕_j P_(σ j) ⊗ V_j), Φ N) = 0` (`ext_sumTensor_extension_eq_zero`).
- `mapExt_bijective_extension k hp M N n`: `(extension k hp).mapExtAddHom M N n :
  Ext^n(M, N) → Ext^n(Φ M, Φ N)` is bijective for every `n`; `extensionExtEquiv` is the
  additive equivalence, with `extensionExtEquiv_apply` (`Ext.mapExactFunctor`). The induction on
  `n` follows Mathlib's `Functor.mapExt_bijective_of_preservesProjectiveObjects`, with D2's
  `resolution_shortExact` as the presentation and `ext_sumTensor_extension_eq_zero` in place of
  the projectivity of `Φ` of its middle term.
- `ext_extension_eq_zero_of_two_le`: `Ext^n(Φ M, Φ N) = 0` for `n ≥ 2` (D2's `ext_eq_zero`).
  `ext_constructible_eq_zero_of_two_le`: for `F G : Constructible k p`, `Ext^n(F, G) = 0` for
  `n ≥ 2` in all sheaves of `k`-modules on `ℝ`, through `sectionsExtensionIso`.

`TDA.Sheaf.RealConstructibleExtExamples` uses one breakpoint `p₁ = 0` over `ℚ`, the point
interval `pointSegment` (`[1, 1]`) and the right cell `rightCell` (`[2, 2]`, the field on
`(0, ∞)` as the sheaf `rightOpen`). `nontrivial_ext_one_point_rightCell`: `Ext¹` of diagrams from
`[1, 1]` to `[2, 2]` is nontrivial, by the connecting map of D2's resolution of `[1, 1]` applied
to the morphism that is the identity on the slot of the arrow `1 → 2`.
`nontrivial_ext_one_pointSheaf_rightOpen`: `Ext¹(pointSheaf ℚ, rightOpen)` is nontrivial in
sheaves on `ℝ` (the comparison). `ext_two_sky_rightClosed_eq_zero`: `Ext²` from Mathlib's
skyscraper `sky ℚ` at `0` to `rightClosed ℚ` (the field on `[0, ∞)`) vanishes.

## Hereditary splitting

`TDA.Sheaf.HereditarySplitting` works in Mathlib's derived category `DerivedCategory C` of an
abelian category `C` (`[HasDerivedCategory C]`), with `Hⁱ = homologyFunctor C i` and
`X[-i] = (singleFunctor C i).obj X`; `K.IsGE a` and `K.IsLE b` say that `Hⁱ K = 0` outside
`[a, b]`. It does not depend on sheaves.

- `exists_iso_biproduct_homology K a b hK`: if `Ext^{j - i + 1}(Hʲ K, Hⁱ K) = 0` for all
  `a ≤ i < j ≤ b` (`Ext` for an instance `HasExt C`), then
  `Nonempty (K ≅ ⨁ fun i : Finset.Icc a b => (Hⁱ K)[-i])`.
  `exists_iso_biproduct_homology_of_two_le` takes the hypothesis `Ext^n(Hʲ K, Hⁱ K) = 0` for all
  `i`, `j` and `n ≥ 2`. The proof inducts on the length of `[a, b]` along Mathlib's truncation
  triangle `τ_{< b} K ⟶ K ⟶ τ_{≥ b} K ⟶ (τ_{< b} K)[1]`; the components of its connecting
  morphism are morphisms `(Hᵇ K)[-b] ⟶ (Hⁱ K)[-i][1]`, which vanish by
  `singleFunctor_hom_eq_zero_of_ext` (a morphism `X[-a] ⟶ Y[-b]` vanishes when
  `Ext^{a - b}(X, Y) = 0`), and Mathlib's `exists_iso_binaryBiproduct_of_distTriang` splits a
  distinguished triangle with zero connecting morphism.
- Truncations and cohomology: `isIso_homologyMap_truncLTι` (`Hⁱ (τ_{< n} K) ⟶ Hⁱ K` is an
  isomorphism for `i < n`), `isIso_homologyMap_truncGEπ` (`Hⁱ K ⟶ Hⁱ (τ_{≥ n} K)` is an
  isomorphism for `n ≤ i`), `nonempty_iso_singleFunctor_homology` (`K ≅ (Hⁿ K)[-n]` when `K`
  is concentrated in degree `n`), `isZero_homology_singleFunctor_obj` (`Hⁱ (X[-n]) = 0` for
  `i ≠ n`).
- Sums of shifted objects, for a finite set `S` of degrees and objects `X x`:
  `homologyBiproductSingleIso` (`Hⁱ (⨁_{x ∈ S} (X x)[-x]) ≅ X i` for `i ∈ S`),
  `isZero_homology_biproduct_single` (zero for `i ∉ S`),
  `nonempty_iso_homology_of_iso_biproduct_single` (`K ≅ ⨁_{x ∈ S} (X x)[-x]` gives
  `X i ≅ Hⁱ K`) and `nonempty_iso_of_iso_biproduct_single` (isomorphic sums have isomorphic
  summands degree by degree).
- Finite biproducts in a preadditive category: `biproductInsertIso`
  (`(⨁_{i ∈ S} f i) ⊞ f j ≅ ⨁_{i ∈ insert j S} f i` for `j ∉ S`, with
  `inl_biproductInsertIso_hom` and `inr_biproductInsertIso_hom`), `biproductIsoOfIsZero` (a
  biproduct whose summands other than `f j` are zero is `f j`, with `biproductIsoOfIsZero_hom` and
  `biproductIsoOfIsZero_inv`), `isZero_biproduct_of_isZero`.

`TDA.Sheaf.HereditarySplittingExamples` works over `ℚ` with any instance
`HasDerivedCategory (ModuleCat.{0} ℚ)`. `ext_rat_eq_zero`: `Ext^n` between `ℚ`-modules vanishes
for `n ≥ 1`; `exists_iso_biproduct_homology_rat`: every object with cohomology in `[a, b]` is
`⨁_{i ∈ [a, b]} (Hⁱ K)[-i]`. `twoTerm` is the complex `ℚ ⟶ ℚ` with zero differential in degrees
`0` and `1`, along the relation `rel_zero_one` (`twoTerm_d`, `twoTerm_isStrictlyGE`, `twoTerm_isStrictlyLE`, `twoTermXIso`); its
cohomology is `ℚ` in degrees `0` and `1` (`nonempty_homology_twoTerm_iso`,
`not_isZero_homology_twoTerm`), and `nonempty_iso_twoTerm` gives its image in the derived
category as `⨁_{i ∈ [0, 1]} ℚ[-i]`.

## Graded barcodes on the real line

`TDA.Sheaf.RealConstructibleDerived` works with strictly increasing breakpoints `p : Fin m → ℝ`
(`hp : StrictMono p`), a field `k : Type`, `Φ = extension k hp`, `Γ = sections k p`, and objects
`K` of Mathlib's derived category `DerivedCategory (TopCat.Sheaf (ModuleCat.{0} k) realLine)` of
all sheaves of `k`-modules on `ℝ`, for an instance `HasDerivedCategory`; `Hⁱ K` is the cohomology
sheaf and `F[-i] = (singleFunctor _ i).obj F`.

- `HasConstructibleCohomology k p K`: every `Hⁱ K` is constructible for the breakpoints of `p`;
  `HasConstructibleCohomology.of_iso` transports it along isomorphisms, and
  `HasConstructibleCohomology.mono` along inclusions `breakpoints p ⊆ breakpoints q`.
  `hasConstructibleCohomology_of_isConstructible`: if `Hⁱ K` vanishes for `i ∉ T` (a finite set)
  and is constructible for its own finite set `S i` for `i ∈ T`, with every `S i` contained in the
  breakpoints of `p`, then `K` has constructible cohomology for `p`.
  `hasConstructibleCohomology_singleFunctor`: a constructible sheaf placed in one degree;
  `hasConstructibleCohomology_biproduct`: a finite sum of barcode sheaves in distinct degrees.
- `exists_iso_biproduct_homology_of_constructible`: such a `K` with `K.IsGE a`, `K.IsLE b` is
  `⨁_{i ∈ [a, b]} (Hⁱ K)[-i]` (`exists_iso_biproduct_homology_of_two_le` with
  `ext_constructible_eq_zero_of_two_le`, with `hasExt_sheaf_realLine` installed in the proof).
- Interval sheaves of a barcode: `intervalSheafSum k hp xs` is the iterated biproduct
  `⊞_{J ∈ xs} Φ (interval J)` of a list of intervals (`intervalSheafSum_nil`,
  `intervalSheafSum_cons`), `extensionIntervalSumIso : Φ (intervalSum xs) ≅ intervalSheafSum xs`;
  `barcodeSheaf k hp B = intervalSheafSum k hp B.toList` for a multiset `B`, with
  `extensionBarcodeDiagramIso : Φ (barcodeDiagram B) ≅ barcodeSheaf B`,
  `isConstructible_barcodeSheaf`, the instance `finiteDimensional_sections_barcodeSheaf`
  (finite-dimensional values of `Γ (barcodeSheaf B)`), `barcode_sections_barcodeSheaf`
  (`barcode (Γ (barcodeSheaf B)) = B`) and `barcode_sections_extension_interval`
  (`barcode (Γ (Φ (interval J))) = {J}`).
- `gradedBarcode k hp K hK i`: D2's `barcode` of the diagram `Γ (Hⁱ K)`, a multiset of
  `FiniteInterval (2 * m + 1)`. `gradedBarcode_eq_of_iso_barcodeDiagram` (any decomposition of
  `Γ (Hⁱ K)` gives it), `gradedBarcode_eq_of_iso` (isomorphic objects have equal graded barcodes
  in every degree), `gradedBarcode_eq_zero_of_isZero`, `gradedBarcode_eq_zero_of_lt` and
  `gradedBarcode_eq_zero_of_gt` (empty outside the degrees of `K`), `gradedBarcode_singleFunctor`
  (a constructible `F` placed in degree `n` has the barcode of `Γ F` in degree `n` and the empty
  barcode elsewhere).
- `exists_iso_biproduct_barcodeSheaf`: the decomposition
  `K ≅ ⨁_{i ∈ [a, b]} (barcodeSheaf k hp (gradedBarcode k hp K hK i))[-i]`, that is
  `K ≅ ⨁_i ⨁_{J ∈ gradedBarcode K i} (Φ (interval J))[-i]`, through
  `nonempty_homology_iso_barcodeSheaf` (`Hⁱ K ≅ barcodeSheaf (gradedBarcode K i)`).
- Uniqueness: `gradedBarcode_eq_of_iso_biproduct`: if
  `K ≅ ⨁_{x ∈ S} (barcodeSheaf k hp (B x))[-x]` for a finite set `S` of degrees, then
  `gradedBarcode k hp K hK i = B i` for `i ∈ S`; `gradedBarcode_eq_zero_of_iso_biproduct` gives
  the empty barcode for `i ∉ S`, and `gradedBarcode_biproduct` computes the graded barcode of such
  a sum.

The one-breakpoint fixtures in `TDA.Sheaf.RealConstructibleDerivedExamples` use
`p₁ = 0` over `ℚ`. By `gradedBarcode_pointSheaf_one`, the field at `0` (`pointSheaf`, interval
`[1, 1]`) placed in degree `1` has barcode `{[1, 1]}` in degree `1` and the empty barcode
elsewhere. `twoDegree`
is `⨁_{x ∈ [0, 1]} (barcodeSheaf (twoDegreeBarcode x))[-x]`, the field on `(-∞, 0]` (`segLeft`)
in degree `0` and the field at `0` in degree `1`, with `hasConstructibleCohomology_twoDegree`;
its graded barcode is `{segLeft}` in degree `0` (`gradedBarcode_twoDegree_zero`),
`{pointSegment}` in degree `1` (`gradedBarcode_twoDegree_one`) and empty elsewhere
(`gradedBarcode_twoDegree_of_ne`).

With rational coefficients and breakpoints `0, 1`, `nonSplitPresentation` has extended
interval sheaves `[2,5)` and `[1,4)` in degrees `0` and `1`, using strata indices. Its
differential is the identity on strata `2, 3` and zero elsewhere. The fixtures
`nonSplitPresentation_differential_nonzero`, `nonSplitPresentation_kernel_nonzero`, and
`nonSplitPresentation_cokernel_nonzero` give a nonzero differential, kernel, and cokernel,
respectively. `nonSplitPresentation_gradedBarcode` gives singleton barcodes `{[4,5)}` in
degree `0` and `{[1,2)}` in degree `1`, and empty barcodes in all other degrees.
`nonSplitPresentation_derivedSplitting` gives an isomorphism in the derived category from
the presentation to the direct sum of those interval sheaves placed in degrees `0` and `1`.

## Interval sets and stalks on the real line

`TDA.Sheaf.RealIntervalSets` works with strictly increasing breakpoints `p : Fin m → ℝ`
(`hp : StrictMono p`), the strata path `orient m` with vertices `Fin (2 * m + 1)` and, for the
sheaf statements, a field `k : Type` and `Φ = extension k hp`.

- `stratum p v`: the points of `star p v` that equal `p_i` whenever `v = 2i+1`. It is the open cell
  `star p v` for an even vertex (`stratum_of_even`) and the breakpoint `{p_i}` for the vertex `2i+1`
  (`stratum_odd`, and `stratum_odd_of_val` for any vertex `v` with `v.val = 2 * i.val + 1`, which
  rewrites at a literal vertex). Strata are nonempty (`stratum_nonempty`), ordered like their
  vertices (`lt_of_mem_stratum`: a point of the stratum `v` lies below every point of the stratum
  `u` when `v < u`), pairwise disjoint (`eq_of_mem_stratum`) and cover `ℝ` (`exists_mem_stratum`);
  the star of the stratum of `x` meets the breakpoints at most in `x`
  (`eq_of_mem_star_inter_breakpoints`).
- `intervalSet p J`: the union of the strata of the vertices of an interval `J` of the strata
  path (`mem_intervalSet`, `stratum_subset_intervalSet`). A point of the stratum `v` lies in
  `intervalSet p J` exactly when `J.alive v` (`mem_intervalSet_iff_alive`). For strictly
  increasing `p : Fin m → ℝ`, `intervalSet_injective` recovers `J : FiniteInterval (2 * m + 1)`
  from `intervalSet p J`. Every interval set is order-connected (`ordConnected_intervalSet`)
  and locally closed (`isLocallyClosed_intervalSet`). By the parities of `J.birth` and `J.death`
  it is `ℝ` (`intervalSet_eq_univ`), a single stratum (`intervalSet_eq_stratum`), a breakpoint
  (`intervalSet_eq_singleton`), `[p_i, p_j]`, `[p_i, p_j)`, `(p_i, p_j]`, `(p_i, p_j)`
  (`intervalSet_eq_Icc`, `intervalSet_eq_Ico`, `intervalSet_eq_Ioc`, `intervalSet_eq_Ioo`) or an
  unbounded interval `(-∞, p_j)`, `(-∞, p_j]`, `(p_i, ∞)`, `[p_i, ∞)` (`intervalSet_eq_Iio`,
  `intervalSet_eq_Iic`, `intervalSet_eq_Ioi`, `intervalSet_eq_Ici`).
- Stalks: for `F` constructible for the breakpoints of `p` and `x ∈ stratum p v`, the germ
  `F(star p v) ⟶ F_x` is an isomorphism (`isIso_germ_star_of_mem_stratum`, from
  `isIso_germ_of_isConstructible`); hence `(Φ M)_x ≅ M v` for a diagram `M` with
  finite-dimensional values (`nonempty_stalk_extension_iso`).
- `Φ (interval J)` is the interval sheaf of `J`, with stalk `k` exactly on `intervalSet p J`:
  `nonempty_stalk_extension_interval_iso` (`(Φ (interval J))_x ≅ k` for `x ∈ intervalSet p J`),
  `isZero_stalk_extension_interval` (the stalk is zero for `x ∉ intervalSet p J`);
  `finrank_stalk_extension_interval_of_mem` and `finrank_stalk_extension_interval_of_notMem`
  (dimension `1` on the interval set and `0` off it, from a membership hypothesis), and
  `finrank_stalk_extension_interval`, both cases as `if x ∈ intervalSet p J then 1 else 0` for an
  instance `[Decidable (x ∈ intervalSet p J)]`. `isIso_extension_interval_map`: for an arrow
  `h : v → w` of `orient m` with `v` and `w` in `J`, the restriction
  `(Φ (interval J))(star p v) ⟶ (Φ (interval J))(star p w)` is an isomorphism; read through the germ
  isomorphisms it is the cospecialisation map from the stalk at the breakpoint to the stalk at a
  point of the adjacent cell. On the diagram side, `isIso_interval_map_gen` says that an arrow
  inside `J` acts invertibly on `interval J`.

`TDA.Sheaf.RealIntervalSetsExamples` uses one breakpoint `p₁ = 0` over `ℚ`, with the intervals
`leftCell = [0, 0]`, `pointSegment = [1, 1]`, `rightCell = [2, 2]`, `segLeft = [0, 1]`,
`segRight = [1, 2]` and `wholeLine = [0, 2]`. Their interval sets are `(-∞, 0)`
(`intervalSet_leftCell`), `{0}` (`intervalSet_pointSegment`), `(0, ∞)` (`intervalSet_rightCell`),
`(-∞, 0]` (`intervalSet_segLeft`), `[0, ∞)` (`intervalSet_segRight`) and `ℝ`
(`intervalSet_wholeLine`); without breakpoints the single vertex has interval set `ℝ`
(`intervalSet_p₀`). Stalk dimensions at points on and off the interval sets:
`finrank_stalk_pointSheaf` (`1` at `0`, `0` at `1`), `finrank_stalk_leftOpen` for the interval
sheaf `leftOpen` of `[0, 0]` (`1` at `-1`, `0` at `0`), `finrank_stalk_rightClosed` (`1` at `0`,
`0` at `-1`), `finrank_stalk_wholeLineSheaf` for `wholeLineSheaf` and
`finrank_stalk_constSheaf₀` (`1` everywhere). `isIso_rightClosed_right`: for the interval sheaf
of `[1, 2]`, the restriction from `ℝ` to `(0, ∞)` is an isomorphism, while the restriction to
`(-∞, 0)` is not (`not_isIso_rightClosed_left`).

## Sections of interval sheaves over order-connected opens

`TDA.Sheaf.RealIntervalSections` computes the sections of an interval sheaf
`Φ (interval J) = (extension k hp).obj (interval (orient m) J)` over an order-connected open `U` of
the real line, for strictly increasing breakpoints `p : Fin m → ℝ`, a field `k : Type`, sheaves in
`ModuleCat.{0} k` and `I = intervalSet p J`.

- `eq_or_arrow_of_mem_star_of_mem_stratum`: a point of `star p v` in the stratum `u` has `u = v`
  or an arrow `v ⟶ u` of `orient m`.
- `isIso_germ_star_extension_interval`: for `J.alive v`, the germ
  `Φ(J)(star p v) ⟶ Φ(J)_z` is an isomorphism at every `z ∈ star p v ∩ I`.
- `injective_germ_extension_interval`: for order-connected `U` and `x ∈ U ∩ I`, the germ
  `Φ(J)(U) ⟶ Φ(J)_x` is injective; the points of the preconnected `U ∩ I` where a section has
  zero germ form an open and closed subset, and germs off `I` vanish.
- `surjective_germ_extension_interval`: if `closure I ∩ U ⊆ I` (`I ∩ U` relatively closed in the
  open `U`), the germ at `x ∈ U ∩ I` is surjective: the images of `1 ∈ k` over the stars of the
  vertices of `J` and `0` on `U \ closure I` glue to a section with nonzero germ at `x`.
- **Case (a)**, `closure I ∩ U ⊆ I`: `isIso_germ_extension_interval` (the germ at every
  `x ∈ U ∩ I` is an isomorphism), `finrank_sections_extension_interval_eq_one`
  (`finrank k (Φ(J)(U)) = 1` when moreover `(U ∩ I).Nonempty`), and
  `isIso_map_extension_interval` (restriction `Φ(J)(U) ⟶ Φ(J)(V)` is an isomorphism for
  order-connected `V ≤ U` with `closure I ∩ U ⊆ I` and a point `x ∈ V ∩ I`).
- **Case (b)**, `¬ (closure I ∩ U ⊆ I ∧ (U ∩ I).Nonempty)`: `isZero_sections_extension_interval`
  and `finrank_sections_extension_interval_eq_zero` (`Φ(J)(U) = 0`). Its two halves are
  `isZero_sections_extension_interval_of_inter_eq_empty` (`U ∩ I = ∅`, any open `U`) and
  `isZero_sections_extension_interval_of_mem_closure` (a point `y ∈ U ∩ closure I` with
  `y ∉ I`).

Cases (a) and (b) are complementary for every order-connected open, and the two dimension lemmas
take them as hypotheses.

`TDA.Sheaf.RealIntervalSectionsExamples` works over `ℚ` with the opens
`RealStratificationExamples.ioo a b = (a, b)` (`mem_ioo`), the point sheaf `pointSheaf ℚ`
(interval set `{0}`), and, for the breakpoints `q2 = (0, 1)`, the interval sheaves `sheafJco` of
`Jco` (`intervalSet_q2_Jco : [0, 1)`) and `sheafJoo` of `Joo` (`intervalSet_q2_Joo : (0, 1)`).
Dimension `1`: `finrank_pointSheaf_ioo_neg_one_one`, `finrank_Jco_ioo_neg_one_one` (with
`closure_Jco_inter_subset`), `finrank_Joo_ioo_quarter` (with `closure_Joo_inter_subset`).
Dimension `0`: `finrank_pointSheaf_ioo_one_two` (the open misses `0`), `finrank_Jco_ioo_neg_one_two`
(the open contains the boundary point `1`), `finrank_Joo_ioo_neg_one_half` (the open contains the
boundary point `0`, `zero_mem_closure_Joo`). `isIso_Jco_restrict` and `not_isIso_Joo_restrict`
are a restriction in case (a) and one from case (b) to case (a). Through the thickening formula:
`finrank_thickening_pointSheaf_ioo` (`1`), `finrank_thickening_pointSheaf_ioo_two_three` (`0`, with
`bandOpen_one_ioo_two_three`), `finrank_thickening_Joo_ioo_quarter` (`0` at radius `1`),
`finrank_thickening_eighth_Joo_ioo_quarter` (`1` at radius `1/8`, with
`bandOpen_eighth_ioo_quarter`) and `finrank_thickening_wholeLineSheaf_ioo` (`1` over every
`(a, b)`, `a < b`).

## Recognition of interval diagrams and sheaves

In `TDA.Sheaf.RealIntervalRecognition`, `nonempty_iso_interval_of_finrank` recognizes a
pointwise finite-dimensional diagram on a finite path with arbitrary orientation. Its
vertex dimensions are one on the proposed bar and zero elsewhere, and each arrow joining
two vertices of the bar is invertible. `eq_of_alive_iff` identifies finite intervals
with the same live vertices. `exists_intervalSet_of_strata` represents every nonempty
order-connected union of strata of strictly increasing real breakpoints as `intervalSet p J`.

Write `MeetsClosed I U` when `I ∩ U` is nonempty and relatively closed in the open `U`.
`nonempty_iso_extension_interval_of_sections` identifies a sheaf with
`(extension k hp).obj (interval (orient m) J)` if its sections over basic opens are
isomorphic to `k` where `MeetsClosed (intervalSet p J) U` holds, and zero elsewhere, with
invertible restrictions between any two such basic opens satisfying the predicate.

## Refinement of the breakpoints on the real line

`TDA.Sheaf.RealConstructibleRefinement` works with strictly increasing breakpoints
`p : Fin m → ℝ` and `q : Fin m' → ℝ` (`hp`, `hq`) with `hpq : breakpoints p ⊆ breakpoints q`, a
field `k : Type`, `Φ_p = extension k hp` and `Γ_q = sections k q`.

- `refinementVertex hq hpq w`: the vertex of the strata path of `p` whose stratum contains the
  stratum `w` of `q` (`stratum_subset_stratum_refinementVertex`, `refinementVertex_eq_of_mem`),
  namely `tau p` of `star q w`, a basic open for the breakpoints of `p` by `IsBasicOpen.anti`. It is
  monotone (`refinementVertex_mono`) and surjective (`refinementVertex_surjective`).
- `refineInterval hp hq hpq J`: the interval of the strata path of `q` whose vertices are those
  with refinement vertex in `J` (`alive_refineInterval`); its endpoints count the vertices of `q`
  with refinement vertex below `J.birth` and below `J.death`. It has the interval set of `J`
  (`intervalSet_refineInterval`).
- `sectionsExtensionIntervalIso : Γ_q (Φ_p (interval J)) ≅ interval (refineInterval hp hq hpq J)`:
  the interval sheaf of `J`, read on the stars of `q`, is the interval diagram of the refined
  interval; `sectionsIntervalSheafSumIso` gives the same for the interval sums
  `intervalSheafSum k hp xs`.
- Sheaf level: for `F` constructible for the breakpoints of `p`,
  `barcode_sections_eq_map_refineInterval` gives
  `barcode (Γ_q F) = (barcode (Γ_p F)).map (refineInterval hp hq hpq)`, and
  `barcode_sections_map_intervalSet_refine` gives
  `(barcode (Γ_q F)).map (intervalSet q) = (barcode (Γ_p F)).map (intervalSet p)`.
- Graded: for `K` with `hK : HasConstructibleCohomology k p K` and any
  `hK' : HasConstructibleCohomology k q K`, in every degree `i`,
  `gradedBarcode_eq_map_refineInterval`
  (`gradedBarcode k hq K hK' i = (gradedBarcode k hp K hK i).map (refineInterval hp hq hpq)`) and
  `gradedBarcode_map_intervalSet_refine`
  (`(gradedBarcode k hq K hK' i).map (intervalSet q) = (gradedBarcode k hp K hK i).map (intervalSet p)`).
- `gradedBarcodeSets k hp K hK i = (gradedBarcode k hp K hK i).map (intervalSet p)`, the graded
  barcode as a multiset of subsets of `ℝ`: invariant under refinement (`gradedBarcodeSets_refine`)
  and isomorphism (`gradedBarcodeSets_eq_of_iso`), and equal for any two breakpoint families for
  which `K` has constructible cohomology (`gradedBarcodeSets_eq`), through their common refinement
  `sortedBreakpoints (breakpoints p ∪ breakpoints q)`. `sortedBreakpoints S` lists a finite set
  `S ⊆ ℝ` in increasing order (`strictMono_sortedBreakpoints`, `breakpoints_sortedBreakpoints`).
- `hasConstructibleCohomology_sortedBreakpoints`: if `Hⁱ K` vanishes outside a finite set `T` of
  degrees and is constructible for its own finite set `S i` for `i ∈ T`, then `K` has
  constructible cohomology for `sortedBreakpoints (T.biUnion S)`.

`TDA.Sheaf.RealConstructibleRefinementExamples` refines the breakpoint-free family `p₀` by the
breakpoint `0` (`p₁`, `breakpoints_p₀_subset_p₁`) over `ℚ`. The constant sheaf `constSheaf₀` has
the single bar `[0, 0]` for `p₀` (`barcode_sections_p₀_constSheaf₀`), with interval set `ℝ`
(`map_intervalSet_barcode_sections_p₀_constSheaf₀`). The breakpoint `0` bisects this cell: the
refined interval is the whole path `[0, 2]` (`refineInterval_p₀_p₁`), and for `p₁` the constant
sheaf has the single bar `[0, 2]` (`barcode_sections_p₁_constSheaf₀`), again with interval set
`ℝ` (`map_intervalSet_barcode_sections_p₁_constSheaf₀`). Placed in degree `n`
(`hasConstructibleCohomology_constSheaf₀`), it has for `p₁` the graded barcode `{[0, 2]}` in
degree `n` and the empty barcode elsewhere (`gradedBarcode_p₁_constSheaf₀`), that is the single
bar `ℝ` in degree `n` as subsets of `ℝ` (`gradedBarcodeSets_p₁_constSheaf₀`).

## Flasque sheaves and section lifting on intervals

`TDA.Sheaf.SheafFlasque` treats sheaves of modules `X.Sheaf (ModuleCat k)` over a ring
`k : Type` on `X : TopCat.{0}`, with Mathlib's `TopCat.Sheaf.IsFlasque` (all restriction maps
are epimorphisms).

- `isFlasque_of_injective`: an injective sheaf is flasque. Its underlying presheaf is injective
  (`presheaf_isFlasque_of_injective` treats presheaves); a section over `U` is classified by a
  morphism out of the free presheaf `yoneda.obj U ⋙ ModuleCat.free k`, and for `U ≤ V` the
  induced map of free presheaves is a monomorphism (private helpers modelling Mathlib's
  `CategoryTheory.Presheaf.freeYoneda`).
- `GermSurjective k F`: every germ of `F` at `x` is the germ of a section over every open
  neighbourhood of `x`. It holds for flasque sheaves (`germSurjective_of_isFlasque`), hence for
  injective ones (`germSurjective_of_injective`), and passes to quotients
  (`germSurjective_of_epi`).
- `exists_local_preimage_of_exact`: along an exact complex `X₁ ⟶ X₂ ⟶ X₃`, a section of `X₂`
  that maps to zero comes from `X₁` near every point.
- Restriction identities on sections: `presheaf_map_map_apply`, `sheafHom_naturality_apply`,
  `shortComplex_g_f_apply`, and `exists_glue₂`, which glues two sections that agree on the
  intersection of their opens.

`TDA.Sheaf.IntervalSections` works on a subspace `S ⊆ ℝ`, as `TopCat.of S`, with the opens
`openIoo S p q = S ∩ (p, q)` (`mem_openIoo`, `openIoo_le_openIoo`, `exists_openIoo_le`). The ring is
`k : Type`, sheaves take values in `ModuleCat.{0} k`, and all spaces are in `TopCat.{0}`. Let
`X₁ ⟶ X₂ ⟶ X₃` be exact and let `s` be a global section of `X₃` that lifts to `X₂` near every point.

- `exists_glue_monotone` (any `X : TopCat.{0}`): compatible sections over an increasing sequence
  of opens glue to a section over their union.
- `exists_section_lift_extend_right` (order-connected `S`, `X₁` germ-surjective on the opens whose
  points lie above `a'`): for `l < a' < a` with `a' ∈ S` and `b ∈ S`, a lift of `s` over
  `openIoo S l a` extends to a lift over `openIoo S l t` for some `t > b`, unchanged over
  `openIoo S l a'`. `exists_section_lift_extend` is the case of a germ-surjective `X₁`.
- `exists_section_lift_extend_left` (order-connected `S`, `X₁` germ-surjective on the opens whose
  points lie below `a'`): for `a < a' < r` with `a' ∈ S` and `b ∈ S`, a lift over
  `openIoo S a r` extends to a lift over `openIoo S t r` for some `t < b`, unchanged over
  `openIoo S a' r`. Both directions are one proof, for a coordinate `x` or `-x`.
- `exists_section_lift_ordConnected` (order-connected `S`, `X₁` germ-surjective on the opens
  avoiding a point `c`): `s` lifts to a global section of `X₂`. It covers open, half-open,
  closed and unbounded intervals and `ℝ`; the lift is swept to both sides of a base point (`c`
  when `c ∈ S`) along cofinal increasing sequences and glued near the base point.
- `sections_exact_ordConnected`: for `L₀ ⟶ L₁ ⟶ L₂ ⟶ L₃` on an order-connected `S`, exact at `L₁`
  and `L₂` with `L₀` germ-surjective on the opens avoiding `c`, global sections are exact at
  `Γ(L₂)`.
- `exists_section_lift_Icc` and `sections_exact_Icc`: the cases `S = [u, v]` with a
  germ-surjective first term, for all `u` and `v` (the empty interval included).

`TDA.Sheaf.IntervalSectionsExamples` works over `ℚ` on `I01 = [0, 1]`: the skyscraper `sky` at
`mid = 1/2` is flasque and germ-surjective (`sky_isFlasque`, `germSurjective_sky`); an
injective sheaf `Injective.under F` is flasque (`isFlasque_under`) and the cokernel of
`Injective.ι F` is germ-surjective (`germSurjective_cokernel_ι`); for the constant sheaf `K`,
every global section lifts along `sky ⊞ K ⟶ K` (`constant_section_lift` from
`sections_exact_Icc`, `constant_section_lift_of_local` from `exists_section_lift_Icc`); and the
lifting statement holds on the empty interval `[1, 0]` (`empty_section_lift`). On an
order-connected `S`, with the skyscraper `skyAt x` (germ-surjective, `germSurjective_skyAt`) and
the constant sheaf `KS S`, every global section of `KS S` lifts along `skyAt x ⊞ KS S ⟶ KS S`
from its local lifts (`section_lift_of_local`, through `exists_section_lift_ordConnected`) and
by exactness (`section_lift_of_exact`, through `sections_exact_ordConnected`); the open interval
`(0, 1)` with `midIoo = 1/2` (`section_lift_Ioo`, `section_lift_exact_Ioo`) and the half-line
`[0, ∞)` with `zeroIci = 0` (`section_lift_Ici`, `section_lift_exact_Ici`) are instances.

## Derived sections on opens

`TDA.Sheaf.OpenDerivedSections` works with a ring `k : Type`, spaces in universe zero,
and derived categories supplied as instance arguments. `openSections k U` evaluates
a sheaf at `U`, and `openSectionsRestr k h` restricts along `h : V ≤ U`.
Evaluation is left exact (`openSections_preservesFiniteLimits`) and additive
(`openSections_additive`).
At the point it also preserves finite colimits
(`openSections_point_preservesFiniteColimits`).

- `derivedSections k U` derives evaluation on the bounded below derived category.
  `derivedSectionsRestr k h` derives ordinary restriction. The laws are
  `derivedSectionsRestr_id` and `derivedSectionsRestr_comp`.
  The comparison from termwise sections intertwines restrictions by
  `derivedSectionsRestr_fac_app`.
- `derivedSectionsH0Iso k U` identifies the degree-zero cohomology of derived sections
  of a sheaf placed in degree zero with its ordinary sections, naturally in the sheaf.
  The identification commutes with restriction by `derivedSectionsH0Iso_restrict`.
  `acyclicClass_openSections` and `isIso_derivedSections_comparison_of_isFlasque`
  compute derived sections by taking sections termwise on a bounded below flasque model.
- `derivedGlobalSectionsIso` identifies sections over the whole space with the derived
  direct image to the point followed by evaluation there. `derivedSectionsOpenIso k U`
  identifies sections over `U` with derived global sections after derived inverse image
  to the open subspace.
- `derivedSectionsPushforwardIso k f I` identifies derived sections of `Rf_*` over
  `I` with derived sections over `f⁻¹ I`. Its inverse satisfies the termwise comparison
  formula `derivedSectionsPushforwardIso_inv_fac_app`. The isomorphism commutes with
  restriction by `derivedSectionsPushforwardIso_restrict` and with
  `pushforwardPlusCompIso` by `derivedSectionsPushforwardIso_comp`.
  Postcomposition forms are `derivedSectionsRestr_comp_assoc`,
  `derivedSectionsRestr_fac_app_assoc`, `derivedSectionsH0Iso_restrict_assoc`,
  `derivedSectionsPushforwardIso_inv_fac_app_assoc`, and
  `derivedSectionsPushforwardIso_restrict_assoc`.

`TDA.Sheaf.RightDerivedHomologyNaturality` gives the underlying comparison
`singlePlusFunctorCompIso_inv_app_ι_map`, the single-complex composition law
`singlePlusFunctorCompIso_inv_app_comp`, the induced comparison
`singleRightDerivedComparison_naturality` on derived single objects, and
`homologyZero_single_comparison_naturality` after taking degree-zero homology.

The fixtures in `TDA.Sheaf.OpenDerivedSectionsExamples` compute the degree-zero and higher
cohomology of the constant rational sheaf on order-connected real opens and exercise
restriction and the affine segment height comparison.

### Mayer–Vietoris for two open sets

For opens `U`, `V` and a bounded below derived sheaf of modules over a ring `k`,
`TDA.Sheaf.OpenMayerVietoris` gives the sequence

```text
Hⁱ(U ∪ V) → Hⁱ(U) ⊕ Hⁱ(V) → Hⁱ(U ∩ V) → Hⁱ⁺¹(U ∪ V) → Hⁱ⁺¹(U) ⊕ Hⁱ⁺¹(V) → Hⁱ⁺¹(U ∩ V).
```

Here `openCohomology` is the cohomology of derived sections and `openCohomologyRestr`
is restriction. The first two maps are `openMVPair`, the pair of restrictions, and
`openMVDifference`, left restriction minus right restriction. The connecting map
`openMVδ` is natural in the derived sheaf by `openMVδ_naturality`. For every integer
degree, `openMV_exact` gives exactness at the four interior terms displayed above.
For a rational derived sheaf `P`, use `have hex := openMV_exact ℚ U V P 0` to obtain the
exactness statement for degrees zero and one.

On a termwise flasque complex, `openMVSequence_shortExact` makes `openMVSequence`
a short exact sequence of section complexes. On a bounded below flasque model,
`isIso_openCohomologyComparison` identifies the cohomology of termwise sections with
derived-section cohomology. Under `openCohomologyComparison`, `openMVδ_fac` identifies
the boundary with `ShortComplex.ShortExact.δ`. The postcomposition forms are
`openMVδ_fac_assoc` and `openMVδ_naturality_assoc`.

### Comparison with the singular interval sequence

Let `f : X ⟶ realLine`, let `k` be a field, and write `P = Rf_* k_X`. Suppose that
`X` is R₁, every open of `X` is paracompact, and the contractible opens form a basis.
For an interval square `Q`, `intervalSectionsDualIso` evaluates derived-section
cohomology against singular homology of the preimage. The map
`intervalSectionsDualBiprodIso` uses the direct sum of the two evaluation pairings.
All interval declarations in this comparison belong to `TDA.Sheaf.SingularCochains`.

- On the northeast, side and southwest windows, the three maps are
  `intervalSectionsMVPair`, `intervalSectionsMVDifference`, and `intervalSectionsMVδ`.
  The formulas `intervalSectionsMVPair_fac` and `intervalSectionsMVDifference_fac`
  identify the corner maps with the union and intersection maps.
  Under evaluation the pair is the transpose of `intervalMVSumMap`, and the difference
  is the transpose of `intervalMVInterMap`, whose components are the first inclusion
  and the negative of the second. The equations are `intervalSectionsDualIso_pair`
  and `intervalSectionsDualIso_difference`.
- For an overlap class ξ in degree `n` and a union class z in degree `n + 1`,
  `intervalSectionsDualIso_boundary_apply` gives ⟨δξ, z⟩ = ⟨ξ, δz⟩. The morphism form
  is `intervalSectionsDualIso_boundary`. For a finite realization with a vertex height,
  `heightIntervalDualIso_boundary_apply` gives this equation under `heightIntervalDualIso`.
- `TDA.Sheaf.openMVδ_swap` negates the boundary under the canonical restrictions
  for the exchanged opens. On an interval square, `intervalSectionsMVδ_swap` expresses
  this negation on the same two corners. `intervalSectionsDualIso_restrict` transposes
  interval inclusions, and `intervalSectionsMVδ_restrict` commutes with restriction
  along an inclusion of squares.
- The postcomposition forms are `openMVδ_swap_assoc`, `intervalSectionsDualIso_pair_assoc`,
  `intervalSectionsDualIso_difference_assoc`, `intervalSectionsDualIso_boundary_assoc`,
  `intervalSectionsDualIso_restrict_assoc`, and `intervalSectionsMVδ_restrict_assoc`.

The model calculation uses `flasque_resolutionPlus`, the extension-by-zero comparison
`mapExtendIso` and its naturality `mapExtendIso_naturality`.
`derivedSectionsCochainIso_inv` gives the map from ordinary singular cochains through
sheafification to derived cohomology.

Over ℚ, take the imaginary-part height on the unit circle. Its overlap `|Im| < 1/2`
has a positive-real and a negative-real component. In the Reeb circle example,
`positiveComponentFunctional` evaluates to one on `[1] − [−1]` by
`overlapClassDiff_comp_positiveComponentFunctional`. In
`TDA.Sheaf.SingularCochains.Examples`, `circleIntervalDualIso` gives the evaluation
isomorphism on these intervals. For the cohomology class `positiveOverlapClass`,
`circle_boundary_pairing_one` gives a degree-one lift of the difference on which both
boundary pairings equal one.

### Covariant interval homology

For a finite realization and an affine interpolation of vertex heights,
`BandConvolution.finiteDimensional_realizationHeight_window` gives finite-dimensional
cohomology over each order-connected open in every integer degree. The closed-face induction
applies to bounded windows, rays, the empty window, and the whole line.
`finite_intervalSingularHomology_realizationHeight` gives finite singular homology in every
natural degree by applying field duality to this calculation.

In `TDA.Sheaf.SingularCochains`, `intervalDerivedSections` restricts the derived sections of
a sheaf along interval inclusions. Taking degree-`n` cohomology and then the field dual gives
the covariant functor `intervalSectionDual`. Under the hypotheses of the singular comparison,
`intervalHomologyEvaluation` maps interval homology naturally to this functor.
`intervalHomologyEvaluation_apply` evaluates a section class on the given homology class.
For homology reflexive on each window, `intervalHomologySectionDualIso` is a natural
isomorphism with forward transformation `intervalHomologySectionDualIso_hom`.
For a finite PL height, `heightIntervalHomologyIso` supplies the isomorphism in every degree.
`heightIntervalHomologyIso_hom` identifies its forward map in the squares below.
Its evaluation formula `heightIntervalHomologyIso_apply` uses `heightIntervalDualIso`.

- `intervalHomologyEvaluation_boundary` identifies the singular boundary from the union to
  the overlap with the transpose of the derived-sections boundary, with coefficient +1.
  `intervalHomologyEvaluation_sum` and `intervalHomologyEvaluation_inter` identify the sum
  and signed overlap inclusion with the transposes of the pair and difference. The middle
  comparison is `intervalHomologyPiecesEvaluation`, invertible for finite-dimensional pieces
  by `isIso_intervalHomologyPiecesEvaluation`.
- `intervalSectionsPerturbation` restricts sections along the inclusion of the source
  preimage in the target preimage of the thickened interval. By
  `intervalHomologyEvaluation_perturbation`, its transpose corresponds to the E2 witness.
  Applying the formula to `perturbationBound_symm` gives the reverse witness.
- The postcomposition forms are `intervalHomologyEvaluation_boundary_assoc`,
  `intervalHomologyEvaluation_sum_assoc`, `intervalHomologyEvaluation_inter_assoc`, and
  `intervalHomologyEvaluation_perturbation_assoc`.

## Cohomology of compact intervals

Let `k : Type` be a ring. `pt` is the one-point space in `TopCat.{0}` and `toPt X : X ⟶ pt`
the unique map. For `X : TopCat.{0}` and a sheaf `G` of `k`-modules on `X`, `Hⁱ(X; G)` is
`(DerivedCategory.Plus.homologyFunctor _ i).obj ((pushforwardPlus k (toPt X)).obj
((DerivedCategory.Plus.singleFunctor _ 0).obj G))`, a sheaf of `k`-modules on `pt`. Derived
categories are instance arguments.

`TDA.Sheaf.StalkPullback`, for a continuous `f : X ⟶ Y` and a sheaf `F` of `k`-modules on `Y`:

- `stalkPullbackSheafIso k f F x : F_{f x} ≅ (f⁻¹ F)_x`, the stalk of the sheaf inverse image
  `TopCat.Sheaf.pullback (ModuleCat k) f`.
- `stalkPullbackSheafIso_unit` (elementwise) and `germ_stalkPullbackSheafIso_hom`: the germ at
  `f x` of a section over `V` goes to the germ at `x` of its image under the adjunction unit
  `F ⟶ f_* f⁻¹ F`. `pullbackPushforwardAdjunction_unit_app_hom` describes that unit through the
  presheaf adjunction and sheafification.
- `stalkPullbackSheafIso_hom_naturality` (with `_assoc`): for `φ : F ⟶ G`, the stalk map of `φ`
  at `f x` corresponds to the stalk map of `f⁻¹ φ` at `x`. `stalkPullbackSheafNatIso k f x` is
  the natural isomorphism `Sheaf.forget ⋙ stalkFunctor (f x) ≅ f⁻¹ ⋙ Sheaf.forget ⋙
  stalkFunctor x` of functors `Sh Y ⥤ ModuleCat k`, with components `stalkPullbackSheafNatIso_app`.
- `pullbackSectionsIso k hf V`: for an open embedding `f` (`hf : IsOpenEmbedding f`) and an open
  `V` of `X`, `Γ(V, f⁻¹ F) ≅ F(f(V))`, naturally in `F` (from Mathlib's
  `IsOpenEmbedding.sheafPullbackIso`, the inverse image along an open embedding as precomposition
  with the image of opens). `pullbackOpenSectionsIso k U` is the inclusion `U.inclusion'` of an
  open `U` with `V` the whole of `U`: `Γ(ι⁻¹ F) ≅ F(U)`.
- `pullbackUnitRes k f G hWB : G(B) ⟶ (f⁻¹ G)(W)`, for opens `W` of `X` and `B` of `Y` with
  `hWB : W ≤ f⁻¹ B`: the adjunction unit on sections over `B` followed by restriction to `W`. Its
  germ at `x ∈ W` is the germ at `f x` read through `stalkPullbackSheafIso`
  (`germ_pullbackUnitRes`); it is natural in `G` (`pullbackUnitRes_naturality`) and compatible
  with restriction to `W' ≤ W`, `B' ≤ B` with `W' ≤ f⁻¹ B'` (`pullbackUnitRes_map`). If every
  point of `B` is `f x` for some `x ∈ W`, it is injective (`injective_pullbackUnitRes`). If
  moreover `f '' O` is open for every open `O ≤ W` and every fibre `W ∩ f⁻¹ {y}`, `y ∈ B`, is
  preconnected, it is surjective (`surjective_pullbackUnitRes`): local representatives of a
  section of `f⁻¹ G` have locally constant germs along each fibre, so they agree on the overlaps
  of their open images and glue over `B`. Hence `bijective_pullbackUnitRes` and
  `isIso_pullbackUnitRes`.

`TDA.Sheaf.DerivedStalks`: `isIso_iff_isIso_stalk_homology φ`, for a morphism `φ` of
`DerivedCategory.Plus (X.Sheaf (ModuleCat k))`: `φ` is an isomorphism if and only if, for every
`i : ℤ` and `x : X`, the stalk at `x` of the homology sheaf map `Hⁱ(φ)` is an isomorphism. It
combines `DerivedCategory.Plus.isIso_iff` with `TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso`.
It is stated for `X : TopCat.{0}`, `ModuleCat.{0} k` and `k : Type`, as in the rest of this
area.

`TDA.Sheaf.DerivedStalksExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance. `shift` is the translation `x ↦ x + 1` of `realLine`, a homeomorphism (`isIso_shift`);
`skyR` is the skyscraper at `1` with value `ℚ` and `skyShift` its inverse image along `shift`.
The stalk of `skyShift` at `0` is `ℚ` (`stalk_skyShift_zero`) and at `5` is zero
(`isZero_stalk_skyShift_five`); `stalk_skyShift_naturality` is naturality at `2 • 𝟙 skyR`; and
the stalk maps of the homology sheaf maps of the derived unit of `shift` at `skyR` are
isomorphisms (`isIso_stalk_homology_derivedUnit_shift`).

`TDA.Sheaf.PointSheaf`:

- `germ_top_bijective`: for a sheaf on `pt`, the germ map from global sections is bijective.
  Hence `exact_of_sections_top` (a complex on `pt` is exact when its global sections are) and
  `isIso_of_bijective_app_top` (a morphism bijective on global sections is an isomorphism).
- `constSh k X N := (toPt X)⁻¹ N` for `N : pt.Sheaf (ModuleCat k)`; `germSurjective_constSh`:
  every germ is the germ of a global section.

`TDA.Sheaf.RightDerivedHomology`, for an additive `F : C ⥤ D`, `C` with enough injectives:

- `homologyRightDerivedIsoOfInjective F K i : Hⁱ(RF(K)) ≅ Hⁱ(F K)` for a bounded below complex
  `K` of injective objects, and `homologyRightDerivedIsoOfQuasiIso F j i` through a
  quasi-isomorphism `j : K₀ ⟶ K` to such a complex.
- `isIso_Q_map_comp_rightDerivedFunctorPlusUnit`: for a quasi-isomorphism `j : A ⟶ B` to a
  bounded below complex of injective objects, `Q u` followed by the comparison
  `F A ⟶ RF(A)` is invertible when `u ≫ F j` is a quasi-isomorphism.
- `singlePlus n X`, the object `X` in degree `n` as a bounded below complex, and
  `singleFunctorIsoQ n X` comparing it with `DerivedCategory.Plus.singleFunctor _ n`.
- Natural in `X`: `singlePlusFunctor C n : C ⥤ CochainComplex.Plus C` (value `singlePlus n X`),
  `singleFunctorIsoCompQPlus C n : DerivedCategory.Plus.singleFunctor C n ≅
  singlePlusFunctor C n ⋙ Q`, and `singlePlusFunctorCompIso F n` commuting `singlePlusFunctor` with
  `F` applied termwise. `singleRightDerivedFunctorPlusComparison F n :
  F ⋙ singleFunctor D n ⟶ singleFunctor C n ⋙ RF` is the comparison `F.rightDerivedFunctorPlusUnit`
  at the single complexes (`singleRightDerivedFunctorPlusComparison_app`); for an exact `F` it is
  invertible (`isIso_singleRightDerivedFunctorPlusComparison`), and
  `singleRightDerivedFunctorPlusIso F n` is the natural form of `rightDerivedFunctorPlusSingleIso`.
- **Degree `0` of a left exact functor.** For `F` additive with `PreservesFiniteLimits F`,
  `homologyZeroRightDerivedSingleIso F : singleFunctor C 0 ⋙ RF ⋙ homologyFunctor D 0 ≅ F`, that is
  `H⁰(RF(X[0])) ≅ F X` naturally in `X`. Its inverse (`homologyZeroRightDerivedSingleIso_inv`) is
  `toHomologyZeroRightDerivedSingle F`, whose component at `X` is
  `F X ≅ H⁰((F X)[0])` (`singleFunctorCompHomologyFunctorIsoPlus`) followed by `H⁰` of the
  comparison (`toHomologyZeroRightDerivedSingle_app`); it is invertible
  (`isIso_toHomologyZeroRightDerivedSingle`) because `F` keeps a quasi-isomorphism in degree `0`
  between complexes concentrated in degrees `≥ 0` a quasi-isomorphism in degree `0`
  (`quasiIsoAt_zero_map_of_preservesFiniteLimits`), applied to an injective resolution
  `X[0] ⟶ I` (`isIso_homologyFunctor_map_rightDerivedFunctorPlusUnit_app`).

`TDA.Sheaf.IntervalCohomology`, on an order-connected `S ⊆ ℝ` as `TopCat.of S`:

- `isZero_H_ordConnected`: `Hⁱ(S; G) = 0` for `2 ≤ i` and every sheaf `G`.
- `isZero_H_of_germSurjective`: `Hⁱ(S; G) = 0` for `1 ≤ i` and `G` germ-surjective.
- `isZero_H_constSh_ordConnected`: `Hⁱ(S; constSh k _ N) = 0` for `1 ≤ i`.

On `[u, v]` as `TopCat.of (Set.Icc u v)`:

- `isZero_H_Icc`: `Hⁱ([u, v]; G) = 0` for `2 ≤ i`, every sheaf `G` and all `u`, `v`.
- `isZero_H_constSh_Icc`: `Hⁱ([u, v]; constSh k _ N) = 0` for `1 ≤ i`, all `u`, `v`.
- `isIso_unit_constSh_Icc` (`u ≤ v`): the adjunction unit `N ⟶ (toPt _)_* constSh k _ N` is an
  isomorphism.
- `isIso_derivedUnit_toPt_Icc` (`u ≤ v`): the derived unit `derivedUnit k (toPt _)` is an
  isomorphism at `N` in degree `0`, for every sheaf `N` of `k`-modules on `pt`.

The proofs read `Hⁱ` off an injective resolution, and use `sections_exact_ordConnected` with
`germSurjective_of_injective` in degrees `≥ 2` and `germSurjective_constSh` in degree `1`; `H⁰`
of a constant sheaf follows from the connectedness of `[u, v]`.

`TDA.Sheaf.IntervalCohomologyExamples` works over `ℚ` with `HasDerivedCategory.standard` as a
local instance. With `kpt`, the sheaf on `pt` with value `ℚ`, the derived unit on `I01 = [0, 1]`
is an isomorphism (`isIso_derivedUnit_kpt`), giving `H⁰([0, 1]; constSh kpt) ≅ kpt`
(`H0_constSh_kpt`) and `H¹ = 0` (`isZero_H1_constSh_kpt`); the same unit statement holds on
`[1, 1]` (`isIso_derivedUnit_kpt_singleton`). `H²` vanishes for the skyscraper `sky` at `1/2`
(`isZero_H2_sky`) and for every sheaf on the empty interval `[1, 0]` (`isZero_H2_empty`). The
stalk of `constSh kpt` at `1/2` is `ℚ` (`stalk_constSh_kpt`).

`TDA.Sheaf.IntervalFibre` transports cohomology along homeomorphisms and applies it to the
fibres of the band projection `BandConvolution.q a`:

- `rightDerivedFunctorPlusSingleIso F n A` (in `TDA.Sheaf.RightDerivedHomology`): for an exact
  functor `F`, the right derived functor on `D⁺` sends `A` in degree `n` to `F A` in degree `n`.
- `comp_toPt h : h ≫ toPt Y = toPt X`.
- `H_iso_of_homeo h G i : Hⁱ(X; G) ≅ Hⁱ(Y; h_* G)` for a homeomorphism `h : X ⟶ Y`, through
  `pushforwardPlusCompIso k h (toPt Y)` and `rightDerivedFunctorPlusSingleIso` for the
  equivalence `h_*`.
- `isIso_derivedUnit_toPt_app_of_homeo h M`: the derived unit of `toPt X` is invertible at `M`
  when that of `toPt Y` is (`derivedUnit_comp_app'`).
- `isIso_toPt_Icc_self u` (an instance): `[u, u]` is homeomorphic to the point; hence
  `isIso_derivedUnit_toPt_Icc_self`, the derived unit of `toPt` on `[u, u]` is invertible.
- `BandConvolution.fibre a y` is the fibre `(q a)⁻¹ {y}` as a `TopCat.{0}`, and
  `fibreHomeo a y : (q a)⁻¹ {y} ≃ₜ [y - a, y + a]` is the first coordinate
  (`coe_fibreHomeo_apply`); `fibreIso a y` is the isomorphism in `TopCat`, with
  `fibreIso_toPt`.
- `isZero_H_fibre`: `Hⁱ((q a)⁻¹ {y}; G) = 0` for `2 ≤ i`, every sheaf `G` and all `a`, `y`.
- `isIso_derivedUnit_toPt_fibre` (`0 ≤ a`): the derived unit `N ⟶ RΓ((q a)⁻¹ {y}; constSh N)`
  is an isomorphism for every sheaf `N` of `k`-modules on `pt`.

`TDA.Sheaf.IntervalFibreExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance. `fibreHomeo 1 0` sends `half = (1/2, 0)` to `1/2` (`fibreHomeo_half`), and the fibre of
`q (-1)` is empty (`isEmpty_fibre_neg`). On the fibre `(q 1)⁻¹ {0} ≅ [-1, 1]` the derived unit at
`kpt` is an isomorphism (`isIso_derivedUnit_kpt_fibre`), so `H⁰ ≅ kpt` (`H0_constSh_kpt_fibre`);
the same unit statement holds on the one-point fibre `(q 0)⁻¹ {y}`
(`isIso_derivedUnit_kpt_fibre_zero`), and on `[2, 2]` the derived unit of `toPt` is invertible
(`isIso_derivedUnit_Icc_two`). For the skyscraper `skyHalf` at `half`, `H²` vanishes
(`isZero_H2_skyHalf`) and `H¹` is transported to `[-1, 1]` (`H1_skyHalf_iso`).

## Flasque acyclicity

`TDA.Sheaf.FlasqueAcyclic` treats sheaves of modules `X.Sheaf (ModuleCat k)` over a ring
`k : Type` on `X : TopCat.{0}`. At the pinned Mathlib, `TopCat.Sheaf.IsFlasque.epi_of_shortExact`
and its corollary are stated for sheaves of abelian groups only.

- `sections_exact_of_left_exact`: along an exact complex `X₁ ⟶ X₂ ⟶ X₃` with `X₁ ⟶ X₂` a
  monomorphism, a section of `X₂` over `U` that maps to zero comes from `X₁` over `U`.
- `epi_of_shortExact`: for a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `X₁` flasque,
  `X₂(U) ⟶ X₃(U)` is an epimorphism (surjective) for every open `U` (Mathlib's Zorn argument).
- `isFlasque_of_shortExact`: if `X₁` and `X₂` are flasque, so is `X₃`.
- `isFlasque_of_iso`, `isFlasque_of_isZero`, `isFlasque_of_id_eq_add` (a sheaf with
  `𝟙 = p₁ ≫ i₁ + p₂ ≫ i₂` through flasque sheaves) and the instance `isFlasque_biprod`.
- `preservesFiniteLimits_pushforward`: the direct image `f_*` is left exact.
- `pushforward_shortExact_of_isFlasque`: for a continuous `f`, `f_*` keeps a short exact sequence
  with flasque first term short exact.
- `acyclicClass_isFlasque`: flasque sheaves form an `AcyclicClass` for `f_*`; the next three
  statements are its instances of the general ones below.
- `acyclic_pushforward_of_isFlasque`: `f_*` keeps a bounded below acyclic complex of flasque
  sheaves acyclic; `quasiIso_pushforward_of_isFlasque`: `f_*` keeps a quasi-isomorphism between
  bounded below complexes of flasque sheaves a quasi-isomorphism.
- `isIso_rightDerivedFunctorPlusUnit_app_of_isFlasque`: for a bounded below complex `K` of
  flasque sheaves (`CochainComplex.Plus`), the comparison `f_* K ⟶ Rf_* K` on `D⁺` is an
  isomorphism; `isIso_rightDerivedFunctorPlusUnit_app_toPt_of_isFlasque` is the case
  `f = toPt X` of global sections.

`TDA.Sheaf.AcyclicClass` states the mechanism for any additive left exact `F : A ⥤ B` between
abelian categories. `AcyclicClass F P` asks that the class `P` contain zero objects and injective
objects, be closed under cokernels of short exact sequences and under objects `Z` with
`𝟙 Z = p₁ ≫ i₁ + p₂ ≫ i₂` through members, and that `F` keep short exact sequences with first term
in `P` short exact. Then:

- `acyclic_map_of_acyclicClass`: `F` keeps a bounded below acyclic complex of objects of `P`
  acyclic (its cycle objects lie in `P`);
- `quasiIso_map_of_acyclicClass`: `F` keeps a quasi-isomorphism between bounded below complexes
  of objects of `P` a quasi-isomorphism (through the mapping cone);
- `isIso_rightDerivedFunctorPlusUnit_app_of_acyclicClass`: for a bounded below complex `K` of
  objects of `P`, the comparison `F K ⟶ RF(K)` on `D⁺` is an isomorphism (`A` with enough
  injectives).

`TDA.Sheaf.IntervalAcyclic` gives the second instance, germ-surjective sheaves for global sections
on a compact interval:

- `germ_pullback_surjective`: for a continuous `i : K ⟶ X`, an open `V` of `K` containing `x`
  and an open `W` of `X` with `V ≤ i⁻¹ W`, if every germ of `G` at `i x` is the germ of a section
  over `W`, then every germ of `i⁻¹ G` at `x` is the germ of a section over `V`.
- `germSurjective_pullback`: for any continuous `i`, the inverse image `i⁻¹ G` of a
  germ-surjective sheaf is germ-surjective (the case `W = X`); `germSurjective_pullback_of_isFlasque` is the case of
  a flasque (for instance injective) sheaf.
- `germSurjective_of_id_eq_add`: a sheaf with `𝟙 = p₁ ≫ i₁ + p₂ ≫ i₂` through germ-surjective
  sheaves is germ-surjective.
- `pushforward_toPt_shortExact_Icc`: on `[u, v]`, global sections keep a short exact sequence
  with germ-surjective first term short exact (`exists_section_lift_Icc`).
- `acyclicClass_germSurjective_Icc u v`: germ-surjective sheaves form an `AcyclicClass` for
  `(toPt [u, v])_*`; hence `isIso_rightDerivedFunctorPlusUnit_app_toPt_Icc_of_germSurjective`:
  bounded below complexes of germ-surjective sheaves compute `RΓ([u, v]; -)`.
- `isZero_H_Icc_of_germSurjective` (in `TDA.Sheaf.IntervalCohomology`): `Hⁱ([u, v]; G) = 0` for
  `1 ≤ i` and `G` germ-surjective; with it, `isZero_H_Icc_pullback_of_isFlasque`:
  `Hⁱ([u, v]; ι⁻¹ I) = 0` for `1 ≤ i`, a flasque sheaf `I` on any space and any continuous
  `ι : [u, v] ⟶ X`.
- `isIso_derivedUnit_Icc`: for `u ≤ v`, the derived unit
  `𝟭 ⟶ (toPt [u, v])⁻¹ ⋙ RΓ([u, v]; -)` of `D⁺(Sh pt)` is an isomorphism. On a complex `K` the
  unit is the termwise isomorphism `K ⟶ Γ([u, v]; constSh K)` (`isIso_unit_constSh_Icc`), and the
  constant terms are germ-surjective, so they compute `RΓ([u, v]; -)`. `isIso_derivedUnit_toPt_Icc`
  (in `TDA.Sheaf.IntervalCohomology`) is its value at a sheaf placed in degree `0`.

`TDA.Sheaf.FlasqueAcyclicExamples` works over `ℚ` on `I01 = [0, 1]` with
`HasDerivedCategory.standard` as a local instance. For the skyscraper `sky` at `1/2` and its
embedding into `Injective.under sky`, the cokernel sequence `embSc` is short exact
(`embSc_shortExact`); sections surject onto the cokernel over every open
(`surjective_cokernel_π`), the cokernel is flasque (`isFlasque_cokernel`) and global sections
keep `embSc` short exact (`shortExact_pushforward_embSc`). For `skyPlus = singlePlus 0 sky`, the
comparison is an isomorphism along the inclusion `ι : [0, 1] ⟶ ℝ` (`isIso_unit_skyPlus_ι`) and
for global sections (`isIso_unit_skyPlus_toPt`).

## Derived base change

`TDA.Sheaf.BaseChange` completes the derived inverse and direct images of
`TDA.Sheaf.DerivedPlus` to an adjunction on `D⁺` and builds the base-change morphism of a
commutative square as a mate. Sheaves are sheaves of `k`-modules over a ring `k : Type` on spaces
in `TopCat.{0}`; each derived category is an instance argument
`[HasDerivedCategory (X.Sheaf (ModuleCat k))]`.

- `isRightDerivedFunctor_rightDerivedFunctorPlus_comp` (instance): for an additive `F` out of an
  abelian category with enough injectives and any functor `H` on `D⁺`, `RF ⋙ H` is the right
  derived functor of `F ⋙ Q ⋙ H` (an absolute derived functor).
- `pullbackPushforwardAdjunctionPlus`: the sheaf adjunction `f⁻¹ ⊣ f_*` on bounded below
  complexes, termwise. `isLeftDerivedFunctor_pullbackPlus` (instance): `f⁻¹` on `D⁺` is also the
  left derived functor of the termwise inverse image.
- `derivedCounit k f : Rf_* ⋙ f⁻¹ ⟶ 𝟭`, characterised on `Q K` by `derivedCounit_fac_app`, and
  `derivedAdjunction k f : f⁻¹ ⊣ Rf_*`, whose unit is `derivedUnit k f` and whose counit is
  `derivedCounit k f` (Mathlib's `Adjunction.derived'`; `derivedAdjunction_unit`,
  `derivedAdjunction_counit`). `isIso_derivedCounit` (instance): the counit is invertible along
  a homeomorphism. `pullbackPushforwardAdjunctionPlus_unit` and
  `pullbackPushforwardAdjunctionPlus_counit_app_hom_f` describe the termwise adjunction.
- For `w : g' ≫ f = f' ≫ g` (`f : X ⟶ Y`, `g : Y' ⟶ Y`, `f' : X' ⟶ Y'`, `g' : X' ⟶ X`),
  `pullbackPlusSquare k w : g⁻¹ ⋙ f'⁻¹ ⟶ f⁻¹ ⋙ g'⁻¹` is the isomorphism of inverse images
  (`pullbackPlusCompIso` and `w`), and `baseChange k w : Rf_* ⋙ g⁻¹ ⟶ g'⁻¹ ⋙ Rf'_*` (that is,
  `g⁻¹ ∘ Rf_* ⟶ Rf'_* ∘ g'⁻¹`) is its mate (`mateEquiv`) for the derived adjunctions of `f` and `f'`
  (`baseChange_eq`; `isIso_pullbackPlusSquare`). `baseChange_app` gives its components (unit of
  `f'`, `pullbackPlusSquare`, counit of `f`), `derivedUnit_baseChange` the mate characterisation,
  `baseChange_naturality` its naturality, and `isIso_baseChange_of_isIso` its invertibility when `f`
  and `f'` are homeomorphisms; it is an instance, so `inferInstance` proves
  `IsIso (baseChange k w)`. The `@[reassoc]` forms `derivedCounit_fac_app_assoc`,
  `derivedUnit_baseChange_assoc` and `baseChange_naturality_assoc` are generated.

`TDA.Sheaf.BaseChangeExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance: the base change of the identity square on `ℝ` is an isomorphism
(`isIso_baseChange_id`), and so is that of the square `ι_square : ι ≫ 𝟙 = 𝟙 ≫ ι` for the
inclusion `ι : [0, 1] ⟶ ℝ` (`isIso_baseChange_ι`).
## Stalks of band projections

`TDA.Sheaf.BandStalks` computes the stalks of `R(q a)_*` for the second projection `q a : D a ⟶ ℝ`
of the closed band. The fibre `(q a)⁻¹ {y}` is parametrised by `[y - a, y + a]` through
`fibreEmb a y : x ↦ (x, y)`: its image is the fibre (`mem_range_fibreEmb`), `fibreEmb_eq` writes it
as `(fibreIso a y).inv` followed by the inclusion of the fibre, and
`fibreEmb_comp_q : fibreEmb a y ≫ q a = toPt _ ≫ ptAt y` holds by `rfl`, where `ptAt y : pt ⟶ ℝ` is
the point `y` (`ptAt_eq : ptAt y = ptOf y`). A stalk at `y` is read as the inverse image along
`ptAt y`. The ring is `k : Type`, sheaves take values in `ModuleCat.{0} k`, and all spaces are in
`TopCat.{0}`.

The band projection is an interval fibration (`TDA.Sheaf.IntervalFibration`): the first
projection `p a` is a fibre coordinate of `q a` (`fibreCoordinate_q`, `fibreCoordinate_q_t`),
`fibreEmb a y` is a fibre parametrisation at `y` (`isFibreParam_fibreEmb`), and
`intervalFibration_q a` has `lo y = y - a`, `hi y = y + a` and `e = fibreEmb a`
(`intervalFibration_q_e`). The general results specialise as follows, for a sheaf `G` of
`k`-modules on `D a`.

Degree-0 tautness of the fibre:

- `exists_preimage_q_le`, `exists_preimage_q_le_of_fibreEmb`: an open set containing the fibre
  contains a tube `(q a)⁻¹ U` with `y ∈ U`, since `q a` is proper.
- `exists_unit_eq_fibreEmb`: every section of `(fibreEmb a y)⁻¹ G` over `[y - a, y + a]` is the
  restriction of the unit image of a section of `G` over an open neighbourhood of the fibre.

The stalk of the underived direct image:

- `stalkComparison a y G : (ptAt y)⁻¹ (q a)_* G ⟶ Γ([y - a, y + a]; (fibreEmb a y)⁻¹ G)`, adjoint
  to `(q a)_*` of the unit. It is the underived base change of the fibre square
  (`baseChangeSheaf_fibreEmb_app`), described on sections by `stalkComparison_app_top`, natural
  in `G` (`stalkComparison_naturality`) and an isomorphism (`isIso_stalkComparison`).
- `stalkIso a y : (q a)_* ⋙ (ptAt y)⁻¹ ≅ (fibreEmb a y)⁻¹ ⋙ (toPt _)_*`, with components
  `stalkIso_hom_app`; `stalkSectionsIso a y G : ((q a)_* G)_y ≅ Γ([y - a, y + a];
  (fibreEmb a y)⁻¹ G)` as modules.

The stalk formula, for `F ∈ D⁺(Sh(D a))`:

- `nonempty_stalkFormula a y F`: `(ptAt y)⁻¹ R(q a)_* F ≅ RΓ([y - a, y + a]; (fibreEmb a y)⁻¹ F)`
  in `D⁺(Sh pt)`, and `nonempty_stalkFormula_homology a y F i` the same for its `Hⁱ`; the
  isomorphism is the base change of the fibre square
  (`FibreCoordinate.IsFibreParam.isIso_baseChange`).
- `isZero_H_stalk_pushforwardPlus_q`: for a sheaf `G` in degree `0`, `Hⁱ((ptAt y)⁻¹ R(q a)_* G)`
  vanishes for `2 ≤ i`.

`TDA.Sheaf.BandStalksExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance. On `I01 = [0, 1]` the constant sheaf `constSh kpt` in degree `0` (`constPlus`) is a
complex of germ-surjective sheaves (`germSurjective_constPlus`), so its global sections compute
`RΓ` (`isIso_unit_constPlus`). On the band `D 1`, for the constant sheaf `kD` in `D⁺`, the stalk
formula gives `H⁰((ptAt 0)⁻¹ R(q 1)_* kD) ≅ kpt` (`nonempty_H0_stalk_kD`), which is nonzero
(`not_isZero_kpt`, `not_isZero_H0_stalk_kD`); `H²` of the stalk of `R(q 1)_* (constSh kpt)`
vanishes (`isZero_H2_stalk_constSh`).

## Amplitude of the band functors

`TDA.Sheaf.BandAmplitude` shows that the band functors `T k a = R(q a)_* (p a)⁻¹` have cohomological
amplitude `[0, 1]` and restricts them to the bounded derived category. An object `K` of `D⁺` lies in
degrees `[m, n]` when `K.IsGE m` and `K.IsLE n` for the canonical t-structure. The general
statements are for abelian categories; in the band statements the ring is `k : Type`, sheaves take
values in `ModuleCat.{0} k`, and all spaces are in `TopCat.{0}`.

Right derived functors on `D⁺`:

- `isGE_rightDerivedFunctorPlus_obj F K n`: for an additive `F`, `RF(K)` is `IsGE n` when `K`
  is.
- `nonempty_homology_rightDerivedFunctorPlus_of_exact F K i`: for an exact `F`,
  `Hⁱ(RF(K)) ≅ F(Hⁱ K)`; `isLE_rightDerivedFunctorPlus_obj_of_exact F K n`: `RF(K)` is
  `IsLE n` when `K` is.

Compact intervals, with `RΓ([u, v]; -) = pushforwardPlus k (toPt _)`:

- `isLE_pushforwardPlus_toPt_Icc G n`: if `G ∈ D⁺(Sh [u, v])` is `IsLE n`, then `RΓ([u, v]; G)`
  is `IsLE (n + 1)`, for every bounded below complex of sheaves. On a bounded below injective
  model `I` of `G`, exact above `n`, global sections are exact in each degree `i ≥ n + 2`
  (`sections_exact_Icc` with the injective `I^{i-2}`).
- `isGE_isLE_pushforwardPlus_toPt_Icc G m n`: degrees `[m, n]` go to `[m, n + 1]`.

The band functors, for every `a : ℝ` and every `K ∈ D⁺(Sh(ℝ; k))`:

- `isGE_T_obj k a K m`: `K` in degrees `≥ m` gives `T k a K` in degrees `≥ m`.
- `isLE_T_obj k a K n`: `K` in degrees `≤ n` gives `T k a K` in degrees `≤ n + 1`. The stalk at
  `y` of `Hⁱ(T k a K)` is read through `(ptAt y)⁻¹` and computed by the stalk formula as
  `Hⁱ([y - a, y + a]; (fibreEmb a y)⁻¹ (p a)⁻¹ K)`.
- `isGE_isLE_T_obj k a K m n`: degrees `[m, n]` go to `[m, n + 1]`.

The bounded derived category. `boundedToPlus C : Dᵇ(C) ⥤ D⁺(C)` is the inclusion, and
`PreservesBounded Φ` says that `Φ : D⁺(C) ⥤ D⁺(D)` sends objects `IsLE n` for some `n` to
objects `IsLE n'` for some `n'` (`PreservesBounded.id`, `PreservesBounded.comp`).

- `restrictBounded Φ hΦ : Dᵇ(C) ⥤ Dᵇ(D)`, with
  `restrictBounded Φ hΦ ⋙ boundedToPlus D = boundedToPlus C ⋙ Φ`
  (`restrictBounded_comp_boundedToPlus`, by `rfl`); accordingly
  `whiskerRight_whiskerRight_restrictBounded` and `whiskerLeft_restrictBounded_whiskerLeft`
  exchange whiskering by `restrictBounded Φ hΦ` and by `boundedToPlus`.
- `restrictBoundedMap τ` restricts `τ : Φ ⟶ Ψ`, with components `restrictBoundedMap_app`,
  `restrictBoundedMap_id`, `restrictBoundedMap_comp` and
  `whiskerRight_restrictBoundedMap : whiskerRight (restrictBoundedMap τ) (boundedToPlus D) =
  whiskerLeft (boundedToPlus C) τ`; `restrictBoundedIso e` restricts `e : Φ ≅ Ψ`
  (`restrictBoundedIso_hom`, `restrictBoundedIso_inv`).
- `restrictBoundedId` and `restrictBoundedComp` identify the restrictions of `𝟭` and of
  `Φ ⋙ Ψ` with `𝟭` and the composite of the restrictions.
- `restrictBoundedCompMap h₁ h₂ hΨ τ` restricts a transformation `τ : Φ₁ ⋙ Φ₂ ⟶ Ψ` between
  composites to `restrictBounded Φ₁ h₁ ⋙ restrictBounded Φ₂ h₂ ⟶ restrictBounded Ψ hΨ`, with
  `whiskerRight_restrictBoundedCompMap`; `restrictBoundedCompMapIso` restricts an isomorphism.

For the band functors (instance arguments on `ℝ`, every `D a`, `pt` and every `[u, v]`):

- `preservesBounded_T k a`, `TB k a = restrictBounded (T k a) _` and
  `TB_comp_boundedToPlus : TB k a ⋙ boundedToPlus _ = boundedToPlus _ ⋙ T k a`.
- The radius maps `restrB k h : TB k b ⟶ TB k a` (`whiskerRight_restrB`, `restrB_refl`,
  `restrB_trans`).
- The unit `T0IsoB k : TB k 0 ≅ 𝟭` (`whiskerRight_T0IsoB_hom`) and the augmentation
  `augB k h : TB k a ⟶ 𝟭` (`whiskerRight_augB`, `augB_eq : augB k h = restrB k h ≫ (T0IsoB k).hom`,
  `augB_zero`, `restrB_comp_augB`). For `0 ≤ a ≤ b` and a bounded complex `M`,
  `restrB_comp_augB_app` identifies the composite
  `(TB k b).obj M ⟶ (TB k a).obj M ⟶ M` with the augmentation at radius `b`.
- `compIsoB k μ : TB k a ⋙ TB k b ≅ TB k c` for an isomorphism `μ : T k a ⋙ T k b ≅ T k c`, with
  `whiskerRight_compIsoB_hom`.

`TDA.Sheaf.BandAmplitudeExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance. `kR` is the constant sheaf `constSh ℚ ℝ kpt` in degree `0`; its inverse image along
`p 1` is `kD` (`nonempty_pullbackPlus_p_kR_iso`), so `H⁰(T ℚ 1 kR)` is nonzero
(`not_isZero_H0_T_kR`), and `T ℚ 1 kR` lies in degrees `[0, 1]` (`isGE_isLE_T_kR`). As an object
`kRb` of `Dᵇ`, `TB ℚ 1 kRb` lies over `T ℚ 1 kR` (`TB_kRb`) with nonzero `H⁰`
(`not_isZero_H0_TB_kRb`), and `restrB_comp_augB_kRb` evaluates `restrB_comp_augB` at `kRb`.
## Underived base change and pasting

`TDA.Sheaf.BaseChangePasting` relates the derived base-change morphism `baseChange k w` of
`TDA.Sheaf.BaseChange` to sheaves and composes it, for a commutative square
`w : g' ≫ f = f' ≫ g` (`f : X ⟶ Y`, `g : Y' ⟶ Y`, `f' : X' ⟶ Y'`, `g' : X' ⟶ X`).

- `pullbackSquareSheaf k w : g⁻¹ ⋙ f'⁻¹ ⟶ f⁻¹ ⋙ g'⁻¹` is the isomorphism of sheaf inverse
  images (`pullbackCompIso` and `w`; `isIso_pullbackSquareSheaf`), and the **underived base
  change** `baseChangeSheaf k w : f_* ⋙ g⁻¹ ⟶ g'⁻¹ ⋙ f'_*` is its mate for the sheaf adjunctions,
  with components `baseChangeSheaf_app`. `unit_baseChangeSheaf`: its adjoint for `g⁻¹ ⊣ g_*` is
  `f_*` of the unit of `g'`. `baseChangeSheaf_app_hom_app_top`: on global sections, for an open
  `U` with `⊤ ≤ g⁻¹ U` and `s` a section of `G` over `f⁻¹ U`, it sends the restriction of the
  unit image of `s` in `g⁻¹ f_* G` to the restriction of the unit image of `s` in `g'⁻¹ G`.
- `pullbackSquareCochain k w` and `baseChangeCochain k w` are the termwise versions on bounded
  below complexes (the mate for `pullbackPushforwardAdjunctionPlus`); in degree `n` they are
  `pullbackSquareSheaf` and `baseChangeSheaf` at the `n`-th term
  (`pullbackSquareCochain_app_hom_f`, `baseChangeCochain_app_hom_f`; components
  `baseChangeCochain_app`). `isIso_baseChangeCochain_app`: if `baseChangeSheaf k w` is invertible at
  every sheaf, `baseChangeCochain k w` is invertible at every complex.
- `pullbackPlusSquare_fac_app`: on `Q M`, `pullbackPlusSquare k w` is `Q` of
  `pullbackSquareCochain k w` between the derived-functor comparisons of the inverse images
  (with the generated `pullbackPlusSquare_fac_app_assoc`).
- `baseChange_app_Q`: for every bounded below complex `K`, `g⁻¹` of the comparison
  `f_* K ⟶ Rf_* K` followed by `baseChange k w` at `Q K` is the inverse comparison of `g⁻¹`,
  then `Q` of `baseChangeCochain k w`, then the comparisons of `f'_*` and `g'⁻¹`.
- `baseChange_comp_app` (pasting): for a second square `w₂ : h' ≫ f' = f'' ≫ h` stacked on `w`
  along the inverse images and the composite square `(h' ≫ g') ≫ f = f'' ≫ h ≫ g`, the base
  change of the composite at `M` is `(pullbackPlusCompIso k h g).inv`, then `h⁻¹` of the base
  change of `w`, then the base change of `w₂` at `g'⁻¹ M`, then `Rf''_*` of
  `(pullbackPlusCompIso k h' g').hom`.

## Base change on band fibres

`TDA.Sheaf.BandBaseChange` treats the fibre square `fibreEmb a y ≫ q a = toPt _ ≫ ptAt y` of the
band projection `q a : D a ⟶ ℝ` (`fibreEmb_comp_q`). The ring is `k : Type`, sheaves take values in
`ModuleCat.{0} k`, and all spaces are in `TopCat.{0}`.

- `baseChangeCochain_fibreEmb_app_hom_f`: termwise, its underived base change is the stalk
  comparison (`baseChangeSheaf_fibreEmb_app` in `TDA.Sheaf.BandStalks`), an isomorphism of
  complexes (`isIso_baseChangeCochain_fibreEmb_app`).
- `isIso_baseChange_fibreEmb` (instance): proper base change on the fibres of `q a`; the
  base-change morphism `R(q a)_* ⋙ (ptAt y)⁻¹ ⟶ (fibreEmb a y)⁻¹ ⋙ RΓ([y - a, y + a]; -)` is an
  isomorphism, the case `ε = fibreEmb a y` of
  `FibreCoordinate.IsFibreParam.isIso_baseChange` (`isFibreParam_fibreEmb`).
- `stalkFormula k a y : R(q a)_* ⋙ (ptAt y)⁻¹ ≅ (fibreEmb a y)⁻¹ ⋙ RΓ([y - a, y + a]; -)`, the
  canonical stalk formula, with `stalkFormula_hom` (it is `baseChange k (fibreEmb_comp_q a y)`)
  and `stalkFormula_hom_app_Q` (its value on `Q K`). Its components witness
  `nonempty_stalkFormula`.

`TDA.Sheaf.BandBaseChangeExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance. `H0StalkIso : H⁰((ptAt 0)⁻¹ R(q 1)_* kD) ≅ kpt` is built from `stalkFormula ℚ 1 0`;
it re-derives `nonempty_H0_stalk_kD` (`nonempty_H0_stalk_kD_of_stalkFormula`) and the
nonvanishing (`not_isZero_H0_stalk_kD_of_stalkFormula`). For the band inclusion square
`inclSquare : incl ≫ q 2 = q 1 ≫ 𝟙`, the fibre square `fibreSquare` of `q 1` at `0` and their
composite `pastedSquare`, `baseChange_pastedSquare_app` is the pasting formula, and
`isIso_baseChange_fibreSquare_app` the invertibility on the fibre square.

## Sections on compact subspaces

`TDA.Sheaf.CompactSections` works with sheaves of modules over a ring `k : Type` on
spaces in `TopCat.{0}`. For a continuous map `i : K ⟶ X`, `OpenNhdsOfImage i` consists
of open neighbourhoods of the image of `i`. The full space gives
`instNonemptyOpenNhdsOfImage`, and intersections give finite lower bounds.
The restriction diagram
`openNhdsSections i G` has a canonical cocone `compactSectionsCocone i G` with vertex
the global sections of the inverse image of `G` along `i`. The legs are the maps
`pullbackUnitRes`.

If `K` is compact and a continuous map `r : X ⟶ A` into a regular space induces the
topology of `K` via `i ≫ r`, `exists_pullbackUnitRes_eq_of_compactSpace` gives a
representative of each section on an open neighbourhood. Together with vanishing
after shrinking, this yields `isColimit_compactSectionsCocone`.
`isColimit_compactSubsetSectionsCocone` specializes it to a compact subset of a
regular space.

For a closed map `f` with a compact fibre parametrised by `i` and with the induced
topology above, inverse images of neighbourhoods of the point are cofinal among
neighbourhoods of the fibre. `isIso_baseChangeSheaf_app_of_compactFibre` identifies
the stalk of the direct image with sections on the fibre through the underived
base-change mate. `TDA.Sheaf.CompactSectionsExamples` treats the closed unit interval
(`isColimit_unitInterval`), the empty subspace (`isColimit_empty`), and projection
from the real line times the closed unit interval (`isIso_baseChangeSheaf_app_projection`).

## Soft sheaves on compact Hausdorff spaces

`TDA.Sheaf.SoftAcyclic` defines `IsSoft F` by surjectivity of the restriction from
global sections to the inverse image on each compact subset. On a compact Hausdorff
space every closed subset is compact, and every compact subset is closed.
`isSoft_pullback_of_isFlasque` proves softness after pulling back a flasque sheaf
along a map whose source topology is induced through a regular space.
`isSoft_of_isFlasque` gives softness on compact subsets of any regular space.

For a short exact sequence with soft kernel on a compact Hausdorff space,
`exists_lift_near_compact_of_isSoft` lifts quotient sections near any compact
subset of the domain of the section. Consequently global sections are surjective
onto the quotient's global sections (`surjective_globalSections_of_isSoft`), and
the quotient is soft if the middle term is also soft (`isSoft_of_shortExact`).

`acyclicClass_isSoft` assembles these results for the direct image to a point.
`isIso_rightDerivedFunctorPlusUnit_app_toPt_of_isSoft` says a bounded-below complex
of soft sheaves computes derived global sections termwise. For a soft sheaf
placed in degree zero, `isZero_H_of_isSoft` gives zero positive-degree cohomology.
`isSoft_pullback_unitInterval` and `isZero_H1_pullback_unitInterval` in
`TDA.Sheaf.SoftAcyclicExamples` apply the results over `ℚ` to the restriction of
a flasque sheaf to the closed unit interval.

## Proper base change

In `TDA.Sheaf.ProperBaseChange`, `isIso_baseChange_of_isProperMap` proves that
for a proper map `f : X ⟶ Y` from a regular Hausdorff space to a Hausdorff space,
the canonical mate `baseChange k h.w` is invertible for every pullback square
`h : IsPullback g' f' f g`. In particular it applies to proper maps between
locally compact Hausdorff spaces. The base map `g : Y' ⟶ Y` is any continuous
map. Coefficients are modules over a ring `k : Type`, and the spaces lie in
`TopCat.{0}`.

`isIso_baseChange_of_compactFibre` is the point formula. For a closed map with
compact Hausdorff fibre `K` at `y`, it identifies
`(ptOf y)⁻¹ Rf_* G` with `RΓ(K; i⁻¹ G)` through the derived mate. The topology
of `K` must be induced by the composite of the fibre parametrisation
`i : K ⟶ X` and a continuous map from `X` into a regular space. In a pullback
square, the projection to the original domain supplies that continuous map
for the pulled-back fibre.

`TDA.Sheaf.ProperBaseChangeExamples` proves the square comparison for a
projection with a compact Hausdorff factor along an arbitrary base map
(`isIso_baseChange_compactProjection`). `isIso_baseChange_intervalFibre`
recovers the canonical point mate of an interval fibration, including empty
and singleton fibres.

## Interval fibrations and the fibrewise criterion

`TDA.Sheaf.PointDetection` detects isomorphisms at points and gives the fibrewise criterion for
base change. For a point `x : X`, `ptOf x : pt ⟶ X` is its inclusion (`TDA.Sheaf.PointSheaf`,
`ptOf_apply`).

- `rightDerivedFunctorPlusCompHomologyIso F i : RF ⋙ Hⁱ ≅ Hⁱ ⋙ F` for an exact functor `F`
  between abelian categories, the source with enough injectives: natural in `D⁺`, extended from
  `Q` by the localization property.
- `isIso_iff_forall_isIso_pullbackPlus_pt φ`: a morphism `φ` of `D⁺(Sh X)` is an isomorphism if and
  only if `(ptOf x)⁻¹ φ` is an isomorphism for every `x : X`. The homology of `(ptOf x)⁻¹ φ` is
  `(ptOf x)⁻¹` of the homology of `φ`, whose stalk is the stalk at `x`
  (`stalkPullbackSheafNatIso`), and `isIso_iff_isIso_stalk_homology` applies.
- `isIso_baseChange_congr`: two squares with the same vertical maps and equal horizontal maps
  have invertible base change together.
- `isIso_baseChange_of_fibres w F e we h₁ h₂`: for a commutative square
  `w : g' ≫ f = f' ≫ g`, a family of squares `we z : e z ≫ f' = toPt (F z) ≫ ptOf z` over the
  points `z : Y'` with invertible base change (`h₁`) whose pastings
  `(e z ≫ g') ≫ f = toPt (F z) ≫ ptOf z ≫ g` with `w` have invertible base change (`h₂`), the
  base change of `w` is invertible. By `baseChange_comp_app`, `(ptOf z)⁻¹` of the base change
  of `w` is invertible at every `z`.

`TDA.Sheaf.IntervalFibration` proves proper base change on the fibres of maps whose fibres are
compact intervals. The ring is `k : Type`, sheaves take values in `ModuleCat.{0} k`, and all spaces
are in `TopCat.{0}`.

- `FibreCoordinate π`: a continuous `t : X → ℝ` with `z ↦ (π z, t z)` inducing, for a closed
  map `π : X ⟶ Y`. `c.IsFibreParam y ε` for `ε : [u, v] ⟶ X`: the fibre square
  `ε ≫ π = toPt _ ≫ ptOf y` (`comp_eq`), `c.t (ε x) = x` (`t_apply`) and the fibre `π⁻¹ {y}` in
  the range of `ε` (`mem_range`; `apply_eq`, `mem_range_iff`). The interval may be empty
  (`v < u`, an empty fibre) or a point (`u = v`).
- `IntervalFibration π`: a fibre coordinate with fibre parametrisations
  `e y : [lo y, hi y] ⟶ X` at every point (`isFibreParam`; `e_comp`, `t_e`, `mem_range`,
  `apply_e`).
- Degree-0 tautness: `exists_le_eq_zero_of_pullback_eq_zero` (any continuous `i : K ⟶ X`: a
  section `s` of `G` over `W` whose image in `i⁻¹ G` vanishes over an open `N ≤ i⁻¹ W` vanishes
  over an open `O ≤ W` with `N ≤ i⁻¹ O`), `exists_unit_eq_of_pt` (any `f : pt ⟶ Y`: global
  sections of `f⁻¹ M` are restrictions of unit images of sections of `M` near the image point),
  `exists_preimage_le_of_isClosedMap` and `IsFibreParam.exists_preimage_le` (tubes `π⁻¹ U` are
  cofinal around a fibre of a closed map), and `IsFibreParam.exists_unit_eq` (every section of
  `ε⁻¹ G` over `[u, v]` is the restriction of the unit image of a section of `G` over an open
  neighbourhood of the fibre).
- `IsFibreParam.isIso_baseChangeSheaf_app`: the underived base change
  `(ptOf y)⁻¹ π_* G ⟶ Γ([u, v]; ε⁻¹ G)` of the fibre square is an isomorphism;
  `IsFibreParam.isIso_baseChangeCochain_app` termwise on complexes.
- `IsFibreParam.isIso_baseChange`: proper base change on the fibre, the base-change morphism
  `Rπ_* ⋙ (ptOf y)⁻¹ ⟶ ε⁻¹ ⋙ RΓ([u, v]; -)` is an isomorphism; on a bounded below injective
  model `I`, `baseChange_app_Q` reduces it to the termwise isomorphism between the comparisons
  of `π_*` (injective terms) and of `Γ([u, v]; -)` (the germ-surjective terms `ε⁻¹ Iⁿ`).
  `IsFibreParam.isZero_H_stalk_pushforwardPlus`: for a sheaf in degree `0`, `Hⁱ` of the stalk at
  `y` of its derived direct image vanishes for `2 ≤ i`.
- For an interval fibration: `IntervalFibration.isIso_baseChangeSheaf_app` and
  `IntervalFibration.isIso_baseChange` (instances) at every point, the canonical stalk formula
  `IntervalFibration.stalkFormula k y : Rπ_* ⋙ (ptOf y)⁻¹ ≅ (e y)⁻¹ ⋙ RΓ([lo y, hi y]; -)` with
  `stalkFormula_hom`, and `IntervalFibration.isZero_H_stalk_pushforwardPlus`.
- `isIso_baseChange_of_isFibreParam w c hf' h`: the fibrewise criterion for a square
  `w : g' ≫ f = f' ≫ g` with `c` a fibre coordinate of `f` and `hf'` an interval fibration
  structure on `f'`, when every `hf'.e z ≫ g'` is a fibre parametrisation of `f` at `g z` in
  `c`.
- `IntervalFibration.isIso_derivedUnit k hπ h`: for an interval fibration with nonempty fibres
  (`h : ∀ y, lo y ≤ hi y`), the derived unit `𝟭 ⟶ π⁻¹ ⋙ Rπ_*` of `D⁺(Sh Y)` is an isomorphism,
  so `Rπ_* π⁻¹ N ≅ N`. At a point `y`, `(ptOf y)⁻¹` of the unit followed by the invertible base
  change of the fibre square is the derived unit of `[lo y, hi y]` (`derivedUnit_baseChange`,
  `isIso_derivedUnit_Icc`); detection at points concludes.

`TDA.Sheaf.IntervalFibrationExamples` works over `ℚ` with `HasDerivedCategory.standard` as a
local instance. `H0_stalk_const hπ y h` identifies `H⁰` of the stalk at `y` of `Rπ_*` of the
constant sheaf `constOn X` with `kpt` for any interval fibration with `lo y ≤ hi y`, so it is
nonzero (`not_isZero_H0_stalk_const`). For the band, `isIso_baseChange_q` and
`not_isZero_H0_stalk_q` go through `intervalFibration_q 1`. The wedge
`wedge = {(x, s) | 0 ≤ s ≤ x}` (`isClosed_wedge`, `W`) with projection `wπ` (`isProperMap_wπ`)
and fibre parametrisations `wedgeEmb y : [0, y] ⟶ W` is an interval fibration
(`intervalFibration_wπ`) with empty fibres over `y < 0` and the one-point fibre `[0, 0]` over
`0`; there `H⁰` of the stalk of the constant sheaf is nonzero
(`not_isZero_H0_stalk_wedge_zero`), and `H²` of every stalk of the derived direct image of a sheaf
vanishes (`isZero_H2_stalk_wedge`). For the translations `shift` of `ℝ` and `shiftD` of `D 1`,
the square `shift_square : shiftD ≫ q 1 = q 1 ≫ shift` has invertible base change
(`isIso_baseChange_shift`) by the fibrewise criterion, with the fibre coordinate
`shiftCoordinate` (`p 1 - 1`, through the homeomorphism `swapShift`) and the fibre
parametrisations `isFibreParam_shift`. On `[0, 1]` the derived unit is invertible at `kpt` placed
in degree `3` (`isIso_derivedUnit_Icc_single_three`). The band projections `q 1` (fibres
`[y - 1, y + 1]`) and `q 0` (one-point fibres) have invertible derived units
(`isIso_derivedUnit_q_one`, `isIso_derivedUnit_q_zero`) through
`IntervalFibration.isIso_derivedUnit`.

## The composition isomorphism of the band functors

`TDA.Sheaf.BandComposition` composes the band functors `T k a` of `TDA.Sheaf.BandConvolution`. The
ring is `k : Type`, sheaves take values in `ModuleCat.{0} k`, and all spaces are in `TopCat.{0}`.

- `bandChain a b = {(x, y, z) | dist x y ≤ a ∧ dist y z ≤ b}` (`mem_bandChain`,
  `isClosed_bandChain`) and the space `Z a b`, with the projections `pr₁₂ a b : Z a b ⟶ D a`,
  `pr₂₃ a b : Z a b ⟶ D b` and `pr₁₃ a b : Z a b ⟶ D (a + b)` (`dist_le_add_of_mem_bandChain`,
  `coe_pr₁₂_apply`, `coe_pr₂₃_apply`, `coe_pr₁₃_apply`). They satisfy, definitionally,
  `pr₁₂_q : pr₁₂ ≫ q a = pr₂₃ ≫ p b`, `pr₁₃_p : pr₁₃ ≫ p (a + b) = pr₁₂ ≫ p a` and
  `pr₁₃_q : pr₁₃ ≫ q (a + b) = pr₂₃ ≫ q b`. `pr₂₃` and `pr₁₃` are proper (`isProperMap_pr₂₃`,
  `isProperMap_pr₁₃`).
- `intervalFibration_pr₂₃ a b`: `pr₂₃` is an interval fibration for all `a b : ℝ`, with fibre
  coordinate `x` (`fibreCoordinate_pr₂₃`), fibre `[y - a, y + a]` over `(y, z)` and fibre
  parametrisation `fibreEmb₂₃ a b (y, z) : x ↦ (x, y, z)` (`isFibreParam_fibreEmb₂₃`); its fibres
  are nonempty for `0 ≤ a` (`lo_le_hi_pr₂₃`).
- `intervalFibration_pr₁₃ a b`: `pr₁₃` is an interval fibration for all `a b : ℝ`, with fibre
  coordinate `y` (`fibreCoordinate_pr₁₃`), fibre `[max (x - a) (z - b), min (x + a) (z + b)]` over
  `(x, z)` and fibre parametrisation `fibreEmb₁₃ a b (x, z) : y ↦ (x, y, z)`
  (`isFibreParam_fibreEmb₁₃`); its fibres are nonempty for `0 ≤ a`, `0 ≤ b` (`lo_le_hi_pr₁₃`) and
  are points where `dist x z = a + b`.
- `isIso_baseChange_pr₁₂_q` (an instance, all `a b`): the base change
  `R(q a)_* ⋙ (p b)⁻¹ ⟶ pr₁₂⁻¹ ⋙ R(pr₂₃)_*` of the central square is an isomorphism, by the
  fibrewise criterion `isIso_baseChange_of_isFibreParam`: `pr₁₂` carries the fibre of `pr₂₃` at
  `(y, z)` onto the fibre `fibreEmb a y` of `q a`.
- `isIso_derivedUnit_pr₁₃ k ha hb`: for `0 ≤ a`, `0 ≤ b` the derived unit of `pr₁₃` is an
  isomorphism (`IntervalFibration.isIso_derivedUnit`).
- `TCompRestr k a b : T k (a + b) ⟶ (pr₁₂ ≫ p a)⁻¹ ⋙ R(pr₂₃ ≫ q b)_*` is `corrRestr` along `pr₁₃`
  (`TCompRestr_eq`, components `TCompRestr_app`), its target written through `pr₁₃_p` and
  `pr₁₃_q`; it is invertible for `0 ≤ a`, `0 ≤ b` (`isIso_TCompRestr`).
- `TComp k ha hb : T k a ⋙ T k b ≅ T k (a + b)` for `0 ≤ a`, `0 ≤ b`: `R(q b)_*` of the base
  change of the central square, then `R(pr₂₃)_* ⋙ R(q b)_* ≅ R(pr₂₃ ≫ q b)_*`
  (`pushforwardPlusCompIso`), then `R(pr₂₃ ≫ q b)_*` of `(p a)⁻¹ ⋙ pr₁₂⁻¹ ≅ (pr₁₂ ≫ p a)⁻¹`
  (`pullbackPlusCompIso`), then the inverse of `TCompRestr`. `TComp_hom_app_TCompRestr` gives
  `(TComp k ha hb).hom.app M ≫ (TCompRestr k a b).app M` through these pieces and `TComp_inv_app`
  gives `(TComp k ha hb).inv.app M`.

`TDA.Sheaf.BandCompositionExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance. Over `vEnd = (0, 2) ∈ D (1 + 1)` the fibre of `pr₁₃ 1 1` is the point `[1, 1]`
(`lo_pr₁₃_vEnd`, `hi_pr₁₃_vEnd`), over `vMid = (0, 0)` it is `[-1, 1]` (`lo_pr₁₃_vMid`,
`hi_pr₁₃_vMid`), and at both `H⁰` of the stalk of `R(pr₁₃ 1 1)_*` of the constant sheaf is nonzero
(`not_isZero_H0_stalk_pr₁₃_vEnd`, `not_isZero_H0_stalk_pr₁₃_vMid`); for `a = b = 0` every fibre of
`pr₁₃` is a point (`lo_eq_hi_pr₁₃_zero`). The base change of the central square of `Z 1 1`
(`isIso_baseChange_one_one`) and the derived units of `pr₁₃ 1 1` and `pr₁₃ 0 0`
(`isIso_derivedUnit_pr₁₃_one_one`, `isIso_derivedUnit_pr₁₃_zero_zero`) are invertible. For
`0 ≤ a`, `0 ≤ b`, `H0_stalk_TT ha hb y` identifies `H⁰` of the stalk at `y` of
`T_b (T_a (constOn ℝ))` with `kpt` through `TComp` and the stalk formula of `q (a + b)`, so it is
nonzero (`not_isZero_H0_stalk_TT`); `not_isZero_H0_stalk_TT_zero` and `H0_stalk_TT_one_one` are the
cases `a = b = 0` and `a = b = 1`.

## Units, counits and restrictions of correspondences

`TDA.Sheaf.BaseChangeRestriction` collects coherences of the derived units and counits
`derivedUnit`, `derivedCounit` with composites and with the restriction `corrRestr k j p q`.

- `derivedCounit_comp_app`: for `f : X ⟶ Y`, `g : Y ⟶ Z`, `(f ≫ g)⁻¹` of
  `Rg_* Rf_* ≅ R(f ≫ g)_*` followed by the counit of `f ≫ g` is `(f ≫ g)⁻¹ ≅ f⁻¹ g⁻¹`, then `f⁻¹` of
  the counit of `g`, then the counit of `f`. `derivedUnit_comp_app_counit` and
  `derivedUnit_comp_app_pullbackPlusCompIso_inv` describe the unit of a composite against a
  counit and against `pullbackPlusCompIso`.
- `corrRestr_counit`: `(j ≫ q)⁻¹` of the restriction along `j`, followed by the counit of `j ≫ q`,
  is the restriction `j⁻¹` of the counit of `q` (the adjoint of the restriction).
  `corrRestr_app_comp_map`: the restriction is natural in the inverse-image leg, for morphisms
  `p⁻¹ Y ⟶ p'⁻¹ M` and `(j ≫ p)⁻¹ Y ⟶ (j ≫ p')⁻¹ M` that agree under `j⁻¹`.
  `corrRestr_eq_of_eq`: the restrictions along equal maps agree up to the identifications of their
  targets.
- The transport of `φ : q⁻¹ N ⟶ p⁻¹ M` along `j` is `(j ≫ q)⁻¹ N ≅ j⁻¹ q⁻¹ N ⟶ j⁻¹ p⁻¹ M ≅
  (j ≫ p)⁻¹ M`. `pullbackPlusCompIso_transport`: transport along `i ≫ j` is `i⁻¹` of transport
  along `j`. `eqToHom_comp_transport`, `pullbackPlusCompIso_hom_app_eqToHom` and
  `pullbackPlusCompIso_inv_app_eqToHom` compare transports and composition isomorphisms along
  equal maps.
- `corrUnitIso k h : u⁻¹ ⋙ Rv_* ≅ 𝟭` for `h : u = v` with invertible derived unit of `v`;
  `pullbackPlus_map_corrUnitIso_inv_app_counit` and `pullbackPlus_map_corrUnitIso_inv_app_transport`
  compute its inverse against the counit of `v` and against its transport along `π`: both are the
  identification along `u = v`.
- `transportCounit k π u v : (u⁻¹ ⋙ Rv_*) ⋙ (π ≫ v)⁻¹ ⟶ (π ≫ u)⁻¹` is the transport along `π` of
  the counit of `v` as a natural transformation (`transportCounit_app`).
  `whiskerRight_corrUnitIso_inv_transportCounit`: for `u = v`, `(π ≫ v)⁻¹` of the inverse of
  `corrUnitIso` followed by `transportCounit` is the identification `(π ≫ v)⁻¹ = (π ≫ u)⁻¹`.
  `corrUnitIso_inv_corrRestr`: the inverse of `corrUnitIso` followed by the restriction along `σ` is
  the derived unit of `σ ≫ v` followed by an identification. `whiskerLeft_derivedUnit_transportCounit`:
  for `π ≫ v = c`, the derived unit of `c` followed by `Rc_*` of `transportCounit` is the
  restriction along `π`, up to the identifications along `π ≫ v = c`.
  `corrUnitIso_corrRestr_transportCounit` combines these for a restriction through equal legs.
  All five are equations of natural transformations.

The coherences are proved for abstract adjunctions and instantiated.

## Laws of the composition isomorphism

`TDA.Sheaf.BandCompositionLaws` relates `TComp k ha hb : T k a ⋙ T k b ≅ T k (a + b)` of
`TDA.Sheaf.BandComposition` to the radius maps `restr`. The ring is `k : Type`, sheaves take values
in `ModuleCat.{0} k`, and all spaces are in `TopCat.{0}`.

- `TComp_hom_app_TCompRestr_eq` (with `_assoc`): `TComp` followed by `TCompRestr` is the restriction
  `corrRestr` along `pr₂₃ a b` at `T_a M`, followed by `R(pr₂₃ ≫ q b)_*` of the transported counit
  `TCompCounit k a b M : (pr₂₃ ≫ p b)⁻¹ T_a M ⟶ (pr₁₂ ≫ p a)⁻¹ M`, the counit of `q a` transported
  along `pr₁₂` (`TCompCounit_eq`).
- `inclZ ha hb : Z a b ⟶ Z a' b'` for `a ≤ a'`, `b ≤ b'`, and `restr_TCompRestr`: the radius map
  `T_{a'+b'} ⟶ T_{a+b}` followed by `TCompRestr k a b` is `TCompRestr k a' b'` followed by the
  restriction along `inclZ`.
- For `0 ≤ a ≤ a'` and `0 ≤ b ≤ b'`:
  `whiskerRight_restr_TComp_hom`:
  `whiskerRight (restr k h) (T k b) ≫ (TComp k ha hb).hom =
  (TComp k (ha.trans h) hb).hom ≫ restr k (add_le_add h (le_refl b))`;
  `whiskerLeft_restr_TComp_hom`:
  `whiskerLeft (T k a) (restr k h) ≫ (TComp k ha hb).hom =
  (TComp k ha (hb.trans h)).hom ≫ restr k (add_le_add (le_refl a) h)`;
  `hcomp_restr_TComp_hom`:
  `(restr k h₁ ◫ restr k h₂) ≫ (TComp k ha hb).hom =
  (TComp k (ha.trans h₁) (hb.trans h₂)).hom ≫ restr k (add_le_add h₁ h₂)`.
- `pr₁₃Of h : Z a b ⟶ D c` for `h : a + b = c`, `(x, y, z) ↦ (x, z)`; on `Z 0 b` it is `pr₂₃ 0 b`
  (`pr₁₃Of_zero_add`) and on `Z a 0` it is `pr₁₂ a 0` (`pr₁₃Of_add_zero`). `eqToHom_TCompRestr`:
  `T_c = T_{a+b}` followed by `TCompRestr k a b` is the restriction along `pr₁₃Of h`.
  `TCompOfEq k ha hb h : T k a ⋙ T k b ≅ T k c` is `TComp` followed by `T k (a + b) = T k c`
  (`TCompOfEq_rfl`, `TCompOfEq_hom`).
- At `a = 0`: `T0Iso_eq_corrUnitIso`; `T0Iso_inv_TCompCounit`: `(pr₂₃ ≫ p b)⁻¹` of the inverse of
  `T0Iso` followed by `TCompCounit k 0 b` is the identification along `p 0 = q 0`;
  `eqToHom_TCompRestr_zero_add`: `T_b = T_{0+b}` followed by `TCompRestr k 0 b` is the restriction
  along `pr₂₃ 0 b` followed by the identification along `pr₁₃Of_zero_add`.
- On `Dᵇ(Sh(ℝ; k))`: `TCompB k ha hb : TB k a ⋙ TB k b ≅ TB k (a + b)` is
  `compIsoB k (TComp k ha hb)`, and `whiskerRight_TCompB_hom` identifies its whiskering by
  `boundedToPlus` with that of `TComp`. The radius laws hold on `Dᵇ` with `restrB`:
  `whiskerRight_restrB_TCompB_hom`, `whiskerLeft_restrB_TCompB_hom` and `hcomp_restrB_TCompB_hom`,
  each the statement above with `TB`, `restrB` and `TCompB` in place of `T`, `restr` and `TComp`.

`TDA.Sheaf.BandCompositionLawsExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance. At the constant sheaf `constOn ℝ`, the radius laws hold for `(1, 1) ≤ (2, 1)`
(`whiskerRight_restr_TComp_constOn`), `(1, 1) ≤ (1, 2)` (`whiskerLeft_restr_TComp_constOn`) and
`(1, 1) ≤ (2, 2)` (`hcomp_restr_TComp_constOn`), with `one_le_two_real : (1 : ℝ) ≤ 2`; `H⁰` of every
stalk of `T_1 (T_2 (constOn ℝ))` and of `T_1 (T_1 (constOn ℝ))` is nonzero
(`not_isZero_H0_stalk_TT_two_one`, `not_isZero_H0_stalk_TT_one_one`). On `Dᵇ`, `TCompB_one_one` is
the bounded composition isomorphism at `(1, 1)` and `whiskerRight_restrB_TCompB_one` the radius law
for `(1, 1) ≤ (2, 1)`.

## The thickening formula for the band functors

`TDA.Sheaf.BandThickening` computes the degree-`0` part of the band functors
`T k ε = R(q ε)_* (p ε)⁻¹` on a sheaf placed in degree `0`. The ring is `k : Type`, sheaves take
values in `ModuleCat.{0} k`, and the real line is `TDA.Sheaf.realLine : TopCat.{0}`.

- `thickening k ε := (p ε)⁻¹ ⋙ (q ε)_*`, the underived functor on sheaves on `ℝ`, and
  `H0TIso k ε : singleFunctor _ 0 ⋙ T k ε ⋙ homologyFunctor _ 0 ≅ thickening k ε`: `H⁰(T_ε (F[0]))`
  is `(q ε)_* (p ε)⁻¹ F`, naturally in `F`. It combines `singleRightDerivedFunctorPlusIso` for the
  exact `(p ε)⁻¹` with `homologyZeroRightDerivedSingleIso` for the left exact `(q ε)_*`;
  `H0TIso_inv_app` writes its inverse at `F` through the two comparisons. With the thickening
  formula below, `H0TSectionsIso k ε F U hU : H⁰(T_ε (F[0]))(U) ≅ F(bandOpen ε U)` for an
  order-connected open `U`.
- `bandOpen ε U = {x | ∃ y ∈ U, dist x y ≤ ε}`, the closed `ε`-thickening of an open `U`, as an
  open (`mem_bandOpen`). `bandOpen 0 U = U` (`bandOpen_zero`); `U ≤ bandOpen ε U` for `0 ≤ ε`
  (`le_bandOpen`); monotone in `ε` (`bandOpen_mono`) and in `U` (`bandOpen_mono_right`);
  order-connected for order-connected `U` (`ordConnected_bandOpen`); `(a, b)` thickens to
  `(a - ε, b + ε)` for `0 ≤ ε`, `a < b` (`coe_bandOpen_Ioo`).
- The band geometry: the tube `(q ε)⁻¹ U` lies over `bandOpen ε U` and maps onto it under `p ε`
  (`tube_le_bandOpen`, `exists_mem_tube`); `p ε` is an open map (`isOpenMap_p`); on the tube over
  an order-connected `U` the fibres of `p ε` are preconnected (`isPreconnected_tube_fibre`).
- **The thickening formula.** `thickeningSectionsIso k ε F U hU : (thickening k ε F)(U) ≅
  F(bandOpen ε U)` for an order-connected open `U` (`hU : (U : Set ℝ).OrdConnected`) and every
  `ε : ℝ`. Its inverse is `pullbackUnitRes` for `p ε` over the tube (`thickeningSectionsIso_inv`),
  invertible by `isIso_pullbackUnitRes`. It is natural in `F`
  (`thickeningSectionsIso_inv_naturality`, `thickeningSectionsIso_hom_naturality`; packaged as
  `thickeningSectionsNatIso k ε U hU : thickening k ε ⋙ sheafToPresheaf ⋙ evaluation (op U) ≅
  sheafToPresheaf ⋙ evaluation (op (bandOpen ε U))`, `thickeningSectionsNatIso_app`) and, for
  order-connected `V ≤ U`, it turns restriction from `U` to `V` into restriction from
  `bandOpen ε U` to `bandOpen ε V` (`thickeningSectionsIso_inv_map`,
  `thickeningSectionsIso_hom_map`). For `ε < 0` both sides are sections over the empty open.

`TDA.Sheaf.BandThickeningExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance and the opens `RealStratificationExamples.ioo a b = (a, b)` (order-connected by
`ordConnected_ioo`). At radius `1`, `(0, 1)` thickens to
`(-1, 2)` (`bandOpen_one_ioo`) and `(1/4, 1/2)` to `(-3/4, 3/2)` (`bandOpen_one_ioo_quarter`); at
radius `0`, `(0, 1)` is unchanged (`bandOpen_zero_ioo`). `thickeningSectionsIoo F` is the formula
`(thickening ℚ 1 F)((0, 1)) ≅ F((-1, 2))` and `H0TSectionsIoo F` the same for the sections of
`H⁰(T ℚ 1 (F[0]))` over `(0, 1)`, through `H0TSectionsIso`; `thickeningSectionsIoo_map` (restriction to `(1/4, 1/2)`, with
`ioo_quarter_le`) and `thickeningSectionsIoo_naturality` (naturality in `F`) check the two
compatibilities.

## Derived sections on thickened windows

For a ring `k`, a nonnegative radius `r` and an order-connected open `I` of the real line,
`TDA.Sheaf.BandWindowSections` gives the natural isomorphism `bandWindowSectionsIso`
from `T k r ⋙ derivedSections k I` to `derivedSections k (bandOpen r I)`.
It applies to bounded open intervals, both open rays, the whole line and the empty open.
The coefficient can be any bounded-below derived sheaf of modules.

- `bandWindowSectionsIso_homologyZero` recovers `H0TSectionsIso` through the degree-zero
  map `bandWindowH0Edge` on a single sheaf.
- `bandWindowSectionsIso_inv_fac` characterizes the inverse on cochain models by the
  underived thickening formula and the correspondence comparison.
- `bandWindowSectionsIso_restrict` identifies window restriction with restriction on the
  thickenings. `bandWindowSectionsIso_radius` identifies a decrease of radius with restriction
  to the smaller thickening. `bandWindowSectionsIso_aug` identifies augmentation with
  restriction from the thickening to the original open.
- In `TDA.Sheaf.BandWindowSectionsComp`, `bandOpen_bandOpen` identifies successive
  thickenings with thickening by the sum. Under this equality, `bandWindowSectionsIso_comp`
  identifies successive section comparisons with the comparison through `TComp`.

The cochain comparisons in `TDA.Sheaf.BandIntervalMaps` are `corrComparison` for a
correspondence and `corrSheaf` for a map between correspondences. `corrComparison_restr`
relates them on cochain models, and `corrSheaf_unitRes` describes the effect on sections.
`singleComparison_comp_fac` factors the comparison for successive functors on a single object.

## Mayer–Vietoris distance and band distance

In `TDA.Sheaf.BandWindowMayerVietoris`, `bandOpen_toOpens` identifies band and interval
thickening. The band thickening preserves unions by `bandOpen_sup`. It preserves the
intersection of two order-connected opens with order-connected union by `bandOpen_inf`.
For such a cover, `bandWindowCohomologyIso_inv_openMVδ` identifies the signed connecting
maps through the inverse degreewise window comparisons `bandWindowCohomologyIso`.

In `TDA.Sheaf.BandIntervalMVDistance`, `Witness.intervalMVInterleaving` takes a band
witness between the derived direct images of the constant sheaves over a field to a
graded interval Mayer–Vietoris interleaving at the same radius. The source spaces are
`R1Space`s with paracompact opens and bases of contractible opens. Every interval
singular homology group of each height is assumed reflexive. The interleaving uses the
duals of the cohomological maps and commutes with the signed boundary in every degree.
`intervalMVDistance_le_distance` gives the corresponding distance bound.
`intervalMVDistance_le_distanceB_realizationHeight` gives the bound for bounded direct
images of two finite PL heights, using interval homology finiteness.
`Witness.intervalMVInterleaving_realizationHeight` uses the same finiteness result to
turn a witness between the bounded-below constant-coefficient derived direct images
of two finite PL heights into a signed interval interleaving at its radius.

`TDA.Sheaf.TriangleBarcodeExamples.intervalMVDistance_translate` gives equality of
the interval Mayer–Vietoris distance, the bounded band distance, and the graded
barcode matching distance for the triangle boundary height with vertex values
`0, 1, 2` and its translate by `t`. Their common value is `ENNReal.ofReal |t|`.
`transportedBoundaryAndSwap` exhibits a degree-one class for the rational triangle
whose connecting boundary and its radius-`1/8` forward image both change sign when the
cover is swapped. The forward image and the backward boundary after the round trip are nonzero.

In `TDA.Sheaf.BandIntervalMVReverse`,
`Witness.exists_gradedMatching_cost_le_of_normalized` transfers a normalized band
witness to an affordable matching of the original interval occurrences.
`HasWindowCohomologyInterleaving.exists_gradedMatching_cost_le` takes ordinary
cohomological window equations at a common radius and gives that matching directly.
`windowCohomologyInterleaving_of_realizationHeight` takes interleavings at a common
radius of the two finite PL heights' interval singular homology in every natural degree.
For each integer degree it returns an interleaving at that radius of the opposite window
cohomology functors of the bounded-below constant-coefficient derived direct images over a
field. In nonnegative degrees it transports the dual maps through the height comparisons.
In negative degrees both window cohomology systems vanish.

`distanceB_realizationHeight_le_intervalMVDistance` gives the reverse bound for
the bounded direct images of two finite PL heights under the forward theorem's
hypotheses. `intervalMVDistance_eq_distanceB_realizationHeight` gives equality.
At distance zero, `intervalMVDistance_realizationHeight_eq_zero_iff_nonempty_iso`
identifies the bounded direct images up to isomorphism, and
`intervalMVDistance_realizationHeight_eq_zero_iff_gradedBarcodeSets` identifies
their multisets of real interval supports in every cohomological degree.
`BandIntervalMVReverseExamples` uses the equality for the triangle boundary
height and its translate.

## Cohomology on open interval windows

In `TDA.Sheaf.IntervalWindowCohomology`, `windowSectionsHomEquiv` reconstructs
a morphism of real-line module sheaves from a natural transformation on their
ordinary interval sections. `windowSectionsHomEquiv_apply` computes its action
on every window and `windowSectionsHomEquiv_symm_apply` computes restriction of
a sheaf morphism. The window category includes the empty interval, rays and the
whole line.

`windowCohomology` gives the contravariant window presheaf in an integer
cohomological degree and acts additively on derived morphisms
(`windowCohomology_additive`).
`windowCohomologySingleIso` identifies this presheaf in the degree of a single
with its ordinary section presheaf. The comparison intertwines maps of singles
by `windowCohomologySingleIso_naturality`. Over a field,
`isZero_windowCohomology_gradedInterval` gives vanishing in other degrees for
closed intervals, half-open intervals, open and closed rays, and the whole line.

## Derived witnesses from window equations

In `TDA.Sheaf.BandIntervalWindowPull`, `intervalBandWindowSectionsIso` identifies
derived sections on an interval after band convolution with those on the thickened interval. The resulting
`windowPull` of a derived map from a convolution is natural in the window by
`windowPull_restrict`. `windowPull_comp_map` describes the action of two
successive maps through the inverse band comparison. `windowPull_aug`
identifies the action of augmentation with window restriction.

`HasWindowCohomologyInterleaving` means that the cohomological window systems
admit ordinary interleavings in all integer degrees at one radius. It is
invariant under isomorphism of the inputs by `HasWindowCohomologyInterleaving.congr`.
For two finite graded interval sums,
`HasWindowCohomologyInterleaving.exists_normalized_biproduct` constructs a
derived band witness at that radius after a common convolution above all
bounded-open half-lengths. The normalized support and effective degree of
each occurrence are part of the result.

## Degree-zero band convolution of interval sheaves

For every real `ε`, `outSet0 ε I` consists of the centres `y` where
`I ∩ [y - ε, y + ε]` is nonempty and closed. For a locally closed order-connected `I`
and an order-connected open `U`, `meetsClosed_outSet0_iff` gives
`MeetsClosed (outSet0 ε I) U ↔ MeetsClosed I (bandOpen ε U)`.
Over a ring `k` with derived category instances for the line and each band space `D a`,
`H0TSectionsIso_hom_map` and `H0TSectionsIso_hom_map_assoc` identify restriction between
nested order-connected opens in degree-zero convolution with restriction between their
thickenings at any real radius.

For a field `k`, an interval sheaf with support `I = intervalSet p J`, and `0 ≤ ε`,
`nonempty_iso_H0T_interval` identifies `H⁰(T_ε (Φ(interval J)[0]))` with the interval
sheaf of any interval set equal to `outSet0 ε I`. `bandBreakpoints p ε` consists of the input
breakpoints shifted by `-ε` and `+ε`. For nonempty output, `exists_intervalSet_outSet0` gives
an interval of that sorted stratification, and `exists_intervalSheaf_H0T` gives the
corresponding sheaf isomorphism. `isZero_H0T_interval` gives the zero sheaf for empty output and
`isConstructible_H0T_interval` gives constructibility for the shifted breakpoints in
both cases. The zero-sheaf criterion `isConstructible_of_isZero` applies to every finite
stratification given by strictly increasing breakpoints.

The following endpoint formulas take `0 ≤ ε`. For bounded inputs, the closed interval
formula takes `a ≤ b` and the open and half-open formulas take `a < b`.

| Input | Degree-zero output | Lemma |
| --- | --- | --- |
| `[a, b]` | `[a - ε, b + ε]` | `outSet0_Icc` |
| `[a, b)` | `[a - ε, b - ε)` | `outSet0_Ico` |
| `(a, b]` | `(a + ε, b + ε]` | `outSet0_Ioc` |
| `(a, b)` | `(a + ε, b - ε)` | `outSet0_Ioo` |
| `[a, ∞)` | `[a - ε, ∞)` | `outSet0_Ici` |
| `(a, ∞)` | `(a + ε, ∞)` | `outSet0_Ioi` |
| `(-∞, b]` | `(-∞, b + ε]` | `outSet0_Iic` |
| `(-∞, b)` | `(-∞, b - ε)` | `outSet0_Iio` |
| `{a}` | `[a - ε, a + ε]` | `outSet0_singleton` |
| `ℝ` | `ℝ` | `outSet0_univ` |

The open bounded output is empty when `b - a ≤ 2ε`.
`TDA.Sheaf.BandIntervalDegreeZeroExamples` checks the endpoint formulas at radius `1`,
a nonzero stalk at the right endpoint of the output of the singleton at `0`, and
vanishing of the open unit interval output at radius `1/2`.

### Degree-zero radius maps

`TDA.Sheaf.BandIntervalMaps` provides `H0Restr k h F`, the degree-zero map induced by
`restr k h` at `F[0]`. For a ring `k`, a sheaf of `k`-modules and an order-connected
open `U`, `H0TSectionsIso_hom_restr` identifies the radius map with restriction from
`F(bandOpen ε U)` to `F(bandOpen δ U)` for real radii `δ ≤ ε`.
The form `H0TSectionsIso_hom_restr_assoc` composes the equation with a map out of its target.

For the interval sheaf `(extension k hp).obj (interval (orient m) J)` over a field,
write `I = intervalSet p J`. For `0 ≤ δ ≤ ε`, `H0Restr_interval_ne_zero_iff` says that
the radius map is nonzero exactly when `outSet0 ε I ∩ outSet0 δ I` is nonempty.
`TDA.Sheaf.BandIntervalMapsExamples` checks a radius map for a singleton and a radius map
between disjoint nonempty half-open outputs.

For `h : 0 ≤ ε`, `H0Aug k h F` is the degree-zero augmentation from convolution of
`F[0]` to `F`. On an order-connected open `U`, `H0TSectionsIso_hom_aug` identifies it with
restriction from `F(bandOpen ε U)` to `F(U)`. The form
`H0TSectionsIso_hom_aug_assoc` composes this equation with a map out of `F(U)`.
For an interval sheaf, `H0Aug_interval_ne_zero_iff` tests nonvanishing by the
intersection `outSet0 ε I ∩ I`. The zero-radius formula `outSet0_zero` holds for
every subset of the real line.

For additive left exact functors `F` and `G` between abelian categories, the lemma
`TDA.Sheaf.homologyZeroRightDerivedSingleIso_inv_naturality` identifies the map
`H⁰(Rτ(X[0]))` with `τ.app X` for `τ : F ⟶ G`.
`homologyZeroRightDerivedSingleIso_inv_naturality_assoc` composes the comparison square
with a map out of `H⁰(RG(X[0]))`.

## Cohomology of band fibres with interval coefficients

For real `ε` and `y`, `windowInclusion ε y` includes the compact interval
`[y - ε, y + ε]` into the line. For a ring `k`, take the inverse image of the
sheaf `F` along this inclusion, place it in degree zero, and take the derived
pushforward along the map from the window to the point.
`fibreCohomology k ε y F i` is the degree-`i` cohomology sheaf of this pushforward.
The construction uses derived category instances for the window and the point.

For real `ε`, `outSet1 ε I` consists of the centres whose window contains `closure I`
when `I` is nonempty and open. For `a < b`, `outSet1_Ioo` gives `[b - ε, a + ε]`,
and `outSet1_Ioo_threshold` gives the singleton `{(a + b) / 2}` when `2 * ε = b - a`.
The endpoint formulas for nonempty bounded closed and half-open intervals, rays,
singletons and the whole line give the empty set. For strictly increasing breakpoints
`p` and `I = intervalSet p J`, `exists_intervalSet_outSet1` realizes a nonempty output
on the sorted shifted breakpoint stratification at `0 ≤ ε`.

Over a ring, `isZero_H_one_of_germSurjective_away` gives degree-one vanishing for the
derived pushforward of a sheaf placed in degree zero from an order-connected subset
of the line to a point. It uses derived category instances for the subset and the
point and surjective germs on opens avoiding a fixed point.
Over a field `k`, for the interval sheaf `(extension k hp).obj (interval (orient m) J)`,
`isZero_fibreCohomology_one_interval` gives vanishing at centres outside `outSet1 ε I`
at any real radius. It uses derived category instances for the window and the point.

Over a field, the following results also use derived category instances for the line
and each band space `D a`, in addition to the window and point instances.

- For an arbitrary sheaf `F` and real `ε`, `nonempty_iso_pullback_homology_T_fibre`
  identifies the pullback of degree-`i` convolution cohomology of `F[0]` to `y`
  with `fibreCohomology k ε y F i`. `nonempty_iso_stalk_T_fibre` identifies the
  convolution stalk at `y` with the stalk of that fibre cohomology sheaf at the point.
- At `0 ≤ ε`, `nonempty_iso_fibreCohomology_zero_interval` gives the stalk module `k`
  at the point for `y ∈ outSet0 ε I`. `isZero_fibreCohomology_zero_interval` gives
  vanishing of the fibre cohomology sheaf for the other centres.
- At any real `ε`, `isZero_stalk_H1T_interval` gives zero degree-one convolution
  stalks outside `outSet1 ε I`.

The following results over a field use instances for the line, every band space `D a`,
the point and every closed window `[u,v]`.

- For any sheaf placed in degree zero and any real radius, `isZero_homology_T_single`
  gives vanishing outside cohomological degrees zero and one.
- At `0 ≤ ε`, `isZero_H1T_interval` gives a zero degree-one sheaf for an empty output.
  At centres in `outSet1 ε I`, `nonempty_iso_stalk_H1T_interval` identifies the stalk
  with `k` via the degree-zero endpoint restriction.
  `nonempty_iso_fibreCohomology_one_interval` identifies the fibre stalk module with
  `k` at the same centres.
- At `0 ≤ ε`, `nonempty_iso_H1T_interval` identifies the degree-one sheaf with the
  interval sheaf of any supplied realization of `outSet1 ε I`.
  `exists_intervalSheaf_H1T` gives the realization and isomorphism on the sorted
  shifted breakpoints for a nonempty output.
- At `0 ≤ ε`, `isConstructible_H1T_interval` gives degree-one constructibility on
  `bandBreakpoints p ε`. `hasConstructibleCohomology_T_interval` gives constructibility
  in every degree on the sorted shifted breakpoints. `hasConstructibleCohomology_T`
  gives the same constructibility for any sheaf that is constructible for
  `breakpoints p` and is placed in degree zero.

On the one-breakpoint basis, the endpoint cokernel restricts by isomorphisms between
opens that meet the closed output interval. The representative-point lemma
`exists_mem_inter_subset` chooses a point of a basic open equal to every breakpoint
in the open.

## Derived convolution of real interval sheaves

`TDA.Sheaf.BandIntervalConvolution` computes convolution of the interval sheaf of
`I = intervalSet p J` placed in degree zero, over a field and at radius `ε ≥ 0`.
`gradedBarcodeSets_T_interval` gives the singleton multiset `{outSet0 ε I}` in degree
zero when that set is nonempty, the singleton multiset `{outSet1 ε I}` in degree one
when that set is nonempty, and the empty multiset in the other degrees.
`outSet0_eq_empty_of_outSet1_nonempty` gives the dichotomy for order-connected sets.
`gradedBarcodeSets_T_decomposition` adds these multisets degreewise for any given
finite interval decomposition of a constructible sheaf, retaining multiplicities.

`nonempty_iso_T_interval_zero` and `nonempty_iso_T_interval_one` identify the derived
object with the sheaf of any supplied realization of the respective output set,
placed in its output degree. For a finite strata interval on strictly increasing breakpoints
and a nonnegative radius, `interval_output_nonempty` gives a nonempty output in degree zero
or one.
`exists_intervalSheaf_T` uses this guarantee to select an output interval on the
sorted shifted breakpoints and identify its placed sheaf with the convolution.

The endpoint corollaries give an interval on the sorted shifted breakpoints, its
support, and an isomorphism in `D⁺` with the interval sheaf placed in the given degree.

| Declaration | Input | Output support | Degree |
|---|---|---|---|
| `exists_intervalSheaf_T_Icc` | `[a,b]` | `[a − ε,b + ε]` | 0 |
| `exists_intervalSheaf_T_Ico` | `[a,b)` | `[a − ε,b − ε)` | 0 |
| `exists_intervalSheaf_T_Ioc` | `(a,b]` | `(a + ε,b + ε]` | 0 |
| `exists_intervalSheaf_T_Ioo_below` | `(a,b)`, `2ε < b − a` | `(a + ε,b − ε)` | 0 |
| `exists_intervalSheaf_T_Ioo_threshold` | `(a,b)`, `2ε = b − a` | `{(a + b)/2}` | 1 |
| `exists_intervalSheaf_T_Ioo_above` | `(a,b)`, `b − a < 2ε` | `[b − ε,a + ε]` | 1 |
| `exists_intervalSheaf_T_Ici` | `[a,∞)` | `[a − ε,∞)` | 0 |
| `exists_intervalSheaf_T_Ioi` | `(a,∞)` | `(a + ε,∞)` | 0 |
| `exists_intervalSheaf_T_Iic` | `(−∞,b]` | `(−∞,b + ε]` | 0 |
| `exists_intervalSheaf_T_Iio` | `(−∞,b)` | `(−∞,b − ε)` | 0 |
| `exists_intervalSheaf_T_univ` | `ℝ` | `ℝ` | 0 |
| `exists_intervalSheaf_T_singleton` | `{a}` | `[a − ε,a + ε]` | 0 |

`TDA.Sheaf.BandIntervalConvolutionExamples` checks the three open-interval regimes,
a closed and a half-open interval, and a nonzero and a zero degree-zero augmentation.

### The threshold augmentation

For `a < b` and `2 * ε = b - a` with `ε ≥ 0`, let `F` be the interval sheaf of
`(a, b)`. In `TDA.Sheaf.BandIntervalDegreeOne`, `aug_interval_Ioo_threshold_ne_zero`
proves that the augmentation from `T_ε (F[0])` to `F[0]` is nonzero in `D⁺`.
`homologyFunctor_map_aug_interval_Ioo_threshold` proves that it induces the zero map
on cohomology sheaves in every degree.

In `TDA.Sheaf.BandIntervalConvolution`, `exists_ext_one_aug_interval_Ioo_threshold`
gives the midpoint interval on the sorted shifted breakpoints, the isomorphism
from `T_ε (F[0])` to its sheaf in degree one, and a nonzero `Ext¹` class from
that sheaf to `F`. Under `Ext.homEquiv` the class is the augmentation transported
by this isomorphism and shifted by one. The class uses `HasExt.{0}` for sheaves
on the real line, supplied by `hasExt_sheaf_realLine`.

- `hom_extension_interval_eq_zero_of_not_subset` in `TDA.Sheaf.RealIntervalSections`
  gives Hom vanishing between closed interval sheaves whenever the target
  interval is not contained in the source interval.
- `derivedUnit_commShift` and `corrRestr_commShift` in `TDA.Sheaf.DerivedPlus`
  give commutation with integer shifts for the derived inverse/direct image unit
  and for restriction of a derived correspondence.
- `restr_commShift` and `aug_commShift` in `TDA.Sheaf.BandConvolution` give the
  corresponding instances for the band radius maps and the augmentation.

`TDA.Sheaf.BandIntervalAugmentationExamples` checks the augmentation and its
`Ext¹` class for `(0, 2)` at radius one over `ℚ`, and the zero cohomology sheaf maps.

## Tensor products of sheaves

`TDA.Sheaf.SheafTensor` defines `presheafTensor` as the sectionwise tensor of
presheaves of modules over a commutative ring. The bifunctor `sheafTensor` sheafifies
that tensor, with unit `toSheafTensor`. The bifunctor `externalTensor` applies
inverse image along the two projections before taking the sheaf tensor on the
product space.

- `stalkSheafTensorIso` and `stalkExternalTensorIso` identify the stalk of the
  corresponding tensor with the tensor of the stalks. The equations
  `stalkSheafTensorIso_naturality` and `stalkExternalTensorIso_naturality` express
  naturality in both arguments.
- `toSheafTensor_germ` computes the stalk comparison on sections of the
  presheaf tensor. In particular, `stalkSheafTensorIso_germ_tmul` sends the germ
  of a pure tensor to the pure tensor of the two germs.
- `externalTensorLeft` fixes the first factor, and `externalTensorLeftMap`
  gives the natural transformation induced by a morphism of first factors.
  Over a field, `externalTensorLeft_exact` gives preservation of finite limits
  and colimits. Thus `externalTensorLeftPlus` acts by termwise external tensor
  on bounded-below complexes, and `externalTensorLeftPlusMap` gives the induced
  maps on the bounded-below derived category.

## External tensors with closed scalar kernels

For a closed subset `A ⊆ X`, `locallyClosedConstantIsoClosedPushforward`
identifies its scalar kernel with the constant sheaf on `A` pushed forward
to `X`. The theorem `locallyClosedConstantIsoClosedPushforward_restrict`
identifies scalar restriction with `closedConstantPushforwardRestrict`.
The stalk isomorphism `closedKernelStalkIso` evaluates scalar germs at points
of `A` by `germ_closedKernelStalkIso`.

The isomorphism `closedKernelExternalTensorIso` identifies tensor with this
kernel on `X × Y` with inverse image from `Y` along the second projection
of `A × Y`, followed by direct image along `closedCylinderInclusion`.
On the cylinder, `closedKernelExternalTensorIso_stalk_tmul` computes the
comparison as scalar multiplication, and
`isZero_stalk_externalTensor_closedKernel` gives vanishing off the cylinder.
The theorem `closedKernelExternalTensorIso_restrict` compares the maps
for nested closed subsets. Over a field,
`closedKernelExternalTensorPlusIso` gives the bounded-below comparison,
and `closedKernelExternalTensorPlusIso_restrict` identifies the derived
scalar restriction with the canonical derived inclusion unit expressed by
`corrRestr`.

## Real-line convolution in addition coordinates

For field coefficients, `BandConvolution.convolutionPlus k a` tensors an
object of the bounded-below derived category with the degree-zero kernel
on `[-a,a]` using the external product, then takes derived direct image
with proper support along `additionMap`.

- `isProperMap_additionCylinderOutput` proves properness of addition on
  the kernel cylinder. `convolutionPlusIsoAdditionCylinder` compares the
  actual proper-support direct image there with the ordinary correspondence.
- `additionCylinderIsoBand` uses the shear to transport that correspondence
  to band coordinates. `bandToAdditionCylinder_input` and
  `bandToAdditionCylinder_output` identify the two projections.
  `additionCylinderIsoBand_hom_eq_corrRestr` gives the shear map as
  correspondence restriction with these endpoint identifications. Composing
  the comparisons gives the isomorphism
  `bandIsoConvolutionPlus : T k a ≅ convolutionPlus k a`, natural in the
  derived input.
- `convolutionPlusStalkIso k a y` identifies the derived stalk at `y` after convolution at
  radius `a` with derived sections over `[y - a, y + a]` of the inverse image of the input
  along the interval inclusion. This comparison is natural in the bounded-below input.
- For `a ≤ b`, `convolutionRestr` is induced by restriction of the kernel on
  `[-b,b]` to `[-a,a]`. The theorem `bandIsoConvolutionPlus_restr` identifies
  this map with `restr` through the comparison.
- `convolutionZeroIso` comes from the second projection of the cylinder at
  radius zero. The equation `bandIsoConvolutionPlus_unit` identifies it
  with the band unit `T0Iso` under the same comparison.

`AdditionChain.isPullback_first_second` identifies the chain of
cylinders with the pullback over the middle real coordinate. The sum map sends
`(u,v,x)` to `(u+v,x)`. It is proper, and `AdditionChain.intervalFibration`
describes its fibres as closed intervals, which are nonempty by
`AdditionChain.fibre_nonempty` for nonnegative radii. Proper base change gives `AdditionChain.toChain`,
and the interval-fibre unit makes `AdditionChain.totalRestr` invertible.
The product `convolutionCompPlus` uses the base-change map followed by the inverse
of this restriction through the closed-cylinder comparison.

The counit transport `chainCounit_map_corrRestr` identifies the counits of two
commuting central squares. `corrCompToChain_naturality` gives the naturality of
the base-change mate with the specified identifications of the correspondence
legs. The pullback compositor used in this transport identifies the targets along
the associativity equation of the underlying continuous maps.
`AdditionChain.shear_toChain` and
`AdditionChain.shear_totalRestr` give the corresponding squares for the base-change
map and the sum-radius restriction. The equation `bandIsoConvolutionPlus_comp`
identifies `convolutionCompPlus` with `TComp` through the comparison.

### Bounded real-line convolution

`isGE_isLE_convolutionPlus_obj` sends an input in cohomological degrees
`[m,n]` to degrees `[m,n+1]`. The theorem `preservesBounded_convolutionPlus`
gives the restriction `convolutionBounded` along `boundedToPlus`.
`convolutionBounded_comp_boundedToPlus` identifies the restricted functor
after inclusion with the original functor applied to the included object.
The comparison `bandIsoConvolutionBounded` with `TB` respects the scalar
radius maps and the zero-radius unit by `bandIsoConvolutionBounded_restr`
and `bandIsoConvolutionBounded_unit`.

The bounded product `convolutionCompBounded` is the restriction of
`convolutionCompPlus` along `boundedToPlus`. Theorems
`whiskerRight_convolutionCompBounded_hom` and `bandIsoConvolutionBounded_comp`
give its compatibility with the inclusion and with the bounded band comparison.

### Convolution witnesses and distances

A `ConvolutionWitness` or `ConvolutionWitnessBounded` at a finite
nonnegative radius consists of two maps. Each composite uses the inverse
product for that radius with itself and the augmentation at the sum
radius. The equivalences `convolutionWitnessEquiv` and
`convolutionWitnessBoundedEquiv` transport the maps across the comparison
at the same radius.

The equations `convolutionDistance_eq` and `convolutionDistanceBounded_eq`
identify the extended convolution distances with `distance` and
`distanceB`. The infima use the same radii for which a witness exists,
so both distances have value `⊤` when the set of radii is empty.

### Closed bands and lenses in a normed space

`TDA.Sheaf.NormedBandGeometry` (namespace `TDA.Sheaf.NormedBand`) works in a normed group `E`.
`band E a` is the set of pairs at distance at most `a`, `bandChain E a b` the set of triples
`(x, y, z)` with `dist x y ≤ a` and `dist y z ≤ b`, and `lens x z a b` the intersection
`closedBall x a ∩ closedBall z b`. All three are closed, and `mem_bandChain_iff_mem_lens`
identifies the lens with the middle points of the chains over `(x, z)`.

In a real normed space a lens is convex (`convex_lens`). For `0 ≤ a` and `0 ≤ b`,
`lens_nonempty_iff` states that the lens is nonempty exactly when `dist x z ≤ a + b`; the
equality case and `a = b = 0` are included. The point `lensPoint x z a b` is
`x + (a / (a + b)) • (z - x)`, which is `x` when `a + b = 0`, and `lensPoint_mem_lens` places it
in the lens. `surjective_forgetMiddle` is the resulting surjectivity of the projection of the
chains to the band of radius `a + b`.

In a proper space, in particular in a finite-dimensional real normed space, lenses are compact
(`isCompact_lens`) and both projections of the chains are proper: `isProperMap_forgetFirst` for
`(x, y, z) ↦ (y, z)`, whose fibres are closed balls (`forgetFirst_eq_iff`), and
`isProperMap_forgetMiddle` for `(x, y, z) ↦ (x, z)`, whose fibres are lenses
(`forgetMiddle_eq_iff`). The statements are about sets and continuous maps of subspaces; they
involve no sheaves. For the supremum norm a lens at the boundary distance can contain more than
one point (`TDA.Sheaf.NormedBandGeometryExamples`).

Supporting declarations: `mem_band`, `mem_lens`, `mem_band_iff_mem_closedBall` (the second points
of the band over `x` form `closedBall x a`), `isClosed_band`, `isClosed_bandChain`,
`isClosed_lens`, `dist_le_add_of_mem_bandChain`, `dist_le_add_of_lens_nonempty`,
`lensPoint_of_add_eq_zero`, and, for the projections `forgetFirst` and `forgetMiddle`,
`coe_forgetFirst`, `coe_forgetMiddle`, `continuous_forgetFirst`, `continuous_forgetMiddle`.

### Amplitude of derived sections on compact convex sets

`TDA.Sheaf.CompactConvexAmplitude` bounds the degrees of derived direct images of bounded-below
complexes of sheaves of `k`-modules, for a ring `k`. Degrees are those of the canonical
t-structure on `D⁺`; `plus_isLE_iff` states that `X.IsLE n` holds exactly when the homology of
`X` vanishes in every degree above `n`.

- `isLE_pushforwardPlus_obj_of_isClosedEmbedding`: `Rf_*` keeps `IsLE n` for a closed embedding
  `f`.
- `isLE_pushforwardPlus_comp_obj`: if `Rg_* (Rf_* G)` is `IsLE m`, so is `R(f ≫ g)_* G`.
- `IntervalFibration.isLE_pushforwardPlus_obj`: along an interval fibration, `IsLE n` becomes
  `IsLE (n + 1)`.
- `isLE_pushforwardPlus_toPt_of_isCompact_convex`: for a compact convex `C ⊆ V → ℝ` with `V`
  finite, `RΓ(C; G)` is `IsLE (n + Nat.card V)` when `G` is `IsLE n`.
- `isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank`: for a compact convex subset `K`
  of a finite-dimensional real normed space `E`, `RΓ(K; G)` is `IsLE (n + finrank ℝ E)`
  when `G` is `IsLE n`.
- `isGE_isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank` gives the same upper bound and
  preserves the lower bound `IsGE m` when `G` also satisfies it.

The convex set may be empty or a point. The statements bound degrees only; invertibility of a
derived unit is a separate statement (`CompactConvexProjection.isIso_derivedUnit_project_pi`).
Derived category structures on the point and on every compact interval are instance arguments.

### Band functors on a finite-dimensional normed space

`TDA.Sheaf.NormedBand` (namespace `TDA.Sheaf.NormedBand`) takes a normed group `E : Type`.
`space E` is `E` as a topological space, `D E a` the closed band `band E a` as a space, and
`p E a`, `q E a : D E a ⟶ space E` its projections (`p_apply`, `q_apply`); `toProd E a` is the
inclusion into `E × E` (`toProd_apply`). In a proper space `isProperMap_p` and `isProperMap_q`
hold. The fibre of `q E a` over `y` is the closed ball around `y`, embedded by `fibreEmb E a y`
(`coe_fibreEmb_apply`, `fibreEmb_comp_q`, `range_fibreEmb`, `isInducing_fibreEmb_toProd`).

`T k E a` is `pullbackPlus k (p E a) ⋙ pushforwardPlus k (q E a)` on `D⁺` of sheaves of
`k`-modules on `E`, for a ring `k`. `isGE_T_obj` keeps `IsGE m`. For a finite-dimensional real
normed space, `isLE_T_obj` sends `IsLE n` to `IsLE (n + finrank ℝ E)` and `isGE_isLE_T_obj`
states the amplitude `[0, finrank ℝ E]`; no condition on the radius `a` or on `k` occurs.

`isLE_pushforwardPlus_obj_of_compactFibres` is the fibrewise bound used in the proof: for a
closed map `f : X ⟶ Y` and a map `r : X ⟶ A` to a regular space, if every fibre of `f` is the
range of a map `i` from a compact Hausdorff space `K` with `i ≫ r` inducing, assume that
`RΓ(K; -)` sends `IsLE n` to `IsLE (n + d)` for every bounded-below complex and every
integer `n`, with the same integer `d` for every fibre. Then `Rf_*` satisfies that bound.
Derived category structures on `E`, on every band and on the point are instance arguments.
`isLE_T_obj` also takes them on every compact interval.

### The derived unit of the forget-middle projection of band chains

`TDA.Sheaf.NormedBandUnit` continues `TDA.Sheaf.NormedBand` for a normed group `E : Type`.
`Z E a b` is the space of chains `bandChain E a b`, with projections `pr₁₂ E a b`, `pr₂₃ E a b`
and `pr₁₃ E a b` to `D E a`, `D E b` and `D E (a + b)` (`coe_pr₁₂_apply`, `coe_pr₂₃_apply`,
`coe_pr₁₃_apply`) and the inclusion `toProd₃ E a b` into `E × E × E`. The equations `pr₁₂_q`,
`pr₁₃_p` and `pr₁₃_q` hold definitionally. In a proper space `isProperMap_pr₂₃` and
`isProperMap_pr₁₃` hold. `lensEmb E a b v` embeds the lens of the two points of `v` as the fibre
of `pr₁₃` over `v` (`coe_lensEmb_apply`, `range_lensEmb`, `isInducing_lensEmb_toProd₃`).

- `isIso_derivedUnit_of_compactFibres`: for a closed map `f : X ⟶ Y` and a map `r : X ⟶ A` to a
  regular space, if every fibre of `f` is the range of a map `i` from a compact Hausdorff space
  `K` with `i ≫ r` inducing and the derived unit of `K ⟶ pt` is an isomorphism, then the derived
  unit of `f` is an isomorphism.
- `isIso_derivedUnit_toPt_of_isCompact_convex`: the derived unit of `K ⟶ pt` is an isomorphism
  for a nonempty compact convex subset `K` of a finite-dimensional real normed space.
- `NormedBand.isIso_derivedUnit_pr₁₃`: for a finite-dimensional real normed space, `0 ≤ a` and
  `0 ≤ b`, the derived unit of `pr₁₃ E a b` is an isomorphism.

Nonemptiness of the lens fibres comes from `lens_nonempty_iff` and holds on the whole band of
radius `a + b`. The proof uses the coordinate projections of
`TDA.Sheaf.CompactConvexProjection` and no degree bound.

### The composition isomorphism of the band functors on a normed space

`TDA.Sheaf.NormedBandComposition` continues `TDA.Sheaf.NormedBandUnit` for a normed group
`E : Type`. `chainBallEmb E a b v` embeds the closed ball of radius `a` around the first point of
`v : D E b` as the fibre of `pr₂₃` over `v` (`coe_chainBallEmb_apply`, `chainBallEmb_comp_pr₂₃`,
`range_chainBallEmb`, `isInducing_chainBallEmb_toProd₃`), and `chainBallEmb_comp_pr₁₂` states that
`pr₁₂` carries it onto `fibreEmb E a` of that point.

- `isIso_baseChange_pr₁₂_q`: in a proper space and for all `a b : ℝ`, the base-change morphism
  `R(q a)_* ⋙ (p b)⁻¹ ⟶ pr₁₂⁻¹ ⋙ R(pr₂₃)_*` of the square `pr₁₂_q` is an isomorphism.
- `TCompRestr k E a b` is `corrRestr` along `pr₁₃` (`TCompRestr_eq`), from `T k E (a + b)` to
  `(pr₁₂ ≫ p a)⁻¹ ⋙ R(pr₂₃ ≫ q b)_*`; `isIso_TCompRestr` holds on a finite-dimensional real normed
  space for `0 ≤ a`, `0 ≤ b`.
- `TComp k E ha hb : T k E a ⋙ T k E b ≅ T k E (a + b)` for `0 ≤ a`, `0 ≤ b`, with components
  described by `TComp_hom_app_TCompRestr`.

### Radius maps and witnesses on a normed space

`TDA.Sheaf.NormedBandWitness` uses the namespace `TDA.Sheaf.NormedBand`. For `a ≤ b`,
`incl E h` is the inclusion of the two bands, and `restr k E h : T k E b ⟶ T k E a`
restricts along it. The restrictions preserve identities (`restr_refl`) and compose
(`restr_trans`). The diagonal identifies the zero band with the target, giving
`T0Iso k E : T k E 0 ≅ 𝟭 _`. For `0 ≤ a`, restricting to radius zero and applying this
isomorphism gives the augmentation `aug k E ha`. Its value at zero is `aug_zero`,
and `restr_comp_aug` identifies its composite with restriction.
For `hs : s = 0`, `T0IsoOfEq k E s hs` uses the derived category at the given radius.
At reflexivity it agrees with `T0Iso` (`T0IsoOfEq_zero`). Its forward map is the
augmentation (`aug_eq_T0IsoOfEq_hom`).

For a finite-dimensional real normed space, `Witness k E ha F G` consists of arrows
`T_a F ⟶ G` and `T_a G ⟶ F`. Its fields `hom_inv` and `inv_hom` identify the two
composites starting at radius `a + a` with the augmentations of `F` and `G`,
using the inverse of `TComp`. The operation `Witness.symm` exchanges the two arrows.

`TComp_hom_app_TCompRestr_eq` expresses composition followed by the outer restriction
in terms of the central counit `TCompCounit`. In `TComp_transportCounit` the adjoint
on a chain is the composite of the two adjacent counits. The same identity holds after
inverse image along any map into the chains (`transportCounit_TComp`).

### Stability of ordinary direct images into a normed space

For any ring `k : Type`, space `X : TopCat.{0}`, finite-dimensional real normed space
`E : Type`, and continuous maps `f g : X ⟶ space E`, suppose
`h : ∀ x, dist (f x) (g x) ≤ a`. For every `F` in the bounded-below derived category
of sheaves of `k`-modules on `X`, the graph section `directImageGraph f g h` gives
`directImageComparison k E f g h F : (T k E a).obj ((pushforwardPlus k f).obj F) ⟶
(pushforwardPlus k g).obj F`. The mate along `g` is the transported band counit
followed by the counit of `f` (`directImageComparison_adjoint`).

For nonnegative radii, `directImageComparison_comp` identifies the composite along
`f, g, l` with the comparison along `f, l` at the sum of the radii. The comparison
of a map with itself is its augmentation (`directImageComparison_self`). Together these
give `directImageWitness k E ha f g h F`. Its two equations identify the composites
with the radius-`a + a` augmentations of the ordinary direct images along `f` and `g`,
respectively. The two images live in `D⁺`; applying the result to images bounded above
requires an upper bound for each image.

For a finite-dimensional real normed space `E` and a ring `k`,
`TDA.Sheaf.NormedBand.TComp_inv_app_aug` states that the augmentations at radii `a` and `b`
compose through the inverse of `TComp` to the augmentation at radius `a + b`, for every
bounded-below input on `space E`.

### Projection of closed-band witnesses

In `TDA.Sheaf.NormedBandProjectionWitness`, let `E` be a finite-dimensional real normed
space and let `ℓ : space E ⟶ space ℝ` satisfy `h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y`.
For a ring `k : Type`, write `P = pushforwardPlus k ℓ` and
`c r = projectionComparison k ℓ h r`. For any bounded-below derived objects `F` and `G`
of sheaves of k-modules on E and any `hr : 0 ≤ r`, the function
`NormedBand.projectWitness k ℓ h` takes `w : Witness k E hr F G` to a witness of type
`Witness k ℝ hr (P.obj F) (P.obj G)`. The lemma `projectWitness_maps` identifies its arrows
with `(c r).app F ≫ P.map w.hom` and `(c r).app G ≫ P.map w.inv`, respectively. Both
round trips through the inverse real band composition give the augmentations at `r + r`.

### Non-expansion of convolution distance under projection

In `TDA.Sheaf.NormedBandProjectionDistance`, let `E` be a finite-dimensional real normed
space, `k` a field, and `ℓ : space E ⟶ realLine` a 1-Lipschitz map with distance bound
`h`. Write `P = pushforwardPlus k ℓ` for derived direct image along ℓ. For arbitrary
bounded-below derived objects `F` and `G` of sheaves of k-modules on `E`,
`NormedBand.project_admissible k ℓ h F G` includes the source closed-ball convolution
witness radii in the real-line band witness radii of `P.obj F` and `P.obj G`.
`NormedBand.distance_project_le k ℓ h F G` gives
`BandConvolution.distance (P.obj F) (P.obj G) ≤ NormedBand.convolutionDistance k E F G`.
The source distance is the extended infimum of the admissible radii, so the bound also
holds for an empty radius set or an unattained infimum.

### Projection of a closed band to the real line

In `TDA.Sheaf.NormedBandProjection` (namespace `TDA.Sheaf.NormedBand`), let `E : Type` be a
normed additive commutative group and `ℓ : space E ⟶ space ℝ` satisfy
`h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y`. For every `r : ℝ`, `projectBand ℓ h r`
applies ℓ to each coordinate of `D E r` (`projectBand_p`, `projectBand_q`).

In `TDA.Sheaf.NormedBandProjectionChain`, under the same hypothesis on ℓ,
`projectChain ℓ h a b : Z E a b ⟶ Z ℝ a b` applies ℓ to all three coordinates for any
real radii `a` and `b`. The continuous map commutes with `projectBand` on the first,
second and endpoint pairs by `projectChain_pr₁₂`, `projectChain_pr₂₃` and
`projectChain_pr₁₃`, at radii `a`, `b` and `a + b`, respectively.

For a ring `k : Type`, write `P = pushforwardPlus k ℓ` on bounded-below derived categories
of sheaves of k-modules. Then `projectionComparison k ℓ h r : P ⋙ T k ℝ r ⟶ T k E r ⋙ P`
restricts the real band along `projectBand ℓ h r`, applies the counit pulled back along
`p E r` (`projectionCounit`, `projectionCounit_app`) and splits the composite direct image
along `q E r ≫ ℓ`. See `projectionComparison_app` and `projectionComparison_naturality`.

For any `j : W ⟶ D E r` and `d : A ⟶ P.obj ((T k E r).obj F)`, `bandMate k ℓ j F d`
restricts the source band along j and transposes along `(j ≫ q E r) ≫ ℓ`.
`bandMate_eq` factors this through the projection counit and the transported source band
counit. For the comparison, `bandMate_comparison` gives the real band counit transported
along `j ≫ projectBand ℓ h r` followed by the projection counit along `j ≫ p E r`.
On the whole band this equation determines the component
(`projectionComparison_adjoint`, `projectionComparison_unique`).

`projectionComparisonLinear` takes a continuous linear functional of operator norm at most
one on a real normed space. `projectionComparisonUnit` takes the inner product with a unit
vector in a real inner product space. Over a field, `projectionPointIso` identifies the
successive derived direct images of the degree-zero constant sheaf on a point along
`ptOf x` and ℓ with the skyscraper at ℓ x.

In `TDA.Sheaf.NormedBandProjectionRestriction`, `projectionComparison_transport` gives the
two-counit equation above with the mate expanded using `bandMate_eq`. For any j,
`bandMate_injective` recovers d from its mate when
`P.map ((corrRestr k j (p E r) (q E r)).app F)` is a monomorphism.

Write `c r = projectionComparison k ℓ h r`. For `hrs : r ≤ s`, `projectBand_incl` commutes
projection with inclusion and `comparison_restr` gives the corresponding component equation

```lean
(c s).app F ≫ P.map ((restr k E hrs).app F) =
  (restr k ℝ hrs).app (P.obj F) ≫ (c r).app F
```

At zero, `comparison_zero` identifies `(c 0).app F ≫ P.map ((T0Iso k E).hom.app F)`
with `(T0Iso k ℝ).hom.app (P.obj F)`. For `hr : 0 ≤ r`, `comparison_aug` identifies
`(c r).app F ≫ P.map ((aug k E hr).app F)` with `(aug k ℝ hr).app (P.obj F)`.
Over a field, use one family of derived categories on all subspaces of ℝ × ℝ for both
presentations of the real band. The component at the direct image of the degree-zero
constant sheaf along `ptOf x` is nonzero for every such r
(`projectionComparison_point_ne_zero`), so `c r ≠ 0` (`projectionComparison_ne_zero`).

### Transposes on a two-step band chain

In `TDA.Sheaf.NormedBandProjectionTransposes`, let `E` be a finite-dimensional real normed
space, `ℓ : space E ⟶ space ℝ` a 1-Lipschitz map and `k : Type` a ring. Write
`P = pushforwardPlus k ℓ`, `U r = T k ℝ r` and `V r = T k E r` on bounded-below derived
categories of sheaves of k-modules. For `ha : 0 ≤ a` and `hb : 0 ≤ b`, both
`NormedBand.successive k ℓ h ha hb` and `NormedBand.total k ℓ h ha hb` have type
`P ⋙ (U a ⋙ U b) ⟶ V (a + b) ⋙ P`, where h witnesses the distance bound.
The first applies `projectionComparison` at a under the outer functor `U b`, then at b,
and uses `TComp` on E. The second uses `TComp` on ℝ before comparing at a + b.

For every input F on E, `NormedBand.comparison_transposes` equates their `bandMate`
components at `i = pr₁₃ E a b` on `Z E a b`. Both arrows go from the pullback of
`(U b).obj ((U a).obj (P.obj F))` along `(i ≫ q E (a + b)) ≫ ℓ` to the pullback of F
along `i ≫ p E (a + b)`.

In `TDA.Sheaf.NormedBandProjectionComposition`, under the same hypotheses,
`NormedBand.comparison_comp` gives the equality of natural transformations
`successive k ℓ h ha hb = total k ℓ h ha hb`. At each F, `comparison_comp_app` expands
the square using both forward maps of `TComp`. With `c r = projectionComparison k ℓ h r`,
`comparison_comp_inv_app` gives the corresponding formula for splitting the bands.

```lean
(TComp k ℝ ha hb).inv.app (P.obj F) ≫ (U b).map ((c a).app F) ≫ (c b).app ((V a).obj F) =
  (c (a + b)).app F ≫ P.map ((TComp k E ha hb).inv.app F)
```

### Direct images with proper support on a common closed subspace

Let `i : S ⟶ X` be a closed embedding and let every cohomology sheaf of `F : D⁺(X; k)`
have zero stalks outside its image. If `i ≫ f` is proper, `properSupportImageIsoRestricted`
identifies `Rf_! F` with the ordinary image of `i⁻¹ F` along `i ≫ f`. It composes the derived
inclusion into ordinary direct image with the closed-support unit and the composition isomorphism.

For maps `f g : X ⟶ space V` into a finite-dimensional real normed space, assume
`‖f (i s) - g (i s)‖ ≤ r` for every `s : S` and `0 ≤ r`. Properness of `i ≫ f` implies
properness of `i ≫ g` by `isProperMap_of_dist_le`. Then `NormedBand.properSupportDirectImageWitness`
gives a radius-`r` witness between `Rf_! F` and `Rg_! F` over any coefficient ring `k : Type`.
Its two composites are the augmentations at `r + r`, obtained by `NormedBand.Witness.congr`
from the ordinary witness on `S`. The images lie in `D⁺`. Applying this result to bounded
images requires an upper bound on each image.

### Convolution with the constant sheaf on a closed ball

In `TDA.Sheaf.NormedBandConvolution`, `NormedBand.convolutionPlus k E a` on bounded-below
complexes takes the external tensor product with the closed-ball scalar kernel and then the
derived proper-support image along addition. The coefficients form a field. On a proper
normed additive commutative group, `bandIsoConvolutionPlus` identifies this functor with
`NormedBand.T k E a`. The shear sends a band point `(x,y)` to the increment and input
`(y-x,x)`. The restricted addition map is proper on this cylinder.

For `a ≤ b`, `bandIsoConvolutionPlus_restr` identifies restriction of the band with the scalar
kernel map from the larger ball to the smaller ball. At radius zero the cylinder projects
homeomorphically onto the input. Its unit and the radius restrictions give the augmentation
square `bandIsoConvolutionPlus_aug` for `0 ≤ a`. In finite real dimension,
`isGE_isLE_convolutionPlus_obj` sends degree bounds `[m,n]` to `[m,n + finrank ℝ E]`.
On the line, `convolutionPlus_real` identifies the functor with interval convolution.
For the sup norm on `Fin n → ℝ` and `r : ℝ≥0`, `convolutionPlus_eq_box` identifies it with
`ClosedBoxConvolution.convolution n k r`. With a common choice of derived category on each
closed-set cylinder, `bandIsoConvolutionPlus_real` and `bandIsoConvolutionPlus_eq_box`
identify the corresponding natural isomorphisms as well. On the line, `convolutionRestr_real`
and `convolutionZeroIso_real` give the scalar-restriction and zero-unit squares.

For `a,b ≥ 0` in finite real dimension, `NormedBand.convolutionCompPlus` identifies
successive convolutions with convolution at radius `a+b`. In `NormedBand.AdditionChain`,
`Space E a b` consists of `(u,v,x)` with increments in the two balls. Its first two arrows
are `(u,x)` and `(v,u+x)`. Proper base change gives `toChain`. The third arrow `(u+v,x)`
induces `totalRestr`, invertible by the compact-convex lens computation under the chain
shear. `bandIsoConvolutionPlus_comp` proves that the resulting product agrees with
`NormedBand.TComp`. On the real line, `convolutionCompPlus_real` gives the product square
with interval convolution.

For a finite-dimensional real normed space and a field, `NormedBand.ConvolutionWitness`
consists of two convolution maps whose composites give the augmentations at radius `r+r`.
`convolutionWitnessEquiv` identifies it with `NormedBand.Witness`. For a bounded-below input,
`convolutionDirectImageWitness` uses the displacement bound everywhere on the source.
`convolutionProperSupportDirectImageWitness` uses the bound on a common closed support of
all cohomology sheaves and properness of the first map there. Its endpoints are the actual
derived images with proper support. `realConvolutionWitnessEquiv_apply` identifies the
transported witness on the real line with the closed-interval construction.
`realConvolutionWitnessEquiv_maps` computes both arrows by the equality of kernel functors.

In `TDA.Sheaf.NormedBandProjectionConvolution`, let `E` be a finite-dimensional real normed
space, `k` a field, and `ℓ : space E ⟶ realLine` a 1-Lipschitz map with distance bound `h`.
For a closed-ball convolution witness `w` of radius `r ≥ 0` between bounded-below objects
`F` and `G`, `NormedBand.projectIntervalBand k ℓ h w` gives the real-line band witness
between the derived direct images along `ℓ`. `NormedBand.projectConvolutionWitness k ℓ h w`
presents it as an interval convolution witness at the same radius.
`projectConvolutionWitness_maps` expresses both arrows using the source band comparison,
the projection comparison, and the real-line band and convolution identifications.
`projectConvolutionWitness_composites` gives both interval convolution augmentations at
`r + r`.

For bounded-below objects over a field on a finite-dimensional real normed space,
`NormedBand.convolutionDistance` is the extended nonnegative infimum of finite radii
admitting a closed-ball convolution witness. `convolutionDistance_eq_band` gives the
same infimum using band witnesses. `distance_le_convolutionDistance_of_transport`
bounds the real-line band distance by the source convolution distance when every source
witness radius admits a real-line band witness at the same radius. `convolutionDistance_eq_top_iff` characterizes
infinite distance by the absence of finite witnesses.
`convolutionDistance_congr` and `convolutionDistance_self` give isomorphism invariance
and zero distance to the same object.
`convolutionDistance_le_of_directImage` bounds the distance between the derived direct
images of a common input by a uniform pointwise displacement bound on the two maps.
`convolutionDistance_real` identifies the normed-space distance on ℝ with the
real-line band distance. `convolutionDistance_real_skyscraper_zero` gives infinite
distance from the skyscraper with coefficients in ℚ at the origin to zero.

### Rational point-cloud projection distance

`TDA.Sheaf.RationalPointProjection.squaredDistance v A B` projects two finite multisets
of rational planar points by the rational covector `v`. It returns `.invalidDirection`
for zero, `.infinite` for unequal cardinalities with a nonzero covector, or `.finite q`
for the exact rational square of the distance in the Euclidean unit direction.
`squaredDistance_zero`, `squaredDistance_of_card_ne` and `squaredDistance_of_card_eq`
give these cases. The finite calculation divides the square of the sorted maximum gap
by `directionSq v`, which is positive for nonzero `v` by `directionSq_pos`.

`monotone_sortedHeight` and `multiset_ofFn_sortedHeight` certify the sorted occurrence
heights, including duplicates. For an occurrence bijection, `maxGap_le_iff` characterizes
a bound by its nonnegativity and the bound at each pair. `maxGap_nonneg` gives nonnegativity,
and `maxGap_eq_zero_or_exists` gives attainment at a pair when the cost is positive.
`maxGap_sorted_le` compares each bijection of two nondecreasing height families with the
sorted pairing. `sortedHeight_maxGap_isLeast` gives the resulting minimum for projected
clouds.

`directionNorm_pos` gives positivity of `Real.sqrt (directionSq v : ℝ)` for a nonzero
rational covector. `cast_dot_eq_inner` identifies the cast rational dot product with
the Euclidean inner product of the cast covector and point.

`unitDirection_norm` gives the unit norm for a nonzero covector, and
`multiset_ofFn_unitHeight` identifies the real unit heights with inner-product projections.
Over a field, `matchingDistance_unitHeight` identifies the graded matching distance
of the corresponding real-line degree-zero skyscraper occurrences, for equal cardinalities,
with the sorted maximum gap divided by the Euclidean norm of the covector.
`matchingDistance_unitHeight_card_ne` gives infinite cost for unequal cardinalities.
`squaredDistance_finite_iff` identifies the exact finite rational output with the square of
the real matching distance. `distance_skyscraper_biproduct` gives the corresponding
band distance between finite sums of degree-zero skyscrapers.

The clouds `diagonalCloud` and `offDiagonalCloud` contain the complementary diagonals of
the unit square. `fixture_pair_costs` gives the two occurrence-bijection costs before
normalization. For nonzero rational covectors, `fixture_all_directions` gives the smaller
squared coordinate divided by the sum of both squared coordinates, and `fixture_half_iff`
characterizes equality with one half by equality of the absolute coordinates.
`fixture_le_half` gives a finite result of at most one half for every nonzero rational
covector. `fixture_horizontal`, `fixture_vertical` and `fixture_diagonal` compute the
squared distances `0`, `0` and `1/2`.

### Real directions for the complementary diagonals

In `TDA.Sheaf.RealPointProjectionFixture`, `pairCost` takes the maximum absolute gap
for a pairing between the two projected occurrence families `[0, u + v]` and `[v, u]`.
`pair_costs` gives `|v|` for the identity pairing and `|u|` for the swap.
`squaredDistance_isLeast` identifies `squaredDistance u v` as the attained minimum over
all occurrence pairings of the squared pairing cost divided by `u² + v²`.
For a nonzero real pair, `squaredDistance_eq` gives
`min (u²) (v²) / (u² + v²)`. `squaredDistance_le_half` bounds it by one half and
`squaredDistance_half_iff` characterizes equality by `|u| = |v|`.

### Exact rational graded interval matching

`TDA.Sheaf.RationalGraded.QE` covers the four bounded nonempty interval shapes, four
rays and the whole line. A `Bar` pairs these endpoint data with an integer cohomological
degree. `Cost` is `WithTop ℚ`. The bounded constructors require endpoint validity, and
infinity is a cost for valid bars. `dropCost` gives half the length for bounded half-open
intervals and infinity for the other shapes. The theorems `dropCost_nonneg` and
`pair_nonneg` give nonnegativity.

In a common degree, `pair` uses the maximum absolute endpoint gap for equal shapes,
with a cap by the larger deletion charge for bounded half-open intervals. Two whole-line
bars in a common degree cost zero. Across degrees it uses the larger deletion charge,
with one override for a bounded open interval `(l, r)` in degree `i` and a bounded closed
interval `[u, v]` in degree `i + 1`. The override is `max (r - u) (v - l)` in either
argument order. Different shapes in the same degree also cost the larger deletion charge.

A `ChoiceMap xs ys` assigns each source list position either deletion or a target position.
`Legal` requires distinct sources to select distinct targets. `score` takes the
maximum of the pair charges, the source deletion charges and the missed target deletion
charges, with empty maximum zero. The theorem `score_le_iff` tests a bound by checking
nonnegativity of the bound and each of the three charge families. `best xs ys`
enumerates all legal assignments, retaining distinct positions for repeated values.
Theorems `best_optimal` and `best_nonneg` give an attaining legal assignment, the lower
bound for every legal score, and nonnegativity.

At any positive real scale `a`, `realizeE a ha` multiplies each endpoint by `a`.
Under `scale a`, `drop_ok` and `pair_ok` identify the rational charges with
`IntervalEndpoints.deletionCost` and `IntervalEndpoints.totalPairCost` of the realized
intervals in the original degrees. The interpretation preserves zero and preserves and
reflects infinity by `scale_zero` and `scale_eq_top_iff`. For a positive scale it
preserves cost bounds by `scale_mono`.

`Presents a ha xs hp X` gives a bijection from list positions to graded interval
occurrences on the strictly increasing real grid of `hp`. It preserves the integer
degree and the support after scaling, including separate positions for tied copies.
For two such presentations on independent grids and one common positive scale,
`best_ok` identifies `scale a (best xs ys)` with the graded matching distance of
the represented families over `ZMod 2`, including infinite distance.

For positive rational `q`, `squareDiv q` divides the square of a finite cost by `q`
and preserves infinity. On nonnegative costs, `scale_squareDiv` identifies its
real interpretation with the square of the cost at scale `(Real.sqrt (q : ℝ))⁻¹`.
For a nonzero rational direction `v`, use `RationalPointProjection.directionSq v` as `q`.

## Sheaf statements as a client writes them

`TDA.Sheaf.ClientExamples` (namespace `TDA.Sheaf.ClientExamples`) states results of `TDA.Sheaf` as a
client of the library writes them: through public declarations and library instances, with
decidability supplied explicitly where a statement needs it. Its only local instances are Mathlib's `HasDerivedCategory.standard` and the
theorems `hasExt_sheaf_realLine` and `hasExt_diagram`, each installed with
`attribute [local instance]` in the section that uses it.

- Orthant topology: `rw [eq_generateFrom]` rewrites the topology of `WithOrthant 2` in a goal
  (`isOpen_of_isOpen_generateFrom_orthant`) and in a hypothesis (`isOpen_generateFrom_orthant`);
  `inferInstance_eq_generateFrom` is `eq_generateFrom` with left side `inferInstance`.
- Diagrams on `Fin 2 → ℝ`: under `open scoped TDA.Persistence`, `ephemeral_orthantBasis_iff_two` (a
  functor) and `isZero_orthantQ_iff_two` (a `PModule`); without the scope,
  `isZero_orthantQ_iff_structureMap` writes the maps through `TDA.Persistence.structureMap`.
- Two `example`s apply `StrictBasis.Q` and `SpaceTranslation.shift` on a space in `TopCat.{1}`.
  To specialize the `Q` example to `S : StrictBasis P X` and `M : P ⥤ ModuleCat.{1,0} ℚ`,
  supply the large limit instance in the proof.

  ```lean
  letI : HasLimits (ModuleCat.{1,0} ℚ) := ModuleCat.hasLimitsOfSize.{1,1,1,0}
  exact (S.Q (ModuleCat.{1,0} ℚ)).obj M
  ```
- The breakpoints `q2 = ![0, 1]` and the intervals `Jc` (`[0, 1]`, `intervalSet_q2_Jc`) and `Jco`
  (`[0, 1)`): `stratum_q2_three : stratum q2 3 = {1}` by `rw [stratum_odd_of_val …]`.
  Stalk dimensions in three styles: with no decidability instance, `rw` with
  `finrank_stalk_extension_interval_of_mem` gives dimension `1` at `1/2`
  (`finrank_stalk_Jc_half_of_mem`) and `simp` with `finrank_stalk_extension_interval_of_notMem`
  dimension `0` at `2` (`finrank_stalk_Jc_two_of_notMem`), from `half_mem_intervalSet_q2_Jc` and
  `two_notMem_intervalSet_q2_Jc`; `decidableMemJc` decides membership in `intervalSet q2 Jc`
  through `decidable_of_iff`, and with it `finrank_stalk_extension_interval` gives the same values
  by `rw` (`finrank_stalk_Jc_half`) and `norm_num` (`finrank_stalk_Jc_two`);
  `finrank_stalk_extension_interval_isTrue` uses the instance `isTrue hx` of a membership
  hypothesis, and `finrank_stalk_extension_interval_classical` is the statement with the instance
  `Classical.propDecidable`.
- Barcodes: `barcode_sections_extension_Jc` and `barcode_sections_barcodeSheaf_Jc_Jco` state
  `barcode_sections_extension_interval` and `barcode_sections_barcodeSheaf` with the instances
  `finiteDimensional_sections_extension` and `finiteDimensional_sections_barcodeSheaf` found by
  instance search; `gradedBarcode_singleFunctor_Jc` computes the graded barcode `{Jc}` of the
  interval sheaf of `[0, 1]` in degree `1` (`isConstructible_Jc`).
- `ext_representable_extension_Jc`: `Ext¹(Φ P_1, Φ (interval Jc)) = 0` with the two `HasExt`
  theorems installed.
- With `TDA.Sheaf` and `TDA.Sheaf.BandConvolution` both open: `isIso_baseChange_id_realLine`, the
  base change of the identity square of `ℝ` is an isomorphism by `inferInstance`; `realLine_eq` and
  `isGE_isLE_T_one` on `realLine`;
  `TCompOneOne := TCompOfEq ℚ zero_le_one zero_le_one (by norm_num) : T ℚ 1 ⋙ T ℚ 1 ≅ T ℚ 2`.
## Unit laws of the composition isomorphism

`TDA.Sheaf.BandCompositionUnit` shows that `T0Iso k : T k 0 ≅ 𝟭` is a two-sided unit for the
composition isomorphism, and that the augmentations compose through it.

- `TCompCounitNT k a b : T k a ⋙ (pr₂₃ ≫ p b)⁻¹ ⟶ (pr₁₂ ≫ p a)⁻¹` is `transportCounit` along
  `pr₁₂`, with components `TCompCounit k a b` (`TCompCounitNT_app`, `TCompCounitNT_eq`).
  `TComp_hom_TCompRestr`: `(TComp k ha hb).hom ≫ TCompRestr k a b` is
  `whiskerLeft (T k a) (corrRestr k (pr₂₃ a b) (p b) (q b))`, then the associator, then
  `whiskerRight (TCompCounitNT k a b) (pushforwardPlus k (pr₂₃ a b ≫ q b))`.
- Left unit, for `0 ≤ b`: `whiskerRight_T0Iso_inv_TCompCounitNT` (on `Z 0 b`) and
  `whiskerRight_T0Iso_inv_TComp_hom`:
  `whiskerRight (T0Iso k).inv (T k b) ≫ (TComp k le_rfl hb).hom =
  (leftUnitor (T k b)).hom ≫ eqToHom (congrArg (T k) (zero_add b).symm)`; hence
  `TCompOfEq_zero_left_hom`:
  `(TCompOfEq k le_rfl hb (zero_add b)).hom =
  whiskerRight (T0Iso k).hom (T k b) ≫ (leftUnitor (T k b)).hom`.
- Right unit, for `0 ≤ a`: `pr₁₂_q_add_zero : pr₁₂ a 0 ≫ q a = pr₂₃ a 0 ≫ q 0` (on `Z a 0`) and
  `whiskerLeft_T0Iso_inv_TComp_hom`:
  `whiskerLeft (T k a) (T0Iso k).inv ≫ (TComp k ha le_rfl).hom =
  (rightUnitor (T k a)).hom ≫ eqToHom (congrArg (T k) (add_zero a).symm)`; hence
  `TCompOfEq_zero_right_hom`:
  `(TCompOfEq k ha le_rfl (add_zero a)).hom =
  whiskerLeft (T k a) (T0Iso k).hom ≫ (rightUnitor (T k a)).hom`.
- Augmentation, for `0 ≤ a`, `0 ≤ b`: `restr_eqToHom` (`restr k h ≫ eqToHom (congrArg (T k) e) =
  restr k (e ▸ h)`) and `hcomp_aug_TComp_hom`:
  `(aug k ha ◫ aug k hb) ≫ (leftUnitor (𝟭 _)).hom =
  (TComp k ha hb).hom ≫ aug k (add_nonneg ha hb)`.
- On `Dᵇ(Sh(ℝ; k))`: `compIsoB_TCompOfEq_zero_left_hom` and `compIsoB_TCompOfEq_zero_right_hom`,
  the unit laws for `compIsoB k (TCompOfEq …)` with `TB`, `T0IsoB` in place of `T`, `T0Iso`. Their
  proofs pass through `boundedToPlus` with `eq_of_whiskerRight_boundedToPlus`
  (`TDA.Sheaf.BandCompositionLaws`), `whiskerRight_whiskerRight_restrictBounded` and
  `whiskerLeft_restrictBounded_whiskerLeft` (`TDA.Sheaf.BandAmplitude`).

`TDA.Sheaf.BandCompositionUnitExamples` works over `ℚ` with `HasDerivedCategory.standard` as a local
instance: the unit laws at radius `1` (`TCompOfEq_zero_left_one`, `TCompOfEq_zero_right_one`), with
nonzero `H⁰` stalks of `T_1 (T_0 (constOn ℝ))` and `T_0 (T_1 (constOn ℝ))`
(`not_isZero_H0_stalk_TT_zero_one`, `not_isZero_H0_stalk_TT_one_zero`); the augmentation law at
`(1, 1)` on `constOn ℝ` (`hcomp_aug_TComp_constOn`); and the left unit law at `b = 1` on `Dᵇ`
(`compIsoB_TCompOfEq_zero_left_one`).

## Associativity and bounded augmentation of band composition

For `0 ≤ a`, `0 ≤ b` and `0 ≤ c`, `BandConvolution.TComp_assoc_hom` in
`TDA.Sheaf.BandCompositionAssociativity` identifies the two maps from
`(T k a ⋙ T k b) ⋙ T k c` to `T k (a + b + c)`. Composing the last two bands first uses the
functor associator and `TCompOfEq k ha (add_nonneg hb hc) (add_assoc a b c).symm`.
`BandConvolution.TCompB_assoc_hom` gives the same equation for `TB`, `TCompB` and
`compIsoB k (TCompOfEq …)` on `Dᵇ(Sh(ℝ; k))`.

For `0 ≤ a` and `0 ≤ b`, `BandConvolution.hcomp_augB_TCompB_hom` in
`TDA.Sheaf.BandCompositionUnit` identifies
`(augB k ha ◫ augB k hb) ≫ (Functor.leftUnitor (𝟭 _)).hom` with
`(TCompB k ha hb).hom ≫ augB k (add_nonneg ha hb)`.

`TDA.Sheaf.BandCompositionAssociativityExamples` specializes the two associativity laws
over `ℚ` to `(1, 2, 3)` (`TComp_assoc_one_two_three`) and `(0, 1, 2)`
(`TCompB_assoc_zero_one_two`). `not_isZero_H0_stalk_TTT_one_two_three` gives nonzero `H⁰`
at each stalk of the first law's source on the constant sheaf.
`hcomp_augB_TCompB_one_one` specializes bounded augmentation to `(1, 1)`.

## Extended band convolution distance

In `TDA.Sheaf.BandConvolution`, a `Witness k hε F G` for `hε : 0 ≤ ε` consists of
`f : (T k ε).obj F ⟶ G` and `g : (T k ε).obj G ⟶ F` in `D⁺(Sh(ℝ; k))`. The
first equation is `(TComp k hε hε).inv.app F ≫ (T k ε).map f ≫ g =
(aug k (add_nonneg hε hε)).app F`. The second exchanges the objects and the maps.
`Witness.symm` exchanges the objects, `Witness.mono` precomposes with `restr` to
enlarge the radius, and `Witness.trans` composes witnesses at the sum of their radii.
At radius zero, `Witness.iso`, `Witness.ofIso`, and `Witness.nonempty_zero_iff`
identify the witness condition with isomorphism.

`distance F G` is the infimum in `ℝ≥0∞` of all finite witness radii.
`Witness.distance_le` bounds it by an explicit witness radius.
`le_distance_iff` tests lower bounds, `distance_lt_iff` extracts witnesses below
strict upper bounds, and `distance_eq_top_iff` characterizes infinite distance.
`Witness.distance_eq_zero` gives zero distance from a radius-zero witness.
`distance_self`, `distance_comm`, `distance_triangle`, and `distance_congr` give
the diagonal, symmetry, triangle, and isomorphism laws.
`distance_eq_zero_iff` characterizes zero distance by witnesses at every positive radius.

`WitnessB` is the bounded witness with `TB`, `TCompB`, and `augB`.
`WitnessB.toPlus`, `WitnessB.ofPlus`, and `nonempty_witnessB_iff` compare it to
the witness in `D⁺` along `boundedToPlus`. `distanceB` computes the distance there,
`distanceB_eq_iInf` gives the infimum over bounded witnesses, and
`WitnessB.distance_le` bounds that infimum by a bounded witness radius.
`WitnessB.symm`, `WitnessB.mono`, `WitnessB.trans`, and `WitnessB.nonempty_zero_iff`
give the bounded witness laws. `distanceB_self`, `distanceB_comm`,
`distanceB_triangle`, and `distanceB_congr` give the bounded distance laws.

For a field `k`, `skyscraperSheaf k a` has value `k` at `a`, and `skyscraper k a`
places it in degree zero. `exists_iso_T_skyscraper` identifies its convolution
with the degree-zero interval sheaf of `[a - ε, a + ε]`.
`skyscraperStalkIso` and `skyscraperBandStalkIso` identify the supported stalks
with the coefficient module. `stalk_map_H0Aug_skyscraper` gives the identity at
the support point under these identifications. `stalk_map_H0Restr_skyscraper` gives the
identity on a stalk belonging to both closed bands. `aug_skyscraper_ne_zero` gives
nonvanishing in the derived category. `hom_T_skyscraper_eq_zero` gives Hom vanishing
to a point beyond the closed band. By `nonempty_witness_skyscraper_iff`, the
skyscrapers at `a` and `b` have a witness exactly at radii `ε ≥ |a - b|`.
`distance_skyscraper` gives their distance as `ENNReal.ofReal |a - b|`, and
`distance_skyscraper_zero` gives infinite distance to the zero object.

## Stability of real derived direct images

In `TDA.Sheaf.BandConvolution`, let `f g : X ⟶ realLine` be continuous maps from a
space in universe zero, and let `F` be an object of the bounded-below derived
category of sheaves of `k`-modules, for a ring `k`. Given `hfg : ∀ x, dist (f x) (g x) ≤ a`,
`directImageComparison k f g hfg F` sends `T_a (Rf_* F)` to `Rg_* F`.
It applies the base-change mate on the closed-band pullback of `f`, then restricts
along the section given by `g`. The map `directImageGraph f g hfg` takes
`x` to `(f x, g x)` in the band. `directImageComparison_adjoint` describes the
comparison by the band counit transported along that graph and the counit of `f`.

`corrRestr_map_adjoint` computes the adjoint of a restriction followed by a derived
direct image. `transportCounit_TCompOfEq` computes the adjoint of band composition
after pullback to a common source. `directImageComparison_comp` uses it to compose
displacements by adding their radii. A nonnegative radius and a displacement bound
give `directImageWitness` with the comparison in each direction.
`distance_directImage_le_of_dist_le` bounds the distance by `ENNReal.ofReal a`.
`distance_directImage_le` bounds it by `⨆ x : X, edist (f x) (g x)` in `ℝ≥0∞`.
`distanceB_directImage_le` gives the same bound for bounded objects whose images
under `boundedToPlus` are isomorphic to the two direct images.

For a finite labelled simplicial complex `K`, `realizationHeight K h` is the affine
interpolation of the vertex heights `h` on `TDA.Topology.Realization K`.
`dist_realizationHeight_le_of_vertex_bound` extends a uniform real distance bound on
the two height functions at every vertex to the same bound at every realized point.
`constantCoefficients k X` puts the constant sheaf of value `k` in degree zero.
`distance_directImage_realizationHeight_le` gives the literal extended sup bound
on the realization for two vertex height functions and these coefficients.
`distanceB_directImage_realizationHeight_le` gives the bounded form given
isomorphisms from bounded representatives.

For a field, `directImageConstantPointIso` identifies the direct image along
`ptOf a` of `constantCoefficients k pt` with `skyscraper k a`.
`distance_directImage_constantPoint` gives equality with the extended supremum
for any two point maps, which is `ENNReal.ofReal |a - b|` for heights `a` and `b`.

## Extension by zero along open embeddings

For an open embedding `j` and a sheaf `F` of modules over a ring, `extensionByZero`
is the subsheaf of the direct image with vanishing germs off the image.
`mem_extensionByZeroSections_iff` expresses this as vanishing on a neighborhood
of each point of the open outside the image. `stalkExtensionByZeroIso` identifies
the stalk at `j x` with the original stalk at `x`.
`isZero_stalk_extensionByZero` gives vanishing at points outside the image.
`extensionByZeroFunctor` restricts morphisms of direct images to these sections.

## Direct image with proper support

For a continuous map `f : X ⟶ Y` and a sheaf of modules over a ring,
`pushforwardWithProperSupport k f` takes the sections over each open preimage
whose nonzero germ locus maps properly to the target open.
`sectionGermSupport` is this relative locus,
`isClosed_sectionGermSupport` proves its closedness, and
`sectionGermSupport_res` describes its restriction by preimage.
`properSupportSections` is the associated submodule.
`mem_properSupportSections_iff` gives its test for membership, and
`res_mem_properSupportSections` gives restriction.
`pushforwardWithProperSupportSectionsIso` identifies the functor's sections
with that submodule. The instances `pushforwardWithProperSupport_additive`
and `pushforwardWithProperSupport_preservesFiniteLimits` give additivity
and left exactness.

`pushforwardWithProperSupportInclusion` forgets the support condition.
For proper maps, `mem_properSupportSections_of_isProperMap` gives membership
for every section, and `pushforwardWithProperSupportIsoPushforward` is the
isomorphism whose map is that inclusion
(`pushforwardWithProperSupportIsoPushforward_hom`).
For open embeddings,
`mem_properSupportSections_iff_mem_extensionByZeroSections` identifies the
section conditions, and `pushforwardWithProperSupportIsoExtensionByZero`
identifies the two functors.
`pushforwardWithProperSupportIsoExtensionByZero_inclusion` relates their
inclusions into ordinary direct image.

`mem_sectionGermSupport_pushforward_iff` compares the source and
ordinary direct-image germ supports at an image point of an embedding.

## Derived direct image with proper support

`pushforwardWithProperSupportPlus` is the right derived functor of direct image
with proper support on `D⁺`, and `pushforwardWithProperSupportPlusToPushforward`
is its natural map into derived ordinary direct image. For a proper map,
`pushforwardWithProperSupportPlusIsoPushforward` gives the isomorphism induced
by that map. The bound `F.IsGE n` gives `((pushforwardWithProperSupportPlus k f).obj F).IsGE n`
by `isGE_rightDerivedFunctorPlus_obj`.

For a closed embedding `i : S ⟶ X` and a continuous map `f : X ⟶ Y`,
`pushforwardWithProperSupportCompClosedEmbeddingIso` identifies
`i_* ⋙ f_!` with `(i ≫ f)_!`.
`pushforwardWithProperSupportPlusCompClosedEmbeddingIso` identifies
`R(i ≫ f)_!` with `Ri_* ⋙ Rf_!`. Their `_inclusion` lemmas
`pushforwardWithProperSupportCompClosedEmbeddingIso_inclusion` and
`pushforwardWithProperSupportPlusCompClosedEmbeddingIso_inclusion` give the
compatibility squares with ordinary direct image.

If `i ≫ f` is proper,
`isIso_pushforwardWithProperSupportPlusToPushforward_app_pushforwardPlus`
gives invertibility at every object of the form `Ri_* F`.
`isZero_stalk_homology_pushforwardPlus_of_notMem_range` gives vanishing of each integer-degree
cohomology stalk of `Ri_* F` off the image of the closed embedding `i`.
For a complex whose cohomology stalks vanish outside the image of `i`,
`isIso_derivedUnit_of_closedSupport` identifies that complex with the direct
image of its inverse image. The resulting invertibility of the canonical
map is `isIso_pushforwardWithProperSupportPlusToPushforward_of_closedSupport`.

### The constant sheaf on the real line over a point

Let `p : realLine ⟶ pt` and let `F` be the constant sheaf on ℝ with coefficient sheaf
`N : pt.Sheaf (ModuleCat k)`, placed in degree zero. For a global section,
`mem_properSupportSections_toPt_iff` identifies proper support over the point with vanishing
of all germs outside some compact subset of the source.

| Cohomology sheaf on the point | Value | Declaration in `RealLineProperSupport` |
| --- | --- | --- |
| `H⁰(Rp_* F)` | `N` | `ordinaryH0RealLineIso` |
| `H⁰(Rp_! F)` | zero | `isZero_compactSupportH0RealLine` |
| `H¹(Rp_! F)` | `N` | `compactSupportH1RealLineIso` |

The degree-one identification is the inverse of the connecting isomorphism from the
intersection of the two closed rays. With rational coefficients the two copies of `N`
have global sections ℚ, and the canonical comparison `Rp_! F ⟶ Rp_* F` fails to be invertible.

## Constant sheaves on locally closed intervals

`locallyClosedConstant k I hI` is the constant sheaf on the locally closed subset
`I`, extended by zero to its closure and pushed forward. Its explicit sections
are locally constant functions on the intersection with the ambient open.
`locallyClosedConstantToFunction_supported` says their nonzero locus can accumulate
within the open only at points of `I`. `locallyClosedConstantSection` constructs a
section from a function with this property. `locallyClosedConstantIso` identifies
the construction starting from Mathlib's constant sheaf.

For strictly increasing real breakpoints and a finite interval `J` of their
strata path, `extensionIntervalIsoLocallyClosedConstant` identifies the extended
interval diagram with `locallyClosedConstant` on `intervalSet p J`. The comparison
uses the constant section with value one at every nonzero interval fibre.
`extensionIntervalIsoLocallyClosedConstant_hom_app_star_apply` gives the value
of the comparison at each point of a star in the interval set.

For nested locally closed sets `A ⊆ B`, `locallyClosedConstantRestrict` restricts a
section from `B` to `A` when `A` is closed in `B`. `locallyClosedConstantExtend`
extends by zero from `A` to `B` when `A` is open in `B`. For two interval sets of the
same strata path, `intervalDiagramRestrict` and `intervalDiagramExtend` give the
maps with identity components on the smaller interval and zero components elsewhere.
`extensionIntervalIsoLocallyClosedConstant_restrict` and
`extensionIntervalIsoLocallyClosedConstant_extend` give the commutative squares.
`isIso_locallyClosedConstantRestrict_app_of_closed` gives invertibility of the restriction
on an order-connected open meeting `A` when `A ⊆ B` are closed, order-connected real sets.

## Bounded direct images of real PL heights

`TDA.Sheaf.CompactConvexProjection.project C` is projection onto the first-coordinate image.
Let `E` be a Hausdorff topological space with `AddCommMonoid E` and `Module ℝ E`. For compact
convex `C ⊆ E × ℝ`, `intervalFibration` parametrizes each fibre by the closed interval between
its second-coordinate extrema and `isIso_derivedUnit_project` gives an invertible derived unit.
For compact convex `C ⊆ E × (V → ℝ)` with `V` finite, `isIso_derivedUnit_project_pi` gives
an invertible derived unit for projection onto the first-coordinate image, forgetting all
`V`-indexed coordinates.

`preservesFiniteColimits_pushforward_of_isClosedEmbedding` gives exact direct image
along a closed embedding. `stalkPushforwardNatIso` identifies stalks on the image
and `isZero_stalk_pushforward_of_notMem_range` gives their vanishing off the closed
image. `closedCoverSequence_shortExact` applies to a sheaf and its restrictions
to two closed pieces and their intersection. For a constant sheaf,
`closedCoverConstantSequence_shortExact` gives the sequence of pushed-forward
constant sheaves. The last arrow is the difference of restrictions.

For a finite set of labels in a linearly ordered type, `simplexOn` has all nonempty
subsets as faces and `simplexOn_mono` includes one such simplex in another.
In `TDA.Sheaf.FiniteClosedResolution`, `finiteSimplexFaces` supplies finiteness even
when the label type is infinite. Given closed sets on those labels and a sheaf of
left modules over a ring, `C` takes the biproduct of the restrictions pushed forward
from all intersections of size `r + 1` in degree `r`. An empty intersection contributes
a zero sheaf (`isZero_piece`). Terms vanish for `r ≥ J.card` (`isZero_term`).
The differential `delta` sums restrictions with signs
starting at +1 in increasing deletion order (`d_eq`, `d_proj`, `delta_sq`). On an edge
this gives the second restriction minus the first. The vertex projections of `diagonal`
are the restriction units (`diagonal_proj`, `diagonal_d`).

`productIso_apply` reads the projections of a finite biproduct after applying an additive
functor to modules. At points of a subspace, `isIso_stalk_subspaceRestrictionUnit`
identifies its restriction stalk with the original stalk. Off a closed subspace,
`isZero_stalk_subspaceRestriction` gives zero. Thus `stalkEquiv` reads coordinates on
the simplex of surviving labels (`survivors_subset`, `stalkEquiv_proj`).
`stalkEquiv_diagonal` gives constant cochains and `stalkEquiv_delta` gives the signed
deletion formula. If the closed sets cover the space, `exact_st` gives exactness at
each augmented degree on every stalk and `exact_aug` gives acyclicity of `aug`.
`quasi_a` identifies the map from the degree-zero single complex as a quasi-isomorphism.
`quasi_aPlus` gives the same conclusion for `aPlus` after extension by zero to integer
degrees. The rational interval examples `two_diagonal`, `two_basis`, `three_edges`,
`three_basis`, `three_square`, `endpoint` and `missing_zero` evaluate the two covers of
`[0,2]` at 1 and 2. `exact_at` and `resolves` specialize the resolution results to both.

For a left exact additive functor between abelian categories with enough injectives
in the source, `BandConvolution.positiveAcyclic` means vanishing of the positive
right derived functors. These objects form an acyclic class (`acyclicClass_positive`).
For a cochain complex in natural degrees, `SingularCochains.mapNat` applies an additive
functor termwise and `extendPlus` extends by zero to integer degrees.
`modelHomologyIso` identifies cohomology after extension, termwise application and
localization with the cohomology of the termwise image in natural degrees.
`modelHomologyIso_naturality` intertwines natural transformations of additive functors.

For a continuous map and a closed subspace of its source, `directImageRestrictionIso`
identifies the derived direct image of the constant ring sheaf restricted and pushed
back from the subspace with the derived direct image along the composite.
Over a field, `FiniteClosedResolution.coeffIso` identifies the scalar module with
global sections on the point. For a real-valued continuous map, `pieceUnit` sends
a scalar to its constant section on the part of a subspace over an open window.
This map respects both window and subspace restriction (`pieceUnit_comp_res`,
`pieceUnit_comp_piece`).

For a continuous map to the real line, `FiniteClosedResolution.B` takes ordinary
sections of the resolution over the preimage of a window, with termwise restriction
`res`. A window is `adapted` if all pieces indexed by nonempty subsets of the labels
have vanishing positive derived sections on that preimage. For an adapted window
and a finite closed cover, `compare` identifies degree-`d` cohomology of derived
sections of the derived direct image of the sheaf in degree zero with degree-`d`
cohomology of `B`, for every natural `d`. It uses the localized augmentation and the
inverse derived-functor unit on the resolution. For nested adapted windows,
`compare_res` carries derived restriction to cohomology of `res`.

A `hit` means a point of the intersection maps into the window. Otherwise ordinary
sections of the piece vanish (`isZero_sections_of_miss`), including on the empty
window. For a family of closed faces in a finite simplicial complex, `locus_faces`
identifies each intersection with the closed face on `commonVertices`.
For affine vertex heights, `hit_faces_iff` tests whether the window meets its range.
Over a field, `adapted_faces` proves adaptedness for every order-connected real open.
The scalar map `u` respects inclusion of label sets and restriction of windows
(`u_face`, `u_res`). For a nonempty subset of valid labels on such a window,
`isIso_u_faces` makes this map an isomorphism on hits.

Over a field, `FiniteClosedResolution.coordinates` requires a subcomplex of the full
label simplex. On its faces the scalar section map is invertible, and on the other
faces the sections vanish. Under these hypotheses `E` identifies `B` for the constant
sheaf with the dual simplicial cochain complex. The differential evaluates a cochain
on the ordered boundary. For nested windows and subcomplexes, `E_res` identifies
termwise restriction with the transpose of chain inclusion.

For an affine height on a finite simplicial complex with a finite closed-face cover,
`FiniteClosedResolution.cech` identifies the degree-`d` cohomology of derived sections
of the constant-coefficient derived direct image on an order-connected open with the
dual of degree-`d` simplicial homology of the clipped nerve. The comparison uses
`compare`, cohomology of `E` and evaluation on cycles. For nested order-connected opens
and every natural `d`, `cech_res` carries derived restriction to the dual of the homology
map induced by inclusion.

In `FiniteClosedComparisonExamples`, `tripod` has three edges (`armVertices`) with
a common center at height 0 and tips at 1. On its realization `X`, `f` extends
`height` affinely and `F` is the constant rational sheaf. The arms `A` indexed by `J`
form a closed cover (`arms_closed`, `cover`) adapted to every open window `O l = (l,2)`
(`adapted_window`). On `(-1,2) ⊇ (0,2) ⊇ (1,2)` (`nested`),
the center drops out first (`triple_hit`, `triple_miss`), then the tips
(`arm_hit`, `endpoint_miss`). The scalar isomorphisms `triple_scalar` and `arm_scalar`
give nonzero generators killed by these restrictions (`triple_restrict`,
`arm_restrict`). The degree-two cochain map has a nonzero kernel when the center drops out
(`triple_cochain_loss`). The two restriction laws hold on surviving pieces
(`surviving_scalar_compatibility`). The comparison square `window_square` holds
for every nested pair of windows `(l,2)` in every natural degree.
The nerves of the three windows are a filled triangle, three vertices and the empty
complex (`shapes`). In degree zero, `threeArms` takes the class corresponding to the
sum of vertex coefficients through both restrictions. It evaluates to one at each
middle vertex and restricts to zero on the last window, also by direct restriction.

For a ring `k`, `closedFace K A` consists of points supported on the face `A`.
`range_closedFaceHeight` identifies its affine height range with the closed interval
between the minimum and maximum height on that face.
`directImageConstantClosedFaceIso` identifies the derived direct image with the
constant sheaf on that interval pushed to the real line in degree zero.
`directImageConstantClosedFaceSkyscraperIso` gives the skyscraper when the range
is a singleton.

`isGE_isLE_directImage_realizationHeight` bounds the cohomology of the constant-coefficient
image in degrees `[0, N - 1]` for a cover by `N` closed faces.
`isZero_directImageConstant_of_isEmpty` gives the zero object on an empty source.
`boundedDirectImageRealizationHeight` packages the same derived object in
`Dᵇ`, with the identification `boundedDirectImageRealizationHeightIso`.
`distanceB_boundedDirectImageRealizationHeight_le` bounds the distance of these
representatives by the extended supremum of the pointwise height displacement.

### Constructibility of finite PL direct images

For a face `A`, `height_mem_range_closedFaceHeight` realizes each vertex height,
and `range_closedFaceHeight_eq_Icc_vertexHeights` gives two vertices attaining the endpoints.
An order-connected open window meeting this closed interval has coefficient module `k` in
degree zero (`closedFaceWindowH0Iso`). Degree zero vanishes on disjoint opens
(`isZero_closedFaceWindowH0`), and the other degrees vanish on every order-connected window
(`isZero_closedFaceWindow_of_ne`). For nested windows meeting the interval,
`isIso_closedFaceWindowH0_restrict` gives an isomorphism, and
`closedFaceWindowH0Iso_inv_restrict` identifies it with the identity on coefficients.
`closedFaceWindowH0Iso_inv_restrict_assoc` gives the same formula after postcomposition.
The intersection test is invariant for equal strata (`inter_heightRange_nonempty_iff_of_tau_eq`)
and for nested basic opens with equal breakpoint intersections
(`inter_heightRange_nonempty_iff_of_le`). If a strata-path interval has this support,
`nonempty_closedFaceIntervalIso` identifies its degree-zero interval sheaf with the direct image.

For a finite complex, `closedFace_cover_induction` extends a property from faces and the empty
set to the entire realization using two-piece closed covers and their intersections.
Over a ring, `isIso_realizationHeight_basicWindow_restrict` gives an invertible restriction
of derived sections along `U ≤ W` when both opens are basic for the same finite set `S`
containing all vertex heights and `U ∩ S = W ∩ S`.
Over a field, `finiteDimensional_realizationHeight_basicWindow` gives finite-dimensional
cohomology in each integer degree on a basic open for such a set.
`finiteDimensional_realizationHeight_window` gives that conclusion on any order-connected open.
See [Covariant interval homology](#covariant-interval-homology).

`basicWindowSections` is the presheaf of derived sections on the basis.
`nonempty_basicWindowCohomologyIso` identifies its degree-`n` cohomology with the sections of
the cohomology sheaf when same-stratum inclusions act invertibly in degree `n`.
`hasConstructibleCohomology_realizationHeight` gives constructibility for any list of
breakpoints containing the vertex heights.
`hasConstructibleCohomology_boundedDirectImageRealizationHeight` uses the sorted distinct
values of `vertexHeights`. For two heights on the same complex,
`distanceB_realizationHeight_eq_matchingDistance` identifies their band distance with the
matching distance of their graded barcodes in degrees `[0, N - 1]` for any cover by `N` faces.
`distanceB_realizationHeight_eq_matchingDistance_allFaces` uses the finite set of all faces
of the common complex, with `N` its cardinality.

In `TDA.Sheaf.BandConvolution`, a `UnitDir` is a unit vector in
`EuclideanSpace ℝ (Fin 2)`. For a finite complex `K`, a planar vertex placement
`p` and a direction `u`, `planeMap_comp` identifies `planeMap K p ≫ axisMap u`
with `realizationHeight K (heights p u)`, where each height is the inner product
of `u` with a vertex position.

Over a ring `k`, `planeImage k K p` is the derived direct image of the constant sheaf
in degree zero under `planeMap K p`. Its derived direct image under `axisMap u` is
`projectedPlus k K p u`. The composition isomorphism gives `projectedIso` from this
iterated image to the direct image under the affine height. By `projectedAmplitude`,
cohomology vanishes outside degrees zero through `lastDegree K`, the face count minus
one. The bounded object `projectedB` has this same iterated image as its underlying
object. The isomorphism `projectedIsoB` to the bounded height image `heightB` maps
to `projectedIso` under `boundedToPlus` (`mapIso_projectedIsoB`). Over a field,
`projectedConstructible` gives constructible cohomology for the sorted distinct values
of all projected vertex labels.

Over a field of coefficients `k`, `projectedMatching k K p L q u` is the graded matching
distance in the Euclidean unit direction `u` for planar placements `p` and `q` on the
finite complexes `K` and `L`. The complexes may have different vertex types. The
matching uses each object's own sorted distinct projected heights and degrees from
zero through its own face count minus one. Each interval occurrence contributes
separately, and the distance takes values in `ℝ≥0∞`.
`projectedIsometryB` and `projectedIsometry` identify it with the band distance of the
iterated derived direct images in the bounded and bounded-below categories, respectively.

In `TDA.Sheaf.PLProjectedIsometryExamples`, `point_verticalEdge` computes vertical
distance one between the origin and the edge from `(0, 0)` to `(0, 1)`.
`isolatedPoints_point` gives infinite distance between two coincident isolated
vertices and one vertex at the origin. `triangleBoundary_varying_constant` computes
distance one between triangle boundaries with vertical heights `0, 1, 2` and
constant height `1`. `point_constantTriangleBoundary` gives infinite distance
between a point and a triangle boundary at constant height `1`, with isomorphic
degree-zero cohomology sheaves.

In `TDA.Sheaf.PLProjectedDirectionMax`, `directionMax k K p L q U hU` takes the
maximum of `projectedMatching k K p L q u` over the nonempty finite set `U` of
Euclidean unit directions. The two complexes retain independent grids and degree
ranges in every direction. `directionMax_mono` gives monotonicity under inclusion.
By `axisMap_nonexpanding`, each scalar projection is 1-Lipschitz.
`directionMax_le_convolutionDistance` bounds the maximum by the extended planar
`NormedBand.convolutionDistance` between `planeImage k K p` and `planeImage k L q`.
For placements `p` and `p'` of the same complex, `directionMax_le_displacement`
bounds the maximum by the supremum of the Euclidean extended distances between
the realized maps at each point.

In `TDA.Sheaf.TriangleBarcodeExamples`, `height t` assigns the vertex heights
`t`, `t + 1`, and `t + 2` to `RealizationExamples.triangleBoundary`. Over a field,
`gradedBarcode_eq` computes the barcode of `directImage k t`. Both intervals lie in
cohomological degree zero. `intervalSet_closedBar` and `intervalSet_openBar` identify
their supports as `[t, t + 2]` and `(t, t + 2)`. The restrictions from the extreme
vertices into the adjacent gaps are diagonal in the two arc coordinates.
`distanceB_translate` identifies the band distance between `directImage k 0` and
`directImage k t` with `ENNReal.ofReal |t|`.

## Rational open stars for finite PL projections

In `TDA.Sheaf.RationalPLStars`, `PL n` gives a rational planar position for each label in
`Fin n` and a list of generating simplices. `generators` appends every labelled singleton.
`mem_K` characterizes the complex `K` by its nonempty subfaces of generators, and
`singleton_mem_K` applies to every label, including labels at coincident positions.

The vertex heights `heights` use the shared `RationalPointProjection.dot`. The list `cuts` is
strictly increasing by `cuts_pairwise`, and `mem_cuts` identifies its entries with the
vertex heights. At a positive real scale, `cuts_ok` says that `pReal` is strictly increasing
and has breakpoint set equal to the vertex-height set of `hReal`.

The window `win p i` uses optional strict bounds. The even index `2j` uses cuts
`j - 1` and `j`, and the odd index `2j + 1` uses cuts `j - 1` and `j + 1`, with absent
indices giving infinite ends. With no vertices there are no cuts and one whole-line window.
`mem_Ω` gives the real membership predicate for a scaled window, and `contains_iff` relates
the rational test `contains` to this predicate at a positively scaled rational height.
For a positive scale, `win_ok` identifies each interpreted window with its library open
star. An inclusion of these opens corresponds to equality or a path arrow from the larger
open to the smaller one (`star_le_star_iff`). `win_le_win` gives the inclusion from an arrow,
and `starRestr` gives its restriction morphism in opposite opens.

Positive dilation transports window, star and stratum membership by `scale_Ω`,
`scale_star` and `scale_stratum` and preserves and reflects star inclusions by
`scale_star_le_iff`. The inclusion equivalence for arbitrary rational windows is
`scale_Ω_le_iff`. When the same positive factor scales the interpolated height and the
window, `realizationHeight_preimage_Ω` and `realizationHeight_opensMap_Ω` identify their
preimage sets and opens in the realization. Over a ring, `scaleDerivedSectionsIso`
compares derived sections of the respective bounded-below direct images on corresponding
windows. For nested windows, `scaleDerivedSectionsIso_restrict` gives the commuting square
with their derived restrictions.

### Exact nerves of rational PL windows

For a labelled rational planar input `X`, `RationalPLNerve.facets X` lists the distinct
maximal faces of `RationalPLStars.K X`. The theorems `facets_nodup` and `mem_facets`
characterize this list. The identifier set `J X` and face lookup `τ X` are shared across
all windows. The lookup is empty off `J X`. For identifiers in `J X`, `τ_mem_facets` gives
list membership and `facet_mem` gives complex membership. The theorem `facet_cover`
gives the closed-face cover of the realization.

For a rational covector `v`, real scale `a` and real open `U`, `N X v a U` is the
nerve of the closed faces `A X i` clipped by the affine height preimage of `U`. The theorem
`mem_N` uses `hit`, the nonemptiness of the clipped common locus, for a nonempty set of
valid identifiers. The theorem `locus_eq` identifies the uncut common locus with the
closed face on the common vertex set. The theorem `simplex_iff` tests that this vertex
set is nonempty and that its closed interval of scaled vertex heights meets `U`.
The theorem `incl` gives the inclusion on the same labels for nested real opens.

For a field `k`, `RationalPLNerve.imagePlus k X v a` is the derived direct image of the
constant coefficients along `f X v a`. For every order-connected open `U` and natural
degree `d`, `RationalPLNerve.cech` specializes the closed-face comparison to the facets
and `N X v a U`. For nested order-connected opens, `RationalPLNerve.cech_res` uses
the dual of the homology map induced by `incl`.

For a rational window `W`, `encode X v W` enumerates all nonempty subsets of the facet
identifiers by size and retains exactly the clipped nerve faces, each in grade zero.
The test `meets` uses strict rational bounds. At every positive scale `a`, `meets_iff`
identifies the test on a common face with `hit` on `Ω a W`, and `encode_ok` gives reducer
validity and equality of the grade-zero sublevel with `N X v a (Ω a W)`.
The theorem `ord_Ω` gives order-connectedness of the scaled open. For nested scaled
opens, `nested_vertexMapInput` verifies the identity vertex function between the two
encodings in grade zero.

### Executable restrictions for rational PL windows

In `RationalPLNerve`, `res xs ys d` runs the finite homology engine on the
identity vertex function at grade zero. For the encodings `xs` of the smaller
window and `ys` of the larger, a successful result is a matrix over `F = ZMod 2`
with row indices `B xs d` and column indices `B ys d`. Here `B` indexes the
active cycle basis in degree `d` at grade zero, retaining both dimensions even
for empty homology row lists. The theorem `res_ok` gives the exact transpose
under the vertex-map input condition. Given the successful run and restriction,
`res_entry` certifies lookup at the swapped indices. The theorem `res_correct`
identifies matrix-vector multiplication on the dual coordinates with
precomposition by the induced grade-zero homology map.

For every pair of nested windows at positive scale, `nested_run` certifies the
successful homology run and `nested_res` identifies the restriction with its
homology matrix transpose. For admitted inputs, `res_comp` multiplies the matrix
from the middle window to the smallest by the matrix from the largest to the
middle. The theorem `res_id` gives the identity matrix on a valid input.

For a rational PL input and positive scale `a`, `coord X v a ha W d` identifies the
degree-`d` cohomology of derived sections of the scaled height image of the constant F₂
sheaf over `Ω a W` with `B (encode X v W) d → ZMod 2`. It uses `cech`, the dual of the
equality transport from the grade-zero sublevel to the nerve, and the dual of the active
homology basis. The theorem `transport_incl` gives naturality of homology inclusion under
the complex equalities. For a smaller window `W` inside `U`, `coords_res` identifies
derived restriction in these coordinates with multiplication by the matrix returned by
`res`. The theorem `coords_res_comp` gives the product for successive restrictions, with
the matrix into the smallest window on the left.

### Decorated graded barcodes of rational PL projections

In `TDA.Sheaf.RationalPLBarcode`, `decorate p hp J` converts a nonempty index interval
on the alternating path of a strictly increasing rational grid to `RationalGraded.QE`.
Birth zero and death past the last stratum give infinite ends. Otherwise an odd birth
includes the left cut and an even death includes the right cut. The two cuts can coincide
for a closed singleton. At every positive real scale, `decorate_ok` identifies the support
with the union of the live strata on the scaled grid.

For a labelled rational PL input `X` and rational covector `v`, `stars X v d` uses the F₂
restriction matrices of the open stars in natural degree `d`. The dimension at each star
is the length of the active basis (`stars_dim`). On every arrow, `stars_mat` certifies that
`res` returns the diagram matrix. At any positive scale `a`,
`gridConstructible` gives constructibility of the bounded direct image of the constant F₂
sheaf under `hReal X v a` on the grid `pReal X v a`. The theorem `stars_ok` identifies the
recovered multiset with its degree-`d` index barcode.

The list `bars X v` retains unscaled rational endpoints and repeated occurrences.
The theorem `bars_degree` bounds every entry's degree between zero and the facet count
minus one. The same bounds hold for the direct image by `facetAmplitude`, including
the empty cover. For every integer degree `z` and `ha : 0 < a`, `bars_ok` identifies
`supports a ha (bars X v) z` with `gradedBarcodeSets` of this direct image.

## Rational PL reference computation

In `TDA.Sheaf.RationalPLPipeline`, `run X Y vs` takes two finite rational PL presentations
and a list of rational planar covectors. The presentations may have different labelled
vertex sets and generating simplices. The result is `none` exactly for an empty list or
a list containing zero (`invalid`). Otherwise it is `some (rs, c)`, with one `Row` in
input order for each occurrence of a direction and the maximum squared cost `c`.

For nonzero `v`, `row X Y v` retains `v` and both lists of decorated F₂ bars in raw
coordinates. Its last field applies `normalizedSq v` to the optimum `RationalGraded.best`.
A finite cost `t` gives `t ^ 2 / directionSq v`, and infinity gives `⊤`. The reference
search enumerates facet subsets, binary vectors in block rank computations, and partial
matchings of bar occurrences.

The fixture certificates give the ordered nerve inputs (`nerves`), dimensions and
target-by-source matrices (`restrictions`), and inclusive rank tables (`ranks`).
For paths with dimensions at most two, `ranks_of_restrictions` certifies a table of span
minima when every matrix agrees with `standard` and `checks` verifies the table.
Here the maps between dimensions one and two are the diagonal and first projection.

The two clouds `A` and `B` use opposite diagonals of the unit square. Theorems
`bars_Ax`, `bars_Ay`, `bars_Bx`, `bars_By`, `bars_Ag` and `bars_Bg` give the bar lists for
the two axes and the diagonal `g = (1, 1)`. The squared maximum goes from zero in
`run_axes` to one half in `run_clouds`. In `run_repeat` both copies of the diagonal row
survive with the same maximum.

For the horizontal direction `x`, the triangle boundary (`bars_T`) has closed and open
bars between 0 and 2 in degree zero. Filling the triangle (`bars_D`) leaves the closed
bar. A constant boundary at height one (`bars_C`) gives one singleton in each of degrees
zero and one. Matching the open bar to the degree-one singleton costs one (`degree_shift`).
The squared cost in `run_T_C` is one, while `run_T_D`, `run_D_C` and `run_C_point` return
infinite costs.

The path with heights 0, 2, 1 has an extra degree-zero bar [1, 2) (`bars_P`).
The plateau in `bars_Q` removes it. Both `run_P_Q` and `run_P_D` give squared cost 1/4.
Reflection gives (−2, −1] in `bars_R`, and `run_R_Q` and `run_P_R` give squared cost 4.
For each bar list the corresponding `nerves_`, `restrictions_` and `ranks_` theorems
give the intermediate data, with degree suffixes on matrices and ranks. For example,
`nerves_P` lists the seven window inputs and `ranks_P_0` gives the degree-zero ranks.
The matrices in `restrictions_P_0` distinguish the projection row [1, 0] from the
diagonal column with both entries one.

The inputs in `bars_emptyPL`, `bars_point` and `bars_doublePoint` give zero, one and
two bars respectively. Theorems `run_emptyPL_emptyPL` and `run_point_doublePoint`
give squared costs zero and infinity. Theorems `run_no_directions` and
`run_zero_direction` check rejection on empty presentations.
`bars_present` identifies output positions with the graded barcode occurrences of the
bounded direct image of the scaled projected height. The bijection covers the full
facet-bounded degree range, including the case of an empty range. For two rational PL
inputs, `bars_best_ok` gives the graded matching distance of their actual image barcodes
as `scale a (best (bars X v) (bars Y v))` at one common positive scale `a`.
Each input uses its own grid and degree range, with the original degrees and endpoint types.

`RationalPLPipeline.val` interprets rational costs in the extended nonnegative reals,
preserving infinity. For a nonzero covector `v`, `s v` is the reciprocal square root of
`directionSq v`, `unit v hv` is its Euclidean unit direction, and `proj X v` is the bounded
direct image of the scaled height. `planeDistance X Y` is the convolution distance between
the actual planar direct images of the two presentations.

For nonzero `v`, `unit_bridge` identifies the projected vertex heights with the scaled
rational dot products. For `v ≠ 0` and `0 ≤ t`, `normalizedSq_ok` identifies the normalized
rational cost with the square of its scaled cost. For nonzero `v`, `row_ok` identifies the
last field of `row X Y v` with the squared band
distance of the two bounded projected images, including infinite distance and independent
breakpoint grids. For nonzero `v`, `projected_bridge` identifies this distance with the graded
matching distance of the actual iterated projections. For nonzero `v` and every integer
degree, `projected_bars_ok` identifies the scaled output supports, with multiplicity, with the
projected graded barcode.
On a successful return, `run_ok` preserves every row in order, including repeated directions,
identifies the result cost with the squared supremum of projected distances, and bounds it by
the squared planar convolution distance.

`RationalPLPipelineCorrectnessExamples` records the exact projected supports for `T`, `D`,
`C`, `P`, `Q`, `R` and the diagonal cloud fixture `B`. It gives projected distances and planar
lower bounds for the boundary/filled/constant triangle comparisons, the path endpoint
regressions, empty and unequal bar counts, and the axis and diagonal cloud comparisons. These
are finite reference fixtures. The pipeline has no operation-count or running-time bound; the
operation-count bounds of `RationalSliceMatching.polynomialRunCounted` concern the separate
rational two-parameter slice-matching evaluator.

## Finite graded matching for band convolution

In `TDA.Sheaf.BandConvolution`, `Witness.biproduct` assembles a finite family of witnesses at one
radius. The band functor preserves the biproduct, and the projections identify each witness
equation with the corresponding summand equation. `Witness.biprod` is the binary form and
`Witness.congr` transports a witness along isomorphisms at its radius.
`Witness.toConvolution` gives a witness from an object to its convolution at the given radius.
`nonempty_witness_zero_iff` tests deletion by the vanishing of the augmentation at twice that
radius. `nonempty_witness_of_distance_lt` gives a witness at a real nonnegative radius strictly
above the distance. `distance_biproduct_le` and `distance_biprod_le` bound the distance of the
sums by the supremum of the summand distances. `distance_biproduct_reindex` transports the bound
along equivalences of labels. `boundedToPlus` is additive.
`WitnessB.biproduct`, `WitnessB.biprod`, `distanceB_biproduct_le`, `distanceB_biprod_le`,
`distanceB_biproduct_reindex`, and `nonempty_witnessB_zero_iff` give the bounded forms.

A `GradedInterval` records an interval of the strata path and its cohomological degree.
Its `obj` and `objB` are the corresponding single complexes in the bounded-below and bounded
categories. `gradedBarcodeOccurrence` indexes copies by their positions in the list of each
degree's barcode multiset. `gradedBarcodeOccurrence_sets` identifies their supports with
`gradedBarcodeSets`. For a constructible complex with cohomology in `[a, b]`,
`nonempty_iso_biproduct_gradedBarcode` identifies it with the biproduct of these occurrences.

A `GradedMatching` is an option-valued partial injection on occurrence labels.
`GradedMatching.empty` leaves all labels unmatched, and `GradedMatching.ofEquiv` pairs every
label along an equivalence. `GradedMatching.cost` takes the supremum of the paired band
distances and the distances to zero for unmatched objects on both sides. Use
`GradedMatching.cost_le_iff`
to test a cost bound on exactly those pairs and deletions.
`GradedMatching.nonempty_witness_biproduct` assembles their witnesses at a common radius.
`GradedMatching.distance_biproduct_le_cost` bounds the distance of the sums by the cost of
one matching. `matchingDistance` is the least cost, attained by `exists_matching_cost_eq`
and bounded by each matching cost through `matchingDistance_le_cost`.
`distance_le_matchingDistance` and `distanceB_le_matchingDistance` apply the least cost bound
to objects isomorphic to the occurrence sums. `distanceB_le_gradedBarcodeMatchingDistance`
applies the bound to the graded barcodes of two bounded constructible complexes on their
chosen finite stratifications.

The costs use the actual cohomological degrees and interval supports through the band distance.
`intervalSet_nonempty` supplies a point of any finite strata interval for strictly increasing
breakpoints. A support equality with a bounded open or half-open interval supplies strict
endpoint order. A support equality with a closed interval supplies weak endpoint order.

Given `intervalSet p J = Set.Ioo a b` and `2 * ε = b - a`,
`nonempty_iso_T_interval_Ioo_shifted_skyscraper` identifies the radius-`ε`
convolution of the degree-zero interval sheaf with the midpoint skyscraper in degree one.
For an independent witness radius `δ` with `0 ≤ δ`,
`nonempty_witness_interval_Ioo_shifted_skyscraper_iff` gives a witness between the
interval sheaf in degree zero and the midpoint skyscraper in degree one exactly
when `ε ≤ δ`. `distance_interval_Ioo_shifted_skyscraper` gives that pair cost as
`ENNReal.ofReal ε`.
`nonempty_iso_skyscraperSheaf_interval` identifies a singleton interval sheaf with its
skyscraper sheaf. `distance_singleFunctor_skyscraper_zero` gives infinite deletion cost
for a skyscraper in any degree. An occurrence with infinite deletion cost must have a
partner in any finite-cost matching by `GradedMatching.exists_partner_of_cost_lt_top`
or `GradedMatching.exists_source_of_cost_lt_top`.

`IntervalEndpoints` describes nonempty real intervals by their finite endpoints and
boundary types. A singleton uses the closed-interval constructor with equal endpoints.
`IntervalEndpoints.ofInterval` obtains endpoint data from a finite strata interval, with
`IntervalEndpoints.support_ofInterval` identifying its support.
`IntervalEndpoints.distance_zero_eq` identifies `deletionCost` with the distance to zero in
any degree. A bounded half-open interval costs half its length, and its deletion witness
exists at the half-length radius. Bounded open and closed intervals, rays and the
whole line have infinite deletion cost.

`distance_interval_Icc_Icc` gives the maximum absolute endpoint difference for two
bounded closed intervals in the same degree, and `distance_interval_Ioo_Ioo` gives the same
formula for bounded open intervals. For two bounded intervals of the same half-open type,
`distance_interval_Ico_Ico` and `distance_interval_Ioc_Ioc` give the minimum of this formula
and the larger deletion cost. For rays of the same type, `distance_interval_Ici_Ici`,
`distance_interval_Iic_Iic`, `distance_interval_Ioi_Ioi` and `distance_interval_Iio_Iio` give
the absolute endpoint difference. The whole-line pair has cost zero by
`distance_interval_univ_univ`. For different endpoint types in a common degree,
`distance_interval_of_different_endpoint_types` gives the larger deletion cost, using
`IntervalEndpoints.sameType` to compare endpoint types. This includes the opposite half-open
formula of `distance_interval_Ico_Ioc`.
`distance_interval_Ioo_Icc_succ` gives
`max (b - c) (e - a)` for `(a, b)` in degree `d` and `[c, e]` in degree `d + 1`.
For a nonclosed or unbounded upper interval that cost is infinite.
When the lower interval has no degree-one output or the degree gap is at least two,
`distance_interval_of_degree_lt` gives the maximum of the two deletion costs.

`IntervalEndpoints.totalPairCost` gives the numeric cost for all endpoint types and degree
pairs. `IntervalEndpoints.distance_eq_totalPairCost` identifies it with the sheaf distance.
`IntervalEndpoints.pairCost` wraps the cost in `some`, with correctness given by
`IntervalEndpoints.distance_eq_of_pairCost`. Use `GradedMatching.cost_le_iff_of_pairCost`
to rewrite matching cost bounds in terms of these pair entries and the deletion costs.

## Common convolution of graded interval occurrences

`IntervalEndpoints.normalizationThreshold` is the length of a bounded open interval and
zero for the remaining types. `exists_normalizing_radius` gives one positive radius `s`
with twice that radius above both finite families' thresholds. `IntervalEndpoints.normalized`
sends a bounded open interval `(a,b)` to `[b-s,a+s]` and `effectiveDegree` raises its
degree by one. The other supports follow their degree-zero convolution formulas and
keep their degrees. `IntervalEndpoints.normalized_hasDegreeOneOutput` says every resulting
type preserves degree under further convolution.

`IntervalEndpoints.exists_iso_normalized` realizes the normalized support and effective
degree on the convolved breakpoint family. `Witness.exists_normalized_biproduct` uses these
isomorphisms summand by summand and gives a witness at the original radius between the
normalized biproducts.

`IntervalEndpoints.normalizedEdge` compares effective degrees, endpoint types and both
signed coordinates. `IntervalEndpoints.totalPairCost_le_iff_normalizedEdge_or_deletable`
says that the original pair cost is at most the radius exactly when the normalized
occurrences form an edge or both occurrences are individually deletable at that radius.
In particular,
an occurrence whose deletion cost exceeds the radius has the same neighbors under the
normalized edge relation and the original cost test.

## Projected equations of graded interval witnesses

`IntervalEndpoints.convolved` gives the endpoint formulas for stable types.
`exists_iso_convolved_endpoints` realizes those endpoints in the original degree.
`IntervalEndpoints.sameType_convolved_left` and `sameType_convolved_right` preserve the
endpoint-type comparison under this operation on either side.
`IntervalEndpoints.normalized_deletionCost` identifies the deletion costs before and after
common convolution above the bounded-open threshold.

`Witness.biproductHom` extracts the map from a convolved source summand to a target
summand. Apply it to `Witness.symm` for the reverse component.
`Witness.sum_homology_biproductHom_in_block` evaluates the sum of two-step components in
the degree of the outer labels when their endpoint types and degrees agree. The sum
ranges over intermediate labels of that degree and endpoint type. On distinct outer labels
it is zero by `biproduct.ι_π_ne`. On equal outer labels it is the cohomology of the
augmentation precomposed with the band-composition isomorphism.

`homology_map_bijective_of_iso_single` identifies maps between sheaves placed in degree
`d` with the maps on their degree-`d` cohomology. For a stable interval,
`homology_band_augmentation_ne_zero_of_lt_deletionCost` makes the diagonal of the
projected equation nonzero when the deletion cost exceeds the radius.

## Finite graded matching isometry

`Witness.card_le_neighbors_of_stable` requires `hasDegreeOneOutput = false` for every endpoint
label on both sides. It gives the Hall inequality for subsets of source occurrences whose
deletion costs strictly exceed the witness radius. An edge requires equal degrees and endpoint
types and an absolute difference at most the radius in each signed coordinate. Exchanging the
witness maps gives the inequality for the opposite graph. For bounded open summands, use the
common normalization in `Witness.exists_gradedMatching_cost_le`.

`Witness.exists_gradedMatching_cost_le` assigns a partial matching of cost at
most the radius to a witness between finite graded interval sums. Common
convolution identifies the graph for the two half-open blocks, the ray and line
blocks, and the central block containing bounded closed intervals and the
degree-shifted bounded open intervals. Both Hall inequalities give a single
matching covering the required occurrences on both sides.

`matchingDistance_le_distance_biproduct` takes the infimum over witness radii.
`distance_biproduct_eq_matchingDistance` identifies the distance of the two
biproducts with the least matching cost.
`distance_eq_matchingDistance_of_iso` transports the formula along presentations
as interval sums. `distanceB_eq_gradedBarcodeMatchingDistance` gives the formula
for bounded objects with constructible cohomology using their graded barcode occurrences.

`IntervalEndpoints.openWindow` removes the exterior and endpoint on each open side.
The support is nonempty by `IntervalEndpoints.support_nonempty` and lies in this
order-connected open by `IntervalEndpoints.mem_openWindow` and
`IntervalEndpoints.ordConnected_openWindow`.
`IntervalEndpoints.closure_inter_openWindow_subset` gives relative closedness on every
subopen. `IntervalEndpoints.bandOpen_openWindow_le` keeps a thickened subopen inside
the original window, and `bandCohomologySectionsIso_hom_map` compares the restrictions.
`IntervalEndpoints.convolved_add` composes the endpoint formulas.
`IntervalEndpoints.convolved_openWindow_le_of_homAllowed` preserves window containment
under a common convolution of a source and target with permitted cuts.
`IntervalEndpoints.outer_overlap_of_score_le` gives an overlap for the outer supports
from the requiredness, score and two-step coordinate bounds.

## Attainment of the band distance

For graded interval sheaves, `IntervalEndpoints.nonempty_witness_iff_totalPairCost_le`
characterizes the real radii admitting a witness by the pair cost. The deletion criterion
`IntervalEndpoints.nonempty_witness_zero_iff_deletionCost_le` uses the endpoint deletion cost.
Both criteria include equality with the cost.

For finite graded interval sums, `nonempty_witness_biproduct_iff_distance_le` characterizes
witness existence at radius `r ≥ 0` by the bound `distance ≤ ENNReal.ofReal r`. A minimizing
matching supplies the component witnesses, including the deletions of unmatched summands.
`nonempty_witness_biproduct_at_distance` uses the real value of the finite distance as
the witness radius. `nonempty_witness_of_iso_biproduct_iff_distance_le` and
`nonempty_witness_of_iso_biproduct_at_distance` apply the two statements along isomorphisms
to such sums.

For bounded objects with constructible cohomology, `nonempty_witnessB_iff_distanceB_le`
characterizes radius bounds and `nonempty_witnessB_at_distanceB` realizes the finite
distance. These statements use the decompositions given by the graded barcodes.

## Morphisms of real interval sheaves

`singleHomExtLinearEquiv` identifies the morphisms between single complexes of
real sheaves in degrees `a` and `b` with `Ext^(a - b)` when `b ≤ a`.
`gradedInterval_hom_eq_zero_of_lt_degree` and
`gradedInterval_hom_eq_zero_of_two_le_degree_sub` give vanishing below zero
and above one for the degree difference.
`IntervalEndpoints.finrank_intervalSheaf_hom` and
`IntervalEndpoints.finrank_gradedInterval_hom_same_degree` give the dimensions
for the two values of the endpoint-cut test.

On a common breakpoint refinement, `intervalExtDifferential_apply` reads the
coboundary on each eligible point-to-cell arrow as the source coordinate minus
the target coordinate, with missing coordinates set to zero. `intervalExtOneEquiv`
identifies its cokernel with the first extension group in real sheaves.
`finrank_intervalExtOne_add_card` gives its dimension from the counts of common
vertices and eligible arrows and the dimension of ordinary morphisms.
`finrank_gradedInterval_hom_adjacent_add_card` gives the same count for derived
morphisms when the source degree is one above the target degree.

`IntervalEndpoints.extOneAllowed` computes the adjacent-degree test on the
sorted union of finite endpoints. For overlapping supports it requires an
eligible arrow across each end of the common vertex path. For disjoint supports
it requires an arrow from an included source boundary to an adjacent target cell
at an omitted target boundary. `IntervalEndpoints.finrank_intervalExtOne` and
`IntervalEndpoints.finrank_gradedInterval_hom_adjacent` give dimension one
when the test holds and zero otherwise, on arbitrary breakpoint grids.

`bandComposite_eq_zero_of_ne_normalized_block` uses graded intervals on strictly increasing
breakpoint families with endpoint labels for their supports. It gives vanishing for a composite
term built from two band maps of the same radius `r ≥ 0`. Take a common normalization radius `s ≥ 0`
with `2 * s` strictly above all three normalization thresholds. If the outer labels have
equal effective degrees and normalized endpoint types, the term through a middle label
that differs in either attribute is zero. `convolveRadiusMap_comp` identifies the common
convolution of an individual composite with the composite of the convolved
radius maps. `Witness.convolve_hom_eq_convolveRadiusMap` identifies this
comparison with the forward map of a convolved witness.

`IntervalEndpoints.extOneAllowed_icc_ioo_iff` characterizes the adjacent-degree
test from a closed interval to an open interval by intersection of their
closures. `IntervalEndpoints.extOneAllowed_icc_icc_iff` characterizes the test
from a closed source to a closed target: it holds exactly when the source lies
in the target's interior. `homology_T_map_single_eq_zero_iff_thickening`
identifies vanishing of the degree-zero homology map after band convolution
with vanishing of the corresponding thickening map.

`map_T_ne_zero_of_stable_hom` preserves nonzero same-degree interval maps under
convolution under its support, degree, endpoint and radius hypotheses.
`map_forward_ne_zero` keeps a witness forward map nonzero when the convolved
target has infinite distance from zero.

For `ε, s ≥ 0`, `map_T_injective_of_normalized_match` states that `(T k s).map`
is injective on outer maps `(T k (ε + ε)).obj X ⟶ Z` between graded interval
sheaves when the normalized endpoint types and effective degrees match and
`2 * s` exceeds both normalization thresholds.

`IntervalEndpoints.homAllowed` tests support intersection and both endpoint cuts. At either
end, status increases from finite open through unbounded to finite closed. For equal finite
left statuses, a closed source endpoint is at most the target endpoint, and an open source
endpoint is at least the target endpoint. The right condition reflects these tests.
`IntervalEndpoints.hom_eq_zero_of_not_homAllowed` gives vanishing when the test fails.
When it holds, `IntervalEndpoints.bijective_stalkMap_of_homAllowed` evaluates the morphism
on the two rank-one stalks at any common point, and
`IntervalEndpoints.finrank_hom_of_homAllowed` gives dimension one. The proof applies
`RealConstructible.bijective_stalkMap_interval_of_arrows` to both diagrams on the sorted union
of their breakpoints. A two-step morphism whose outer interval sheaves have the same
endpoint type vanishes through a different type by
`IntervalEndpoints.hom_comp_eq_zero_of_different_type`.

`IntervalEndpoints.coordinates` sends `[a,b]` to `(a,-b)`, `[a,b)` to `(a,b)`, and
`(a,b]` to `(-b,-a)`. The four rays use the respective finite coordinate and zero for the
unbounded end. The line uses `(0,0)`. In a common cohomological degree a nonzero band
morphism of radius `r` between intervals of the same stable type gives the bounds
on both coordinates in `IntervalEndpoints.coordinates_le_add_of_nonzero_band_hom`.

`bandCohomologySectionsIso` identifies sections of same-degree convolution cohomology over
an order-connected open with the original sections over its thickening. Its degree-zero
component is `H0TSectionsIso` by `bandCohomologySectionsIso_app_zero`.
`bandCohomologyGlobalSectionsIso` compares global sections at nonnegative radius.
When both germ maps are isomorphisms, `bandCohomologyStalkIso` transports the section
identification to stalks. `bandCohomologyStalkIso_hom_naturality` compares the stalk
maps of a morphism in the transported bases.
`bandCohomologyStalkIso_hom_eq_of_le` makes that comparison compatible with restriction.
For translating supports, `IntervalEndpoints.coefficientPoint` reads the source stalk at
`x + r` for `[a,b)` and `(-∞,b)`, and at `x - r` for `(a,b]` and `(a,∞)`.
`IntervalEndpoints.coefficientPoint_mem_inter` places that point in both original supports.
`IntervalEndpoints.exists_band_coefficient_window` supplies an order-connected open
on which the two original germs and two convolved germs are isomorphisms.

## Review and extension boundaries

The selected PH claims and their proof-critical bridges received the source-based review
recorded in [PR #220](https://github.com/uda-lab/tda-lib/pull/220). Its distinction between
source matches, checked finite specializations and independently proved extensions is
retained in the mathematical notes. This does not certify every helper or the entire
library against external sources.

Reeb/cosheaf and ordinary Mapper have merged bounded contract implementations, as
recorded in [#34](https://github.com/uda-lab/tda-lib/issues/34) and
[#168](https://github.com/uda-lab/tda-lib/issues/168). The review recorded in
[#215](https://github.com/uda-lab/tda-lib/issues/215) is complete: it is source-based for
the selected PH, Mapper and DMP Reeb claims it covers, and digest-based for the
graph-realization, piecewise-linear and ordering adaptations. The implemented
graph/cosheaf equivalence, component bounds and smoothing results have their stated
finite-graph and constructible-space hypotheses. In the finite real-graph category,
geometric and cosheaf interleavings agree with equal extended distances. Product
thickenings of graph objects and smoothings of constructible cosheaves are
constructible; quotient absorption holds for every constructible real space, without
a general topological-space comparison.

For finite graph-PL input under the stated covering, adaptedness and gap/radius
hypotheses, MultiNerve Mapper finite Reeb data agree with extracted star-and-gap
components and their constructible interval-components cosheaf. The Reeb
quotient of the graph-PL realization is identified with its finite graph realization.
Categorical Mapper reconstruction for finite bounded interval covers of the attained
range has geometric error at most the full width of retained intervals; vanishing
full or retained resolution yields convergence to that quotient. These
results do not identify categorical Mapper with the ordinary Mapper simple graph
or supply an executable component algorithm. Neither Mapper construction claims
a Nerve Lemma. Ordinary Mapper refinements induce selector-independent homology
maps on the ordered chain model; the resulting modules carry interleaving, finite-barcode,
step-diagram and capped centred bottleneck bounds, including bounds from height-map pairs
between different domains, for supplied component orders. For fixed data,
`stepMapperDiagram_eq_of_homeomorph` and `cappedCentredDiagram_eq_of_homeomorph` give
diagram equality across supplied orders by taking the identity homeomorphism. The categorical
Mapper–Reeb quotient identification and convergence results also cover constructible real-valued
inputs under their explicit constructibility and cover hypotheses.

Finite GH–Rips stability and sampling compare full diagrams of finite metric spaces;
the possibly infinite sampling target has no diagram in these results; the q-tame Rips
diagrams above supply diagrams and sample convergence for totally bounded targets. Finite
weighted boundary transport permits real masses, and its canonical atomic
measures have the same optima over all Borel boundary plans, and minimizing Borel plans exist
for arbitrary finite Borel inputs and `p ≥ 1` (`BoundaryTransport.exists_minimizing_boundaryPlan`),
with no moment or support hypothesis. Finite-line adapters construct modules
over a ring; rectangular matrix-sequence adapters require a commutative ring. Over a field, both reuse
finite interval classification without computing barcodes over arbitrary fields. Gaussian
C₀ universality and signed-measure separation concern the full birth–death plane;
positive persistence measures require a strictly positive weight and finite weighted
mass. These conclusions do not make finite-pixel images characteristic.

General geometric tame-function PH stability, manifold charts and executable
arbitrary-field decomposition are outside the reviewed PH scope. Locally finite decorated
diagrams of q-tame modules and their algebraic stability are proved, but are not covered by
the source-based review above. A first
stable release must state its selected results and limitations; it need not finish every
roadmap extension. This guide describes the current API and does not announce a release.


### Collapsed-boundary geometry

`TDA.Persistence.BoundaryTransportGeometry` equips the strict birth–death half-plane
with one additional boundary point. The distance between interior points is the
minimum of their maximum-coordinate distance and the sum of their distances to the
diagonal; the distance to the boundary is half the lifetime. This metric is complete
and separable. The interior has its usual topology, is open and dense, and its Borel
sets determine the Borel structure of the enlarged space. Collapsing the diagonal of
the closed half-plane defines a measurable Lipschitz map onto this space.

`BoundaryTransportGeometryCore` is the canonical reusable import; it retains the
arbitrary interior geometry, density and small-positive-boundary-distance results.
`BoundaryTransportGeometryExamples` contains the fixed far-point witnesses. The old
`BoundaryTransportGeometry` import continues to expose both modules.

`TDA.Persistence.BoundaryPlans` uses Borel measures on closed-half-plane pairs
outside the diagonal–diagonal region. Their two interior marginals are prescribed;
boundary marginals are free. Every admissible plan has mass at most the sum of
the input masses. The explicit deletion/insertion plan sends each bar to its
nearest diagonal point and has cost equal to the sum of the diagonal persistence
moments. Finite moments therefore give a finite-cost competitor and a finite
powered infimum over all admissible plans. The simp lemmas
`interiorIncl_mem_image` and `diagonalProjection_not_mem_image` support basic
fiber-membership proofs by identifying interior-inclusion membership and
excluding diagonal projections. `BoundaryPlanLaws` proves self-value
zero and symmetry by identity plans and a cost-preserving measurable transposition.
The optimization and its reciprocal-p root remain extended nonnegative values.

`ReservoirMeasure` augments an interior measure to a common finite mass by adding
a boundary atom. The interior restriction is preserved, and for every positive p
the p-th boundary moment is exactly the original diagonal persistence moment.
Paired capacities dominate the sum of the original masses. Finite augmented
measures are regular on the collapsed Polish space; dividing by a positive
capacity gives probability measures and the corresponding moment scaling.

`BoundaryTransportForward` and `BoundaryTransportReverse` compare every admissible
plan in both directions. The forward map collapses the diagonal and adds a
boundary–boundary atom. The reverse map keeps a direct interior leg when its
distance is no greater than the two boundary legs, and otherwise splits it into
deletion and insertion. For p at least one, both transformations preserve the
required marginals and do not increase powered cost, including infinite values.
`BoundaryTransport.boundaryTransportPowerValue_eq_reservoirPowerValue`
identifies the two infima for every finite capacity dominating the sum of the
original masses; the reservoir value is independent of that capacity. Taking the
reciprocal-p root gives the corresponding distance-value equality.


`BoundaryTransportReverseCore` is the canonical reusable reverse-plan import and
exports `Reverse.boundaryPlan_add`. Its `Reverse.boundaryPlan_dirac_points_cost`
states the actual selected plan cost for any real exponent: the `≤` case retains
the direct leg at a tie. This is not an optimal-cost formula. Fixed far atoms and
their cost calculations live in `BoundaryTransportReverseExamples`. The old
`BoundaryTransportReverse` import keeps its prior declarations and types, and
continues to provide Geometry through its imports.

`ReservoirNormalization` proves the probability scaling law by multiplying every
competitor measure by the reciprocal capacity and reversing that operation.
The powered value scales by the capacity; for positive p its root scales by
the capacity raised to 1/p. Together with the comparison theorem, this identifies
boundary transport with that scaled capacity-one reservoir value. The paired
probability statement retains the full sum-of-masses capacity bound.


`TDA.Persistence` imports the Geometry and Reverse Core modules, not the fixed
far-atom examples. A client that previously reached those specific names only
through `TDA.Persistence` or `TDA.Library` should explicitly import the matching
Examples module or the corresponding old compatibility entrance.
`TDA.Persistence.Examples` imports both Examples modules and both old entrances.

`BoundaryTransportZero` identifies the powered value against zero with the
diagonal persistence moment, for every finite-mass input and p at least one.
`boundaryTransportPowerValue_zero_target_of_isFiniteMeasure`,
`boundaryTransportDistance_zero_target_of_isFiniteMeasure`, and
`boundaryTransportDistance_zero_target_rpow_of_isFiniteMeasure` expose those
formulas under `[IsFiniteMeasure μ]`. The reciprocal-p root and
p-th power formulas hold in the extended nonnegative reals, including when the
moment is infinite.

`BoundaryTransport.atomicMeasure` assigns each native finite weighted
diagram its positive atomic measure on the strict half-plane. Its singleton
masses are exactly the diagram's coefficients, so coincident terms in a
finitely supported sum contribute their combined mass.
`BoundaryTransport.atomicMeasure_isFinite` supplies the finite-measure instance, and
`BoundaryTransport.atomicMeasure_firstDiagonalMoment_lt_top` bounds the integral of
`ENNReal.ofReal (depth x)` against that measure strictly below infinity. Every feasible native
matrix gives an admissible measure plan with exactly its native powered cost.
Conversely, every Borel plan between these atomic measures gives a feasible
matrix by taking its interior singleton-pair masses. The remaining row and
column masses equal its deletion and insertion masses, whose nearest-diagonal
charges bound the original plan's charges. This comparison permits arbitrary
diagonal endpoints, including a continuous distribution of them, and infinite
competitor costs.

`boundaryTransportPowerValue_atomic_eq_native` identifies the all-plan powered
infimum with the native finite weighted optimum for nonnegative exponents.
For p at least one, the reciprocal-p roots agree as well. The native finite
optimizer supplies an actual minimizing Borel boundary plan; fractional masses
and zero inputs are included.

In `BoundaryTransportIndexed`, `atomicMeasure_ofIndexed` identifies the same
measure with the original indexed Dirac sum. The indexed/coalesced plan maps
preserve the full powered boundary cost of every feasible finite matrix and
transport actual optimizers in both directions. Their all-Borel powered and
rooted values recover the indexed
weighted values for p≥0 and p≥1, respectively, and recover the existing finite
matching values for unit masses. The construction accepts repeated coordinates
and zero weights; splitting and then aggregating recovers every coalesced matrix
entry.

`BoundaryTransportAttainment` exports `exists_minimizing_boundaryPlan`, constructing a
minimizing Borel plan for arbitrary finite inputs and p≥1, including when the
optimal cost is infinite. `exists_minimizing_reservoirPlan` gives the
reservoir minimum for p≥0 and finite positive full sum-capacity.
`exists_finite_cost_minimizing_boundaryPlan` uses finite diagonal moments to
obtain finite cost, and `exists_minimizing_boundaryPlan_rooted` realizes both
powered and rooted values with the same plan. The proof derives weak
compactness and cost lower semicontinuity from pinned mathlib; neither is a
caller premise. A nonatomic band and a countable noncompact input with
infinite Euclidean first moment exercise the result. An admissible
infinite-cost competitor still permits a finite attained optimum.

`BoundaryTransportQuantization` identifies the native diagram of a simple
interior quantizer with the exact pushforward of its input. Its graph plan
uses a full sum-of-masses reservoir and bounds the native powered/rooted
costs. `BoundaryTransportApproximation` constructs `quantizedDiagram μ n`
with exactly the original mass at every index. For finite original mass,
finite diagonal p-persistence and p≥1, its powered and rooted transport
errors tend to zero. `exists_atomicMeasure_approx_same_mass` gives a native
diagram at every positive accuracy, including zero inputs. Quantizers take
only interior values; the added reservoir atom remains separate from the
original mass. Scaled nonatomic and countable noncompact inputs exercise
this [same-mass approximation](math/boundary-transport-approximation.md).

`BoundaryTransportNorm` identifies each coupling's actual mathlib `eLpNorm`
with its rooted collapsed cost. It exposes the reservoir and native boundary
values as literal infima of these norms over the two marginal equations.
`boundaryTransportDistance_eq_normalized_iInf_eLpNorm` gives the probability
form with the exact factor R^(1/p) and the full sum-of-masses capacity bound.

`BoundaryTransportMetric` exports `boundaryTransportDistance_triangle`, the sharp
triangle inequality for arbitrary finite original measures and p≥1, using one
common reservoir capacity, actual minimizing plans and pinned mathlib kernel
composition and Minkowski. `boundaryTransportDistance_eq_zero_iff` proves
separation. Both permit infinite distances and require no persistence moment;
finite moments give finite distance through the existing bound. Translated
unit atoms realize the sharp triangle, the wrong-capacity example has full
powered infimum four instead of the native value two, and two same-mass
approximants control the error in the original distance. See
[finite-measure metric laws](math/boundary-transport-metric.md).

The [DL20-v4 register entry](math/references.md#DL20-v4) records the source-use state of
these results and their relation to ordinary Wasserstein APIs.
The [ordinary-OT dependency map](math/boundary-transport-ot-dependency.md)
identifies incompatible package pins and the current native bridges.

### Gaussian signed measures and C₀ universality

`TDA.Persistence.GaussianMeasureEmbedding` defines the Banach-valued signed integral
`signedEmbedding` into the existing `WeightedKernel.Space`. Continuity and unit feature norm
prove integrability for every finite signed Borel measure on ℝ². For nonzero bandwidth,
`signedEmbedding_injective` separates these measures, and `probabilityEmbedding_injective`
gives the probability characteristic corollary. `inner_signedEmbedding`,
`signedEmbedding_apply`, `norm_signedEmbedding_sq` and `norm_signedEmbedding_sub_sq` expose
signed pairing, evaluation and kernel energy. `norm_signedEmbedding_le_totalVariation`
controls the mean by total variation. Linearity, Jordan comparison and atomic formulas include compatibility with the existing finite-support and weighted finite-diagram
embeddings. `WeightedKernel.GaussianSpectral.eq_of_gaussian_integrals` supplies the
finite positive-measure separation result on the Euclidean plane.

At nonzero bandwidth, `TDA.Persistence.GaussianUniversality` proves every RKHS function
lies in C₀(ℝ²), with the continuous linear inclusion `rkhsToC0CLM` of norm at most one.
Gaussian sections span a uniformly dense subspace (`gaussian_sections_dense`), and
`denseRange_rkhsToC0` states
C₀ universality of the RKHS. `exists_gaussian_span_approx` exposes uniform approximation
without unfolding density. The bounded-functional representation used by the proof is
`TDA.Topology.C0MeasureRepresentation.exists_finite_regular_measure_sub`.

`TDA.Persistence.WeightedPersistenceMeasure` uses the existing open finite-bar space
`UpperPoint`. At nonzero bandwidth, a measurable strictly positive weight with finite
weighted mass gives `weightedPersistenceEmbedding_eq_iff`, recovering positive measures that
may have infinite original mass. `weightedPersistenceEmbedding_eq_iff_continuous` exposes the continuous
positive-weight Radon consumer. Finite weighted measures are regular; weighted-feature
integrability and the integral comparison are public. `weightedPersistenceEmbedding_finite_occurrences`
connects finite occurrence measures to the existing birth–persistence weighted embedding, and
`countableDiagramEmbedding_eq_iff` recovers locally finite occurrence measures under explicit
summability. `GaussianUniversalityExamples` includes a non-atomic signed Gaussian law with
noncompact support, unequal multiplicities, infinite-total-mass Radon data accumulating at the
diagonal with summable positive weights, cross-bandwidth uniform approximation, and explicit
zero-weight, zero-bandwidth and open-half-plane C₀ failure controls. Essential bars stay separate.
The results provide abstract noncomputable integration and approximation existence, with finite
atomic correctness bridges. They make no finite-pixel persistence-image characteristic claim
or second-level Gaussian universality claim. See [Gaussian measure embeddings and C₀ approximation](math/gaussian-measure-universality.md).

### Gaussian stability under native boundary transport

`WeightedBoundaryTransportFeature` identifies the native strict half-plane with
`UpperPoint` and proves bounded-feature integrability for every finite original
measure. In `WeightedBoundaryTransportStability`,
`enorm_weightedPersistenceEmbedding_sub_le_boundaryTransportDistance` bounds the
actual full-plane RKHS embedding difference by
`(2*A + √2*B/|σ|) * BT₁(μ,ν)` in extended nonnegative values. The birth–persistence
weight is nonnegative, bounded by B, A-Lipschitz and zero at persistence zero,
with A,B ≥ 0. Inputs may have unequal masses and nonatomic or noncompact support;
the estimate requires no moment. Its real-valued companion proves transport
finiteness from finite first diagonal moments before taking `.toReal`.

`WeightedBoundaryTransportApproximation` gives real-mass atomic sum formulas,
the native finite weighted-diagram bound, and
`weightedPersistenceEmbedding_quantizedDiagram_tendsto`: the existing
same-original-mass quantizations converge in RKHS norm under finite first
diagonal moment. Zero weights and coincident fractional atoms are included.
See [the statement, direct-plan proof and source boundaries](math/weighted-boundary-transport.md).

### Sampled Rips laws

`Probability.FiniteSampling`, `SamplingMoments`, and `GromovWasserstein` provide
atomic probability couplings, iid sampling with replacement, unordered-pair
moment bounds with the constant `C(n,2)` (non-strict; optimality is not claimed), and distortion GW with factor one half. Their measure-valued
counterparts in `MeasureCoupling`, `MeasureSampling`, and `MeasureGromovWasserstein`
use actual `ProbabilityMeasure` couplings with exact marginals. `RipsSampling`
applies the atomic estimates to full diagrams of finite tuple ranges. For `PMF`
inputs on arbitrary metric spaces, with no compactness assumption,
`Rips.wasserstein_sampleLaw_le_gromovWasserstein_allDegrees` and
`Rips.wassersteinInfinity_sampleLaw_le_gromovWassersteinInfinity_allDegrees`
prove the same finite-p and `W_∞` bounds for the atomic laws `Rips.sampleLaw` in
every natural degree `q`, including full H₀ at degree zero. Positive-degree
specializations are also available without the `_allDegrees` suffix.
`RipsSamplingMeasureStability` proves finite-p and `W_∞` bounds on whole diagram
laws with bottleneck ground cost in every natural degree `q`, including degree
zero. The theorems
`Rips.wasserstein_sampleLawMeasure_le_measureGromovWasserstein_allDegrees` and
`Rips.wassersteinInfinity_sampleLawMeasure_le_measureGromovWassersteinInfinity_allDegrees`
state these bounds. Writing `U_{n,q}(μ) = Rips.sampleLawMeasure k μ n q`, they are

\[
 W_p(U_{n,q}(μ),U_{n,q}(ν))
 \le 2 {n\choose2}^{1/p} GW_p(μ,ν), \qquad p\ge1,\ n\ge2,
\]

and `W_∞(U_{n,q}(μ),U_{n,q}(ν)) ≤ 2 GW_∞(μ,ν)` for every `n`. Positive-degree
specializations are also available as
`Rips.wasserstein_sampleLawMeasure_le_measureGromovWasserstein` and
`Rips.wassersteinInfinity_sampleLawMeasure_le_measureGromovWassersteinInfinity`.
At `q = 0` these are laws of the actual full ordinary H₀ diagrams, including
the essential `(0, ⊤)` occurrence for each nonempty sample; they do not state a
probability-law bound for reduced H₀ diagrams. The factor `2` uses the
half-distortion convention, without an optimizer or a finite-`p` limit.
`RipsSampleQuotient` identifies tuple-index and metric-sample Rips homology
filtrations by a natural isomorphism. See [sampled Rips laws](math/sampled-rips-laws.md)
for the finite-p and infinity bounds and the ε regression. The real-valued input
law has positive atoms at `0` and `1` for `0 < ε < 1`; on the separate Bool metric
chart induced by those coordinates, the full H₀ diagram has a finite bar dying
at `1` and lies exactly `1/2` from the singleton diagram. In that chart, the
`n = 2` atomic sample-law mass at the nontrivial diagram is `2ε(1−ε)`, tending to zero
as `ε → 0`; `sampleLaw_map_isometry` transports the whole law under isometric
embeddings, and `epsilonTwoPoint_realSampleLaw_nontrivial_mass` states this atom
for the real-valued input law. This does not give an arbitrary-`n` atom formula.
The degree-zero fixture `weighted_twoPoint_sampleLaw_bound_degreeZero` applies
the atomic all-degree finite-p bound to this input law and a one-point input, and
`twoPoint_pair_sampleLaw_bound_degreeZero` applies it to the `n = 2` laws of two
weights `ε` and `ε'`, together with both exact rare-atom masses and the fact that
the two laws differ whenever those masses differ. The positive-degree fixture
`weighted_twoPoint_sampleLaw_bound` only instantiates the `q+1` wrapper.
The compact Borel law and its finite-PMF agreement are described with the
`Rips.sampleLawMeasure` API above. The finite-PMF transport cost has not yet been
identified with the infimum over all Borel couplings on finite support.
For finite input laws, `RipsSamplingEmpirical` instead works directly with the
atomic `sampleLaw` and its full-degree Wasserstein bound. It uses a proved
common-mass coupling and a uniform-index empirical PMF, with no full-support
assumption. Its bound is deterministic in the empirical law; random training
concentration is separate.
`RipsReducedH0` defines reduced sublevel H₀ as the categorical kernel of the
augmentation induced by collapsing each Rips sublevel to a point. For a finite
nonempty metric space, `reducedSublevelH0Diagram_points_eq_finitePart` identifies
its diagram points with the finite part of the ordinary H₀ diagram, and
`reducedSublevelH0Diagram_points_eq_eraseEssential` proves that removing one
`(0, ⊤)` occurrence gives that multiset, preserving all other multiplicities.
This pointwise finite-space bridge concerns reduced diagrams; the compact
sampled-law bounds above concern full H₀ diagrams.

### Barycentric subdivision and prism homotopies

`PrismAdmissible f g` weakens contiguity: every mixed prism tuple over a source face is a
target face, although `f(s) ∪ g(s)` need not be one; `Contiguous.prismAdmissible` derives it from
contiguity (no fixture shows the weakening is strict). `PrismAdmissible.chainHomotopy` is the
signed prism homotopy, of the same shape as the separately constructed `Contiguous.chainHomotopy`,
and `simplicialHomologyMap_eq_of_prismAdmissible` gives equal homology maps in every degree over
any ring. `TDA.Simplicial.ArbitraryApexCone` inserts a
chosen apex into each oriented tuple at its position in the ambient order; when the apex can
be inserted into every face (`ApexInsertionClosed`), `boundary_arbitraryApexConeFill_add`
contracts positive-degree chains and `boundary_arbitraryApexConeFill_zero` subtracts the
coefficient sum at the apex in degree zero. `TDA.Simplicial.BarycentricHomology` takes the
barycentric subdivision to be the mass-zero normalized subdivision flag complex. For a finite
nonempty ordered vertex type with an auxiliary linear order on its finite subsets, the
subdivision chain map and the last-vertex map form `barycentricChainHomotopyEquiv`, and `barycentricHomologyIso` is natural for inclusions of
complexes. Over a field, `simplicialHomologyClass_zeroVertexCycle_ne_zero` shows that every
vertex has a nonzero `H₀` class. These results are stated for the ordered chain model only;
no comparison with singular homology is made.

### Realizations, subdivision mesh and nerves of nested convex families

`TDA.Topology.NerveThickening` (imported by `TDA.Topology`, namespace `TDA.Topology`) treats
open thickenings of a `CoverFamily X I` in a metric space. For a finite index type and
compact members, `exists_pos_nerve_thickening_eq` gives `δ > 0` with
`nerve (fun i => thickening ε (C i)) = nerve C` for every `0 < ε ≤ δ`, and
`exists_pos_common_nerve_thickening_eq` gives one such `δ` for two families. In a real
normed space, `convex_thickening_of_iUnion_eq` takes convex families with `C i ⊆ D i` and
`⋃ i, C i = ⋃ i, D i`, with any index type, and states at every real `ε` that both families
of thickenings have union `thickening ε (⋃ i, C i)`, that they are nested and that their
members are open and convex. `exists_pos_common_convex_thickening` assumes in addition a
finite index type and compact members and gives one `δ > 0` with all these properties and
both nerve equalities for `0 < ε ≤ δ`.

`TDA.Topology.Realization` defines `Realization K`, for
`K : PreAbstractSimplicialComplex V`, as the points of mathlib's `StdSimplex ℝ V` whose
weight support is a face of `K`, and the continuous `Realization.incl` for `K ≤ L`. In
namespace `TDA.Topology.Realization`, `coordinateStar K v` is the set of points with
positive weight at `v`. For every vertex type the stars are open (`isOpen_coordinateStar`)
and cover the realization (`covers_coordinateStar`), a nonempty finite set of labels has a
common star point exactly when it is a face (`interMember_nonempty_iff`), and
`nerve_coordinateStar` states `nerve (coordinateStar K) = K`. Under `[Finite V]`,
`isEmbedding_weights` embeds the realization in `V → ℝ` by its coordinates, and for a face
`J` the homotopy `contraction` joins the identity of `StarIntersection K J` to the constant
map at `faceBarycenter` along straight lines, which gives
`contractibleSpace_starIntersection`. `pullback_coordinateStar` states that `incl` pulls
stars back to stars, and `starNerveInclusion_naturality` that the induced map of star nerves
is the inclusion `K ≤ L` under `nerve_coordinateStar`.

For `w : StdSimplex ℝ V`, `stdSimplex_restrict_eq_self_of_support_subset` identifies
`w.restrict S hne` with `w` when `S : Set V` contains the support of `w.weights` and `hne`
witnesses a member of `S` with nonzero weight.

`TDA.Topology.VertexCover` (imported by `TDA.Topology`, namespace `TDA.Topology.Realization`)
attaches to a label `v` the set `vertexComplement K v` of points of `Realization K` with weight
less than one at `v` (`mem_vertexComplement_iff`). For every label type it is open
(`isOpen_vertexComplement`), its union with `coordinateStar K v` is `Set.univ`
(`vertexComplement_union_coordinateStar`), and
`interior_vertexComplement_union_interior_coordinateStar` states the same cover with interiors.
Under `[Finite V]`, `contractibleSpace_coordinateStar` gives `ContractibleSpace` of
`coordinateStar K v` when `{v} ∈ K`, and two homotopy equivalences
(`ContinuousMap.HomotopyEquiv`) identify the other pieces:
`deletionHomotopyEquiv K v` from `vertexComplement K v` to `Realization (deletion K {v})`, and,
under `[DecidableEq V]`, `linkHomotopyEquiv K v` from
`vertexComplement K v ∩ coordinateStar K v` to `Realization (link K v)`. Both forward maps set
the weight of `v` to zero and multiply every other weight by `(1 - w_v)⁻¹`, where `w_v` is the
weight at `v` (`deletionHomotopyEquiv_apply_weights_self`,
`deletionHomotopyEquiv_apply_weights_of_ne`, `linkHomotopyEquiv_apply_weights_self`,
`linkHomotopyEquiv_apply_weights_of_ne`). The inverse of `deletionHomotopyEquiv` is the
inclusion `incl (deletion_le K {v})` (`deletionHomotopyEquiv_symm_apply`); the inverse of
`linkHomotopyEquiv` sends `q` to the midpoint of `q` and the vertex point of `v`, with weight
`1 / 2` at `v` and `1 / 2 * q.val.weights u` at `u ≠ v`
(`linkHomotopyEquiv_symm_apply_weights_self`, `linkHomotopyEquiv_symm_apply_weights_of_ne`).
The statements cover the degenerate cases in which these sets are empty.
`TDA.Topology.VertexCoverExamples` (imported by `TDA.Topology.Examples`) takes the boundary of
the triangle on `Fin 3` (`triangleBoundary`, `mem_triangleBoundary`): the link of `0` has the
faces `{1}` and `{2}` (`mem_link_triangleBoundary`), the deletion of `0` has the faces `{1}`,
`{2}` and `{1, 2}` (`mem_deletion_triangleBoundary`), and `triangleBoundary_vertexCover`
collects the cover and its three pieces at `0`.

`TDA.Topology.SubdivisionRealization` (namespace of the same name) iterates barycentric
subdivision for a finite vertex type `V`. The labels `Vertex V n` depend only on `V` and
`n`, `complex K n` is the `n`-fold `barycentricSubdivision` of `K`, and `complex_mono`
carries `K ≤ L` to every depth. For a placement `p : V → E` in a real normed space,
`vertexPosition p n` places a label at its iterated barycenter and
`realize p K n : C(Realization (complex K n), E)` interpolates these positions.
`barycentricProjection K n : C(Realization (complex K n), Realization K)` composes the
one-step maps `projectStep`; `realize_eq_comp_projection` states
`realize p K n = (realize p K 0).comp (barycentricProjection K n)`, and `projection_incl`
and `realize_incl` state compatibility with `Realization.incl`. `originalFace n F` is the
face of `K` that supports a face `F` of `complex K n` (`originalFace_mem`), and
`projection_support` states that the support of a projected point is the original face of
the support of the point.

`TDA.Topology.PLProjection` adds `SubdivisionRealization.comp_realize`. For any depth
`n` and continuous linear map `L` between real normed spaces, it identifies the
continuous map `(L : C(E, F)).comp (realize p K n)` with `realize (L ∘ p) K n`.
At depth zero, a real-valued functional gives the affine map underlying
`realizationHeight K (L ∘ p)`.
On `EuclideanSpace ℝ (Fin 2)`, `PLProjection.abs_sub_le_of_opNorm_le_one` bounds
the absolute difference of the values of a continuous linear functional of operator
norm at most one by the Euclidean distance between the input points.
`PLProjection.abs_inner_sub_le_of_norm_eq_one` gives the bound for the inner
products with a Euclidean unit vector. The examples exercise axis, diagonal and
mixed-sign directions, an explicit expanding pair of points for a non-unit direction,
and two realized vertices with equal axis heights and distinct diagonal heights.

`TDA.Topology.SubdivisionMesh`, in the same namespace, defines `faceImage K p n F`, the
image under `realize` of the points supported in `F`, and `closedStarImage K p n v`, the
union of the images of the faces containing `v`. `diam_le` assumes that every face of `K`
has at most `d + 1` vertices and that the placed vertices of each face are pairwise within
`M ≥ 0`; then every face image at depth `n` has diameter at most `(d / (d + 1)) ^ n * M`
and every closed-star image at most twice that. `eventually_diam_lt` gives a depth from
which both are smaller than a given `ε > 0`, and `diam_eq_zero_of_card_le_one` is the case
of faces with at most one vertex.

`TDA.Topology.ConvexNerveInclusion` (namespace `TDA.Topology.ConvexNerve`) proves
`ConvexNerve.isIso_simplicialHomologyIncl`. Its hypotheses are an index type `I` with
`[Fintype I] [LinearOrder I]`, a real normed space `E` and families `C D : I → Set E` with
every `C i` open and convex, every `D i` convex, `C i ⊆ D i` and `⋃ i, C i = ⋃ i, D i`. Its
conclusion is `IsIso (simplicialHomologyIncl R (nerve_mono h) k)` for every ring `R` and
every degree `k`: the inclusion `nerve C ≤ nerve D` on the same labels induces an
isomorphism of simplicial homology. `ConvexNerve.isIso_simplicialHomologyIncl_of_compact` has the same
conclusion for `[LinearOrder I] [Finite I]` when every `C i` and `D i` is compact and
convex, by `exists_pos_common_convex_thickening`. The supporting modules are
`TDA.Topology.SubdivisionLastVertex` (`iteratedLastVertex`, its naturality
`iteratedLastVertex_naturality` and `isIso_iteratedLastVertex`, and the flag versions
`flagLastVertex`, `isIso_flagLastVertex`), `TDA.Topology.NerveStarLabeling`
(`exists_subordinate_closedStars` and `exists_common_labeling`, a vertex map from an
iterated subdivision of `nerve D` to `nerve C` whose closed-star images lie in the members
of `C` that label them) and `TDA.Topology.ConeCarrierComparison`
(`coneCarrier`, `exists_contiguous_apexMap` and
`chainHomotopy_of_contiguous_after_lastVertex`). `Vertex V n` is not reducible, so its
linear order `SubdivisionRealization.vertexLinearOrder` (the order of `V` at depth `0`, the
fixed face order `faceLinearOrder` at positive depths) is a global instance on these labels
only, and does not apply to an unrelated `Finset`. The labels `Vertex (Finset I) n` of
`subdividedFlags K n` take `flagVertexLinearOrder`, which starts from `faceLinearOrder I` on
the flags and has priority over any other order on `Finset I` in context; a complex whose
original labels are finsets with a different order therefore needs that order passed
explicitly to `vertexLinearOrder`. A client states and applies `isIso_iteratedLastVertex`,
`isIso_flagLastVertex`, `chainHomotopy_labeling_lastVertex`,
`exists_common_chain_comparisons` and `exists_contiguous_apexMap` without opening a scope or
declaring an instance, at a variable or a literal depth; `exists_contiguous_apexMap` takes
`[DecidableEq I]`. `TDA.Topology.LastVertexClientExamples` (imported by
`TDA.Topology.Examples`) states each of them this way, at depth `1` where a depth occurs, and
applies the flag statement with another order on `Finset I` in context.
`TDA.Topology.ConvexNerveInclusionExamples` (imported by `TDA.Topology.Examples`) has three
intervals whose nerve inclusion is strict and an isomorphism (`strict_inclusion_isIso`),
eight open boxes around a square hole where enlarging one box gives a strict inclusion
(`Annulus.nerve_boxes_lt`) that is an isomorphism (`Annulus.isIso_simplicialHomologyIncl`)
with nonzero first homology over F₂ (`Annulus.not_isZero_homology_one`), and the
enlargement of every box to the plane, where the unions differ and the inclusion is not an
isomorphism in degree one over F₂ (`Annulus.unequal_union_not_isIso`).
See [nerves of nested convex families](math/convex-nerve-inclusion.md).
The source register records these Topology modules as library derivations attributed to no
source; see its [declaration mappings](math/references.md#existing-declaration-and-proof-mappings).

Finite images of index sets in the nerve statements take a decidable equality on the target
index type as an instance argument. `TDA.Topology.mem_nerve_relabel_iff`
(`s ∈ nerve (fun i => U (e i)) ↔ s.image e ∈ nerve U` for `e : I ≃ J`) and
`TDA.Topology.interMember_image_subset`
(`interMember U σ ⊆ interMember V (σ.image R.selector)`) take `[DecidableEq J]`, and
`TDA.Topology.MeasureBifiltration.mem_largeFaceNerve_iff` (with `S.biUnion id`) takes
`[DecidableEq V]`. `multiNerveMap` and `refinementFaceMap` are defined with a classical
decidable equality on the target index type, and `support_multiNerveMap`, `multiNerveMap_face`
and `projection_multiNerveMap` state their images with it. Their forms for any `[DecidableEq J]`
are `support_multiNerveMap_eq_image`, `multiNerveMap_face_image` (the face of the image cell
over `τ.image R.selector`, with the containment in the support proved from
`support_multiNerveMap_eq_image`) and `projection_multiNerveMap_eq_image`.
`TDA.Topology.NerveRelabelClientExamples` (imported by `TDA.Topology.Examples`) is a downstream
regression fixture (#1281): it states these results on `Fin 3`, `Bool` and `Fin 4` with the
decidable equality of the index type and proves each by direct application.

### Affine chains and the subdivision diameter bound

`TDA.Topology.AffineChains` (imported by `TDA.Topology`, namespace
`TDA.Topology.AffineChains`) prepares the singular subdivision of #1190. For any type `X`,
`affineSSet X` is the simplicial set whose `n`-simplices are the vertex tuples
`Fin (n + 1) → X` (`affineSSet.mk`, `affineSSet.vertices`, `affineSSet.equiv`); a simplicial
operator acts by precomposition, so the `i`-th face deletes vertex `i` (`affineSSet.δ_mk`), and
the chain complex `(affineSSet X).chainComplex R` uses Mathlib's alternating face differential
`SSet.ιChainComplex_d` with no sign convention of its own. The coefficients `R` lie in any
preadditive category `C` with coproducts, for example `ModuleCat.of k k` over a ring `k`.
`cone b σ = Fin.cons b σ` puts the apex at vertex `0`, and `coneMap R b n` is the cone on
`n`-chains (`ιChainComplex_coneMap`). `coneMap_d` states
`coneMap R b (n + 1) ≫ d (n + 2) (n + 1) = 𝟙 - d (n + 1) n ≫ coneMap R b n`, that is
`∂(b · c) = c - b · ∂c` in positive degree, with the simplex form `ιChainComplex_coneMap_d`;
`coneMap_zero_d` states `∂(b · c) = c - ε(c) · b` in degree zero, where `augmentation R S`
sends every vertex generator of a simplicial set `S` to `𝟙 R`. `affineSSet.map f` is the map
induced by `f : X → Y`, and `coneMap_comp_chainComplexMap` is its compatibility with cones.

For `K : Set (StdSimplex ℝ (Fin (m + 1)))` with `hK : IsConvexSet ℝ K`,
`realize hK σ : C(StdSimplex ℝ (Fin (n + 1)), K)` is the affine map sending vertex `i` to `σ i`
(`coe_realize_apply`, `realize_single`, `realize_injective`); faces realize by
`StdSimplex.map` (`realize_comp`), the realized cone is Mathlib's `AffineMap.cone`
(`coe_realize_cons`), and an affine map of ambient simplices carrying `K` into `K'` commutes with
realization (`coe_realize_mapsTo`). For `Y : TopCat.{u}` and `e : C(K, Y)`, `toSingular hK Y e`
is the map of simplicial sets to `TopCat.toSSet.obj Y` sending `σ` to `e ∘ realize hK σ`,
natural in `Y` (`toSingular_comp`) and a monomorphism for injective `e` (`mono_toSingular`);
`toSingularChains hK Y e R` is the induced chain map into the singular chains of `Y`.

`TDA.Topology.SubdivisionDiameter` (same namespace) defines the barycentre
`simplexBarycenter hK σ`, the image of `StdSimplex.barycenter` under `realize hK σ`, and the
inductive predicate `IsSubdivisionSimplex hK σ τ` for the simplices of the recursive
barycentric subdivision `sd(σ) = b_σ · sd(∂σ)`: a vertex is its own subdivision, and
`cone (simplexBarycenter hK σ) τ` is a simplex of `sd(σ)` when `τ` is one of `sd(σ ∘ i.succAbove)`.
`IsIteratedSubdivisionSimplex hK N σ τ` composes `N` steps. Distances are measured through
`position L x = L x.weights` for any linear map `L : (Fin (m + 1) →₀ ℝ) →ₗ[ℝ] E` into a real
normed space `E`; every affine map from the simplex to `E` is of this form.
`diam_range_position_realize` identifies the diameter of a realized simplex with that of its
vertices, and `dist_position_simplexBarycenter_le` bounds the distance from the barycentre of an
`n`-simplex to any of its points by `n / (n + 1)` times its diameter. Every subdivision simplex
lies in `σ` (`IsSubdivisionSimplex.range_realize_subset`) and has realized diameter at most
`n / (n + 1)` times that of `σ` (`IsSubdivisionSimplex.diam_range_realize_le`, vertex form
`IsSubdivisionSimplex.diam_le`); after `N` steps the factor is `(n / (n + 1)) ^ N`
(`IsIteratedSubdivisionSimplex.diam_range_realize_le`). Both predicates are preserved by affine
maps carrying `K` into `K'` (`mapsTo`).
`TDA.Topology.AffineChainsExamples` (imported by `TDA.Topology.Examples`) proves
`∂(b · [p, q]) = [p, q] - [b, q] + [b, p]` over any ring (`cone_boundary_segment`) and the factor
`2 / 3` for a subdivision simplex of the standard `2`-simplex in any norm
(`diam_subdivisionTriangle_le`, `diam_iterated_triangle_le`).

### Singular barycentric subdivision

`TDA.Topology.AffineSubdivision` (imported by `TDA.Topology`, namespace
`TDA.Topology.AffineChains`) defines, for a convex `K` in a standard simplex and coefficients `R`
in a preadditive category with coproducts, the barycentric subdivision chain map
`affineSubdivision hK R` on `(affineSSet K).chainComplex R`. It is the identity in degree `0`
(`affineSubdivision_f_zero`), and on a simplex `σ` of positive dimension it is the cone from the
barycentre on the subdivided boundary, `sd(σ) = b_σ · sd(∂σ)`
(`ιChainComplex_affineSubdivision_f_succ`); on a segment it is `[b, v₁] - [b, v₀]`
(`ιChainComplex_affineSubdivision_f_one`). The chain-map property uses `coneMap_d`,
`coneMap_zero_d` and `d_comp_augmentation` (the augmentation vanishes on boundaries).
`affineSubdivisionHomotopy hK R : Homotopy (affineSubdivision hK R) (𝟙 _)` is `0` in degree `0`
and `T(σ) = b_σ · (sd(σ) - σ - T(∂σ))` in positive degree
(`ιChainComplex_affineSubdivisionHomotopy_hom_succ`); it is built with `chainHomotopyOfSucc`, the
homotopy of `ℕ`-indexed chain complexes given by degreewise maps `h n : P.X n ⟶ Q.X (n + 1)`
(`chainHomotopyOfSucc_hom_succ`). Both commute with the chain maps of affine maps carrying `K`
into `K'` (`affineSubdivision_comp_chainComplexMap`,
`affineSubdivisionHomotopy_hom_comp_chainComplexMap`). The subdivision of a simplex `σ` lies in
the additive subgroup generated by the generators of the simplices `τ` with
`IsSubdivisionSimplex hK σ τ` (`ιChainComplex_affineSubdivision_mem_closure`), and one more
subdivision carries integer combinations of `N`-fold subdivision simplices to integer
combinations of `(N + 1)`-fold ones (`comp_affineSubdivision_mem_closure`).

`TDA.Topology.SingularSubdivision` (namespace `TDA.Topology`) uses the standard simplex as a
convex subset of itself, `modelSimplex n` with `isConvexSet_modelSimplex n`, its identity affine
simplex `idSimplex n`, and for a singular simplex `σ` the map `modelMap σ` on the model; the chain
map `toSingularChains (isConvexSet_modelSimplex n) X (modelMap σ) R` sends `idSimplex n` to `σ`
(`toSingular_idSimplex`, `ιChainComplex_idSimplex_toSingularChains`). Singular chains are written
`(TopCat.toSSet.obj X).chainComplex R`, which is by definition
`((singularChainComplexFunctor C).obj R).obj X`, and `toSingularChains` has this target.
`singularSubdivision R X` sends a generator `σ` to `σ_*` of the subdivision of `idSimplex n`
(`ιChainComplex_singularSubdivision_f`); it is the identity in degree `0`
(`singularSubdivision_f_zero`), commutes with `e_*` for every continuous `e` from a convex subset
of a standard simplex (`toSingularChains_comp_singularSubdivision`), and is natural in `X`
(`singularSubdivision_naturality`, `singularSubdivisionNatTrans`).
`singularSubdivisionHomotopy R X : Homotopy (singularSubdivision R X) (𝟙 _)` is `σ_*` of the
affine homotopy of `idSimplex n` (`ιChainComplex_singularSubdivisionHomotopy_hom`), with the same
compatibility (`toSingularChains_comp_singularSubdivisionHomotopy_hom`) and naturality
(`singularSubdivisionHomotopy_hom_naturality`). Supporting lemmas: `map_comp_toSingular`
(affine reparametrization of `toSingular`) and `range_toSingular_le`.

For a subcomplex `A` of singular simplices that contains, with each simplex, every singular
simplex with image in its image, the subdivision and the homotopy factor through the chains of
`A` (`exists_singularSubdivision_f_lift`, `exists_singularSubdivisionHomotopy_hom_lift`).
For module coefficients, `singularSubdivision_f_apply_mem_range` and
`singularSubdivisionHomotopy_hom_apply_mem_range` give the two image preservation hypotheses
of `quasiIso_of_iterate_mem`. The small simplices of an indexed family, or of two subsets, form
such a subcomplex by `simplicesIn_range_le_smallSimplicesCover` and
`simplicesIn_range_le_smallSimplices`. `TDA.Topology.SingularSubdivisionExamples`
(imported by `TDA.Topology.Examples`) shows, over any ring, that a singular segment subdivides to
its two half-segments from the midpoint with signs `+` towards `v₁` and `-` towards `v₀`
(`singularSubdivision_segment`, `halfSegment_apply_zero`, `halfSegment_apply_one`), that the
boundary is preserved (`singularSubdivision_segment_d`), and one naturality instance
(`singularSubdivision_segment_naturality`).

### Small chains of a cover and the Mayer–Vietoris sequence

`smallSimplicesCover U` is the subcomplex of singular simplices whose images lie in a single
member of a family `U : ι → Set X` (`mem_smallSimplicesCover_iff`). Refinement gives
`smallSimplicesCover_mono`, and `smallSimplices_eq_smallSimplicesCover` identifies
`smallSimplices s t` with the instance indexed by `Bool`. The chain complex
`smallChainsCover U R` maps into singular chains by `smallChainsCoverι U R`, which is
monic for abelian coefficients with coproducts (`mono_smallChainsCoverι`).
Given `f : X ⟶ Y` and `φ : ι → κ` with `f '' U i ⊆ V (φ i)` for each `i`,
`range_le_smallSimplicesCover` restricts the map of simplicial sets to the small simplices.
`smallChainsCoverMap R f φ h` is the induced chain map, and `smallChainsCoverMap_comp_ι`
and `smallChainsCoverMap_comp_ι_assoc` express commutation with the singular-chain inclusions.

For any family `U : ι → Set X` with `⋃ i, interior (U i) = Set.univ`,
`quasiIso_smallChainsCoverι U M h` makes the small-chain inclusion a quasi-isomorphism. Here
`X : TopCat.{u}` and `M : ModuleCat.{u} k` for a ring `k : Type u`. The proof applies
`quasiIso_of_iterate_mem` to `singularSubdivision` and `singularSubdivisionHomotopy`.
The eventual smallness of each chain follows in three steps.

- `exists_isIteratedSubdivisionSimplex_subset`: for an open cover of `modelSimplex n` there is an
  `N` such that for every `N' ≥ N` each simplex of the `N'`-fold subdivision of `idSimplex n`
  lies in one member. Distances are taken on weight vectors in `Fin (n + 1) → ℝ`, with Mathlib's
  `lebesgue_number_lemma_of_metric` on the compact simplex and the bound
  `IsIteratedSubdivisionSimplex.diam_range_realize_le`.
- `exists_iterate_singularSubdivision_ιChainComplex_mem_range_cover` gives a bound `N`
  for each singular `n`-simplex `σ`. Every iterate `sd^{N'}` with `N' ≥ N` takes the
  generator `r · σ` into the range of `(smallChainsCoverι U M).f n`, with the same bound
  `N` for every coefficient `r`.
- `exists_eventually_iterate_singularSubdivision_mem_range_smallChainsCoverι` gives, for
  each singular `n`-chain, a depth `N` such that its `N'`-fold subdivision lies in the
  range of `(smallChainsCoverι U M).f n` at every `N' ≥ N`. The proof uses
  `iSup_range_ιChainComplex` and takes maxima of the bounds when adding chains.
  `exists_iterate_singularSubdivision_mem_range_smallChainsCoverι` gives membership
  at a single depth.

For two subsets with `interior s ∪ interior t = Set.univ`,
`exists_iterate_singularSubdivision_ιChainComplex_mem_range` gives each singular simplex
a cutoff `N` independent of its coefficient: for every `N' ≥ N` and every `r : M`, the
`N'`-fold subdivision of the generator `r · σ` lies in the degreewise range of the
two-set inclusion `smallChainsι s t M`.
`exists_eventually_iterate_singularSubdivision_mem_range_smallChainsι` gives, for each
singular `n`-chain, a cutoff `N` such that the `N'`-fold subdivision lies in the range of
`(smallChainsι s t M).f n` for all `N' ≥ N`.
`exists_iterate_singularSubdivision_mem_range_smallChainsι` gives membership at a single depth.
`quasiIso_smallChainsι s t M h` gives the quasi-isomorphism for the pair.
With `shortExact_smallChains` this gives the Mayer–Vietoris long exact sequence on
`singularHomologyFunctor`: the connecting map `mayerVietorisδ s t M h n : H_{n+1}(X) ⟶ H_n(s ∩ t)`
(the inverse of the homology isomorphism of `smallChainsι`, then `bicartδ`, whose sign is
`bicartδ_eq`), `mayerVietorisInterMap s t M n : H_n(s ∩ t) ⟶ H_n(s) ⊞ H_n(t)` (the inclusions,
with the sign `(inc, -inc)`), and `mayerVietorisSumMap s t M n : H_n(s) ⊞ H_n(t) ⟶ H_n(X)` (the
sum of the inclusions). The composites vanish (`mayerVietorisδ_comp_mayerVietorisInterMap`,
`mayerVietorisInterMap_comp_mayerVietorisSumMap`, `mayerVietorisSumMap_comp_mayerVietorisδ`), and
the sequence is exact at `H_n(s ∩ t)` (`mayerVietoris_exact_inter`), at `H_n(s) ⊞ H_n(t)`
(`mayerVietoris_exact_sum`) and at `H_{n+1}(X)` (`mayerVietoris_exact_space`). It ends with the
epimorphism `H_0(s) ⊞ H_0(t) ⟶ H_0(X)` (`epi_mayerVietorisSumMap_zero`): the sum map of small
chains is an epimorphism in degree `0`, where no differential leaves.
`TDA.Topology.SmallChainsQuasiIsoExamples` (imported by `TDA.Topology.Examples`) gives the
cover of `ℝ` by the bounded open intervals `integerInterval n = (n − 1, n + 1)`,
with coverage `iUnion_interior_integerInterval` and quasi-isomorphism
`quasiIso_smallChainsCoverι_integerInterval`. It also specializes the general theorem to
the two open rays of `ℝ`
(`quasiIso_smallChainsι_rays`), with the exact Mayer–Vietoris sequence of the rays
(`mayerVietoris_exact_rays`); that the segment from `2` to `-1`, which is not small, has small
iterated subdivisions from some step on (`segmentSimplex_not_small_and_eventually_small`); and a
Lebesgue step for the cover of the model `1`-simplex by the open parts where the weight of
vertex `0` is below `2/3` and above `1/3` (`exists_isIteratedSubdivisionSimplex_one_subset`).

### The Mayer–Vietoris connecting map: sign and naturality

`TDA.Topology.MayerVietorisSequence` (#1190, imported by `TDA.Topology`, namespace `TDA.Topology`)
describes the connecting map `mayerVietorisδ s t M h n` of `TDA.Topology.SmallChainsQuasiIso` and
proves that the Mayer–Vietoris sequence is natural. Coefficients are a module `M : ModuleCat.{u} k`
over a ring `k : Type u`, and `h : interior s ∪ interior t = Set.univ`.

- Singular homology as homology of chains: `singularHomologyIso R X n` identifies
  `((singularHomologyFunctor C n).obj R).obj X` with the homology of the singular chain complex
  (the identity), and `singularHomologyFunctor_obj_map` writes the induced map as `homologyMap` of
  the induced chain map, by `rfl`. Rewriting across these two forms inside a composite can fail at
  instance transparency; the proofs here first restate the goal through the isomorphisms below.
- Characterisation: `mayerVietorisδ_eq_bicartδ` (by `rfl`) writes `mayerVietorisδ` as the inverse
  of `smallChainsHomologyIso s t M h (n + 1)` (the isomorphism induced on homology by
  `smallChainsι`, an isomorphism by `isIso_homologyMap_smallChainsι`), then `bicartδ`, then
  `homologySubsetIso M (s ∩ t) n` (homology of `simplicesIn (s ∩ t)` as singular homology of
  `s ∩ t`). `homologyMap_smallChainsι_comp_mayerVietorisδ` is the same statement precomposed with
  `homologyMap (smallChainsι s t M)`. The chain-level identifications
  `singularChainsSubsetIso_inv_comp_map_inclusion` and
  `singularChainsSubsetIso_hom_comp_homOfLE_comp_smallChainsι` are public.
- The sign, `mayerVietorisδ_liftCycles`: for an `(n + 1)`-cycle `z = a + b` of `X`, with `a` a
  singular chain of `s` and `b` of `t` (generalized elements `W ⟶ _`), and `x` an `n`-chain of
  `s ∩ t` whose image in `s` is `∂a`, the connecting map sends the class of `z` to the class of
  `x`. Exchanging the pieces negates it: `mayerVietorisδ_flip` states that the connecting map of
  `(t, s)` is minus that of `(s, t)` followed by the map induced by `s ∩ t ⊆ t ∩ s`.
- Naturality: for `f : X ⟶ Y` with `Set.MapsTo f s s'` and `Set.MapsTo f t t'`,
  `subsetRestrict f hs : TopCat.of s ⟶ TopCat.of s'` is the restriction
  (`subsetRestrict_apply_val`, `subsetRestrict_comp_subsetIncl`, `inclusion_comp_subsetRestrict`).
  When both pairs have interiors covering their space, `mayerVietorisδ_naturality` states
  `mayerVietorisδ s t ≫ H_n(f|) = H_{n+1}(f) ≫ mayerVietorisδ s' t'`, and
  `mayerVietorisInterMap_naturality` and `mayerVietorisSumMap_naturality` state the naturality of
  the other two maps (these two need no cover hypothesis). The instances `mono_ofHom_inclusion`
  and `mono_singularChainComplexFunctor_map` make inclusions of subsets monomorphisms of singular
  chains.

`TDA.Topology.MayerVietorisSequenceExamples` (imported by `TDA.Topology.Examples`) uses the two
open rays of `ℝ`. With the generators `pathChain` and `pointChain` of the chains of a path and of
a point (`pathChain_d`, `pathChain_map`, `pathChain_map_d`, `pointChain_map`), the path
`lowerPath` from `1/4` to `3/4` in `(-∞, 1)` and the path `upperPath` back through `2`
(`upperPath_half`) in `(0, ∞)` give chains `lowerChain` and `upperChain` whose sum is a cycle of the
line (`loop_isCycle`); the boundary of `lowerChain` is the image of
`interChain = [threeQuarterPoint] - [quarterPoint]` (`loop_boundary`), and `mayerVietorisδ_loop`
is the sign lemma on this loop. `halfMap : x ↦ x / 2` is not the identity (`halfMap_ne_id`) and
maps each ray into itself (`halfMap_mapsTo_lowerRay`, `halfMap_mapsTo_upperRay`), and
`mayerVietoris_naturality_halfMap` is naturality of the three maps for it.

### Singular homology of contractible spaces and Mayer–Vietoris dimension counts

`TDA.Topology.SingularHomologyBasic` (imported by `TDA.Topology`, namespace `TDA.Topology`) states
basic computations for `((singularHomologyFunctor C n).obj R).obj Y`, with `C` a preadditive
category with homology and coproducts indexed in the universe of the spaces and `R : C`:

- a homotopy equivalence `e : ContinuousMap.HomotopyEquiv X Y` of spaces `X Y : Type w` induces
  an isomorphism in every degree (`isIso_singularHomologyFunctor_map_of_homotopyEquiv`, packaged
  as `singularHomologyIsoOfHomotopyEquiv R n e` with `singularHomologyIsoOfHomotopyEquiv_hom`);
  for a module `M : ModuleCat.{u} k` over a ring `k : Type u` and `X Y : Type u`, the homology
  modules have equal `Module.finrank` (`finrank_singularHomology_eq_of_homotopyEquiv`);
- a contractible `Y : TopCat.{w}` has zero homology in every degree `n ≠ 0`
  (`isZero_singularHomology_of_contractibleSpace`). For a division ring `k : Type u` and a
  path-connected `Y : TopCat.{u}`, `H_0(Y; k)` has `Module.finrank` `1`
  (`finrank_singularHomology_zero_of_pathConnectedSpace`). Contractible spaces specialize this
  degree-zero formula (`finrank_singularHomology_zero_of_contractibleSpace`) and have
  finite-dimensional `H_n(Y; k)` in every degree
  (`finiteDimensional_singularHomology_of_contractibleSpace`);
- a space `Y : TopCat.{w}` with `IsEmpty Y` has zero homology in every degree
  (`isZero_singularHomology_of_isEmpty`).

`TDA.Topology.MayerVietorisEuler` (imported by `TDA.Topology`, namespace `TDA.Topology`) derives
dimension statements from the Mayer–Vietoris sequence of `TDA.Topology.SmallChainsQuasiIso`, for
`X : TopCat.{u}`, subsets `s t : Set X` with `h : interior s ∪ interior t = Set.univ`, and a
module `M : ModuleCat.{u} k`. `Hₙ(Y)` is `((singularHomologyFunctor (ModuleCat.{u} k) n).obj
M).obj Y` for `Y = TopCat.of s`, `TopCat.of t`, `TopCat.of ↥(s ∩ t)` or `X`, the objects of the
exactness theorems.

- Vanishing, over a ring `k`: `isZero_singularHomology_zero_of_mayerVietoris` (`H_0(s) = 0` and
  `H_0(t) = 0` give `H_0(X) = 0`), `isZero_singularHomology_succ_of_mayerVietoris`
  (`H_{n+1}(s) = 0`, `H_{n+1}(t) = 0` and `H_n(s ∩ t) = 0` give `H_{n+1}(X) = 0`), and
  `isZero_singularHomology_of_mayerVietoris` (if `Hₙ(s)` and `Hₙ(t)` vanish for `n > N` and
  `Hₙ(s ∩ t)` vanishes for `n ≥ N`, then `Hₙ(X)` vanishes for `n > N`).
- Finiteness, over a division ring `k`: `finiteDimensional_singularHomology_zero_of_mayerVietoris`
  (from `H_0(s)` and `H_0(t)`), `finiteDimensional_singularHomology_succ_of_mayerVietoris` (from
  `H_{n+1}(s)`, `H_{n+1}(t)` and `H_n(s ∩ t)`), and
  `finiteDimensional_singularHomology_of_mayerVietoris` (all degrees at once).
- Euler characteristic, over a division ring `k`: Euler characteristics are alternating sums
  `∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (Module.finrank k (Hₙ(Y)) : ℤ)` over the degrees
  `0, …, N`, the form of `TDA.Simplicial.finsum_faces_eq_sum_finrank_simplicialHomology`.
  `sum_finrank_singularHomology_of_mayerVietoris s t M h N` states that if `Hₙ(s)`, `Hₙ(t)` and
  `Hₙ(s ∩ t)` are finite-dimensional for every `n` and `Hₙ(s)`, `Hₙ(t)` vanish for every
  `n > N`, then the sum for `X` over `0, …, N + 1` equals the sum for `s` plus the sum for `t`
  minus the sum for `s ∩ t`, each over `0, …, N`. The proof uses rank–nullity at every term of
  the sequence and the surjectivity `epi_mayerVietorisSumMap_zero`.
  `sum_range_finrank_singularHomology_eq_of_le` (over a nontrivial ring `k`) shows that the sum
  for a space does not change when the bound `N` is enlarged to `N' ≥ N` and the homology vanishes
  in every degree `n > N`; `sum_range_finrank_singularHomology_of_contractibleSpace` states that
  the sum with coefficients in `k` is `1` for a contractible space and every `N`.

`TDA.Topology.MayerVietorisEulerExamples` (imported by `TDA.Topology.Examples`) covers the line by
the two open rays of `TDA.Topology.SingularMayerVietorisExamples`, which with their intersection
`(0, 1)` are convex and hence contractible, and computes with
`sum_finrank_singularHomology_of_mayerVietoris` that for every field `k` and every `N` the sum for
the line over `0, …, N + 1` is `1 + 1 - 1 = 1` (`sum_finrank_singularHomology_line`). The discrete
space `Bool` is covered by its open singletons, contractible with empty intersection
(`isZero_singularHomology_of_isEmpty`), and the sum for `Bool` is `1 + 1 - 0 = 2`
(`sum_finrank_singularHomology_bool`).

`TDA.Topology.RealizationEulerPoincare` (imported by `TDA.Topology`, namespace `TDA.Topology`)
states the singular Euler–Poincaré formula for `Realization K`, for a finite type
`V : Type u` (`[Finite V]`) and `K : PreAbstractSimplicialComplex V`. Write `Hₙ(K; M)` for
`((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj (TopCat.of (Realization K))`; the
coefficient ring `k : Type u` lies in the universe of `V`. Let `N : ℕ` with
`hN : ∀ s ∈ K.faces, s.card ≤ N + 1`. The complex with no faces is included.

- `isZero_singularHomology_realization M K N hN n hn`, over a ring `k` and for every
  `M : ModuleCat.{u} k`: `Hₙ(K; M)` is zero for every `n` with `N < n`.
- `finiteDimensional_singularHomology_realization k K n`, over a division ring `k`:
  `Hₙ(K; ModuleCat.of k k)` is finite-dimensional over `k` for every `n`.
- `sum_finrank_singularHomology_realization k K N hN`, over a division ring `k`: in `ℤ`,
  `∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (Module.finrank k (Hₙ(K; ModuleCat.of k k)) : ℤ)`
  equals the alternating face count `∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card - 1)`.
- `sum_finrank_singularHomology_realization_eq_sum_finrank_simplicialHomologyOrderFree k K N hN`,
  over a field `k`: the alternating sum above equals
  `∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (Module.finrank k
  (TDA.Simplicial.simplicialHomologyOrderFree K k n) : ℤ)`. Only the two alternating sums are
  compared.

The proofs induct on a finite set of labels containing every face, using the cover of
`TDA.Topology.VertexCover` at a vertex `v` with `{v} ∈ K`, the Mayer–Vietoris statements of
`TDA.Topology.MayerVietorisEuler` and `TDA.Simplicial.finsum_faces_eq_deletion_add_one_sub_link`.
`TDA.Topology.RealizationEulerPoincareExamples` (imported by `TDA.Topology.Examples`) obtains
from `sum_finrank_singularHomology_realization`, for every division ring `k : Type`, the
alternating sum `0` over the degrees `0, 1` for the boundary of the triangle on `Fin 3`
(`sum_finrank_singularHomology_triangleBoundary`) and `1` over the degrees `0, 1, 2` for the
filled triangle `⊤ : PreAbstractSimplicialComplex (Fin 3)`
(`sum_finrank_singularHomology_filledTriangle`). The same identity gives the alternating sum
`1` over degrees `0, 1` for the filled edge `⊤ : PreAbstractSimplicialComplex (Fin 2)`.

### Dual cochains and homology evaluation

`TDA.Topology.DualCochains` constructs the contravariant `dualCochainFunctor` on
natural-number-indexed chain complexes over a commutative ring. The degree-`n` cochains are
`Module.Dual k (C.X n)`. The differential and the map on cochains act by precomposition
(`dualCochain_d_apply`, `dualCochainMap_f_apply`). The differential is the unsigned
transpose of the chain differential. Chain homotopies and homotopy equivalences transpose
via `dualCochainHomotopy` and `dualCochainHomotopyEquiv`.

The natural transformation `evaluationNatTrans` pairs cohomology and homology.
`evaluation_apply` gives `evaluation [λ] [z] = λ z` on cocycle and cycle representatives.
Over a field, `evaluationNatIso` identifies the dual cochain cohomology with the dual of
homology in every degree, and `quasiIso_dualCochainMap` transposes quasi-isomorphisms.

The reversed sequence `dualSequence S` of a short exact sequence `S` over a field is short
exact (`dualSequence_shortExact`). With Mathlib's `ShortExact.δ` on both sides,
`evaluation_connecting_apply` gives `⟨δcoh ξ, z⟩ = ⟨ξ, δchain z⟩`.
The commuting square `evaluation_comp_connecting` works over any commutative ring given
short exactness of both sequences. For reflexive homology, including finite-dimensional homology,
`homologyDualCohomologyEquiv` identifies homology with the dual of the cohomology of the dual
complex, and `homologyDualCohomologyEquiv_naturality` gives its covariant commuting square.

`TDA.Topology.DualCochainsExamples` evaluates the cochain connecting image of the identity
functional on the class of `1` in the degree-one quotient of `ℚ ⟶ ℚ` with identity
differential. The value is `1`.

### Augmented singular cochain sheaves

In `TDA.Sheaf.SingularCochains`, `presheafComplex k X` assigns the linear dual of
singular chains to each open subspace. Over any commutative ring, `restrict_apply` and
`differential_apply` compute restriction and coboundary by precomposition with the
inclusion and the boundary on chains. The augmentation sends a scalar to the
zero-cochain taking that value on every singular vertex (`augmentation_apply_vertex`).

`sheafComplex` sheafifies the terms. The sheafification units assemble into the cochain map
`toSheafComplex` and induce the stalk identifications `stalkIso`. The constant sheaf maps
into degree zero by `sheafAugmentation`. Over a field, `acyclic_augmentedStalk` and
`acyclic_augmentedSheaf` give exactness on stalks and on sheaves whenever the contractible
opens form a basis. In resolution form, `quasiIso_augmentedMap` identifies the constant
sheaf concentrated in degree zero with the complex of singular cochain sheaves.

`Realization.isBasis_contractibleOpens` establishes the basis condition for finite labels.
`Realization.isBasis_contractibleOpens_of_isOpen` gives the basis on open subspaces, including
open interval preimages of continuous heights. The fixtures use rational coefficients on
a point, a segment, and the preimage of `(0, 1)` under its affine height.

### Derived sections from singular cochains

For a commutative ring, ordinary cochains extend by zero on the simplex basis
(`surjective_restrict`). On a paracompact R₁ open, `surjective_toSheafComplex_app` lifts
every section to a cochain. The germ of its image is given by `stalkIso_hom_germ`, and
`toSheafComplex_app_eq_zero_iff` identifies the kernel with the locally zero cochains.
On an R₁ space with paracompact opens, `isFlasque_sheafComplex` gives flasqueness in every degree.

Over a field, `sectionsMap` compares ordinary cochains to sections as complexes on opens
(`sectionsMap_f`). The kernel is the union over open covers of the kernels of
`smallCochainRestriction` (`sectionsMap_eq_zero_iff_exists_cover`).
The vanishing test `smallCochainRestriction_eq_zero_iff` uses ordinary restriction to
each member. The kernel complex is acyclic on any open (`acyclic_kernel_sectionsMap`).
The comparison is a quasi-isomorphism on a paracompact R₁ open (`quasiIso_sectionsMap`).
The induced isomorphism on cohomology is `sectionsCohomologyIso` (`sectionsCohomologyIso_hom`).

If the contractible opens form a basis, `resolutionIso` identifies the constant sheaf
in degree zero with the localization of the bounded below complex `resolutionPlus`.
With R₁ separation and paracompact opens, `flasqueSectionsIso` computes derived sections
on the resolution. Its map and its restriction square are `flasqueSectionsIso_hom` and
`flasqueSectionsIso_restrict`. The resulting identifications `derivedSectionsCochainIso`
and `derivedSectionsDualIso` give singular cohomology and the dual of singular homology.
The maps on nested opens are cochain pullback and the transpose of inclusion on homology
(`derivedSectionsCochainIso_restrict`, `derivedSectionsDualIso_restrict`).
For `X = TopCat.of (Realization K)` with finite vertex labels, `Realization.metrizableSpace`
supplies the pseudometrizability used to prove paracompactness on opens. In the following
setup, open `CategoryTheory`, `TopologicalSpace` and `TDA.Topology` and install
`attribute [local instance] HasDerivedCategory.standard` in the section.

```lean
let hp := fun U : Opens X =>
  paracompactSpace_subtype_of_pseudoMetrizable (Y := Realization K) (U : Set X)
let hB := Realization.isBasis_contractibleOpens K
```

For the degree-zero pairing, let `C` be the rational singular chain complex of `U : Opens X`
and let `D := dualCochain C`, using `TDA.Topology.DualCochains`. For a chain `z : C.X 0`
and cochain `c : D.X 0`, assume the differential equations `hz : C.d 0 0 z = 0` and
`hc : D.d 0 1 c = 0`.

```lean
let zCycle := C.cyclesMk z 0 (by simp) hz
let cCycle := D.cyclesMk c 1 (by simp) hc
have hzRep : C.iCycles 0 zCycle = z := C.i_cyclesMk _ _ _ _
have hcRep : D.iCycles 0 cCycle = c := D.i_cyclesMk _ _ _ _
```

Apply `derivedSectionsDualIso_apply ℚ hp hB U 0 cCycle zCycle` and use these equations
to evaluate the derived cohomology class represented by `cCycle` on the homology class
of `zCycle` as `c z`.

For a finite realization with height map `f`, `derivedSectionsPushforwardIso` identifies
derived sections of the derived direct image on an open with derived sections on its
preimage. Over a field, `heightSectionsDualIso` identifies degree-`n` cohomology of those
sections for the constant-coefficient derived direct image with the dual of degree-`n`
singular homology of the preimage with the same coefficients, for `n : ℕ`.
`heightIntervalDualIso` gives the same identification on an open interval using the interval
singular homology functor. Their
restriction formulas are `heightSectionsDualIso_restrict` and `heightIntervalDualIso_restrict`.
The fixtures give vanishing in positive degrees on a point and restrict from `(0, 1)` to
`(1/4, 3/4)` on the segment with endpoint heights zero and one.

Each restriction square can be postcomposed using `flasqueSectionsIso_restrict_assoc`,
`derivedSectionsCochainIso_restrict_assoc`, `derivedSectionsDualIso_restrict_assoc`,
`heightSectionsDualIso_restrict_assoc`, or `heightIntervalDualIso_restrict_assoc`.

### Finite-tree realizations and quotient comparison

For a leaf `ℓ` of `G : SimpleGraph V` with neighbour `m`, `leafHomotopyEquiv` is a homotopy
equivalence from `Realization G` to the realization of `G.induce {ℓ}ᶜ`, with forward map
`leafCollapse` and inverse `deleteVertexInclusion`; collapsing after including is the identity
(`leafCollapse_comp_deleteVertexInclusion`), and the leaf step assumes no finiteness. For
`[Finite V]`, `contractibleSpace_realization_of_isTree` and
`simplyConnectedSpace_realization_of_isTree` prove that the realization of a tree is
contractible and simply connected, and with `isTree_of_simplyConnectedSpace` they give
`isTree_iff_simplyConnectedSpace_realization` and `isTree_iff_contractibleSpace_realization`.
On an empty vertex type both sides are false. Trees on infinite vertex types and fundamental
groups of realizations with cycles are not treated, and no Reeb-quotient, cosheaf or Mapper
result uses these criteria. See
[contractible realizations of finite trees](math/reeb-graph-tree-contraction.md).

The general quotient comparison is surjective at every open but not injective in general: for
the first coordinate of the topologist's sine curve,
`Examples.TopologistsSineCurve.componentComparison_not_injective` and
`intervalComponentComparison_not_injective` prove non-injectivity at `⊤` and at the interval
`ℝ`. They do not show that the two cosheaves are not isomorphic, that the Reeb quotient is
homeomorphic to `[0, 1]`, or failure at smaller intervals. See
[the topologist's sine curve](math/reeb-quotient-comparison.md#the-topologists-sine-curve).

### Normalized subdivision-Rips and measure stability

The normalized subdivision-Rips modules construct open-radius finite flag
bifiltrations and their actual simplicial homology, including restricted-index
stability for a bounded perturbation of one labelled distance matrix. Finite
sup-norm Čech/Rips flag homology diagrams agree naturally. Common-ambient
finite-uniform GP has exact finite sup-norm witness reduction, the arbitrary
outlier-mass bound, and a concrete multicover interleaving.
For a witness `w : SupNormWitness X Y δ`,
`SupNormWitness.interleaving_left_of_borelSpace` and
`SupNormWitness.interleaving_right_of_borelSpace` identify the restrictions along
`copy δ false` and `copy δ true` with the topological diagrams of the uniform measures
along `w.left` and `w.right`, respectively. The targets use the caller's
`[MeasurableSpace ((X ⊕ Y) → ℝ)]` and `[BorelSpace ((X ⊕ Y) → ℝ)]`.
The large-face cover has the exact multicover union and contractible intersections in normed
ambients. Its flag inclusion is a natural isomorphism on actual simplicial homology
(`cechHomologyToLargeFaceNerveIso`, from `cechHomologyToLargeFaceNerve_isIso`), over every
ring and in every degree; barycentric subdivision invariance supplies the inverse. A GP witness
interleaves the two large-face nerve homology diagrams by near-label vertex maps, and these
isomorphisms transport that interleaving to the subdivision-Rips modules.
`subdivisionRipsHomologyInterleavingDistance_le_gromovProkhorovEDist` bounds their restricted
homology interleaving distance by the finite-uniform GP distance, for finite nonempty metric
inputs in one universe; `subdivisionRipsHomologyInterleaving_of_isometric_embedding` gives the
outlier consumer. The distance is the infimum over the public predicate
`SubdivisionRipsHomologyInterleavingExistsAt`, and
`subdivisionRipsHomologyInterleavingDistance_le_of_interleaving` bounds it by the scale of any
supplied restricted-index interleaving. No comparison with the homology of the multicover space, homotopy
interleaving or bound for non-uniform measures is stated. See
[normalized subdivision-Rips and measure stability](math/subdivision-rips.md).

### Q-tame persistence rectangle measures

`TDA.Persistence.PersistenceMeasure` constructs the image-and-kernel quotient
`PersistenceMeasureSpace` and its dimension `persistenceMeasureValue` for
real modules over a field. A finite crossing image suffices for the
four-rank formula, birth and death splitting, and the crossing-rank bound;
`PModule.QTame.persistenceMeasureSpace_finiteDimensional` supplies this
finiteness on every rectangle separated from the diagonal.
`TDA.Persistence.PersistenceMeasureEssential` constructs essential-boundary
strip counts as the eventual dimensions of image quotients and proves
birth-coordinate additivity. It includes no assumed interval decomposition.
The decorated multiplicity representation is constructed below; for q-tame modules over a
field, `qTame_bottleneck_le_of_realInterleaving` bounds the bottleneck distance of the extracted
diagrams by the parameter of any actual interleaving. See
[persistence rectangle measures](math/persistence-rectangle-measure.md).

For a field `k : Type u` and modules `M N : PModule.{u,0,w} k ℝ`,
`LocallyFiniteDecoratedDiagram.qTame_bottleneck_le_realInterleavingDistance` bounds the
bottleneck distance of their finite-birth diagrams by the extended real interleaving
distance, assuming only that both modules are q-tame. The field and carrier universes
`u` and `w` are independent; finite distance and an attained minimizer are not required.
`LocallyFiniteDecoratedDiagram.ofQModule_eq_of_iso` identifies the extracted diagrams
under a natural module isomorphism, including essential `infinityCut` deaths. The bottleneck bound
does not reverse for arbitrary q-tame modules: in `TDA.Persistence.WholeLineObstructionExamples`,
`canonical_zero_but_module_distance_top` states that, over a field, the constant scalar module
on `ℝ` and the zero module have the same diagram `LocallyFiniteDecoratedDiagram.ofQModule`,
hence bottleneck distance `0`, while their real interleaving distance is `⊤`; see
[a whole-line module](math/real-interval-decomposition.md#a-whole-line-module-and-the-finite-birth-diagram).
The finite diagram base point `Diagram.empty` is defined alongside the general diagram API in
`TDA.Persistence.Diagram`.

For `M N : PModule.{u,0,u} k ℝ` over a field `k`, with pointwise finite-dimensional fibres
and `IsLeftBounded`, let `D := canonicalLeftBoundedPfdDiagram M` and
`E := canonicalLeftBoundedPfdDiagram N`. Every
`μ : OccurrenceMatching D.finiteOccurrences E.finiteOccurrences D.essentialOccurrences
E.essentialOccurrences` with the strict bound
`LocallyFiniteDecoratedDiagram.matchingCost μ < (ε : ℝ≥0∞)`
for finite `ε : ℝ≥0` gives an
actual `RealInterleaving ε M N` through `realInterleaving_of_occurrenceMatching`.
`FiniteScalarOccurrences` and `EssentialScalarOccurrences` describe
the positive-width scalar indices with finite and infinite death cuts.
`finiteOccurrenceScalarEquiv` and `essentialOccurrenceScalarEquiv`, together with
`finiteOccurrenceScalarEquiv_preserves_cuts` and
`essentialOccurrenceScalarEquiv_preserves_cuts`, retain the exact decorated cut pairs.
`support_subset_Icc_cutEndpoint_of_mem_cutCell`,
`Ioo_cutEndpoint_subset_support_of_mem_cutCell`,
`support_subset_Ici_cutEndpoint_of_mem_cutCell` and
`Ioi_cutEndpoint_subset_support_of_mem_cutCell` bound supports for each finite decoration and
the infinite death cut. `matchingDatum_of_occurrenceMatching` transfers the strict cost bound
to all scalar indices, including zero-width singleton summands.
`realInterleavingDistance_le_bottleneck_of_leftBounded_pfd` bounds the interleaving distance
by the bottleneck distance of the canonical diagrams, including when the infimum is not
attained or the matching type is empty. The source and target cost terms of one matching are
bounded by its cost (`LocallyFiniteDecoratedDiagram.finiteSourceCost_le_matchingCost`,
`LocallyFiniteDecoratedDiagram.finiteTargetCost_le_matchingCost`). The pointwise cost
projections are `LocallyFiniteDecoratedDiagram.finitePairCost_le_matchingCost`,
`LocallyFiniteDecoratedDiagram.unmatchedSourceDiagonal_le_matchingCost` and
`LocallyFiniteDecoratedDiagram.unmatchedTargetDiagonal_le_matchingCost` and
`LocallyFiniteDecoratedDiagram.essentialPairCost_le_matchingCost`.
`LeftBoundedPfdInterleavingExamples.zero_bottleneck_bound` applies the capstone to zero
modules.

For q-tame left-bounded modules `M N : PModule.{u,0,u} k ℝ` over a field `k`,
`realInterleavingDistance_eq_bottleneck_of_leftBounded_qTame` identifies the extended real
interleaving distance with the bottleneck distance of their existing finite-birth decorated
diagrams `LocallyFiniteDecoratedDiagram.ofQModule hM` and
`LocallyFiniteDecoratedDiagram.ofQModule hN`. The reverse inequality uses smoothing by
positive centered images, the left-bounded pfd theorem, forward stability and both triangle
inequalities, then lets the smoothing radius tend to zero in `ℝ≥0∞`. Its hypotheses require
no finite distance, pfd input, finite summand count, attainment, constructibility or common
cutoff. `TDA.Persistence.QTameExamples.nonPfdEssentialModule` is the algebraic sum over `ℚ`
of infinitely many singleton summands and a finite-birth essential interval. Its q-tame
certificate is `nonPfdEssentialModule_qTame`; `nonPfdEssentialModule_isLeftBounded` proves
left boundedness for nonnegative births. For positive births,
`nonPfdEssentialModule_not_finiteDimensional_at_zero` proves it is not pfd at zero, and
`nonPfdEssentialModule_multiplicity` extracts one essential token at the actual birth and zero
at other cut pairs from its persistence measure. `shiftedEssentialBirth_distance` proves both
distances are one for births two and three.
`TDA.Persistence.QTameInfExamples.unequalEssentialCounts_realInterleavingDistance_top`
proves infinite interleaving distance for the one-versus-two essential-count fixture.
`TDA.Persistence.QTameZeroExamples.endpointDecoration_qTame_isometry` gives zero distance for
`[0,1]` and `(0,1]`, while `endpointDecoration_no_zero_interleaving` proves there is no
zero-interleaving. `TDA.Persistence.LeftBoundedQTameIsometryPublicImportExamples` applies the
theorem from a client that imports only `TDA.Persistence`. The whole-line regression
`WholeLineObstructionExamples.canonical_zero_but_module_distance_top` is why the theorem
requires left-boundedness.

`TDA.Persistence.PersistenceMeasureBox` derives a rectangle box inequality
from a real interleaving. Its local theorem needs only a finite-dimensional
crossing image in the expanded rectangle; q-tameness supplies this when that
rectangle stays strictly above the diagonal. The public crossing factorization
and a displaced-interval fixture check the comparison on actual modules. See
[interleavings and rectangle measures](math/persistence-measure-box.md).

`TDA.Persistence.PersistenceMeasureEssentialBox` compares finite-target tail
quotients along an actual interleaving. A finite expanded crossing image is
sufficient locally. The inequality of defined essential minima needs only
target q-tameness; its interpretation as a genuine essential birth-strip box
inequality requires q-tameness of both modules. See
[interleavings and essential birth strips](math/persistence-measure-essential-box.md).

`TDA.Persistence.PersistenceMeasureMatching` derives a finite local occurrence
matching from two-sided positive-square count inequalities. Source lifetimes
must exceed 4ε and distinct source values must be separated by more than 2ε.
Its Hall argument retains multiplicities and bounds unmatched target costs.
See [local matching from finite box counts](math/persistence-measure-matching.md)
for the precise hypotheses. The global algebraic-stability bridge,
`qTame_bottleneck_le_of_realInterleaving`, is proved by finite window matching and saturation
rather than through this separated local step:
`PersistenceMeasureWindowMatching.exists_finite_window_matching_of_center_counts` is the
finite-window step, which, for `δ ≥ 0` and source point values separated by more than `2δ`,
uses closed-ball count comparisons at the source values to inject every source occurrence
within distance `δ`, and the reverse comparison at each target value whose exit value exceeds
`δ` to cover that target occurrence; repeated values remain separate tokens and target values
need no separation.

`TDA.Persistence.DecoratedMeasureCuts` identifies the existing persistence cuts with
mathlib lower sets, retaining boundary decorations and compact open coordinate cells.
`DecoratedRectangleCells` proves the semiring laws for finite separated rectangles, and
`DecoratedRectangleTopology` proves their compactness, openness and point separation.
`IntegerContentAtoms` constructs minimum-cell multiplicities of natural-valued additive
contents, finite atomic representations on compact cells, and finite local positive
support with exact cell counts. The construction permits infinite global support.
`PersistenceMeasureBoxContent` proves arbitrary finite box-partition additivity from the
actual module quotient split identities; `PersistenceMeasureContent` constructs the
module's actual `AddContent`. `DecoratedRectangleBox` turns decorated rectangle covers into
ordinary half-open box partitions by taking preimages along pairs of minus cuts, and
`IntegerContentTransport` transports additive contents along such preimages and converts a
cellwise nonnegative integer content to a natural-valued one. `PersistenceMeasureDiagram.moduleDiagramMultiplicity`
extracts finite-death decorated point counts, with finite local support and exact rectangle
counts. `DecoratedCutEndpoints` supplies finite numeric endpoints.
`PersistenceMeasureEssentialContent` and `PersistenceMeasureEssentialDiagram`
construct the essential birth-strip content and its multiplicities.
`PersistenceMeasureExtendedDiagram.moduleExtendedDiagramMultiplicity` includes death at
infinity, with exact finite rectangle, essential strip and full tail-rectangle counts and
finite positive support on every separated tail rectangle.
`PersistenceMeasureDiagramCountability` proves countable global support;
`PersistenceMeasureLowerBound` transfers a module zero tail to a birth lower bound.
`TDA.Persistence.LocallyFiniteDiagramBottleneck` packages these extended multiplicities of a
q-tame module as `LocallyFiniteDecoratedDiagram.ofQModule`, with countable support and finite
positive support on every separated and tail rectangle; its `bottleneck` is the extended infimum
of global occurrence-matching costs. For an actual ε-interleaving of q-tame modules over a field,
`RealInterleaving.exists_finite_saturating_matching` covers any prescribed finite sets of
finite-death occurrences longer than `2ε` and of essential occurrences on both sides by injective
edge sets of cost at most ε, and `qTame_bottleneck_le_of_realInterleaving` in
`LocallyFiniteMatchingCompactness` passes to one global matching through a coherent section of
the finite inverse system, bounding the bottleneck distance of the two extracted diagrams by ε.
No interval decomposition is assumed. The extracted diagrams have finite births;
birth-at-minus-infinity strata of unrestricted q-tame modules are not represented. Positive
finite diagrams embed isometrically (`Diagram.toLocallyFinite`, `bottleneck_toLocallyFinite`), and
`TDA.Persistence.ConstructibleQTameCompatibility` identifies the canonical diagram with the
finite barcode for a real module over any field satisfying `FiniteConstructible.IsConstructible`
on a finite critical grid and having finite-dimensional critical fibers. This is the
right-continuous convention: the module is zero before the first critical value, constant
up to isomorphism on cells `[cᵢ,cᵢ₊₁)`, and may have a nonzero final tail. Pointwise
finite-dimensionality follows from `finiteDimensional_of_isConstructible`, and
`FiniteConstructible.qTame_of_isConstructible` derives q-tameness.
`FiniteConstructible.moduleExtendedDiagramMultiplicity_eq_count` says that at every decorated
point the canonical multiplicity counts the occurrences in `moduleDiagram`, including
repeated and essential bars. The decoration map sends a finite bar `(b,d)` to
`(minusCut b,minusCut d)` and an essential bar `(b,∞)` to `(minusCut b,infinityCut)`.
`FiniteConstructible.ofQModule_eq_toLocallyFinite` identifies the resulting diagrams.
`FiniteConstructible.ofQModuleMatchingEquiv` transports finite occurrence matchings to
the canonical diagram with their costs preserved, using
`Diagram.toLocallyFiniteMatchingEquiv` and its cost theorem.
`FiniteConstructible.ofQModule_bottleneck_eq_finite` then gives equality of their locally
finite and finite bottleneck values through `bottleneck_toLocallyFinite`, including different
or empty grids and infinite distances.
The theorem concerns these half-open bars and finite births; arbitrary endpoint decorations
and singleton summands of general pointwise finite-dimensional modules are outside its scope.
`Rips.qTameDiagramMultiplicity_eq_diagramOccurrenceCount` retains the finite-metric-space
specialization. See [integer contents on decorated cells](math/persistence-measure-atoms.md) and
[decorated diagrams of infinite Rips spaces](math/rips-metric-stability.md#decorated-diagrams-of-infinite-rips-spaces).


### Greedy sparse Rips geometry and deletion maps

`TDA.Filtration.SparseRips.GreedyNet` constructs a farthest-first permutation of a
finite metric space from a chosen initial vertex. Its prefixes satisfy covering
and separation bounds; insertion radii decrease. The initial vertex has no finite
insertion radius. `threshold_net` gives a closed covering bound and strict
separation at the same threshold, including threshold zero.

For `0 < η ≤ 1/3`, `deletionTime` assigns each other vertex its insertion radius
divided by `η(1−2η)`. The initial vertex's time is `none`, interpreted as survival
forever. `finiteWeight` implements the three specified weight branches.
`relaxedComplex` uses the dissimilarity `dist x y + w x + w y`, including self-pairs.
Its monotonicity and the diameter-scale Rips sandwich are proved. `sparseFiltration`
is the union of closed active complexes over earlier nonnegative scales and is
an ordinary inclusion filtration, extended by bottom at negative scales.

`deletionMap_domination` proves the weighted distance bound for an explicit
projection onto open active vertices. `closedActiveHomologyIso` identifies the
closed active complex with the relaxed complex at one nonnegative scale, in every
degree and over every ring in the existing ordered-vertex chain model, using the
signed prism homotopy.
`unionDeletionHomologyIso` proves the adjacent two-scale union step under an
explicit absence of intervening deletion times. `deletionGrid` consists of the
terminal scale and actual finite vertex-deletion times at or before it;
`sparseComplex_eq_activeUnion_deletionGrid` proves this finite union presents the
sparse complex. `tailDeletionHomologyIso` retracts the earliest stage from a
finite union when the remaining scales are later and no deletion occurs before
the next one. `isIso_terminal_activeUnion` iterates this retraction over a
complete grid. `isIso_sparse_relaxed` identifies the resulting sparse complex
with the relaxed complex on homology; `sparseRelaxedHomologyIso` is the natural
isomorphism of their real-indexed persistence modules, including degree zero
and negative scales. `sparseRipsLogInterleaving` combines that isomorphism
with the relaxed/Rips inclusions. Reindexing positive radii by `exp` gives an
interleaving with shift `log((1−2η)⁻¹)` in every degree, including degree zero.
`sparseRipsLogDistance_le` bounds the corresponding module interleaving distance.
Each relaxed pair, including a weighted self-pair, has a closed, attained first
entry time (`pairEntry_mem`); `finiteWeight_eq_max_min` writes each finite-deletion weight as
`max 0 (min ((r−(1−2η)t)/2) (ηr))`, so `continuous_relaxedDistance` makes every relaxed pair
threshold closed in the scale. `finiteSparseFiltration` chooses an initial vertex when one exists
and is bottom on empty input. `faceEntry` takes the maximum over a face's pairs.
`mem_sparseCarrier_iff_faceEntry` shows that a nonempty candidate face occurs
precisely when this entry is at most the deletion time of each of its vertices (`≤`, so a
tie at a deletion time is allowed). On that actual carrier,
`sparseFilter_sublevel_eq` identifies the finite filter's closed sublevels with
the sparse filtration. For a coefficient field in the vertex universe, an auxiliary linear
order on the vertices and a degree `n ≥ 1`,
`sparseLogDiagram_bottleneck_le` bounds the bottleneck distance from its
log-scale diagram to the diameter-scale Rips log diagram by
`log((1−2η)⁻¹)`. The diagram bound uses the proved module interleaving and
finite-constructible matching. Degree zero retains the module interleaving;
zero-born classes do not fit the finite positive-log diagram.

The sparse Rips construction takes no order on the vertices; the order of the ordered-homology
bounds above is auxiliary. On a finite metric space with no order,
`sparseRipsLogDistanceOrderFree_le` bounds the real interleaving distance of the order-free
modules `simplicialHomologyPModuleOrderFree` of the exp-reindexed sparse and diameter-scale Rips
filtrations by `log((1−2η)⁻¹)`, over any ring and in every degree, and
`sparseLogDiagramOrderFree_bottleneck_le` bounds the bottleneck distance of the order-free
log-scale diagrams `logDgmOrderFree` of `sparseFilter seed η` and the diameter-scale Rips filter
by the same factor in every degree `n ≥ 1`, for a field `k : Type v` and vertices `V : Type u`
in independent universes.
`TDA.Filtration.SparseRips.OrderFreeExamples` applies both to the three points `triPts` of
`ℝ × ℝ` (`TriPt`, seed `triSeed`, `η = 1/3`): `triPt_sparseRipsLogDistanceOrderFree_le` over
`ZMod 3` and `triPt_sparseLogDiagramOrderFree_bottleneck_le`.
`TDA.Filtration.SparseRips.OrderFreeUniverseExamples` applies the diagram bound to the lifted
points `TriPtOne : Type 1` (seed `triSeedOne`) over `ZMod 2 : Type`
(`triPtOne_sparseLogDiagramOrderFree_bottleneck_le_zmod2`).

The finite images, erasures and pairs of vertices in the statements on the greedy prefixes, the
sparse carrier and the deletion maps take a decidable equality on the vertex type as an instance
argument: `GreedyNet.prefix_succ`, `mem_laterNeighbors`, `mem_orientedEdges`,
`pair_mem_carrier_iff_oriented`, `exists_assigned_vertex`, `deletionMap_image_later`,
`image_mem_later_of_noDeletion` and `image_union_mem_relaxedComplex` take `[DecidableEq V]`.
`TDA.Filtration.SparseRips.DecidableEqClientExamples` (imported by `TDA.Filtration.Examples`)
applies these results directly through `TDA.Filtration` and checks sparse-filter positivity
using just the metric and finite-type instances.

The homology equivalence `sparseRelaxedHomologyIso`, log-scale APIs
`sparseRipsLogInterleaving` and `sparseRipsLogDistance_le`, and diagram bound
`sparseLogDiagram_bottleneck_le` take an explicit `seed : V`, using
`sparseFiltration seed η` or `sparseFilter seed η` as their sparse input.
Use these seeded constructions when applying the results. The seed-free
`finiteSparseFiltration` wrapper chooses its seed classically on nonempty input.

`parameterOfTolerance` converts `0 < τ ≤ 1` to `η = τ/(2(1+τ))`, for which the
multiplicative factor is `1+τ`; at `η=1/3` the factor is `3`. For a finite metric vertex type
and `0 < η ≤ 1 / 3`, `sparseFilter_positiveOnEdges` gives strict positivity of the value of every
face of `sparseCarrier seed η` with at least two vertices. In explicit
`@sparseFilter_positiveOnEdges` calls from v0.5.0, drop the `LinearOrder V` instance argument
immediately before the seed. `TDA.Filtration.SparseRips.Examples` checks both weight
breakpoints, the deletion-time tie between closed and open activity, a weighted self-pair, an
edge entering at its distance, and a deleted singleton retained by the sparse union.
`ClosedBallDoubling.packing_bound`
gives the uniform separated-set bound `Λ^h` from iterated closed-ball covers.
`facesOfDimension_card_le` bounds the number of distinct j-simplices in the full
all-scales carrier by `Fintype.card V · (Λ^h)^j`; `skeletonFaces_card_le` bounds its m-skeleton
by `Fintype.card V · Σ_{j=0}^m (Λ^h)^j`. Here `2/2^h < η(1−2η)`, and the depth can be chosen
from η alone. The constants are independent of cardinality, metric spread and
maximum scale. `LineSamples.uniform_skeleton_bound` uses one doubling bound of
four at every sample size.

On four vertices with the shortest-path metric of a cycle, adjacent distances
are one and opposite distances are two. At scale one,
`H1Examples.sparseFilter_h1_nonzero` constructs a rational `H₁` class from the
four-edge chain: its boundary cancels, and there are no 2-faces to fill it.
`H1Examples.sparse_relaxed_h1_nonzero` shows that the sparse-to-relaxed
inclusion carries this class nontrivially. All four vertices remain active at
this scale. `H1Examples.deleted_pendant_h1_nonzero` extends the metric by a
short pendant point attached near the seed. That point passes its deletion time
before scale one (`pendant_inactive_one`), while the four cycle vertices remain
active. The core inclusion and collapse compose to the identity, so the cycle's
nonzero `H₁` class survives in the sparse complex and maps nontrivially to the
relaxed complex. The sparse complex retains faces from earlier scales through its union;
the deletion claim concerns the closed active complex at scale one.

## Finite affine ratio arrangements

`TDA.Persistence.AffineRatioArrangement` represents affine forms on the plane and a
nondegenerate closed box. `HasOpenCellFormula` assumes a
positive denominator on each weakly compatible closed cell and the absolute-affine over
affine formula only on the corresponding open cell.
`openCell_formula_extends_to_closed_compatible`, `lineWalk_bound`,
`exists_candidate_dominating` and `sSup_on_box_eq_candidate_sup` additionally assume
continuity on the closed box.
`Box.hasSideForms` requires each inward-oriented `Box.sideForm` value to occur in the
indexed family.
`openCell_formula_extends_to_closed_compatible` extends that formula to the whole
compatible closed cell, including box faces. `affineQuotient_monotoneOn`,
`affineQuotient_antitoneOn` and `abs_affineQuotient_le_max_endpoints` give the
one-dimensional quotient bound used by `lineWalk_bound`. `Box.candidatePoints` is the
explicit finite set of box-contained Cramer intersections of pairs whose linear parts
are independent; it is nonempty because the box sides meet at corners.
`exists_candidate_dominating` bounds every value on the closed box by a candidate value,
and `sSup_on_box_eq_candidate_sup` identifies the supremum with the maximum over that
finite set. The construction allows zero, repeated, parallel, concurrent and side forms.
The helper theorems include `AffineForm.eval_interpolate`,
`AffineForm.eval_linePoint`, `Box.contains_interpolate`, `Box.center_mem_openContains`,
`sign_interpolate`, `interpolate_openBox`, `interpolate_openBox_and_sign`,
`closure_formula`, `inwardPush`, `weaklyCompatible_pushSign`, `intersectionPoint_on_both_forms`,
`mem_candidatePoints_iff` and `candidatePoints_nonempty`.
`TDA.Persistence.AffineRatioArrangementExamples` applies these results to a side-only
corner maximum, a diagonal with different formulas on its two sides, concurrent and
degenerate cuts, and a maximum attained on a box side.

## Finite affine endpoint-cost arrangement

`TDA.Persistence.EndpointCostSign` proves the two-factor sign identity for
weighted absolute differences. `TDA.Persistence.AffineSwitchArrangement`
constructs finite affine cuts from a finite set of coordinate pairs and derives
`AffineSwitch.SameCell.sign_cost_sub_eq`, `cost_le_iff`, and `cost_eq_iff`.
Push branches, the slope-one normalization boundary, repeated endpoints, and
zero forms are retained. This is the endpoint comparison result. Barcode templates,
essential counts, axis limits and the finite candidate maximum are in
[finite matrix presentations](#finite-matrix-presentations-regrading-and-slice-stability) and
[finite candidates](#finite-candidates-for-the-matching-distance); the general theorem attains
the maximum on the closed chart, whose axis points are not slices, and does not claim
attainment by a positive line. See
[finite affine cuts](math/affine-switch-arrangement.md) for definitions, proof,
and the two-cut regression.
