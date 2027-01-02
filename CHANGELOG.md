# Changelog

Published entries summarize the existing GitHub Releases, which contain the full
results, assumptions and limitations. Their versioned API guides describe the
released interfaces. [Current documentation](docs/README.md) follows the checkout;
it can include work absent from the latest release. This is a 0.x API with no
cross-version compatibility promise.

## Unreleased

- The strong-flow examples evaluate the coordinate interleaving distance at dimensions zero and
  two, exhibit strict contraction under postcomposition of interval precosheaves, and identify
  the distance between rational skyscrapers at zero and one with the opposite-flow distance.
  Further fixtures transport witnesses using `Compatible.id` and `Compatible.comp` and apply
  `Flow.assoc` to three positive interval smoothings.
  The flow guide covers diagonal shifts (`coordinateTranslation`, `realTranslation_apply`)
  and compatible postcomposition (`Translation.compatibleWhiskeringRight`,
  `intervalInterleavingDistance_postcomp`, `realInterleavingDistance_postcomp`).

- For space translations whose zero map fixes opens under preimage,
  `SpaceTranslation.toFlow_obj`, `SpaceTranslation.toFlow_unit_eq_transition` and
  `SpaceTranslation.toFlow_compIso` identify the associated flow's endofunctors, unit and
  composition isomorphism with the space translation's shift, transition and composition
  isomorphism.

- `TDAFrontier.Reeb.Complexity.Hardness` proves NP-completeness under `encDecision` for Reeb
  interleaving and strict-cut merge interleaving on valid finite common-grid codes whose shared
  heights form a strictly increasing list of rationals, with the nonnegative rational radius
  supplied in the input (`reeb_npComplete`, `merge_npComplete`). The merge language also requires
  valid merge syntax. The separate hardness results
  `reeb_fourHeightUnitRadius_npHard` and `merge_fourHeightUnitRadius_npHard` restrict to the
  heights `0, 3, 4, 5` and radius one. The reduction
  `toTrees` maps 3-Partition instances to pairs of merge trees in polynomial time on unary numbers
  (`toTrees_poly`) and is correct on every instance (`toTrees_reeb`, `toTrees_merge`). Invalid
  instances give the constant `fixedNoCode`.
- `ofFn_blocks_group` in `TDA.Reeb.Complexity.Packing` lists the group positions of all atoms of
  `blocks xs` in order.
- `TDAFrontier.Reeb.Complexity.Membership` proves that Reeb interleaving and strict-cut merge
  interleaving are in NP under `encDecision` for valid finite common-grid codes whose shared
  heights form a strictly increasing list of rationals, with their nonnegative rational radius
  supplied in the input (`reeb_mem_NP`, `merge_mem_NP`). The merge language also requires valid
  merge syntax. The verifiers `verifyR` and `verifyM` read a witness
  of `verifyExact` padded by false bits. The certificate length is the value of the polynomial
  `membershipBound` at the length of the encoded input. `verifyR_poly` and `verifyM_poly` are the
  machine certificates.
- Client examples apply `reeb_npComplete`, `merge_npComplete`,
  `reeb_fourHeightUnitRadius_npHard`, `merge_fourHeightUnitRadius_npHard`,
  `wireCertificateCheck_iff`, `wireBits_le_encodedInput_sq`, `verify_exactLength_iff`,
  `estimator_implies_P_eq_NP`, `finiteTokenEquiv`, `finiteTokenEquiv_label`, `emitColumn`,
  `reduceVC_optimal_critical_threshold`, `bars_eq_of_restrictions` and `supportLabel.eq_1` on
  concrete fixtures.
- `TDAFrontier.Reeb.Complexity.CheckCost` runs the Reeb verifier on raw codes and bit strings in
  polynomial time. `verifyExact_eq` says that when `readR x` succeeds, `verifyExact (x, z)` is
  `checkReeb` on the decoded input, and that it is `false` when `readR x` fails;
  `verifyExact_poly` is its machine certificate, and `verifyExact_iff` characterizes `reebProblem`
  by an accepted witness of length `payload`. The reachability iteration is certified on encoded
  Boolean matrices: `warshallPivot_poly`, `warshallPrefix_poly` and `warshall_poly` are the
  machine certificates, `warshallPrefix_size` bounds every intermediate matrix of a square input,
  and `warshallPrefix_eq_reachTable` and `warshall_reachTable` identify the iteration with the
  core `reachTable`. `payload` is the witness length of an encoded input, with the certificate
  `payload_poly` and the quartic bound `payload_le`. `TDAFrontier.Reeb.Complexity.TokenEncoding`
  provides the token records `tokenCodes` of a raw diagram and their agreement with the core
  enumeration. In TDA, `readPair_grid_read` and `readR_pair_read` recover the raw grid, radius and
  pair of a decoded input. The row reader `readRows` and the component checks `rowsValid`,
  `withinValid`, `naturalValid`, `roundTripValid` and `checkRows` of `checkReeb` are public
  definitions. `tokens_map_idxOf` and `readRows_map_idxOf` describe a table row by the positions
  of its true bits.
- `TDAFrontier.Reeb.Complexity.GraphReductions` reduces `Cslib.Complexity.GraphIsomorphism` under
  `encGraphIsomorphism` and Reeb isomorphism under `encIso` to each other in polynomial time
  (`gi_to_reeb`, `reeb_to_gi`). `isoProblem` contains the codes accepted by `readPair` (a shared
  strictly increasing rational grid and two valid diagrams) whose diagrams are isomorphic.
  `emitFlags` writes the two-level flag diagram of a raw graph. `ofGI` pairs two of them over
  the heights `0/1` and `1/1`, with `emitFlags_eq_write`, `emitIso_eq_writePair`, `ofGI_mem_iff`,
  `emitFlags_poly` and `ofGI_poly`. `toGI` maps an encoded pair to its two occurrence graphs, with
  `toGI_mem_iff` and `toGI_poly`. `TDAFrontier.Reeb.Complexity.OccurrenceGraph` provides their
  emitter `emitGraph` with `emitNodes`, `nodeAdj`, `emitGraph_adjIndex_eq_plain` and the machine
  certificates. In TDA, `WireDiagram.write_of_read` and `readPair_layer_reads` recover the raw
  diagrams of a decoded pair.
- The shared rooted face helpers (`rootedInputFaces`, `cardinalityBucket`, `orderedFaces`),
  localization row equivalences (`coordinateEquiv`, `rowEquiv`), Reeb endpoint helpers
  (`heightAt`, `lowerPosition`, `upperPosition`), and `WireFraction.numerator` and
  `WireFraction.value` are public for reuse by their Frontier clients.
- `dgmOrderFree_empty_faces` applies over every linearly ordered grade type.
- **Breaking.** In `TDA.Persistence`, rename
  `matrixGeneratorShiftInterleaving_of_one_sided_bound` to
  `matrixGeneratorShiftInterleaving_of_abs_sub_le` for its absolute generator-height bound.
- **Breaking.** Move `ephemeralModule`, `ephemeralModule_pfd`,
  `ephemeralModule_strict_map_zero` and `ephemeralModule_self_map` from
  `TDA.Persistence.CutSubspacesExamples` to `TDA.Persistence`.
- `TDA.Persistence.RationalSlicePolynomialWinnerPath` puts the returned chart point on the
  candidate path for every raw input. `polynomialRun_winner_onPath` equates the returned
  `WithTop ℚ` value with the counted candidate score at that point.
  `polynomialRationalOnPath_covers_runValue` gives rational path membership when the returned
  value is finite. If `H ≥ 2`, `storedGradeHeightBound (encode I) H`, and the returned value is
  finite, `polynomialRun_value_num_den_log2_le` proves it equals a rational `t` on the path whose
  numerator and denominator base-two logarithms are at most `1542 * (Nat.log2 H + 1)`.
  `TDA.Persistence.CountedPathScoreClientExamples` applies them to a fresh input with one
  generator and one relation on each side.
- `TDA.Persistence.InterleavingComplexity.checkAt` checks an encoded interleaving certificate at
  a caller-supplied natural shift. `checkAt_witness_iff` and `checkAt_eq_true_iff` identify
  acceptance with `ValidAt` of the decoded certificate, `checkAt_iff` identifies existence of an
  accepted list with a coordinate interleaving at that shift, and `checkAt_one` recovers
  `checkOne`.
- `TDA.Persistence.PositiveSlopeBoxCandidates` connects the active slice costs to the affine-ratio
  candidate theorem on a closed slope/intercept box with positive slopes. For presentations with
  equal coefficient-cokernel finranks, `positiveSlopeRealValue_continuousOn`,
  `positiveSlopeRealValue_hasOpenCellFormula` and `positiveSlopeForms_hasSideForms` supply the
  premises of `AffineRatioArrangement.exists_candidate_dominating`, and
  `exists_positiveSlope_candidate_dominating` is the resulting domination by a candidate point.
- `SupportInterval.map` is the linear map between supported fibers at any two indices.
- `CoordinateShift.reindexIso` identifies pointwise-equal reindexings of a persistence module.
- `RealShift.reindexIso` identifies pointwise-equal real reindexings of a persistence module.
- `FiniteInterval.alive_middle` preserves interval membership between live endpoints.
- `indexPoint` maps finite index-bar endpoints through a grid and sends terminal death `N` to
  `⊤`; `indexPoint_positive` proves strict endpoint order when the grid is strictly monotone.
- `TDA.Persistence.MatrixPresentationSliceTemplateLabels` reindexes slice templates to client
  occurrence labels. `MatrixPresentation.SliceBarcodeTemplate.finitePart_toDiagram` identifies
  the finite part of an evaluated template with its finite-token endpoint multiset when every
  finite token has strictly increasing entrance heights on the line. `finiteTokens_eq_of_finitePart`
  applies to a field `k`, a two-coordinate presentation
  `X : MatrixPresentation k (Fin 2 → ℝ) g r`, and a positive affine line
  `L : PositiveAffineLine 2`. For a finite client type `A` and `label : A → Fin g × Fin r`,
  `hstrict` requires strictly increasing entrance heights for every `e ∈ T.finiteTokens`, and
  `hlabel` requires them for every client label. Its `hinj` premise requires endpoint-height
  injectivity on the set of strictly ordered generator–relation pairs in `Fin g × Fin r`; its
  `hfinite` premise equates `finitePart (T.toDiagram X L).points` with
  `(Finset.univ : Finset A).val.map (fun a =>
  (L.entrance (X.generatorGrade (label a).1), L.entrance (X.relationGrade (label a).2)))`.
  The conclusion is `(Finset.univ : Finset A).val.map label = T.finiteTokens`, retaining
  multiplicities; essential labels with death `⊤` are excluded by `finitePart`.
  `finiteTokenEquiv` with `finiteTokenEquiv_label` gives a
  label-preserving equivalence onto the template's finite occurrences from a client occurrence
  type whose labels list the finite tokens with multiplicity.
  `TDA.Persistence.SliceOccurrenceLabelClientExamples` reindexes the matching returned by
  `weightedSliceBottleneck_active_cost_on_cell` to fresh client labels and keeps its cost equal
  to the actual ordinary bottleneck at two parameters of one joint sign cell.
- `TDAFrontier.Persistence.Morse.Optimal.HardnessEmit` adds natural-number emitters for the
  record stream of `TDA.Simplicial.Patch.emit` and the rooted, size-bucketed face list of
  `toWire`, with polynomial-time certificates under unary IDs. `rawEmit_eq` identifies the raw
  stream with `(Patch.emit s).map Patch.Record.ids`, and `toWire_faces_eq_rawRootedFaces`
  identifies the rooted bucket list with the faces of `toWire`.

- `TDAFrontier.Persistence.Morse.Optimal.Hardness` defines the vertex-cover reduction `reduceVC`
  to rooted Morse wires through the dense graph of a source graph, proves that it preserves
  membership (`reduceVC_iff`), that every output decodes to a connected rooted complex of
  dimension two (`reduceVC_decodes`). For a vertex-cover instance `x`, if
  `decodeFaces (reduceVC x).1 = some xs` and `c` is a maximum certified matching on `xs`, set the
  wire pair threshold `b = (reduceVC x).2`. `reduceVC_optimal_threshold` says `x` is a yes-instance
  exactly when `b ≤ c.pairs.length`; `reduceVC_optimal_critical_threshold` says `x` is a
  yes-instance exactly when `c.critical.length ≤ xs.length - 2 * b`.
  `TDAFrontier.Persistence.Morse.Optimal.HardnessEncoding` fixes the length-framed wire encoding
  (`encLengthFramedList`, `encFace`, `encFaces`, `encMorse`) with polynomial-time framing
  conversions, and certifies the dense edge scan (`denseEdges_poly`) and the raw port columns
  (`rawPortColumns_poly`, and `portColumnsVC_poly` for the dense graph of the encoded instance),
  which agree with `ports` (`rawPortColumns_eq`, `rawPortColumns_denseGraph`).
  `TDAFrontier.Persistence.Morse.Optimal.HardnessReduction` composes the stages into the direct
  emitter `emitVC`, proves it equal to `reduceVC` and polynomial time (`emitVC_eq_reduceVC`,
  `emitVC_poly`, `reduceVC_poly`), and concludes that deciding the pair threshold `morseYes` is
  NP-hard under `encMorse` (`reduceVC_reducible`, `morse_hard`).
  These complexity-class results are in the separate `frontier/` package, which `TDA` does not
  import.

- The source register records the Reeb, sparse-rank, homology-localization and optimal-Morse
  complexity references as metadata-only, with comparisons between the current Lean statements
  and the article text outstanding.

- `TDA.Simplicial.BinaryCoordinates` holds the binary boundary formulas `boundaryMatrix_binary`,
  `boundary_apply_binary` and `mem_coordinateCycles_binary`, with unchanged names and statements.
  `TDA.Simplicial.Patch.pair_of_card_two_subset_triple` and
  `TDA.Simplicial.Localization.strip_hyps` are public.
- The ordered-face chain-complex API exposes `swapDeletion` with `swapDeletion_involutive` and
  `swapDeletion_ne`, `deletedFace_twice`, and `doubleTerm` with `doubleTerm_pair`,
  `boundary_on_signed_sum` and `double_sum_zero`.
- Comparator coverage of the headline results grows from the one pilot target to thirty-seven.
  Seventeen use independent references (`comparator.json`), which Comparator checks against the
  production theorems. Twenty use the statement-only contract (`comparator-statements.json`):
  coverage matches each challenge theorem to its production statement, Comparator checks the
  solution and permitted axioms, and `scripts/comparator/closure-record.tsv` hashes reachable
  project declaration types and non-theorem values. The two remaining headline results are
  definitions and are exempt.
- Comparator `diff <base>` fails before its base build when dependency artifacts are missing.
- The nineteen Frontier headline results use a statement-only Comparator contract in
  `frontier/comparator-statements.json`, with their closure record in
  `frontier/scripts/comparator/closure-record.tsv`; `scripts/check.sh --frontier` runs both.
- `LabeledSupportIntervalPresentation` in `TDA.Persistence.LabeledOccurrencePresentation` lets
  a client present a left-bounded pointwise finite-dimensional module by finite and essential
  occurrence labels. Its `finiteOccurrenceEquiv` and `essentialOccurrenceEquiv` identify the
  labels with the canonical diagram's tokens, `finiteOccurrenceEquiv_cut` and
  `essentialOccurrenceEquiv_birth` keep their exact decorated cuts, and
  `multiplicity_eq_card_finite` and `multiplicity_eq_card_essential` count multiplicity by
  labels. `matchingCost_canonicalMatching_le` bounds the canonical `matchingCost` of a label matching
  relabeled by `canonicalMatching` by its finite cost on the label endpoints `finitePoint` and
  `essentialPoint`, and `realInterleaving` gives `RealInterleaving ε M N`
  from a labeled cost below `ε`. `TDA.Persistence.LabeledOccurrenceInterleavingExamples` applies
  it to fresh interval families, with `clientInterleaving` a `1`-interleaving.
- `CoordinateGrid.floorArrow` exposes the canonical costructured arrow from the greatest lower
  grid point to a real grade.
- Shared Reeb wire encodings and raw arithmetic in
  `TDAFrontier.Reeb.Complexity.Encoding` provide
  polynomial-time certificates for fraction, radius and strict-grid scans, signed fraction
  comparisons, and one add/subtract step. Their specifications agree with `WireFraction` reads,
  and occurrence counts for diagram and decision codes are bounded by their encoded lengths.

- `TDAFrontier.Reeb.Complexity.Encoding` adds total raw scans for common-grid pairs and Reeb
  inputs, with parser-success equations and polynomial-time certificates under the shared
  encodings. It also certifies the existing merge validator; Reeb scans preserve parallel arc
  occurrences, while merge syntax requires a singleton terminal level and ascending left indices.
  The TDA wire bridges `TDA.Reeb.Complexity.readPair_isSome_eq`,
  `TDA.Reeb.Complexity.readR_layer_reads` and
  `TDA.Reeb.Complexity.WireDiagram.read_asMerge_isSome_eq` expose the raw parser boundaries.

- `TDAFrontier.Reeb.Complexity.Encoding` exposes the explicitly tagged finite-cell encoding,
  polynomial-time constructors and eliminator, exact rational grid expansion and bottom-first
  lexicographic cell enumeration, with ordered bridges to `around` and `cells`. The raw fraction
  value equations and one-shift encoded-length bound support linear bit bounds through two
  expansions. Module examples prove both requested expansions, semantic deduplication, cell
  counts 7, 22 and 37, radius-zero preservation, and malformed-grid and radius rejection.
  `TDA.Reeb.Complexity.cells_map_code` exposes the core cell enumeration correspondence.

- `TDAFrontier.Reeb.Complexity.Encoding` adds `roundCellCode`, the outward rounding of a raw cell
  onto a target grid, with its polynomial-time certificate, exact agreement with the core
  `roundCell` positions and an encoded output bound logarithmic in the target grid size.
  `GridRead.value_at` and `readRadius_value` expose the rational values of read grids and radii.
  `cellCodeElimWithInput_poly` eliminates a computed cell with branches that read the input, and
  `aroundCode_length_le`, `aroundCode_twice_output_fraction_length` and
  `aroundCode_twice_denominator_form` bound grid expansions.

- `TDA.Persistence.CompactSliceMaximizationClientExamples` supplies generic theorems for
  candidatewise bounds, unequal cokernel ranks, strict thresholds at a maximizing left-axis
  point, and interior slice evaluation. Its fresh client presentations exercise the equal-rank
  candidate bound and empty-grade self-distance through public leaf imports.
  `TDA.Persistence.MatrixPresentation.coefficientCokernel_finrank_eq_of_coefficients_eq`
  gives equal coefficient-cokernel finranks for same-shape presentations with equal coefficient
  matrices, independent of their generator and relation grades.
  `TDA.Persistence.CompactSliceMaximizationClientExamples.distance_le_of_candidate_bounds`
  transfers candidatewise bounds to the full distance;
  `TDA.Persistence.CompactSliceMaximizationClientExamples.unequal_finrank_distance_eq_top`
  handles unequal cokernel finranks;
  `TDA.Persistence.CompactSliceMaximizationClientExamples.left_axis_threshold_line`
  extracts a positive line above a strict threshold for equal or unequal coefficient-cokernel
  finranks; and
  `TDA.Persistence.CompactSliceMaximizationClientExamples.interior_candidate_slice_value`
  identifies an interior candidate's actual slice.
- Downstream interleaving and partner clients in
  `TDA.Persistence.InterleavingsClientExamples` use fresh modules and diagrams through public
  imports. `FiniteObservation.supportInterval_module_finiteDimensional` gives pointwise
  finite-dimensionality of a support module, and
  `supportInterval_module_isLeftBounded_of_lowerBound` gives left boundedness from a support lower
  bound. `TDA.Persistence.finitePart_add` and `TDA.Persistence.finitePart_singleton` expose
  finite-part multiset laws used to enumerate a two-point diagram and verify its unique partner.

- `TDA.Persistence.RationalSliceEvaluationClientExamples` exercises exact rational stored
  evaluation from fresh validated and invalid raw presentations, permutation invariance, finite
  winner classification and witness cost, and indexed chart-bar provenance through public imports.
  The API adds `computeStored_of_validateInput_eq_ok`, `chartDiagram_finiteBars_eq`,
  `chartDiagram_essentialBirths_eq`, and `runStored_winner_chartDiagrams_eq`,
  `denominator_mem_common_dvd` and `denominator_mem_common_dvd_right` to expose the validation
  branch and endpoint-index bridges used by those clients.
- `TDA.Persistence.CountedResourceBarcodeClientExamples` chains counted barcode output through
  the semantic ordinary-barcode result. `barcodeOutputListsDiagram` constructs a real diagram from
  supplied output lists, and `barcodeOutputListsDiagram_eq_of_eq` identifies it with
  `barcodeOutputDiagram` when those lists equal the executable output.
- Supplied constructible-height presentations now expose their graph comparison through
  `RGraph.HeightPresentation.reebGraphOfHeightIso`, identifying that presentation graph with
  the graph selected by `RGraph.reebGraphOfHeight`. The companion
  `RGraph.HeightPresentation.geometricInterleavingDistance_eq_constructibleHeightDistance`
  equates the distance of supplied presentation graphs with the constructible-height distance.
- `interval_quotient_zero_not_iso` gives a zero interleaving between the constant-height
  interval and its Reeb quotient as constructible spaces over `ℝ` and proves their non-isomorphism.

- Downstream interface lemmas for rounding, support transfer and equation wires, exercised by
  `TDA.Simplicial.LocalizationTransferClientExamples`:
  - `Localization.exists_band_round_cost` refines `round_cost` with the coefficients of the rounded
    filling.
  - `Localization.residualLE_iff` states a residual bound as the existence of an assignment.
  - `Localization.equationValid_iff`, the instance `Localization.decidableEquationValid`,
    `Localization.mat_decodePorts_apply`, `Localization.decodeTarget_apply`,
    `Localization.mem_equationYes_iff` and `Localization.emitUnit_of_not_valid` describe an
    equation wire, its decoding and its emission in terms of the wire.

- Downstream interface lemmas for the port complex and its simplex stream, exercised by
  `TDA.Simplicial.PatchClientExamples`:
  - `TDA.Simplicial.Patch.DecodedHomology` adds `mem_decoded_iff`, `decoded_downClosed`,
    `decodedHomologyIso`, `decodedHomologyIso_hom` and `finrank_homology_eq_beta2`, which identify
    the homology of a complex built from the decoded stream with that of the port complex.
  - `mat_apply`, `fill_patch` and `loop_row` evaluate a matrix entry, a constant patch filling and a
    row loop.

- Downstream interface lemmas for support thresholds and the unit-edge subdivision, exercised by
  `TDA.Simplicial.LocalizationMeshClientExamples`:
  - `FiniteComplex.sum_face` and `FiniteComplex.card_face` evaluate sums over the faces of one
    dimension, and their number, on the stored faces.
  - `mem_coordinateCycles_succ_iff` describes coordinate cycles by the boundary matrix, and
    `mem_coordinateCycles_binary` describes binary cycles by sums over cofaces.
  - `Localization.triangle_vertices` gives the enumerated vertices of a triangle `{a, b, c}`.
  - `Localization.numEquiv_symm_oldVertex`, `numEquiv_symm_pathVertex`,
    `numEquiv_symm_perimVertex`, `numEquiv_symm_ringVertex` and `numEquiv_symm_centerVertex` give
    the tag behind each vertex map of the subdivision, and `Localization.edgeTags_segment` gives
    the tags of a path segment.

- Downstream interface lemmas for support relabelling, cover refinement and order-free Mapper
  modules, exercised by `TDA.Mapper.RelabelRefinementClientExamples`:
  - `mem_usedVertices_of_face`, `mem_usedVertices_iff`, `supportLabel_injOn` and
    `supportLabel_mem_totalFaceRelabelEquiv_iff` describe the used vertices of a finite-face
    complex and their labels.
  - `multiNerveMapWithDecidableEq_eq_multiNerveMap` equates the multinerve cell map for the
    caller's decidable equality with `multiNerveMap`.
  - `mapperHomologyPModuleOrderFree_obj`, `structureMap_mapperHomologyPModuleOrderFree`,
    `finrank_range_mapperMap_orderFree` and `mapperBarcodeOrderFree_eq_iff` describe the values,
    structure maps, ranks and barcode of the order-free Mapper module through order-free
    simplicial homology.
  - `GraphPL.constructibleHeightDistance_plHeight_of_equiv` identifies the distance of graph-PL
    heights on a vertex type in any universe with the distance of the graph-PL Reeb graphs
    transported to `Type`.
  - `RGraph.constructibleHeightDistance_eq_geometricInterleavingDistance` states the distance of
    constructible heights through their selected Reeb graphs.

- Three local instances are now private (breaking): `TDA.Persistence.orderFreeStabilityDefaultOrder`
  and the two universe-lift decidable equality instances in `TDA.Simplicial.VertexMapULift`.

- Downstream interface lemmas for Reeb layers, flag graphs and reachability, exercised by
  `TDA.Reeb.ComplexityLayersClientExamples`:
  - `Grid.real_value`, `view_level` and the five lemmas `splitLayers_verts_of_eq`,
    `splitLayers_verts_of_mem_gap`, `splitLayers_verts_of_outside`,
    `splitLayers_arcs_of_subset_gap` and `splitLayers_arcs_of_outside` state level heights, the
    interval of a bounded cell and the exact block sizes of a subdivision.
  - `TDA.Reeb.Complexity.FlagsSimpleGraph` adds `Adj.ofSimpleGraph`, `Adj.ofSimpleGraph_bit`,
    `sameAdj_iff_nonempty_iso` and `flags_ofSimpleGraph_iff`, which express Boolean adjacency
    tables and flag-diagram isomorphism through mathlib simple graphs.
  - `partsEquiv_mk_vertex` and `partsEquiv_mk_arc` identify token classes with components of
    points of the realization.
  - `linkedBit_iff_of_view_eq` reads a reachability bit for any open interval, and
    `activeBit_of_linkedBit` recovers activity from a true bit.
- The flag-graph fixture distinguishes a triangle with an isolated vertex from a four-vertex
  star. Each has four vertices and three edges.

- Downstream interface lemmas for merge trees, packing and natural tables, exercised by
  `TDA.Reeb.ComplexityPackingClientExamples`:
  - `Packs.instDecidable` decides packings; `card_blocks_group_eq`, `filled_blocks` and
    `filled_bins` give the group sizes and the `Filled` hypotheses of `ofFits`.
  - `succ_le_stage_iff` compares the stage of a time with a level, and `OpenInterval.upper_ioo` and
    `OpenInterval.upper_iio` compute upper endpoints.
  - `SetInterleaving.cosheaf` turns an interleaving of strict merge trees into one of component
    cosheaves, with its maps given by `SetInterleaving.ray_cosheaf_φ` and
    `SetInterleaving.ray_cosheaf_ψ` and its symmetry by `SetInterleaving.cosheaf_symm`;
    `ray_mk_vertex` evaluates `ray` on vertex tokens.
  - `coe_eps`, `adequate_around`, `push_applyAt`, `applyAt_eq_iff` and `applyAt_tableEquiv_symm`
    build tables on the critical grids and read their rows at arbitrary open intervals.
  - `tablesEquiv` is the equivalence between interleavings and pairs of natural tables behind
    `tables_iff`, with `tablesEquiv_apply`, `tablesEquiv_symm_φ`, `tablesEquiv_symm_ψ` and
    `Round.applyAt_applyAt`.

- One-hot finite-grid Reeb certificates in `TDA.Reeb.Complexity.Verifier`: `proofBits` gives the
  exact two-table length, `checkReeb` checks activity, connectedness, naturality and both round
  trips, and `checkReeb_length` fixes the length of every accepted certificate.
  `checkReeb_iff` characterizes interleaving at the given radius by the existence of an accepted
  certificate. `VerifierExamples` covers empty and identity tables, malformed rows, naturality
  and triangle failures, and a 480-bit merge certificate.

- Public zero-radius conversion in `TDA.Reeb.Complexity.CellShifts`: `eps_zero` identifies
  `eps ⟨0, le_rfl⟩` with `0` for downstream verifier clients.

- Position-indexed packing in `TDA.Reeb.Complexity.Packing`: when every item size is positive,
  `m` and `B` are positive, and `xs.sum = m * B`, `Packs xs m B` is equivalent to the associated
  bucket fit, radius-one Reeb interleaving, and strict or closed merge-tree interleaving.
  `PackingExamples` checks feasible, infeasible, repeated-size, empty, and zero-size inputs.

- Common-grid merge interleavings in `TDA.Reeb.Complexity.MergeBridge`: `ray_upper_shift`
  computes the endpoint after thickening a live finite-upper interval, and
  `treeAt_strict_iff`, `treeAt_iff` and `treeAt_geometric_iff` identify merge-tree, component
  cosheaf and realized-graph interleavings at the same radius.

- Exact threshold source gap for three-dimensional matching in
  `TDA.Simplicial.Localization.ExactSource`: `perfect_iff` characterizes threshold `3*q`
  by a perfect matching, and `strict_no` rules out threshold `3*q+2` when no matching exists.
  `binary_eq_zero_or_one` exposes the two-value coefficient fact used by residual proofs.
  `ExactSourceExamples` checks empty, single, repeated and non-covering occurrence inputs.

- Equation and cycle wires in `TDA.Simplicial.Localization.Wire`. `equationValid`,
  `decodePorts` and `decodeTarget` validate and decode sources; `decodePorts_row_values`
  recovers the exact serialized row lists from the decoded columns. `equationYes` expresses
  residual feasibility. `emitUnit` serializes the subdivided complex and its lifted cycle.
  `cycleValid` checks the face records and selected-edge parity, and `cycleYes` expresses
  unit-weight attainability. `emitUnit_decode` establishes output validity, threshold scaling
  and exact cost correspondence at every replacement threshold. `emitUnit_iff` identifies
  the source and emitted YES predicates.

- Add a guarded Frontier package check with module aggregators, theorem pins, live axiom audit
  and public-theorem coverage. Its smoke theorem
  `TDA.Simplicial.Localization.equationYes_polyTimeReducible_refl` applies polynomial-time
  reduction reflexivity to the equation-wire YES problem for any binary encoding.

- In the Frontier Simplicial package, `systemOfDM` serializes the exact 3DM equation system
  with a global candidate-coordinate range check, and `dm_poly` proves polynomial-time
  computability under unary 3DM and right-nested equation-wire encodings. The correspondence
  theorem identifies equation feasibility with perfect three-dimensional matching. Reusable
  list/count certificates are exposed from `TDAFrontier.Basic.ListCounts`.
- `TDA.Simplicial.Localization.encCycle` defines the right-nested Boolean-list encoding
  of an explicit cycle wire, with unary face entries and a binary support threshold.
- `TDA.Simplicial.Localization.unit_poly` proves that the exact equation-to-cycle emitter
  `emitUnit` is polynomial-time computable from `encEq` to `encCycle`. On a valid equation wire
  with stored threshold `k`, it emits threshold `3 * k` in binary; on an invalid wire it returns
  `([[]], [], 0)`. `TDAFrontier.Basic.ListPrefixes` provides
  exclusive prefix-sum lookup and ordered offset-zip certificates for the other Frontier
  families.
- `TDA.Simplicial.Localization.unit_hard` proves that the exact unit-weight cycle language
  `cycleYes` is NP-hard under `encCycle`, composing the reductions `systemOfDM` and `emitUnit`
  with the NP-hardness of three-dimensional matching.
- In `TDAFrontier.Simplicial.Localization.Gap`, `equationGap a d hd ha` and
  `cycleGap a d hd ha` are the fixed-ratio gap promise problems on equation and cycle wires
  for `0 < d ≤ a`, with threshold setters `withEqBound` and `withCycleBound` and NO sets
  `equationNo` and `cycleNo`. For a valid equation wire `s`, `emitUnit_bound_iff` states that
  the emitted cycle wire is in `cycleYes` at a replacement threshold `t` exactly when `s` is in
  `equationYes` at some natural replacement threshold `u` with `3 * u ≤ t`; `gap_reduction`
  proves that `emitUnit` is a polynomial-time promise reduction between the two gaps, and
  `transfer_gap` transports a supplied NP-hardness of the equation gap to the cycle gap with
  the same ratio.

- In `TDAFrontier.Simplicial.Localization.ParityWire`, `parityWire` converts a native XOR system
  into a valid equation wire. `parityWire_empty`, `parityWire_valid`, `parityWire_bound`,
  `parityWire_empty_iff` and `parityWire_iff` state its empty override, validity, stored threshold
  and exact residual-count feasibility contract; the Simplicial examples check the concrete wire
  fields and threshold boundaries. The private `replicatedColumn_poly` implementation lemma
  certifies the exact
  `fun p : Dense.Input × ℕ => replicatedColumn b p.1 p.2` on every typed pair under
  `encProd Dense.encInput encUnary → encList encUnary`. `denseToEquationWire_poly` certifies the
  exact `denseToEquationWire a` from `Dense.encInput` to `encEq` on every typed `Dense.Input` as a
  private implementation lemma,
  including ragged rows and `a = 0`; `replicatedColumn` retains its row-local `getD j false`
  lookup. The public `parityWire_poly` theorem certifies the exact `parityWire a` from
  `XORSAT.encoding` to the right-nested equation-wire encoding `encEq` on every typed
  `XORSAT.System`, for each fixed `a`.

- `TDAFrontier.Simplicial.Localization.GapSource` defines the GapLin promise `parityGap a` with
  completeness `1 - 1 / (8 * a)` and soundness `3 / 4`. `parity_reduction` uses the exact
  polynomial-time `parityWire` certificate for every typed XORSAT system. `residual_gap_hard`
  proves `PromiseProblem.NPHard encEq (equationGap a d hd ha)`, and `cycle_gap_hard` proves
  `PromiseProblem.NPHard encCycle (cycleGap a d hd ha)` for each fixed rational factor `a / d`,
  with natural `a`, `d` and `0 < d ≤ a`. Simplicial fixtures check exact YES boundaries, strict
  NO, the exact `3 / 4` boundary outside both sides of `parityGap 1`, and the empty-system override.

- `TDA.Simplicial.Localization.Wire` adds `cycleHomologous` and `cycleHomologous_refl` for
  valid wires on a common face list. `cycleHomologous_of_triangleFilling` proves
  `cycleHomologous x y` for valid `x` and `y` with the same ordered face list, when a Boolean
  list has one bit per triangle record in face-list order and its mod-two incidence sum at each
  edge equals the difference of the two edge bits. `cycleHomologous_support_feasible` gives
  feasibility for the reference cycle at the true-bit count of a homologous wire.
  `filledTriangle_homologous_zero` and `filledTriangle_zero_support_feasible` check the
  zero-support representative on the explicit filled triangle.

- `TDAFrontier.Simplicial.Localization.Approximation` defines the fixed-factor contracts
  `Approximates` and `EmitsFactorApproximation`. `cycleNo_has_feasible` supplies a feasible
  threshold for every NO wire. For each `0 < d ≤ a` and supplied embedding
  `enc : α ↪ List Bool`, `approx_implies_P_eq_NP` proves `P enc = NP enc` from
  `ComputableInPolyTime v encCycle encNat` with `Approximates a d v`, and
  `emitter_implies_P_eq_NP` proves `P enc = NP enc` from
  `ComputableInPolyTime emit encCycle encBits` with `EmitsFactorApproximation a d emit`.

- Finite-grid interleaving tests in `TDA.Reeb.Complexity.RoundTrip`: for
  `h : Adequate S T ε`, `Round h U a b` checks the ordered composite from `L` through `N` by `a`
  and back to `L` by `b` on each cell of `U`. Given `q : Adequate T U ε`, `tables_iff`
  characterizes an ε-interleaving between the component cosheaves of `L` and `N` by a pair of
  natural tables satisfying `Round` in both orders.
  `round_iff_selectedRunTokens` expresses the lookup test through equality of final component
  classes.

- Homology bases from simplicial column reductions in
  `TDA.Persistence.Reduction.SimplicialReductionBasis`. `AliveFaceIndex` labels the live
  pairs and essential births. `reductionCycleVector`, `prefixReductionCycle` and
  `prefixReductionCycle_coordinates` give their cycles with the supplied reduction's
  signed coefficients. `prefixReductionClass` and `sublevelReductionClass` give their
  classes in actual prefix and closed sublevel homology over a field.
  `exists_prefixHomologyBasis_of_isColumnReduction` and
  `exists_sublevelHomologyBasis_of_isColumnReduction` identify these classes as bases.
  `finrank_prefixHomology_of_isColumnReduction` and
  `finrank_sublevelHomology_of_isColumnReduction` count their labels.

- The public persistence-rank bridge `structureMapRank_eq_finrank_range` rewrites
  `structureMapRank` as the `Module.finrank` of the structure-map range, so clients can state
  original-rank equations without unfolding the rank definition.

- Natural finite-grid tables in `TDA.Reeb.Complexity.ShiftTable`. `Adequate` records the source
  and shifted-level coverage, and `Table` stores component maps with inclusion naturality.
  `applyAt` extends a table to arbitrary open intervals; `applyAt_natural` and `applyAt_view`
  give its inclusion and cell equations. `tableEquiv` identifies such tables with natural
  transformations to the smoothed component cosheaf, and `tableEquiv_app` gives the evaluation.

- Live intervals of finite merge cosheaves in `TDA.Reeb.Complexity.MergeParts`.
  `Live` records intersection with the closed grid span, `le_iio_of_upper_eq` locates a finite
  upper-endpoint interval inside its lower ray, and `ray` identifies that ray's cosheaf fibre
  with the strict merge-tree fibre. `live_ray_bijective` proves bijectivity of the inclusion
  map for a live interval with the same finite upper endpoint, and `ray_natural` relates
  inclusions of lower rays to strict merge-tree maps. `dead_empty` proves emptiness outside
  the span, and `live_top_unique` gives a unique component for live intervals unbounded above.

- Degree components of a column reduction in `TDA.Persistence.Reduction.ReductionDegreeComponents`.
  `faceDegreeComponent`, `faceDegreeComponent_apply_same` and `faceDegreeComponent_zero`
  project to one degree, retain coordinates in that degree and preserve zero.
  `faceBoundaryMatrix_mulVec_faceDegreeComponent` identifies the boundary of a degree-`q + 1`
  change component with the degree-`q` reduced component.
  `faceBoundaryMatrix_mulVec_faceDegreeComponent_zero` gives the zero boundary in degree zero.
  `faceDegreeComponent_changeColumn_diag` and `faceDegreeComponent_changeColumn_eq_zero`
  give the diagonal and support of the change component in the column's own degree.
  `IsColumnReduction.faceDegree_eq_succ_of_columnPivot_eq_some` locates the pivot's degree,
  and `faceDegreeComponent_reducedColumn_pivot` keeps the pivot in that component.
  `faceBoundaryMatrix_mulVec_faceDegreeComponent_of_zero_reducedColumn` gives a cycle at a
  zero reduced column. `degreeRestrictedReduction` restricts both matrices by degree,
  `IsColumnReduction.degreeRestricted` certifies the restricted reduction, and
  `IsColumnReduction.degreeRestricted_columnPivot` and
  `IsColumnReduction.degreeRestricted_isEssential_iff` preserve pivots and essential indices.

- Equal continuous maps induce an isomorphism of derived inverse-image functors via
  `pullbackPlusCongrIso`. The indexed transports `congrIsoOfEq` and `congrIsoOfEq₂` have
  formulas for reflexivity (`congrIsoOfEq_refl`) and equality morphisms
  (`congrIsoOfEq_hom`, `congrIsoOfEq_inv`, `congrIsoOfEq₂_hom`).
  `T0Iso` and `corrUnitIso` use these transports, preserving all existing statements and
  substantially reducing kernel type-checking time in the band modules.

- **Compatibility.** Lean 4.37.0 and mathlib v4.37.0 are the library pins. Explicit Lean terms
  preserve the propositions of
  `denseRange_compactlySupported`, `comp_realize`,
  `quotientComponentGraphHomeomorph_comp_proj`, `height_comp_quotientComponentGraphHomeomorph`,
  `intervalComponentComparison_ofFiniteData`, `parallel_comparison_eq_projHomeomorph`,
  `zeroIso_hom_app_left_hom`, `addMap_zero_left`, `addMap_zero_right`, `perturbationTopHom_eq`,
  `acyclic_augmentedStalk`, `acyclic_augmentedSheaf`, `quasiIso_augmentedMap`,
  `germ_locallyConstantScalarStalkIso`, `germ_closedKernelStalkIso`,
  `rational_scale41_magnitude_long_composite_nonzero`,
  `rational_scale14_magnitude_long_composite_nonzero`,
  `diagonalIdeal_eq_incidenceToEndAlgHom_ker`,
  `diagonalIdeal_le_incidenceToEndAlgHom_ker`, `incidenceToEndAlgHom_ker_le_diagonalIdeal`,
  `diagram_eq_map_of_realize_reindex_orderIso`, `rank_realize_map_orderIso`, and
  `ordinaryBarcode_regrade_orderIso`.

  The v0.7.1 released-signature comparison found 22,276 advisories: 22,272 elaborated type
  changes and four declarations no longer pinned. The checker marks 419 advisories as named in
  this Unreleased section: 361 type changes with identical printed strings, 54 type changes
  with different printed forms, and the four declarations no longer pinned.
  Of the changed types, 20,891 print identically; none differs only by whitespace, and 1,381
  differ after whitespace is collapsed. Of those, 1,204 replace `TopCat.Sheaf` with
  `TDA.Sheaf.TopologicalSheaf`; a further group of 37 changes to `asSource`, `asTarget` or
  `ofMathlib` adapter wrappers. The remaining 140 comprise 92 explicit `HasCoproducts` universe
  arguments in `TDA.Reeb` (14),
  `TDA.Topology` (49), `TDA.Topology.AffineChains` (27) and
  `TDA.Topology.DirectionalLowerStar` (2); eight continuous-map coercion renderings; six
  `.weights.support` to `.support` changes in `TDA.Topology.Realization` (3),
  `TDA.Topology.SubdivisionRealization` (2) and `TDA.Topology` (1); six references to the moved
  `TDA.Persistence.ephemeralModule` (five `TDA.Persistence.CutSubspacesExamples` pins and
  `TDA.Persistence.IntervalCompatibility.ephemeralIso`); five `IsFlasque` predicate renderings;
  four explicit nonnegative-value constructor renderings in
  `TDA.Mapper.GraphPL.mergeFoldHeightMapPair`,
  `TDA.Mapper.GraphPLReebMergeHeightExamples.mergeY_injective_needed`,
  `TDA.Persistence.WeightedKernel.lipschitz_boundaryFeature` and
  `TDA.Sheaf.BandConvolution.bandWitnessEquiv`; four `RingHom.ker` to `.ker` changes in
  `TDA.Persistence.FiniteRankProjectiveEndAlgebra.diagonalIdeal_eq_incidenceToEndAlgHom_ker`,
  `TDA.Persistence.FiniteRankProjectiveEndAlgebra.diagonalIdeal_le_incidenceToEndAlgHom_ker`,
  `TDA.Persistence.FiniteRankProjectiveEndAlgebra.incidenceToEndAlgHom_ker_le_diagonalIdeal`
  and `TDA.Persistence.IncidenceQuotientBaseChange.kernel_action_annihilates`; three
  order-embedding coercion renderings; three set-predicate renderings;
  two references where `indexPoint` loses its private-name marker; two locally constant evaluation
  renderings; and five singletons: composition normalization, a generated `let`, matrix
  column-domain generalization, order-free grading-domain generalization and a Ray subtype
  projection.

- Concrete examples now apply the v0.8.0 headline persistence, Morse, Mapper, Reeb, sheaf and
  Frontier complexity results to named fixtures.

- Added the `frontier/` Lake package, which builds with TDA and `cslib-frontier` v4.37.0.
  The root `lakefile.toml` declares TDA under Apache-2.0; [NOTICE](NOTICE) lists Apache-2.0 for
  the `cslib-frontier` and `cslib` dependencies.
- **Compatibility.** Changed the generated reassociation lemmas
  `TDA.Sheaf.stalkPullbackSheafIso_hom_naturality_assoc` and
  `TDA.Sheaf.stalkExternalTensorIso_naturality_assoc` to state compositions with
  right-associated parentheses, from `(a ≫ b) ≫ h = (c ≫ d) ≫ h` to
  `a ≫ b ≫ h = c ≫ d ≫ h`.
- **Compatibility.** These public definitions became `noncomputable`:

  - `TDA.Persistence.RectangleMeasure.boxRectangleCell`
  - `TDA.Persistence.FiniteBarcode.inducedDomain`
  - `TDA.Persistence.IntervalMatching.boolLeftSupport`
  - `TDA.Persistence.IntervalMatching.boolRightSupport`
  - `TDA.Persistence.IntervalMatching.infiniteRightSupport`
  - `TDA.Persistence.RealIntervalDecomposition.scalarSupport`
  - `TDA.Persistence.RealIntervalExamples.accumulatingInterval`
  - `TDA.Reeb.Examples.twoOpens`
  - `TDA.Topology.ConvexNerveInclusionExamples.Annulus.boxes`
  - `TDA.Topology.ConvexNerveInclusionExamples.Annulus.enlargedBoxes`
  - `TDA.Topology.ConvexNerveInclusionExamples.triangleIntervals`
  - `TDA.Topology.Examples.twoOpens`

- **Breaking.** Changed derived and underived sheaf signatures to use `TDA.Sheaf.TopologicalSheaf`,
  definitionally equal to `TopCat.Sheaf` and supplying its own category and functor instances.
  Affected underived pinned declarations are `TDA.Sheaf.externalTensor`,
  `TDA.Sheaf.pullbackCompIso_assoc`, `TDA.Sheaf.stalkExternalTensorIso`,
  `TDA.Sheaf.pushforwardEquivalence`, `TDA.Sheaf.pushforward_isEquivalence`,
  `TDA.Sheaf.pullback_preservesFiniteLimits`, `TDA.Sheaf.pullback_additive`,
  `TDA.Sheaf.pushforward_additive`, `TDA.Sheaf.externalTensorLeft_exact`,
  `TDA.Sheaf.extensionByZero`, `TDA.Sheaf.baseChangeSheaf`, and
  `TDA.Sheaf.pushforwardCompIso`.
- Added public round-trip laws for the `TopologicalSheaf` Mathlib carrier and pushforward adapters,
  plus finite-limit preservation bridges for `asSource` and right adjoints. The client examples
  compile degree-zero counit naturality and both PL restriction comparison squares.
- `TDA.Sheaf.RationalPLRestrictionBarcode` derives the bars of a rational PL projection from its
  restriction data. `restrictions_stars` reads the dimensions and matrices of a star path from
  the encoded nerves, `bars_eq_barsOfRanks` assembles `bars X v` from the rank tables of those
  paths for every input, and `bars_eq_of_restrictions` states that `bars X v` equals
  `(List.range (facets X).length).flatMap fun d => barsOfRanks (cuts X v) d (ts d)` when, for
  every `d < (facets X).length`, the
  restriction data equals that of
  `standard (orient (cuts X v).length) (ds d)` and
  `checks (2 * (cuts X v).length) (ds d) (ts d)` holds. The checked tables have the required shape,
  span minima on and above the diagonal, zeros below the diagonal, and dimensions at most two.
  `RationalPLPipeline.nerves` moves to this module from
  `TDA.Sheaf.RationalPLPipelineExamples` with the same name.
- Added `TDA.Sheaf.BandProjectionClientExamples` with
  `clientLinearProjection_nonexpanding`, plus downstream clients for projected convolution
  witnesses, finite direction bounds, and normalized rational point-cloud matching.
- The declaration `isIso_baseChange_of_isIso` remains a theorem; instance search uses a private
  instance indexed by the base-change morphism.
- Shared cyclic strip helpers `cycNext_val`, `cycNext_ne` and `pair_of_card_two_subset_triple`
  now live in `TDA.Simplicial.Patch.Strip`; localization modules use those shared declarations.
- Example modules now import their provider modules directly instead of importing area
  aggregators.

- Simplex persistence pairs in `TDA.Persistence.Reduction.PersistencePairs`.
  `IsPersistencePair` relates a degree-`p` birth face to a degree-`p + 1` death face.
  `isPersistencePair_iff_columnPivot_of_isColumnReduction` gives reduction independence
  at a fixed compatible order, and `isPersistencePair_iff_columnPivot` reads the library
  reduction. `degreewiseFaceIndex_eq_iff` compares positions across degrees.
  `enum_degreewiseFaceIndex` identifies the enumerated face at a degreewise face's zero-based
  position.
  `IsPersistencePair.birth_unique`, `IsPersistencePair.death_unique` and
  `IsPersistencePair.birth_ne_death` give uniqueness and disjoint roles, while
  `IsPersistencePair.index_lt` and `IsPersistencePair.value_le` order the positions and
  grades. `persistencePairDiagram` collects the strictly increasing grade pairs.
  `persistencePairDiagram_points_eq_finitePart_dgm` identifies their multiset with the
  finite sublevel diagram, preserving multiplicities and giving independence of tie order.
  `mem_finitePart_dgm_iff_exists_isPersistencePair` characterizes membership by a simplex
  pair. `bottleneck_persistencePairDiagram_le_of_abs_sub_le` gives stability under uniform
  changes in real grades. `finitePart_add` and `essentialPart_add` preserve the respective
  multisets under addition. `finitePart_finiteEmbed`, `essentialPart_finiteEmbed`,
  `finitePart_essentialEmbed` and `essentialPart_essentialEmbed` give the projection laws for the
  explicit embeddings.

- `PersistentVolumes` defines the chain constraint set for a simplex pair. Its
  `persistentVolume_boundary_not_cycle_before_birth`,
  `persistentVolume_boundary_cycle_at_birth`, and
  `persistentVolume_boundary_boundary_at_death` relations hold for every member;
  `persistentVolume_boundary_not_boundary_before_death` requires an actual `IsPersistencePair`.
  `exists_persistentVolume_of_isPersistencePair` supplies a volume for every existing pair.

- `IsOptimalVolume` minimizes support cardinality on `persistentVolumes` and exists for
  every pair. The stable-volume predicates define real-bandwidth candidates and their
  support-restricted sub-volumes; minimizers exist when the corresponding candidate set is
  nonempty.

- Partners of isolated diagram points, in `TDA.Persistence.DiagramBottleneckIsolated`. The
  finite occurrence `x i` is isolated at `ρ` when `ρ ≤ diagonalCost (x i)` (`hdiag`) and
  `ρ ≤ finitePairCost (x i) (x i')` for every `i' ≠ i` (`hsep`), equal pairs with different
  labels included. For such an `i`, `OccurrenceMatching.exists_partner_of_isolated` (matching
  cost at most `ε < ρ`) and `exists_partner_of_bottleneck_le` (`bottleneck D E ≤ ε < ρ`) give a
  partner `j` within `ε` such that every `j' ≠ j` satisfies
  `ρ ≤ finitePairCost (x i) (y j') + ε`, and `existsUnique_partner_of_bottleneck_le`
  (`bottleneck D E ≤ ε`, `ε + ε < ρ`) gives exactly one target label within `ε`.

- Specification of a column reduction and uniqueness of its pivots, in
  `TDA.Persistence.Reduction`: `IsColumnReduction D R V` states `R = D * V` with `V` upper
  triangular with ones on the diagonal and distinct pivots in the nonzero columns of `R`, for
  rows `Fin m` and columns in any finite linear order.
  `matrixReductionTrace_isColumnReduction` proves it for the all-column reducer.
  `IsColumnReduction.columnPivot_eq` and `IsColumnReduction.pivotPairs_eq` prove that two
  reductions of the same matrix have the same pivot in every column and the same set of pivot
  pairs. The predicate `DistinctPivots` is generalized from square matrices to matrices with
  rows `Fin m` and columns in any type; the earlier form is the case of the column type `Fin m`.

- Pendant-leaf graphs for rational common-grid Reeb diagrams, in `TDA.Reeb.Complexity.Leaves`.
  `Token`, `color`, `incident`, `Node` and `plain` retain vertex positions and each arc
  occurrence. `incident_symm`, `incident_loopless`, `plain_symm` and `plain_loopless` give
  the Boolean adjacency laws. `plain_iff` equates uncolored graph isomorphism with
  `IsoYes` on the common grid. `tokens` and `nodes` enumerate the carriers with
  `mem_tokens`, `tokens_nodup`, `mem_nodes` and `nodes_nodup`; `nodeEquiv_apply` specifies
  the forward map of `nodeEquiv`. `plainEdges_nodup` and `mem_plainEdges` characterize
  the ordered upper-triangle list `plainEdges`, and `nodes_length_le` bounds its vertex carrier.

- Subdivision of independently graded Reeb layers: `Complexity.Extends` expresses inclusion
  of rational levels, and `Extends.real` gives the corresponding real inclusion.
  `unionGrid` computes the sorted union with exact rational equality. Its specifications are
  `unionGrid_range`, `unionGrid_extends_left`, `unionGrid_extends_right`, and
  `unionGrid_length_le`. `splitLayers` copies label blocks and preserves arc occurrences.
  `splitLayers_verts_le` and `splitLayers_arcs_le` bound each new block by the original total
  token count. `splitDataIso` identifies the output with geometric refinement data, and
  `splitIso` gives the isomorphism of realizations over the real line.
  `splitIsoYes_iff` and `splitReebAt_iff` transport the two decision predicates between
  subdivisions on a common extending grid and the original realizations or cosheaves.

- Cyclic strip triangulation: `TDA.Simplicial.Patch.stripTri` labels the two triangles at each
  position between disjoint injective rings. `stripEdge` labels the four boundary, diagonal and
  radial edge rows. `stripTri_card`, `stripTri_injective` and `cycPair_injective` classify the
  triangles and cyclic boundary pairs; `stripEdge_injective` and `stripEdge_exhaustive` classify
  the edges. `outerEdge_incident_iff`, `innerEdge_incident_iff`, `diagonal_incident_iff` and
  `radial_incident_iff` give exact incidence, and `strip_connected` proves connectedness through
  shared mixed edges.

- Port complex: `TDA.Simplicial.Patch.complex P` is the nonempty downward closure of the row
  edges `rowEdge` and the triangles `tri` tagged by `Tri P`: bottom and intact top triangles,
  two cyclic strips per port and the padding triangle. `mem_complex`, `singleton_mem`,
  `rowEdge_card`, `rowEdge_mem`, `tri_card`, `tri_mem` and `card_le_three_of_mem` describe its
  faces; `mem_iff_of_card_eq_two` and `mem_iff_of_card_eq_three` classify edges and triangles,
  and `rowEdge_subset_tri` places each row edge in the inner second-strip triangle of a port.

- Binary boundary coordinates on patch labels, in `TDA.Simplicial.Patch.Boundary`:
  `incidentDecidable` supplies finite-set decidability for edge incidence, and `δ` sums
  incident triangle coefficients over `ZMod 2`; `boundaryMatrix_entry_eq_incident` and
  `boundaryMatrix_mulVec_eq_delta` specify the binary matrix entries and its action after
  `edgeEquiv`/`triEquiv` reindexing. `fill` and `loop` extend column values to patch triangles
  and row values to the three row edges, with `fillLinear` the linear filling map.
  `fillLinear_apply`, `fill_injective` and `loop_injective` specify its action and injectivity.
  `boundary_fill` computes the boundary as `loop (mat P *ᵥ v)`, and `supported_iff` characterizes
  exactly those row-loop boundaries. `BoundaryExamples` checks duplicate ports, cyclic position
  `2`, pad support, empty columns, the padding-only patch and the concrete face counts.

- Second homology and matrix rank for patch complexes, in `TDA.Simplicial.Patch.Rank`.
  `kernelHomology` identifies `LinearMap.ker (Matrix.toLin' (mat P))` with the actual
  `simplicialHomology (K P) F 2`, where `F = ZMod 2`. `beta2` is its finrank,
  `rank_add_beta2` gives `(mat P).rank + beta2 P = c`, and `recover_rank` gives
  `c - beta2 P = (mat P).rank`.

- Integral edge costs transfer residual weight to row cycles in
  `TDA.Simplicial.Localization.Weighted`. `wt` is `hammingNorm`, and `residualLE P b k` records
  whether some column assignment leaves residual weight at most `k`. `reference P b` is the
  cycle given by `Patch.loop P b`, and `weights P` assigns `1` to row edges and `3*r+1` to every
  other edge, including the pad. `reference_val` gives the coefficient at every reindexed patch
  edge. `reference_cost` and `weights_bounds` give the exact reference cost and positive weight
  range. `weighted_iff` identifies attainable cost at threshold `k` with
  `∃ x, 3 * wt (b + Patch.mat P *ᵥ x) ≤ k`, for arbitrary fillings and assignments. The
  construction is independent and makes no paper-equivalence claim. `WeightedExamples` checks
  thresholds `2`, `3` and `4`, the zero-cost one-incidence case, repeated and empty columns, and
  the zero-dimensional residual and pad-only cost. Its fixtures are `noColumns_thresholds`,
  `oneIncidence_thresholds`, `repeatedIncidence_thresholds`, `emptyColumn_thresholds`,
  `zeroDimension_residual` and `zeroDimension_pad_filling_cost`.

- `TDA.Persistence.InterleavingComplexity.Mask` and `InverseOK` encode two-sided zero-pattern
  inverse problems over `F = ZMod 2`. `dim`, executable `corner`, and `corner_iff` embed partial
  binary dot-product tests and characterize feasibility; `dim_pos` gives positivity of every
  encoded mask dimension. `CornerExamples` checks zero-size, required and free cells, a feasible
  2×2 partial product, repeated entries, and a two-sided slack regression.

- Isolated births for directed zero constraints: `TDA.Persistence.InterleavingComplexity.Slots`
  defines `width`, `Family`, `left`, `right` and `realBirth`, which turn a `Mask n` into two
  families of `n` rational plane staircases with `2 + 2*n*n` births each. `forward_cost` and
  `reverse_cost` prove that `directedFiniteUpsetCost` is `3` when `banF j i`, respectively
  `banG i j`, holds and `1` otherwise. `SlotsExamples` checks the birth coordinates and both
  directed costs for `n = 1` with both bits set and for a non-symmetric mask with `n = 2`.

- Finite presentations of staircase families: `TDA.Persistence.InterleavingComplexity.Staircase`
  constructs an independent validated presentation with one generator per birth slot and one
  relation for each ordered within-summand slot pair. The equivalences `idxEquiv` and `ridxEquiv`
  and their zero-based applications `idx` and `ridx` retain repeated births as distinct
  occurrences; `sumSlots` records one coefficient sum per summand. `sumSlots_mul_D`, `live_kernel`
  and `cls_eq_iff_sumSlots_eq` characterize live boundaries and classes by these sums.
  `idx_value`, `ridx_value`, `presentation_generatorGrade_apply`,
  `presentation_relationGrade_apply`, `presentation_coefficients_apply`, `gen_presentation_idx`,
  `rel_presentation_ridx`, `D_presentation_apply` and `sumSlots_apply` specify the flattened
  grades and coefficient rows. This is an independent construction with no paper-equivalence
  claim. `StaircaseExamples` checks births at both sides of a join, repeated grades, summand
  separation, ordered rows `00, 11, 11, 00`, diagonal rows, zero sizes and final indices.

- Masked inverses of arbitrary interleavings of staircase presentations:
  `InterleavingComplexity.allowed` requires each nonzero compressed entry to have a fitting
  target occurrence for every source slot. `MatrixPair` requires both masks and two-sided
  inverses, and `compress` proves it for every interleaving when the slot count is positive.
  `CompressExamples` checks a non-permutation binary shear, a forbidden target slot, repeated
  births, one-slot families and the empty-summand case. This is an independent construction
  with no paper-equivalence claim.

- Expanding masked inverses to certificates: `InterleavingComplexity.expand` constructs an
  `ε`-interleaving from any `MatrixPair ε L N` when the slot count is positive, and
  `family_iff` combines this with `compress`. `ExpandShearExamples` checks a concrete
  non-permutation shear certificate at shift zero and all four equations as matrix equalities,
  and applies `expand` to its zero-shift pair. `ExpandShearPositiveExamples` checks the translated
  shear certificate at shift one and all four equations as matrix equalities, and applies `expand`
  to its positive-shift pair. `ExpandExamples` checks repeated slots, per-source-slot choices, and
  one-slot and zero-summand families.
  `ExpandBoundaryExamples` checks the doubled-shift equation at the grade boundary and empty
  presentation matrices at `s = 0`. This is an independent construction with no paper-equivalence
  claim.

- Witnessed threshold and one-sided distance gap:
  `TDA.Persistence.InterleavingComplexity.Gap` defines `AtRadius` and `dist` for the real-coordinate
  interleaving of the validated staircase presentations. For `0 < n`, `atRadius_iff` gives the
  exact threshold, `gap` proves the distance is `1` or `3` according to `InverseOK`, and
  `estimate_lt_three_iff` proves the one-sided estimate cutoff for `1 ≤ c < 3`. `GapExamples` checks
  the `n = 1` no-ban and single-forward-ban masks at radii `0`, `1`, `2` and `3`, both distances,
  the `c = 3, y = 3` interval endpoint, and the empty `n = 0` witness and zero distance. This is an
  independent construction with no paper-equivalence claim.

- Concrete presentation wire codes and polynomial-size SAT emission:
  `TDA.Persistence.InterleavingComplexity.Wire` parses rational presentation pairs, rejects
  zero denominators and ragged relation rows, accepts unreduced rational coordinates, and
  validates graded support through the existing validator. `encodePresentation` and
  `parse_encodePresentation` serialize and recover raw presentations exactly. `SyntaxOK` checks
  exactly three occurrences with distinct names; `maskOf` densely indexes arbitrary natural names,
  including distinct labels `0` and `2^64`, and
  `maskOf_none_iff`, `maskOf_of_syntax`, `maskOf_success_pos` and
  `maskOf_success_inverse_iff` certify the source syntax and reduction; `emit_iff` identifies
  positive emitted instances with satisfiable valid syntax. `parse_emitMask` and
  `validate_emitMask` certify the decoded staircase pair. `wireSize_emitMask_bound`,
  `wireSize_emit_none_le` and `wireSize_emit_bound` bound valid and malformed output by a fixed
  degree-sixteen polynomial; `wireSize_emit_bound_explicit` exposes coefficient `10^18` for
  direct client use. `WireExamples` checks empty and sparse-name formulas, repeated and
  shared names, malformed clause lengths including four occurrences, both grade-list denominators,
  unreduced coordinates, missing and ragged rows, support failure after parsing, zero generators
  and repeated grades. For the valid two-clause sparse-name input in
  `TDA.Persistence.InterleavingComplexityWireClientExamples`, the left staircase presentation has
  210,309,040 generator grades before the `PointCode` list is materialized. One recorded attempt to
  project the emitted `List PointCode` was stopped by the 3,500 MiB guard at 3,513 MiB; the runtime
  for this fixture remains unmeasured.
  This is an independent construction with no paper-equivalence claim.

- The rational presentation wire parser exposes its rational and point decoders, exact
  shape-and-denominator success condition, raw counts and grade/coefficient access equations.
  Parser facts are `parsePresentation_isSome_iff`, `parsePresentation_counts`,
  `parsePresentation_generatorGrade_eq`, `parsePresentation_relationGrade_eq`,
  `parsePresentation_coefficient_eq`, and `parse_counts`. The separate Frontier package adds
  matching pair-code encodings, the six-block certificate length and polynomial-time wire-shape
  and layout certificates.

- `TDAFrontier.Persistence.InterleavingComplexity.Support` implements the exact
  validator-backed `gradedSupportOK` predicate, characterizes it by successful parsing and both
  support checks, and certifies its list-length-bounded wire scan as polynomial-time. The raw
  signed cross-product comparison `shiftedRatCodeLE` is correct for positive denominators and is
  certified under the nested rational-code encoding.

- `TDAFrontier.Persistence.InterleavingComplexity.Certificate` implements the exact-length
  `wireCertificateCheck`. The TDA bridge `TDA.Persistence.InterleavingComplexity.decode_rowMajor_reads`
  records all six row-major wire offsets. `wireCertificateCheck_iff` identifies accepted wires
  with the six support and four matrix conditions of `ValidAt 1` on the decoded matrices, and
  `wireCertificateCheck_poly` certifies this exact checker under `encProd encPair encBits` to
  `encBool`.

- `TDAFrontier.Persistence.InterleavingComplexity.Membership` defines the total `verify`
  wrapper, proves its parser/checker/padding characterization and exact quadratic
  witness-length characterization, and establishes
  `problem ∈ NP encPair`. Proof-level fixtures cover empty, one-generator, repeated-generator,
  short-prefix, malformed-row, zero-denominator and unsupported-coefficient cases, including the
  corrected exact input/witness lengths 7/128, 349/245000 and 691/957728.

- `TDAFrontier.Persistence.InterleavingComplexity.Hardness` adds the injective
  `encMask` serialization for dimension-tagged Boolean masks and the stage carrier encodings.
  `denseNames_eq_distinctVars` and `denseFormula_matches_denseRelabel` identify the variable
  numbering of the library's `denseNames` and `denseFormula` with Frontier's first-occurrence
  relabeling; `emit_eq_emitMask_of_syntax` identifies the library's emitter `emit` on valid CNF
  syntax with the concrete mask emitter. The TDA bridge `denseFormula_index_eq_idxOf`
  exposes the index equation needed for that comparison.

- `TDAFrontier.Persistence.InterleavingComplexity.Hardness` proves `cnfToMask_poly`, a
  polynomial-time certificate for the library's total CNF-to-mask encoder `maskOf` from `encCNF` to
  `encOption encMask`. The TDA equations `tests_allowA_eq`, `tests_allowB_eq`, `tests_must_eq`,
  `corner_banF_eq` and `corner_banG_eq` state the masks of `tests` and `corner` at natural
  indices through `literalCode`, `testsAllowANat`, `testsAllowBNat`, `testsMustNat`,
  `cornerSlackNat`, `cornerBanFNat` and `cornerBanGNat`.

- `TDAFrontier.Persistence.InterleavingComplexity.Hardness` splits `emitMask` into
  `maskToBirthLists`, `relationRows` and `emitMaskLists` (`emitMask_eq_emitMaskLists`) and
  certifies each stage in polynomial time from the exact stage encodings
  (`maskToBirthLists_poly`, `relationRows_poly`, `emitMaskLists_poly`), with the encoded
  output-length bounds `maskToBirthLists_length_bound`, `relationRows_length_bound` and
  `emitMaskLists_length_bound` and fixtures in `MaskEmitterExamples`. The TDA equations `left_apply_nat` and `right_apply_nat` state the births
  of `left` and `right` at natural indices through `leftOffsetNat` and `rightOffsetNat`.

- `TDAFrontier.Persistence.InterleavingComplexity.Hardness` adds the total ordinary reduction
  `reduceSAT` with its polynomial certificate and exact membership equivalence, and proves
  `one_npComplete` for the witnessed coordinate 1-interleaving language of validated rational F₂
  presentation pairs under `encPair`, reduced from `EUThreeSAT`. The exact-distance promise
  `distancePromise` is the exact 1-versus-3 coordinate-distance promise on validated pairs under
  `encPair`; its total map
  `reduceSATPromise`, two distance lemmas and polynomial certificate prove
  `distancePromise_npHard` from `EUThreeSAT`. These complexity-class results live in the separate
  Frontier package under `frontier/`, which `TDA` does not import. `estimateCutoff_poly` certifies
  the strict rational test `e z < 3` for a polynomial-time estimator `e : PairCode → ℚ`
  (`ComputableInPolyTime e encPair encRat`). For an estimator `e` that runs in polynomial time
  and satisfies the one-sided bounds on every exact-distance promise pair for a factor
  `c : ℝ≥0∞` with `1 ≤ c < 3`, namely
  `1 ≤ ENNReal.ofReal (e z) ≤ c * 1` on the distance-1 side and
  `3 ≤ ENNReal.ofReal (e z) ≤ c * 3` on the distance-3 side, `estimator_separates` puts
  `distancePromise` in `PromiseP encPair`, and `estimator_implies_P_eq_NP` concludes
  `P enc = NP enc` for a supplied Boolean-list encoding
  `enc : α ↪ List Bool`. `HardnessExamples` checks
  malformed syntax, the eight-sign UNSAT formula, empty and sparse-label YES formulas, both
  producer equations, the fixed NO wire,
  and the cutoff.

- Unit-edge subdivision with independent collars: `TDA.Simplicial.Localization.mesh` subdivides a
  `Plan` (a complex of dimension at most two with positive edge weights and a positive collar
  depth) by replacing each edge with a path of unit segments and each triangle with its own
  collar of strip bands and a cone, on `Fin (vertices L)` with `vertices_eq`. `edgeEquiv`,
  `triEquiv` and `vertexEquiv` classify its edges, triangles and vertices by labels;
  `card_vertexFaces`, `card_edges`, `card_triangles`, `mesh_card_le`,
  `mesh_faces_eq_empty_iff`, `singleton_oldVertex_mem_iff` and `exists_edge_of_oldVertex_mem`
  give counts and the behaviour of old vertices, with `exists_not_oldVertex_of_triangle` and
  `pair_oldVertex_mem_iff` excluding old triangles and unsplit heavy edges; `perimEquiv`,
  `segment_perimEquiv`, `perimVertex_injective` and `perimVertex_eq_perimVertex` describe
  perimeters; `ringVertex_succ_ne` states that private ring vertices of distinct triangles
  differ. `ringVertex_succ_ne_centerVertex` states that each private ring vertex differs from
  every centre, and `centerVertex_injective` states that centres of distinct triangles differ.
  `ringVertex_succ_ne_pathVertex`, `ringVertex_succ_ne_oldVertex`,
  `ringVertex_succ_ne_perimVertex`, `centerVertex_ne_pathVertex`, `centerVertex_ne_oldVertex`
  and `centerVertex_ne_perimVertex` give the remaining separation from path, old and perimeter
  vertices. Public examples are
  `heavy_perimeter`, `heavy_vertices`, `heavy_vertexFaces`, `heavy_edges`, `heavy_triangles`,
  `heavy_old_faces`, `t012_side_two`, `t023_side_zero`,
  `kite_perimeter`, `kite_perimEquiv`, `kite_reversed`, `kite_segments`,
  `kite_collars_disjoint`, `edgePlan_counts`, `emptyPlan_zero`, `emptyPlan_one`,
  `isolated_stays`, `deep_perimeter`, `deep_vertexFaces`, `deep_edges`, `deep_triangles` and
  `deep_intermediate`.

- Unit-edge lift and the boundary identities for each collar, over `F = ZMod 2`:
  `TDA.Simplicial.boundaryMatrix_binary` and `TDA.Simplicial.boundary_apply_binary` express the
  binary boundary by incidence.
  `TDA.Simplicial.Localization.liftChain`, `liftCycle` and `liftFaces` repeat old edge and
  triangle coefficients on the segments and collar triangles of `mesh L`;
  `boundary_liftChain_oldVertex` and `boundary_liftChain_of_ne` give the vertex boundary of a
  lifted chain at vertex faces, `oldVertex_not_mem_edge` and `sum_liftChain_unused` show that an
  unused old label lies in no edge of the mesh, so the incidence sum there is zero, `lift_cost`
  preserves weighted support with unit weights, `lift_boundary` commutes with the boundary, and
  `lift_attainable` transfers attainability at every threshold.
  `boundary_segment`, `boundary_diagonal`, `boundary_radial`, `boundary_ring_of_lt`,
  `boundary_ring_last` and `boundary_spoke` list the triangles containing each edge of the mesh,
  with `perimSegment`, `perimSegment_val`, `existsUnique_perimSegment_eq`,
  `perimSegment_ne_segment` and `card_segment_cofaces` for segments; `lift_add_boundary_segment`,
  `lift_add_boundary_diagonal`, `lift_add_boundary_radial`, `lift_add_boundary_ring_of_lt`,
  `lift_add_boundary_ring_last` and `lift_add_boundary_spoke` give the coefficients of a lifted
  cycle plus the boundary of an arbitrary fine filling; `liftChain_segment`, `liftChain_private`,
  `liftCycle_val` and `liftFaces_apply` evaluate the lifts. Public examples are `fan_perimeter`,
  `fan_segment_orders`, `fan_multiplicity`, `fan_two_cancel`, `fan_three_odd`,
  `fan_outer_wraparound`, `fan_cap_values`, `fan_cap_cost`, `fan_standalone`, `fan_lift_cost`,
  `empty_lift_cost` and `unused_vertex`.

- Rounding below the depth of a collar subdivision over `F = ZMod 2`.
  `TDA.Simplicial.Localization.round_cost` bounds the weighted residual of a base filling
  by the unit-weight residual of the fine filling. `collar_iff` equates attainability on the
  weighted base and unit-weight mesh at every threshold strictly below the collar depth.

- Exact support-threshold transfer in `TDA.Simplicial.Localization.Transfer`. `plan P` uses
  `Patch.complex P`, the `weights P` edge costs and collar depth `3*r+1`. `unit_iff` identifies
  every fine unit threshold with residual support at three times the Hamming weight, and
  `threshold_iff` gives the exact threshold transfer. For positive `d`, `gap_iff` preserves
  multiplicative gap inequalities; `mesh_faces_card_le` bounds all stored faces, including
  the pad. `TDA.Simplicial.Localization.TransferExamples` checks
  `TDA.Simplicial.InternalTransferExamples.cyclic_successor_wraps`,
  `TDA.Simplicial.InternalTransferExamples.empty_system_unit_zero`,
  `TDA.Simplicial.InternalTransferExamples.one_occurrence_zero_class`,
  `TDA.Simplicial.InternalTransferExamples.unsupported_row_unit_minimum`,
  `TDA.Simplicial.InternalTransferExamples.repeated_occurrences_unit_minimum`,
  `TDA.Simplicial.InternalTransferExamples.equal_factor_endpoints`,
  `TDA.Simplicial.InternalTransferExamples.three_to_two_equality` and
  `TDA.Simplicial.InternalTransferExamples.unsupported_mesh_faces_bound` for wraparound,
  zero, threshold, equality and face-count cases.

- Port complex face indices: `TDA.Simplicial.Patch.Edge P` tags the row edges, the shell and
  port edges of each column and the padding edges, and `edge P` gives their vertex pairs;
  `edge_card` and `edge_mem` make each a two-vertex face. `edge_injective` and `tri_injective`
  show that the tags are duplicate free; `edgeEquiv` and `triEquiv` enumerate the one- and
  two-dimensional faces with forward equations `edgeEquiv_val` and `triEquiv_val`.
  `card_face_zero`, `card_face_one`, `card_face_two` and `faces_card` count the faces by
  dimension and in total. The ring lemmas `gapRing_injective`, `collarRing_injective`,
  `rowRing_injective`, `gapRing_disjoint_collarRing` and `collarRing_disjoint_rowRing` of the
  port complex are public. `cycNext_ne_self` states that cyclic successor has no fixed point on
  any `Fin (n + 3)`.

- Port complex edge stars: `TDA.Simplicial.Patch.incident P e t` holds when the vertex pair of
  the edge label `e` lies in the triangle `t`. `row_incident_iff` places the row edge `(i, h)`
  exactly in the port faces `portFace P j s h` of the list positions with
  `(P.rows j).get s = i`, and `rowStarEquiv` with `rowStarEquiv_val` makes this a bijection;
  `edge_row`, `rowEdge_eq_pair`, `stripEdge_inner_eq_rowEdge` and `tri_portFace` fix the vertex
  order. `privateStar P j e` names the two triangles on an edge of column `j`;
  `privateStar_incident_iff` and `private_incident_iff` classify these stars and
  `pad_incident_iff` the padding stars. `adjacent P j` joins distinct triangles
  of column `j` sharing an edge of that column, and `connected` joins any two of them. The ring
  disequalities `gapRing_ne_collarRing`, `gapRing_ne_rowRing` and `collarRing_ne_rowRing` are
  public.

- Explicit simplex stream for sparse port inputs: `TDA.Simplicial.Patch.Sparse` stores the
  row count and column occurrence lists. `emit` writes sorted vertex, edge and triangle
  records in row, column and pad order. `emitColumnPorts_nil`, `emitColumnPorts_cons`,
  `emitColumns_nil`, `emitColumns_cons` and `emit_eq` expose its occurrence and column
  recursion. `emit_ids` bounds each record's sorted IDs; `decoded_nodup` proves the decoded
  face list has no duplicates, and `decoded_faces` equates its `toFinset` with the faces
  of `complex s.ports` after relabelling by `Fin.val`. `emit_length` gives the exact record count.

- Tagged serialization and linear charge bounds for sparse port streams in
  `TDA.Simplicial.Patch.WordCost`. `parseWire_serialize`, `run_fst`, `run_columnCount`, and
  `run_wire_roundtrip` connect the parser and stream to `emit`;
  `parseRecord_encodeRecord_append` gives the record parser roundtrip with an appended suffix;
  `run_wire_length` counts
  record tags and vertex words. For declared rows `r`, columns `c`, and occurrences `N`,
  `run_work_exact` gives the exact word-operation count of `(run s).2`,
  `476 * r + 2483 * c + 5592 * N + 490`. `run_work_eq_runEval_work_add_seven` states that this
  returned work is seven more than `(runEval s).work`. Under the premise `rows.length = k`,
  `emitColumnCounted_work` gives exact column work `3333 * k + 1217` and
  `emitColumnCounted_value` equates the counted output to `emitColumn`'s record list. Row emission,
  column recursion, serialization, and top-level work are evaluated from counted primitives under
  the module's unit table. `decodeRankCounted` reads the retained column count and subtracts the
  oracle answer; `decodeRankCounted_value` equates its value with `decodeRank`, and
  `decodeRankCounted_work` gives its exact work `4`. The work conjunct of
  `run_correctness` includes that counted decoding step and excludes the oracle's computation.
  This is a count of word operations under the unit table, not a machine-model running time. The
  public `run_work_bound` constant, the `linear_work` witness, and the work conjunct of
  `run_correctness` use `16384`; `run_word_bound` keeps the separate `4096` numeric-word envelope.
  For one column with 20 occurrences, the returned work plus the counted decoder work is
  `115293 > 4096 * 24 = 98304`, so the earlier constant is insufficient. The evaluator retains
  column and occurrence counts without a second indexed mass traversal. `oracle_decode` applies
  `recover_rank` to the retained count. `run_correctness` proves the face-set, parser and
  work facts unconditionally, and uses the single ordinary F₂ `beta2` answer contract to decode
  the matrix rank for that same duplicate-free emitted complex.

- Port incidence systems for finite vertex-cover instances:
  `TDA.Persistence.Morse.Optimal.PortGraph` defines `Graph` with vertex positions and a
  duplicate-free list of edges with strictly increasing endpoints; `covers` states that a vertex
  set meets every edge.
  `columnLabelEquiv` and `rowLabelEquiv` enumerate vertex/edge columns and vertex/incidence rows.
  `ports` records one vertex-row occurrence per vertex column, two incidence-row occurrences in
  each endpoint vertex column, and the two incidence rows plus two copies of each endpoint vertex
  row in each edge column. `vertexCol_val`, `edgeCol_val`, `vertexRow_val`, `incidenceRow_val`,
  `endVertex_zero` and `endVertex_one` give the label values. `mass_ports` gives total mass
  `n + 10 * edges.length`; `vertexRow_count_vertexCol`, `vertexRow_count_edgeCol`,
  `incidenceRow_count_vertexCol` and `incidenceRow_count_edgeCol` give exact occurrence counts;
  `rowHits_card` counts incident triangles in a fixed column by row occurrences.
  `PortGraphExamples` checks `empty_graph_shape`, `isolated_vertex_shape` and
  `isolated_vertex_boundary_hit`; `single_edge_shape`, `single_edge_vertex0_ports`,
  `single_edge_vertex1_ports`, `single_edge_edge_ports`, `single_edge_left_incidence_vertex_hits`,
  `single_edge_left_other_vertex`, `single_edge_left_incidence_edge_hit`,
  `single_edge_right_vertex_hits`, `single_edge_right_other_vertex`,
  `single_edge_right_incidence_edge_hit` and `single_edge_vertex_row_edge_hit`; and
  `triangle_graph_shape` with mass 33.

- Propagation through connected port triangle patches in
  `TDA.Persistence.Morse.Optimal.Propagation`: `Spread` assigns depth zero to a first triangle
  and gives every other triangle a private edge to a lower-depth triangle. `spread_exists`
  proves a spread exists, and `peel_of_phases` propagates each first removal through a column patch
  while ordering row-edge hits by phase and identifying exactly the skipped first triangles.
  `PropagationExamples.emptyColumn_peel`, `singlePort_peel`, `singlePort_row_hits`,
  `repeatedPort_row_faces`, `repeatedPort_no_start`, `repeatedPort_peel`, `twoColumns_peel`,
  `twoColumns_row_hits`, `zeroByZero_pad_peel`, `positiveRowsZeroColumns_pad_peel` and
  `positiveRowsZeroColumns_no_row_hits` cover empty and repeated row entries, two columns and
  both pad-only zero-column cases.

- Vertex covers from arbitrary acyclic matchings on rooted port complexes, in
  `TDA.Persistence.Morse.Optimal.Reverse`: `chargeVertex` assigns each column triangle to its
  vertex column or the first endpoint of its edge column, and `cover_of_matching` returns a
  vertex cover whose size is at most the missed-triangle count. `ReverseExamples` checks the
  two-hit middle incidence and the three-hit endpoint-incidence rows of a path, the two-miss
  lower bound for the 3-cycle, the empty graph with its padding triangle and empty matching, and
  the first-endpoint charge.
  Fixtures: `TDA.Persistence.Morse.Optimal.ReverseExamples.path_middle_incidence_hits`,
  `TDA.Persistence.Morse.Optimal.ReverseExamples.path_edge01_incidence_three_hits`,
  `TDA.Persistence.Morse.Optimal.ReverseExamples.path_empty_matching_has_cover`,
  `TDA.Persistence.Morse.Optimal.ReverseExamples.triangle_cycle_two_misses`,
  `TDA.Persistence.Morse.Optimal.ReverseExamples.emptyGraph_only_pad_triangle`,
  `TDA.Persistence.Morse.Optimal.ReverseExamples.emptyGraph_empty_matching_returns_empty_cover` and
  `TDA.Persistence.Morse.Optimal.ReverseExamples.edgeColumn_charge_first_endpoint`.

- Vertex covers give peeling orders and acyclic matchings in
  `TDA.Persistence.Morse.Optimal.Forward`. For each graph `G`, finite vertex set `S` and
  `h : covers G S`, `cover_peel G S h` produces a peel with exactly `S.card` skipped triangles,
  and `cover_matching G S h` provides an acyclic matching `R : Rel (target G)` with
  `pairs (target G) R + S.card = capacity G`. The construction processes selected vertex
  columns, edge columns and remaining vertex columns in three phases, including the padding
  triangle in the capacity. The pinned fixtures
  `TDA.Persistence.Morse.Optimal.ForwardExamples.empty_graph_case`,
  `TDA.Persistence.Morse.Optimal.ForwardExamples.isolated_empty_cover_case`,
  `TDA.Persistence.Morse.Optimal.ForwardExamples.isolated_singleton_cover_case`,
  `TDA.Persistence.Morse.Optimal.ForwardExamples.single_edge_left_cover_case`,
  `TDA.Persistence.Morse.Optimal.ForwardExamples.single_edge_right_cover_case`,
  `TDA.Persistence.Morse.Optimal.ForwardExamples.single_edge_both_cover_case` and
  `TDA.Persistence.Morse.Optimal.ForwardExamples.triangle_two_vertex_cover_case` exercise the
  empty graph, isolated vertex, both endpoint choices, a nonminimum K₂ cover and the triangle.

- Exact pair thresholds and transfer optimality in `TDA.Persistence.Morse.Optimal.Threshold`.
  `cover_iff_reaches` equates a cover of size at most `k` with reaching `capacity G - k` for every
  natural budget, `exists_optimal_matching` proves global maximum attainment, and
  `optimal_pair_count` proves the existence of a minimum cover with the exact equality
  `pairs (target G) R + S.card = capacity G`. The fixtures
  in `ThresholdExamples` check the four-pair empty graph, capacities `4`, `253`, and `658`, the
  zero-budget cases, the K₂ optimum `capacity - 1`, the triangle optimum `capacity - 2`, and
  capacity and above-capacity budgets. The pinned fixtures are
  `TDA.Persistence.Morse.Optimal.ThresholdExamples.accepted_graph_capacities`,
  `TDA.Persistence.Morse.Optimal.ThresholdExamples.empty_graph_optimal_pair_count`,
  `TDA.Persistence.Morse.Optimal.ThresholdExamples.empty_graph_threshold_zero`,
  `TDA.Persistence.Morse.Optimal.ThresholdExamples.single_edge_threshold_zero`,
  `TDA.Persistence.Morse.Optimal.ThresholdExamples.single_edge_threshold_one`,
  `TDA.Persistence.Morse.Optimal.ThresholdExamples.triangle_threshold_zero`,
  `TDA.Persistence.Morse.Optimal.ThresholdExamples.triangle_threshold_one`,
  `TDA.Persistence.Morse.Optimal.ThresholdExamples.triangle_threshold_two` and
  `TDA.Persistence.Morse.Optimal.ThresholdExamples.named_graph_capacity_boundaries`.

- Bridge ordinary acyclic matchings on each rooted graph target to the constant-grade finite
  input checker in `TDA.Persistence.Morse.Optimal.Checker`. The equivalence covers arbitrary
  matchings, a second statement characterizes checker certificates by their critical-position
  count, `input_face_card_bounds` exposes the input's face-card range, and
  `input_faces_targetImage` identifies the emitted face set with the rooted target.
  `CheckerExamples` checks the K₂ threshold boundary 252/253, a 588-critical-position one-spoke
  certificate, reversed and duplicate pairs, an invalid rank, and the empty-graph thresholds
  0/4/5. Public theorem statements and checked fixtures are listed in `docs/api.md`.

- `RationalPresentationInput.validateInput_eq_ok_of_support` proves that support conditions for
  both raw matrices make `validateInput` return their corresponding validated pair. The
  algebraic-certificate client uses this bridge to construct an accepted shift-one bit list
  from a fresh presentation, recover its validated pair and interleaving, and evaluate the
  Morse matching checker on valid and invalid fresh data.

- `RationalDiagram.offDiagonalBarPosition` maps each filtered off-diagonal occurrence back to
  its position in the input `finiteBars` list. `offDiagonalBarPosition_get` preserves the bar
  value, and `offDiagonalBarPosition_injective` keeps repeated occurrences at distinct input
  positions. `TDA.Persistence.ThresholdMatchingClientExamples` exercises this bridge with the
  checked threshold-bottleneck witness. The component-value bridge is
  `thresholdBottleneck_value_eq_max_of_len_eq`. It identifies the
  reported value with the checked witness threshold when essential-list lengths are equal.

- Serialize rooted graph targets as natural-number face lists and pair-count thresholds in
  `TDA.Persistence.Morse.Optimal.Wire`. `decodeFaces` checks sortedness, face sizes and finite-input
  validity; `morseYes` is the exact finite-input matching checker predicate. `toWire_iff` equates
  acceptance with a vertex cover of size at most the requested budget, and `toWireRaw` bridges
  natural-number graph data to the indexed graph emitter. Exact face-count theorems and fixtures
  cover empty, isolated-vertex and one-edge graphs, malformed face lists, threshold boundaries,
  the padding triangle and maximal root spokes. Pinned declarations are
  `TDA.Persistence.Morse.Optimal.decodeFaces_toWire`,
  `TDA.Persistence.Morse.Optimal.toWire_faces`,
  `TDA.Persistence.Morse.Optimal.toWire_threshold`,
  `TDA.Persistence.Morse.Optimal.toWire_iff`,
  `TDA.Persistence.Morse.Optimal.toWireRaw_eq_toWire`,
  `TDA.Persistence.Morse.Optimal.toWireRaw_faces`,
  `TDA.Persistence.Morse.Optimal.toWireRaw_threshold`,
  `TDA.Persistence.Morse.Optimal.rootId_eq`,
  `TDA.Persistence.Morse.Optimal.capacity_eq`,
  `TDA.Persistence.Morse.Optimal.toWire_ids_le_root`,
  `TDA.Persistence.Morse.Optimal.toWire_face_length_bounds`,
  `TDA.Persistence.Morse.Optimal.toWire_vertices_count`,
  `TDA.Persistence.Morse.Optimal.toWire_edges_count`,
  `TDA.Persistence.Morse.Optimal.toWire_triangles_count`,
  `TDA.Persistence.Morse.Optimal.toWire_record_count`,
  `TDA.Persistence.Morse.Optimal.toWire_id_count`,
  `TDA.Persistence.Morse.Optimal.input_pad_is_triangle` and
  `TDA.Persistence.Morse.Optimal.input_spoke_is_maximal`. Fixtures are
  `TDA.Persistence.Morse.Optimal.WireParserExamples.empty_list_parses_and_accepts_zero`,
  `TDA.Persistence.Morse.Optimal.WireParserExamples.empty_list_threshold_one_rejected`,
  `TDA.Persistence.Morse.Optimal.WireParserExamples.malformed_faces_rejected`,
  `TDA.Persistence.Morse.Optimal.WireParserExamples.closure_and_order_failures_rejected`,
  `TDA.Persistence.Morse.Optimal.WireParserExamples.fixed_malformed_wire_not_yes`,
  `TDA.Persistence.Morse.Optimal.WireGraphExamples.empty_graph_wire_sizes`,
  `TDA.Persistence.Morse.Optimal.WireGraphExamples.isolated_vertex_wire_sizes`,
  `TDA.Persistence.Morse.Optimal.WireGraphExamples.edgeless_graphs_accept_zero`,
  `TDA.Persistence.Morse.Optimal.WireGraphExamples.single_edge_wire_sizes`,
  `TDA.Persistence.Morse.Optimal.WireGraphExamples.single_edge_thresholds_and_answers`,
  `TDA.Persistence.Morse.Optimal.WireGraphExamples.single_edge_raw_wire_bridge` and
  `TDA.Persistence.Morse.Optimal.WireGraphExamples.single_edge_rooted_face_facts`; statements
  and fixtures are also listed in `docs/api.md`.

- Interval components as classes of active tokens, in `TDA.Reeb.Complexity.Tokens`.
  `support`, `Active`, `link` and `Parts` give, for each open interval, the incidence classes
  of the vertex and arc tokens whose support lies in its envelope.
  `support_inl_le_envelope_iff` and `support_inr_le_envelope_iff` characterize active vertex and
  arc tokens, `link_iff` characterizes `link` by incidence, `isEmpty_parts` covers empty
  intervals, and `mk_eq_mk_iff` equates class equality with reachability through active tokens.
  `push` with `push_mk`, `push_id` and `push_comp` gives the inclusion maps, and `moveEq` with
  `moveEq_mk`, `moveEq_symm_mk` and `moveEq_eq_push` identifies the classes of intervals with
  equal envelopes.

- Bounded Boolean reachability on active tokens, in `TDA.Reeb.Complexity.Reach`.
  `activeBit` uses natural-number endpoint positions, with `activeBit_iff` and
  `activeBit_roundCell_iff` connecting its result to token support and rounded cells.
  `reachSeed` records active equality and incidence, `reachStep` adds one pivot, and
  `reachTable` folds the first `min k (tokens L).length` pivots in the order of `tokens L`.
  `reachTable_zero`, `reachTable_succ`, `reachTable_seed_entry` and `reachStep_entry`
  specify the seed and one-pivot equations. `reachTable_shape`, `reachTable_inactive_entry`
  and `reachTable_entry_symm` specify the table; `linkedBit` reads its final entry, with
  `linkedBit_iff` identifying true entries with equality in `Parts` and `linkedBit_symm`
  proving symmetry. Fixtures cover zero tokens, inactive vertices, an isolated vertex,
  parallel arcs and a multi-pivot path.

- Volume sources (#1784): `docs/math/references.md` registers background entries
  `Obayashi18-VoR` (profile **U**) and `Obayashi17-1712.05103` (**AR**, exact arXiv version
  unresolved) from bibliographic metadata only. `Obayashi23-VoR` (**CC4**) has an original,
  located background summary; its CC BY 4.0 notice and third-party credit-line scope are
  recorded.

- Natural identification of active-token classes with the existing finite-data component
  cosheaf, in `TDA.Reeb.Complexity.TokenEquiv`. `partsEquiv` identifies `Parts S L I` with
  `(L.data.toCosheaf S).obj I` for every open interval, and `partsEquiv_natural` commutes with
  every interval inclusion. `partsEquiv_vertexLabel`, `partsEquiv_arcLabel`,
  `partsEquiv_symm_vertexLabel` and `partsEquiv_symm_arcLabel` give the representative equations
  for the existing vertex and edge labels. The `TokenEquivExamples` fixtures check gap, star,
  union, top, tail and bottom cases, including `n = 0` with zero and two isolated vertices.

## v0.7.1

Published 2026-12-25. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.7.1)
· [Versioned API guide](https://github.com/uda-lab/tda-lib/blob/v0.7.1/docs/api.md).

Lean: `leanprover/lean4:v4.35.0`, as in v0.7.0. All v0.7.0 modules and theorem pins
retain their names. See the release notes for migration and review details.

- Two-level Reeb flags for finite simple graphs: `Complexity.Adj` stores a positional Boolean
  adjacency table, and `edgePairs` enumerates its true upper-triangle entries in lexicographic
  order. `mem_edgePairs`, `edgePairs_nodup` and `edgePairs_length_le` specify its contents;
  `flagPairEquiv` identifies `2 * d` positions with `Fin d × Fin 2`, including `d = 0`.
  `levels01` and `flags` give exact two-level incidence data with `n` low vertices, `d` high
  vertices and `2*d` flags; `levels01_q_zero`, `levels01_q_one`, `flags_verts_zero`,
  `flags_verts_one`, `flags_arcs`, `flagIndex_val`, `flags_left_eq` and `flags_right_eq` state
  the exact counts and endpoints. `flagsHomOfEquiv`, `edgeIndexEquiv` and `sideEquiv` define
  map transport; `flagsHomOfEquiv_bijective`, `flagsHomOfEquiv_flagIndex` and `flags_iff`
  characterize the induced maps and graph isomorphisms. The acceptance fixtures are
  `emptyGraph_sizes`, `singletonGraph_sizes`, `empty_not_iso_singleton`, `reversal_adj`,
  `reversal_sameAdj`, `reversal_sizes`, `reversal_flag_swap`, `reversal_left_comm_zero`,
  `reversal_right_comm_zero`, `reversal_left_comm_one`, `reversal_right_comm_one`,
  `path_edge_count`, `triangle_edge_count`, `path_sizes`, `triangle_sizes`,
  `path_repeated_low_endpoint` (two distinct flags both have low endpoint `1`) and
  `path_not_iso_triangle`.

- Constructible heights on carriers in any universe: `RGraph.IsConstructibleHeight f` for
  `f : C(X, ℝ)` with `X : Type u`, with the data `RGraph.HeightPresentation`,
  `isConstructibleHeight_iff_nonempty`, `IsConstructibleHeight.presentation` and, for `X : Type`,
  `isConstructibleHeight_iff`; constructible heights `isConstructibleHeight_height`,
  `IsConstructibleHeight.ulift` and `isConstructibleHeight_of_isEmpty`. The universe-`0` Reeb graph
  `RGraph.reebGraphOfHeight` with `reebQuotientHomeomorphReebGraphOfHeight`,
  `height_reebQuotientHomeomorphReebGraphOfHeight`, `isoOfHomeomorph`,
  `reebGraphOfHeightIsoOfHomeomorph` and, for `X : Type`, `reebGraphOfHeightIso`, built from
  `HeightPresentation.data`, `graph`, `graphHomeomorph`, `height_graphHomeomorph`,
  `quotientHomeomorph`, `height_quotientHomeomorph` and `intervalComponentsIso`.
  `RGraph.constructibleHeightDistance` for carriers in any two universes, with
  `constructibleHeightDistance_congr`,
  `constructibleHeightDistance_eq_constructibleInterleavingDistance`,
  `constructibleHeightDistance_eq_interleavingDistance` and `constructibleHeightDistance_le_edist`.
  Supporting declarations: `FiniteReebData.shrink`, `shrinkHomeomorph` and
  `height_shrinkHomeomorph`; `CylinderPresentation.realizationHomeomorph`,
  `height_realizationHomeomorph`, `ulift`, `uliftHomeomorph` and `height_uliftHomeomorph`;
  `ReebQuotient.mapHomeomorph`, `mapHomeomorph_mk` and `height_mapHomeomorph`;
  `Interleaving.whiskerRight`, `Interleaving.ofFullyFaithful`,
  `interleavingDistance_comp_of_fullyFaithful`, `interleavingDistance_comp_uliftFunctor`,
  `intervalComponentsIsoOfHomeomorph` and `intervalComponentsULiftIsoOfHomeomorph`. Graph-PL
  heights on `V : Type u` with `[Finite V]`: `GraphPL.isConstructibleHeight_plHeight`,
  `GraphPL.constructibleHeightDistance_plHeight_le` (vertex budget `|h v - g v| ≤ ε`),
  `GraphPL.constructibleHeightDistance_plHeight_le_edist`, and for `V : Type`
  `GraphPL.reebGraphOfHeightPlHeightIso` and `GraphPL.constructibleHeightDistance_plHeight`.
  Public examples in `TDA.Reeb.Examples.ConstructibleHeight` are `parallelHeight`,
  `singleHeight`, `parallelHeightUp`, `isConstructibleHeight_parallel`,
  `isConstructibleHeight_single`, `isConstructibleHeight_parallelUp`,
  `constructibleHeightDistance_parallel_single`, `constructibleHeightDistance_parallelUp_single`
  and `constructibleHeightDistance_empty`, and in
  `TDA.Mapper.GraphPLConstructibleHeightExamples` are `pathUp`, `lowHeights`, `highHeights`,
  `pathUp_le_one` and `pathUp_le_edist`.
- Finite merge trees on a rational grid: `Complexity.Merge` stores label counts per level, the
  maps one level up and a single top label, with `Merge.layers` as layer data. `width`, `hop` and
  `advance` (with `advance_refl`, `advance_of_eq`, `advance_hop`, `advance_trans`,
  `advance_succ`) describe the label maps between stages; `stage` counts the grid heights `x`
  with `x < t` for `Cut.strict` and `x ≤ t` for `Cut.closed` (`stage_val`, `stage_strict_val`,
  `stage_closed_val`, `stage_mono`), and `tree` is the set-valued functor on `ℝ` (`tree_obj`,
  `tree_map`, `tree_map_cast`). `SetInterleaving` is the interleaving over the strong flow
  `setFlow` of real translation on `ℝ ⥤ Type`, with fibre components `toFun`, `invFun`, the
  pointwise equations `toFun_naturality`, `invFun_naturality`, `invFun_toFun`, `toFun_invFun`,
  the constructor `ofPointwise` (`ofPointwise_toFun`, `ofPointwise_invFun`), and `TreeAt` for
  trees. Fixtures in `TDA.Reeb.Complexity.Examples` cover a single point, an empty first level,
  two branches merging at a level, a composite of two hops, the zero radius, the flow laws on
  `TreeAt` (`treeAt_zero_iff`, `treeAt_symm`, `treeAt_trans`) and a pointwise radius-one
  interleaving of distinct trees.

- Changing the cut of finite merge trees: `Complexity.stage_window` gives one window of
  perturbations turning closed stages into strict stages to the right and strict stages into
  closed stages to the left at `t`, `t + ε` and `t + ε + ε`, and `Complexity.treeAt_cut_iff`
  states that strict and closed merge-tree interleavings exist at the same radii. Fixtures in
  `TDA.Reeb.Complexity.Examples` (`window_at_levels`, `window_near_level`, `window_terminal`,
  `point_treeAt_zero_cuts`, `stay_bornLate_cuts`, `stay_pair_cuts`) cover grid heights, times
  near a level, the terminal ray, radius zero, a pair of trees with an empty level and a lower
  birth tied with an upper merge after the shift.

- Four-level bucket diagrams in `TDA.Reeb.Complexity.Buckets`: `early` and `late` group atom
  positions at heights 3 and 4 on `levels0345`, respectively. `fits_of_treeAt` extracts a
  commuting atom bijection and group function (`Fits`) from a strict radius-one interleaving.
  The strict stage formulas are `levels0345_stage_val`, `stage_levels0345_of_le_zero`,
  `stage_levels0345_atoms`, `stage_levels0345_three_four`, `stage_levels0345_four_five`, and
  `stage_levels0345_of_five_lt`. The structure maps in fibre coordinates are given by
  `earlyAtoms_map`, `earlyGroups_map_earlyAtoms`, `earlyGroups_map`, `lateAtoms_map`,
  `lateGroups_map_lateAtoms`, `lateGroups_map`, `empty_map`, and `root_map`.

- Strict bucket interleavings: `earlyEval` and `lateEval` evaluate atom positions at positive
  times, with cases `earlyEval_atoms`, `earlyEval_groups`, `earlyEval_root`, `lateEval_atoms`,
  `lateEval_groups`, and `lateEval_root`. Structure maps preserve the evaluations
  (`earlyEval_map`, `lateEval_map`), which are surjective for `Filled` buckets
  (`earlyEval_surjective`, `lateEval_surjective`). The witness `ofFits` uses a commuting atom
  bijection and group function, with component formulas `ofFits_toFun` and `ofFits_invFun`.
  For filled buckets, `treeAt_of_fits` gives a strict radius-one interleaving from `Fits`,
  and `bucket_iff` gives the equivalence.

- Normal intervals on Reeb grids in `TDA.Reeb.Complexity.Cells`: endpoint positions
  (`cellEndpoint_zero`, `cellEndpoint_level`, `cellEndpoint_last`, `cellEndpoint_strictMono`),
  envelope representatives (`view_normal`, `envelope_cell`, `view_injective`), Boolean
  inclusion (`cellLE_spec`), and lexicographic enumeration (`mem_cells`, `cells_nodup`,
  `cells_length_le`). The rational grid expansion `around` has real range
  `around_range` and one- and two-step height bounds `around_count_le` and
  `around_around_count_le`. The envelope identities `envelope_refine`, `envelope_shift`
  and `envelope_shift_twice` handle refinement and one or two shifts. The rational
  radius conversion satisfies `eps_doubleRadius`, and `roundCell_spec` identifies
  rational cell rounding with the envelope of the thickened real interval.

- Common-grid Reeb and merge input in `TDA.Reeb.Complexity.Wire` adds `FractionCode`,
  `DiagramCode`, `IsoCode`, `DecisionCode`, the readers `readPair`, `readR` and `readM`,
  and the writers `writePair` and `writeDecision`. Membership in `isoProblem`, `reebProblem`
  and `mergeProblem` is characterized by `mem_isoProblem_iff`, `mem_reebProblem_iff`
  and `mem_mergeProblem_iff`. The round trips are `readPair_writePair`, `readR_writeDecision`
  and `readM_writeDecision`. `validMerge` is the bit `(readM x).isSome` (`validMerge_eq_isSome`),
  and `readR_of_readM` recovers the same decoded layers and radius. The exact input counts are
  `readPair_counts`, `readR_counts` and `readM_counts`. Component results are
  `WireFraction.readGrid_write`, `WireFraction.readRadius_write`, `WireDiagram.read_write`,
  `WireDiagram.read_counts`, `WireDiagram.layers_of_asMerge` and `WireDiagram.asMerge_layers`.

- Rooted complexes and lifted peeling orders: `TDA.Persistence.Morse.Optimal.rooted` adds a
  root, all singletons and a spoke from each old label to a relabelled `FiniteComplex`, with
  `mem_rooted_faces`, `rootedTriEquiv`, `rootedTriEquiv_apply_val`, `subset_rootedTriEquiv_iff`,
  `rooted_card_le` and `card_rooted_vertices`. `Peel`, `Peel.chosen_injective` and `skipped`
  describe peeling orders of the triangles, and `lift_peel` lifts one to an acyclic matching of
  the rooted complex with `pairs + skipped = n + #triangles`. Public examples are
  `rooted_emptyC_faces`, `rooted_emptyC_vertices`, `emptyPeel_lift`, `trianglePeel_lift`,
  `twoTri_no_shared_choice`, `rooted_twoTri_label_four`, `rooted_twoTri_triangles`,
  `twoPeel_skipped`, `twoPeel_lift` and `simplexPeel_lift`.
- Rational common-grid Reeb layers: `Complexity.Grid` stores strictly increasing rational
  heights, `Complexity.Layers` stores finite vertex and arc labels with endpoint maps, and
  `Grid.real` and `Layers.data` construct the corresponding real critical values and finite
  incidence data. `IsoYes`, `isoYes_iff`, and `isoYes_iff_bijective` characterize common-grid
  slice isomorphisms, while `ReebAt` and `reebAt_iff` characterize geometric interleavings at
  the specified radius. The fixtures cover the one-level vertex counts 0, 1 and 2, plus
  parallel arcs versus a single arc. Their public results are
  `TDA.Reeb.Complexity.Examples.oneLevel_isoYes_iff_eq`,
  `TDA.Reeb.Complexity.Examples.oneLevel_reebAt_zero_iff_eq`,
  `TDA.Reeb.Complexity.Examples.parallelSwap_square`,
  `TDA.Reeb.Complexity.Examples.parallelSwap_ne_id`,
  `TDA.Reeb.Complexity.Examples.parallel_gap_components`,
  `TDA.Reeb.Complexity.Examples.single_gap_components`,
  `TDA.Reeb.Complexity.Examples.parallel_not_iso_single`, and
  `TDA.Reeb.Complexity.Examples.parallel_not_reebAt_single`.

- Pair counts of acyclic matchings on finite complexes: `TDA.Persistence.Morse.Optimal` defines
  `FaceOf`, `Rel`, `pairs`, `lowerCount`, `missed` and `reaches`, with `pairs_eq_lowerCount`,
  `lowerCount_one_add_missed`, `lowerCount_zero_add_one_le` and `critical_add_two_mul_pairs`.
  Public examples are `emptyZero_reaches_iff`, `emptyTwo_reaches_iff`, `emptyTwo_card_vertices`,
  `point_reaches_zero`, `point_not_reaches_one`, `segment_reaches_one`,
  `segment_not_reaches_two`, `triangle_reaches_three`, `triangle_not_reaches_four`,
  `triangle_empty_missed`, `loop_reaches_two` and `loop_not_reaches_three`, on the fixture
  complexes `emptyZero`, `emptyTwo`, `point`, `segment`, `triangle` and `loop`.
- Fixed-zero space translations on sheaves induce strong flows
  (`TDA.Sheaf.SpaceTranslation.toFlow`);
  `TDA.Sheaf.SpaceTranslation.interleavingEquiv` identifies the witnesses, and
  `TDA.Sheaf.SpaceTranslation.interleavingDistance_eq_interleavingDist` equates the extended
  distances. The generic `TDA.Sheaf.SpaceTranslation.interleavingDistance_triangle` and the
  ray and orthant results
  (`TDA.Stability.rayTranslation_zero_fixed`,
  `TDA.Stability.raySheafInterleavingDistance_triangle`,
  `TDA.Stability.orthantTranslation_zero_fixed`,
  `TDA.Stability.orthantTranslation_interleavingDistance_triangle`) state the normalization
  and triangle laws. A Sierpiński fixture checks a translation that does not satisfy it.

- Real-band convolution gives `TDA.Sheaf.BandConvolution.bandOpFlow` on the opposite
  bounded-below derived category of sheaves of modules on the real line.
  `bandOpFlow_unit` identifies its unit with the opposite augmentation,
  `bandWitnessEquiv` identifies the witnesses at each radius, and
  `distance_eq_bandOpFlow` identifies the extended distances.

- Sparse patch coordinates: `TDA.Simplicial.Patch.Ports` stores each column as a list of row
  indices, retaining repeated positions. `columnStart`, `code` and its `code_injective`,
  `code_row`, `code_pole`, `code_rim`, `code_collar` and `code_pad` results give labels in
  `Fin (size P)`. `mat` stores occurrence counts modulo two;
  `mat_apply_eq_ite_of_nodup` and `mat_mulVec_eq_sum_occurrences` expose its entry and product
  formulas.
- Prescribed binary dot products for ordinary three-literal satisfiability:
  `InterleavingComplexity.Formula` and `Sat` describe signed occurrences and satisfaction;
  `OneTest` and `Feasible` describe matrix support and prescribed product entries over
  `F = ZMod 2`. The executable `tests` builds the masks, and `tests_iff` proves feasibility
  is equivalent to satisfiability, including empty formulas, repeated literals and unused
  variables.

- Finite interleaving certificates: in `TDA.Persistence.InterleavingComplexity`, `Cert X Y`
  holds six F₂ matrices between validated presentations, with relation matrix `D X` the
  transpose of the stored coefficients. `ValidAt ε X Y w` combines the support masks `fits` at
  shifts `ε` and `ε + ε` with the four lift and doubled-shift equations. `ValidAt.intro`, the
  ten projections `ValidAt.fits_A`, `ValidAt.fits_B`, `ValidAt.fits_U`, `ValidAt.fits_V`,
  `ValidAt.fits_H`, `ValidAt.fits_K`, `ValidAt.A_mul_D`, `ValidAt.B_mul_D`,
  `ValidAt.B_mul_A_add_one` and `ValidAt.A_mul_B_add_one`, `Cert.swap`, `Cert.swap_swap` and
  `ValidAt.swap` complete the interface. Public examples are
  `asymCert_equations`, `asym_two_validAt`, `asym_three_not_validAt`,
  `asymRaw_negative_rejected`, `asymRaw_two_accepted`, `empty_validAt` and `single_validAt`.
- Fibers as supported columns: `TDA.Persistence.InterleavingComplexity.Fiber` adds `P`,
  `live`, `pack`, `packRel` and `cls` for validated presentations, with `live.mono`,
  `live.add`, `pack_apply`, `packRel_apply`, `pack_injective`, `live_val`, `live_val_rel`,
  `eq_pack`, `eq_packRel`, `structureMap_pack`, `structureMap_packRel`, `live_mulVec`,
  `relationMap_generator`, `relationMap_packRel`, `cls_zero_iff`, `cls_eq_iff` and
  `cls_surjective`. Public examples are `e_live`, `pt_nonneg`, `rel_fiberFixture`,
  `rel_fiberFixture_eq`, `rel_fiberFixture_le`, `fiberFixture_mulVec`, `singleton_classes_ne`,
  `singleton_classes_ne_origin`, `singleton_classes_ne_incomparable`, `row0_live`,
  `singleton_classes_eq_at_birth`, `dup_live`, `duplicate_rows_cancel`, `zeroRow_live`,
  `zero_row_image`, `empty_free_fibers`, `empty_fiber` and `emptyInput_fiber`.
- Shifted morphisms as supported lifts: `TDA.Persistence.InterleavingComplexity.MapLift` adds
  `MapAt`, `Respects`, `Represents` and `colMap`, with `lift_map`, `descend_map`,
  `represents_zeroIso_inv`, `live_mulVec_of_fits`, `live.smul`, `live_single`, `cls_congr`,
  `cls_add`, `cls_smul`, `cls_structureMap`, `birth_eq_pack`, `birth_eq_packRel`,
  `colMap_app_pack` and `represents_of_cover_comp`. Public examples are `liftSource_D`,
  `liftTarget_D`, `lift_late_relation_rejected`, `lift_timely_relation_accepted`,
  `lift_timely_descends`, `identity_at_zero`, `glued_mulVec`, `unitFirst_respects`,
  `unit_columns_same_map` and `empty_descends`.
- Certificates versus interleavings: `TDA.Persistence.InterleavingComplexity.Equivalence` proves
  `cert_iff`, a certificate valid at `ε` exists exactly when the presented modules are
  `ε`-interleaved, with `composite_iff` and `translation_translation`. Public examples are
  `empty_interleaved`, `first_equation_passes`, `second_equation_fails`,
  `free_ranks_no_certificate`, `free_ranks_not_interleaved`, `twoRows_D_mul`, `twoRows_validAt`,
  `twoRows_interleaved` and `twoRows_late_no_certificate`.
- Rational interleaving checker: `TDA.Persistence.InterleavingComplexity.Check` exports
  `checkOne` on raw rationally graded F₂ presentations and bit lists, and `oneYes` for
  validated one-interleavings. The codec provides `bits`, `encode`, `decode`, `bits_eq`,
  `bits_le`, `encode_length`, `decode_encode` and `encode_decode`. The checker provides
  `checkOne_witness_iff`, `checkOne_length` and `checkOne_iff`.
- Rectangular inverse completion: `TDA.Persistence.InterleavingComplexity.complete_corner`
  extends F₂ matrices `L` and `R` with `L * R = 1` to mutually inverse square matrices
  `A` and `B`, preserving `L` as the first rows of `A` and `R` as the first columns of `B`.
- Minimum support in a fixed binary homology class: `TDA.Simplicial.Localization` defines
  `EdgeOf`, `Chain1`, `Cycle1`, the weighted support `cost` and the closed-threshold predicate
  `attainable` over `ZMod 2` on a `FiniteComplex`, with `attainable_iff_quotient`,
  `attainable_iff_filling`, `attainable_zero_iff_mem_boundaries` for positive weights,
  `cost_one`, `cost_zero`, `cost_eq_zero_iff`, `attainable_self` and `attainable_mono`. Public
  examples are `filled_zero`, `filled_three`, `filled_mem_boundaries`, `unfilled_not_two`,
  `unfilled_not_zero`, `unfilled_not_mem_boundaries`, `unfilled_three` and `empty_zero`, on the
  fixture complexes `filled`, `unfilled` and `empty0` with the reference `onesCycle` and the
  face lemmas `filled_skel` and `unfilled_skel`.
- Cross-universe order-free sublevel diagrams: `dgmOrderFree` supports finite-face filters with
  arbitrary linearly ordered grade types, no order on the original vertices, and internal finite
  support labels in the coefficient field's universe. `dgmOrderFree_eq_dgm` compares the
  real-grade diagram with the existing ordered `dgm`; `dgmOrderFree_eq_toSupport` and
  `dgmOrderFree_eq_of_vertexMaps` provide real-grade transport. `dgmOrderFree_isPositive`,
  `dgmOrderFree_empty_faces`, `bottleneck_dgmOrderFree_le_faceSupDifference`,
  `bottleneck_dgmOrderFree_le_of_abs_sub_le`, `Cech.diagram_eq_dgmOrderFree`, and
  `Cech.bottleneck_diagramOrderFree_le_displacement` provide positivity, empty-face, stability,
  and Cech companions. Support relabelling declarations are `usedVertices`, `usedVertexType`,
  `instFintypeUsedVertexType`, `supportLabel`, `supportComplex`, `totalFaceRelabelEquiv`,
  `instFintypeTotalFaceSupportComplex`, `totalFaceRelabelEquiv_val`, `totalFaceRelabel_card`,
  `totalFaceRelabel_subset_iff`, `FilterFunction.toSupport`,
  `FilterFunction.toSupport_value`, and `FilterFunction.toSupport_mem_sublevel_iff`.
  Public examples are `typeOne_zmod2_stability`, `typeOne_zmod3_stability`,
  `hollowReal_dgm_zmod2_one`, `hollowReal_dgm_zmod3_one`,
  `typeOne_hollow_dgm_zmod2_one`, `typeOne_hollow_dgm_zmod3_one`,
  `typeOne_repeated_face_values`, `nat_singleton_ordered_diagram_agrees`, `nat_one_is_unused`,
  `nat_ambient_is_infinite`, `no_face_diagram_has_no_points`,
  `hollow_triangle_repeated_face_grades`, and
  `cech_stability_client`.

- The standalone fixtures of `TDA.Persistence` and `TDA.Sheaf` moved to
  `TDA.Persistence.Examples` and `TDA.Sheaf.Examples`; `import TDA` loads them.
  `TDA.Sheaf.OrthantBirthFixture` remains imported by `TDA.Sheaf` as a reusable
  library interface.

- `LocallyFiniteDecoratedDiagram.finiteSourceCost_le_matchingCost` and
  `LocallyFiniteDecoratedDiagram.finiteTargetCost_le_matchingCost` bound the source and target
  cost terms of an occurrence matching by its cost; the pseudometric laws and the finite
  pointwise cost projections use them. `familyModule_isLeftBounded` shows that an algebraic
  family of support interval modules over a field with every support in `[a, ∞)` is left
  bounded.

- Order-free Mapper companions (#1630): `mapperHomologyPModuleOrderFree` chooses the component
  orders internally and is isomorphic to `mapperHomologyPModule` for every supplied family of orders
  (`mapperHomologyPModuleOrderFreeIso`); `stepMapperDiagramOrderFree` and `mapperBarcodeOrderFree`
  equal the ordered step diagram and barcode for every supplied family of orders, and two order-free
  modules on `Fin N` are isomorphic exactly when their barcodes agree
  (`nonempty_iso_iff_mapperBarcodeOrderFree_eq`); the equalities are `stepMapperDiagramOrderFree_eq`
  and `mapperBarcodeOrderFree_eq`, the barcode realization is `nonempty_mapperBarcodeOrderFreeIso`,
  and `mapperHomologyPModuleOrderFree_finiteDimensional` gives finite-dimensional values over a
  field when the Mapper complex of every stage has finitely many faces in the degree. The
  centred-tower perturbation bound (`realInterleavingDistance_centredMapperHomologyOrderFree_le`),
  its rank lower bound (`le_realInterleavingDistance_centredMapperHomologyOrderFree_of_finrank_lt`),
  the finite bottleneck distance of capped centred diagrams
  (`bottleneck_cappedCentredDiagramOrderFree_lt_top`) and their essential counts
  (`card_essentialPart_cappedCentredDiagramOrderFree_zero`,
  `card_essentialPart_cappedCentredDiagramOrderFree_succ`,
  `card_essentialPart_cappedCentredDiagramOrderFree_zero_of_unique`,
  `card_essentialPart_cappedCentredDiagramOrderFree_plHeight`,
  `card_essentialPart_cappedCentredDiagramOrderFree_plHeight_zero_of_unique`) are stated for these
  order-free objects. `TDA.Mapper.RefinementHomologyOrderFreeCompanionsExamples` checks the
  perturbation bound for `id` and `shiftByOne` on `ℝ` over `ZMod 3`
  (`id_shiftByOne_interleavingDistance_le`), the merge barcode `{[0, 2), [0, 1)}` and its agreement
  with the ordered barcode for the reversed well order `mergeReversedOrder`
  (`merge_mapperBarcodeOrderFree`, `merge_mapperBarcodeOrderFree_eq_reversed`,
  `merge_mapperBarcode_reversed`, with the instance `mergeIndex_finite`), the single edge with
  heights `h01` and `h31` on `quarterGrid9` (`edge_bottleneck_cappedCentredDiagramOrderFree_lt_top`,
  `edge_essential_zero_orderFree`) and the empty domain (`emptyDomain_mapperBarcodeOrderFree`, with
  the instances `emptyMap_componentIndex_isEmpty` and `emptyMap_face_isEmpty`).
- Order-free simplicial persistence modules and diagrams (#1631):
  `simplicialHomologyPModuleOrderFree` is the simplicial homology persistence module of a filtration
  on vertices with no order, with `simplicialHomologyPModuleOrderFree_obj`,
  `structureMap_simplicialHomologyPModuleOrderFree` and the isomorphisms
  `simplicialHomologyPModuleIso_of_linearOrder` (two orders) and
  `simplicialHomologyPModuleOrderFreeIso` (to every supplied order), with
  `simplicialHomologyPModuleIso_of_linearOrder_hom_app` and
  `simplicialHomologyPModuleOrderFreeIso_hom_app`. `dgm_congr_linearOrder` and
  `logDgm_congr_linearOrder` show that `dgm` and `logDgm` do not depend on the vertex order;
  `moduleDiagram_eq_of_iso` equates module diagrams of isomorphic modules; `logDgmOrderFree` with
  `logDgmOrderFree_eq` is the log-scale diagram without an order. The sparse Rips bounds have
  order-free forms `sparseRipsLogDistanceOrderFree_le` and
  `sparseLogDiagramOrderFree_bottleneck_le`.
  Fixtures: `fin3Reversed`, `hollowReal_dgm_congr_reversed_zmod2`,
  `hollowReal_dgm_congr_reversed_zmod3`, `hollowReal_dgm_reversed_one`,
  `hollowReal_dgm_reversed_one_zmod3` (the singleton `{(1, ⊤)}` over `ZMod 3`),
  `hollowReal_logDgmOrderFree_one`,
  `logDgmOrderFree_points_eq_zero_of_isEmpty` (empty in every degree on a complex without faces),
  and on the three points `triPts` of `ℝ × ℝ` (`TriPt`, `triSeed`)
  `triPt_sparseRipsLogDistanceOrderFree_le` and
  `triPt_sparseLogDiagramOrderFree_bottleneck_le`.
- Cross-universe order-free simplicial homology maps (#1633): `VertexMap.uliftTo` and
  `VertexMap.ulift` lift vertex maps. `simplicialHomologyMapOrderFreeCrossUniverse` uses
  `chainULiftMappedComplexIso` and `homologyFunctorMapIso` through the ULift comparison.
  `chainULiftMappedComplexIso_hom_f_single` gives the chain comparison on face generators.
  `simplicialHomologyOrderFreeULiftIso_naturality_vertexMap` proves naturality and
  `simplicialHomologyOrderFreeULiftIso_chain_classes` gives its cycle representative.
  The induced map preserves identities (`simplicialHomologyMapOrderFreeCrossUniverse_id`)
  and agrees with the single-universe map
  (`simplicialHomologyMapOrderFreeCrossUniverse_eq_of_sameUniverse`).
  `simplicialHomologyMapOrderFreeCrossUniverse_comp` composes maps across three vertex
  universes using `moduleCatULiftSwapIso`, and
  `simplicialHomologyMapOrderFreeCrossUniverse_apply_simplicialHomologyClass` identifies the
  class image with the class of the cycle `vertexMapCycle` (`vertexMapCycle_coe`). Fixtures cover the hollow triangle over `ZMod 3`
  (`hollowTriangle_crossUniverse_class_map_nonzero`), a vertex merge
  (`mergeTwo_crossUniverse_degreeOne_zero`), composition (`crossUniverse_comp_three_universes`),
  and the empty complex (`emptyComplex_crossUniverse_map_eq_zero`).
- Universe descent of pointwise finite-dimensional persistence modules (#1634):
  `PModule.descend` moves a module over `k : Type u` with finite-dimensional stages to carriers
  in `Type u` along the coordinate equivalences `PModule.descendEquiv`, with `descend_obj`,
  `structureMapLinear_descend`, the instances `finiteDimensional_descend_obj` and
  `finiteDimensional_comp_uliftFunctor_obj`, `PModule.descendUliftIso`, `PModule.descendIso`,
  `finrank_range_equiv_comp_comp`, `finrank_range_structureMapLinear_descend`,
  `PModule.descendMapIso` and `nonempty_iso_descend_of_iso`. Barcodes: `structureMapRank_descend`,
  `rankBarcode_descend_eq_iff`, `structureMapRank_descend_self`, `rankBarcode_descend`,
  `rankBarcode_descend_congr`, `rankBarcode_descend_uliftFunctor`. Interleavings:
  `RealInterleaving.mapFunctor`, `RealInterleaving.ofFullyFaithful`,
  `nonempty_realInterleaving_comp_iff`, `realInterleavingDistance_comp_of_fullyFaithful`,
  `nonempty_realInterleaving_uliftFunctor_iff`, `realInterleavingDistance_uliftFunctor`,
  `RealInterleaving.descend`, `RealInterleaving.ofDescend`, `realInterleavingDistance_descend`
  and `FiniteConstructible.IsConstructible.descend`. Stability across carrier universes:
  `FiniteConstructible.moduleDiagram_descend`,
  `FiniteConstructible.bottleneck_le_of_interleaving_descend` and
  `FiniteConstructible.bottleneck_eq_distance_descend`. `logDgmOrderFree` and
  `sparseLogDiagramOrderFree_bottleneck_le` take a field `k : Type v` in any universe, with
  `finiteDimensional_logModule_obj`. Fixtures: `TwoVertex`, `edgeStage`, `edgeFiltration`,
  `edgeH0`, `edgeH0_finiteDimensional`, `edgeH0_rank`, `essentialBar`, `shortBar`,
  `edgeH0_rankBarcode_descend` (the descent of a `ZMod 3` homology module with labels in
  `Type 1`), `zeroModule`, `zeroModule_finiteDimensional`, `zeroModule_rankBarcode_descend`,
  `zeroReal`, `zeroReal_finiteDimensional`, `emptyGrid`, `zeroReal_isConstructible`,
  `zeroReal_bottleneck_descend`, `lateBar`, `liftedBar`, `liftedBar_rankBarcode_descend`,
  `liftedBar_descend_finrank_zero`, and `TriPtOne`, `triSeedOne`,
  `triPtOne_sparseLogDiagramOrderFree_bottleneck_le_zmod2` (labels in `Type 1`, `ZMod 2`).
- Strong-flow identifications (#1639): interval-precosheaf smoothing is the flow
  `TDA.Stability.intervalSmoothing`, with equivalent witnesses and equal extended distance to
  the existing Reeb interleaving API. Real-indexed module shifts are the flow
  `TDA.Stability.realShift`, built from the core `TDA.Stability.realTranslation`, with equivalent
  witnesses and equal extended distance to the existing real interleaving API. Examples transport
  the nonattained zero-distance pair, empty-witness and exact-distance fixtures, the infinite
  real-distance fixture, generic composition and the triangle laws.
- Coordinate-indexed module shifts identify as the strong flow `TDA.Stability.coordinateShift`.
  The flow data agree with `TDA.Persistence.CoordinateShift`, concrete interleavings are
  equivalent to flow interleavings, and the extended distances are equal, including at `n = 0`.
- Compatible functors between strong flows transport interleavings at the same parameter and do
  not increase extended interleaving distance (`Flow.Compatible.mapInterleaving` and
  `Flow.Compatible.interleavingDist_le`); identity, composition and postcomposition by a functor
  on translation diagrams preserve compatibility. Postcomposition distance bounds are exposed for
  interval precosheaves and real-indexed modules.
- Interleavings over a strong flow (#1638): `TDA.Stability.Flow.Interleaving` with symmetry,
  the unit witness, enlargement, composition with added parameters, transport along
  isomorphisms and the equivalence of `0`-interleavings with isomorphisms; the extended
  distance `Flow.interleavingDist : ℝ≥0∞` with the bound by a witness, the `⊤` and zero
  characterisations, symmetry, the triangle inequality and isomorphism invariance, for every
  strong flow ([strong flows](docs/math/stability-flow.md)).
- Strong flows (#1637): the new area `TDA.Stability` defines `TDA.Stability.Flow`, a family of
  endofunctors `obj a` of a category indexed by `a : ℝ≥0` with order maps, a unit isomorphism
  `obj 0 ≅ 𝟭 C`, composition isomorphisms `obj b ⋙ obj a ≅ obj (a + b)` and explicit coherence
  laws; the derived unit `Flow.unit`, its order and whiskered-unit laws, and
  `Flow.ofTranslation`, the strong flow of a two-sided translation of a preorder on its diagrams
  in any category ([strong flows](docs/math/stability-flow.md)).

- `RationalSliceMatching.polynomialRun_threshold_witness` gives, for a finite value of the
  polynomial evaluator, the threshold backend's checked perfect matching and essential
  bijection at the returned chart point, with value equal to the returned value after
  normalization. `polynomialInputSize_encode` and `storedGradeHeightBound_encode_iff` state the
  size and grade-height hypotheses of the counter and height bounds on raw inputs;
  `polynomialTwoGenerator_polynomialRun_value` and `polynomialBoundary_polynomialRun_value`
  evaluate the polynomial evaluator on two fixtures. `polynomialEssentialSorted_length` is
  deprecated in favour of `List.length_insertionSort`. Also deprecated:
  `FiniteCostSelection.sup_empty_eq_zero` (use `Finset.sup_empty`),
  `FiniteCostSelection.inf_empty_eq_top` (use `Finset.inf_empty`) and
  `height₂_le_height₁_add` (use `abs_sub_le_iff`).

- Compact slice candidates expose `compactSliceCandidateBox_contains_iff`,
  `mem_compactSliceCandidateForms_iff` and `mem_compactSliceCandidatePoints_iff`, explicit
  parameter limits `compactSliceCandidateLeftApproachParameter_tendsto` and
  `compactSliceCandidateRightApproachParameter_tendsto`, and explicit line-value limits
  `compactSliceCandidateValue_leftAxis_tendsto_approachLine` and
  `compactSliceCandidateValue_rightAxis_tendsto_approachLine`. The unconditional maximum is
  `sliceMatchingDistance_eq_compactSliceCandidateSup'`; unequal essential counts give the
  closed-chart `⊤` result in
  `compactSliceChartValue_eq_top_of_cokernel_finrank_ne_closed`. The public radius lemmas are
  `compactSlicePresentationGradeRadius_nonneg`, `compactSliceGradeRadius_nonneg` and
  `compactSliceShearBound_pos`. For generator regrading, the additive
  `matrixGeneratorShiftInterleaving_of_one_sided_bound` derives the reverse height bound and
  the two-shift interleaving from one absolute bound while preserving the released two-sided
  theorem. The active-cost examples apply one occurrence matching to two nonempty barcodes at
  two points of a sign cell. The continuity fixtures have actual bottleneck values `1/2` and
  `1`; the former shows that its radius-one bound is not attained.

- Rational occurrence conversion now preserves list order and multiplicity through
  `RationalBottleneck.integerPresentation_finite_length`,
  `rationalFiniteAt_eq_offDiagonalBars_get` and
  `rationalEssentialAt_eq_essentialBirths_get`. Removed the unused, unpinned
  `rationalFinite` and `rationalEssential` definitions, which abbreviated
  `rationalFiniteAt (commonDenominator D E) D` and
  `rationalEssentialAt (commonDenominator D E) D`. `GradedFree.GradedGenerators.rename`
  reindexes generator occurrences, and `renameModuleIso`, `renameModuleIso_birth` and
  `renameModuleIso_apply_val` describe the induced free-module isomorphism. Raw geometry
  signatures use the public `RationalPresentationInput.RawInput` name. Added
  `MatrixPresentation.regradeLabels_congr`, `rationalHeight_cast_eq_mulHeight₁` and
  `Reduction.Counted.vector_get_ofFn`.

- `PresentationBarcode.Event` is the `Label` occurrence type. The counted rational fixture
  `Counted.PresentationBarcode.Examples.nonunitCancellationFixture_evaluates` checks the exact
  barcode `[(0, 1), (0, 1)]` with no essential births, an actual `-3/2` reducer cancellation
  whose reduced coefficient is `1/2`, and the public counted-reducer and barcode correctness
  equalities.

## v0.7.0

Published 2026-12-22. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.7.0)
· [Versioned API guide](https://github.com/uda-lab/tda-lib/blob/v0.7.0/docs/api.md).

- Source-comparison records (#1616): the `DL20-v4`, `CB14-v3` and `KS-1705.00955v6` records
  of `docs/math/references.md` state which comparison with the article text has not been
  made, why, and what it needs; the API guide and the boundary-transport and interval
  decomposition notes link to the `DL20-v4` and `CB14-v3` records for that state. A retained
  API documentation snapshot is recorded on the release Issue of its version
  (`CONTRIBUTING.md` § API documentation snapshot).

- Review rights condition (#1606): an agent reviewer opens, fetches or searches for the text
  of an article or book only when `docs/math/references.md` records, for that exact
  manifestation, a rights profile whose evidence covers processing by the reviewer (**CC4**
  or **CC3**); otherwise the review is `digest-based` against the Issue contract and the
  register entry where one exists, an absent entry is stated, and a required primary-source
  comparison stays outstanding (`lean-review-routing` § Source beats digest). The
  formalization Issue template points to this condition for the source audit.

- `RationalSliceMatching.polynomialRunCounted` runs the stored polynomial slice-matching
  evaluator and returns its result with an operation counter. Its value agrees with `run` for
  every validated input, its winning chart point is a candidate point, and the total counter is
  bounded by `562949953421312 * (n + 1)^11` for `n` generators and relations across both inputs.
  The evaluator retains duplicate forms and streams line pairs. The sum of named forms,
  matrix, barcode and partner-table lengths, the bar arrays backing the cost table, and the
  arrays and paths of reached growth-call inputs is bounded by `4096 * (n + 1)^4` entries.
  This sum excludes buffers internal to list primitives, intermediate versions inside one
  step, and recursion frames.
  The named storage lengths, pair tally, forms counter, pair-operation counter, accumulated
  candidate-operation counter, and total counter have logarithmic size bounds.
  Rational height bounds apply to form, intersection, chart, and matching operands.

- `TDA.Persistence.Reduction.Counted` provides a column-local matrix reducer with a pivot-owner
  table. `reduceColumns` is the result projection of `countedReduceColumns`, whose result and
  pivot data agree with the chronological reference for every square matrix over a field with
  decidable equality. Its reduction counter is bounded by `64 * (m + 1)^3`, and the pivot-data
  counter by `96 * (m + 1)^3`. `Counted.PresentationBarcode` counts insertion-sort comparisons,
  builds the ordered block table once, and returns the same barcode lists as
  `PresentationBarcode.barcodeOutput` for every input. Its event-order and block-table counters
  are each bounded by `32 * (g + r + 1)^2`; the combined output counter is bounded by
  `256 * (g + r + 1)^3`. The cost model charges loop iterations, field operations and stored
  table reads and writes, with each vector access counted as one operation.
  The exported matrix proofs are
  `TDA.Persistence.Reduction.Counted.reduceColumns_eq_counted_projection`,
  `TDA.Persistence.Reduction.Counted.scanColumnPivot_eq_stored`,
  `TDA.Persistence.Reduction.Counted.scanColumnPivot_eq`,
  `TDA.Persistence.Reduction.Counted.addScaledColumn_apply`,
  `TDA.Persistence.Reduction.Counted.countedReduceColumns_read_eq_reduced`,
  `TDA.Persistence.Reduction.Counted.countedPivotData_eq_reference`,
  `TDA.Persistence.Reduction.Counted.countedReduceColumns_count_le` and
  `TDA.Persistence.Reduction.Counted.countedPivotData_count_le`. The presentation proofs are
  `TDA.Persistence.Reduction.Counted.PresentationBarcode.countedEventOrder_eq`,
  `TDA.Persistence.Reduction.Counted.PresentationBarcode.countedEventOrder_count_le`,
  `TDA.Persistence.Reduction.Counted.PresentationBarcode.countedBlockTable_count_le`,
  `TDA.Persistence.Reduction.Counted.PresentationBarcode.countedBarcodeOutput_count_le`,
  `TDA.Persistence.Reduction.Counted.PresentationBarcode.countedBlockTable_read_eq`,
  `TDA.Persistence.Reduction.Counted.PresentationBarcode.countedBlockPivotData_eq_stored`,
  `TDA.Persistence.Reduction.Counted.PresentationBarcode.countedBarcodeOutput_eq_stored` and
  `TDA.Persistence.Reduction.Counted.PresentationBarcode.countedBarcodeOutput_eq`.
  The fixture proofs are
  `TDA.Persistence.Reduction.Counted.Examples.twoCancellationFixture_evaluates`,
  `TDA.Persistence.Reduction.Counted.Examples.edgeFixtures_evaluate` and
  `TDA.Persistence.Reduction.Counted.PresentationBarcode.Examples.sharedRelationFixture_evaluates`.

- `TDA.Persistence.rationalHeight` is the maximum of the natural absolute value of a
  normalized rational numerator and its denominator. Natural casts have height `max n 1`,
  and integer casts have height `max z.natAbs 1`. Addition and subtraction have height
  at most twice the product of the input heights; multiplication and division have height
  at most that product, including division by zero. Negation, absolute value and inversion
  preserve height, including `rationalHeight (0 : ℚ)⁻¹ = 1`; maximum and minimum are
  bounded by the maximum input height. If the input heights are at most `B^a` and `B^b`
  with `2 ≤ B`, the power bounds use exponent `a + b + 1` for addition and subtraction,
  and `a + b` for multiplication and division. For two `RationalAffineForm`s whose six
  coefficients have height at most `B`, `candidateIntersection_height_le` bounds both
  coordinates of the public Cramer intersection by `4 * B^8` without a determinant
  condition; `candidateIntersection_height_pow_le` gives `B^10` when `2 ≤ B`.
  The generic declarations are `one_le_rationalHeight`, `rationalHeight_zero`,
  `rationalHeight_one`, `rationalHeight_natCast`, `rationalHeight_intCast`,
  `rationalHeight_neg`, `rationalHeight_abs`, `rationalHeight_add_le`,
  `rationalHeight_sub_le`, `rationalHeight_mul_le`, `rationalHeight_inv`,
  `rationalHeight_div_le`, `rationalHeight_max_le`, `rationalHeight_min_le`,
  `rationalHeight_add_pow_le`, `rationalHeight_sub_pow_le`,
  `rationalHeight_mul_pow_le` and `rationalHeight_div_pow_le`.

- For rational slice matching, `storedBoxBound_height_le` bounds the stored box bound by
  `H₀^3` when every grade coordinate has height at most `H₀` and `2 ≤ H₀`.
  `storedFormsAt_height_le` bounds raw `formsAt` members from the concatenated grade lists by
  `H₀^19`; `storedFormsAtDedup_height_le` gives the same bound for the deduplicated grade list
  used by `Stored.points`. `storedNormalizeCut_height_le` and
  `storedNormalizeCutDedup_height_le` bound their normalized coefficients by `H₀^38`.
  `storedMeet_height_le` and `storedPoints_height_le` bound candidate point coordinates by
  `H₀^306`. `storedChartHeight_height_le` bounds chart heights by
  `H₀^616`, and `barcodeOutputStored_finiteEndpoints_mem`,
  `barcodeOutputStored_essentialBirth_mem` and `storedDiagram_height_le` cover stored barcode
  endpoints and essential births. `rationalThresholdCosts_height_le` bounds direct rational
  threshold costs and `rationalThresholdList_height_le` bounds every listed threshold by
  `H₀^1234`. `rationalThresholdNormalizedCosts_height_le` bounds normalized cost entries, and
  `rationalThresholdNormalizedValue_height_le` bounds a finite selected threshold's normalized
  value by `H₀^1542` from a bound on the first chart coordinate. `rationalHeight_num_den_log2_le`
  and `rationalSliceHeight_num_den_log2_le` give numerator and denominator logarithms at most
  `c * (Nat.log2 H₀ + 1)` from a height bound `H₀^c`.

- `TDA.Persistence.ThresholdMatching` specifies finite occurrence bottleneck matching. Its
  cost table uses pair costs, occurrence-specific deletion costs and private deletion dummies;
  perfect matchings correspond to partial injections with the same threshold bound. The
  Boolean `perfectMatchingCheck` validates a supplied optional assignment against the graph
  and its correctness theorem recovers the matching partner. The general neighbor-count
  lemma excludes perfect matchings, and sorted births characterize essential matching. For
  `RationalDiagram`, the sorted candidate list includes zero, finite pair and deletion costs,
  and essential-birth costs; `feasibleAt` at any rational threshold is equivalent to
  `exactBottleneck ≤ t`, and the least feasible listed threshold, `⊤` when none is feasible,
  equals `RationalBottleneck.exactBottleneck`. Both are `⊤` exactly when the essential counts
  differ.

- `treeGrowthCounted` returns a finite occurrence matching and its counter for every ordered
  cost table, including negative costs; its value is the least feasible threshold, and its
  threshold decision returns a checked perfect matching or Hall obstruction. The rational
  `thresholdBottleneckCounted` combines finite matching with the sorted essential-birth value,
  agrees with `RationalBottleneck.exactBottleneck` for all diagram pairs, and supplies matching
  witnesses at the combined value when essential occurrence counts agree. Its counter has the
  explicit cubic bound `thresholdBottleneck_count_le`.

- `RationalSliceMatching.computeStored` validates rationally graded F₂ presentations and
  selects a maximum from stored candidate evaluations. `runStored_correct` identifies the
  embedded value with the slice matching distance. The stored reducer preserves both barcode
  lists, and the integer search preserves the matching at each candidate. The candidate order
  can select a different witness among tied maxima. The standalone `Stored.compute` returns
  the same value, chart data and matched occurrence indices on encoded valid inputs.

- `RationalSliceMatching.compute` validates two rationally graded F₂ presentations and returns
  the exact slice matching distance together with a maximizing chart point, rational barcodes,
  and a minimum-cost occurrence matching witness at that point when finite. Rational Cramer
  intersections cast exactly to the compact-slice candidate set; the normalized bottleneck
  agrees with the actual slice matching distance for every validated input. Unequal essential
  counts produce `⊤`, while invalid graded support is returned as a validation error.

- `RationalPresentationInput.RawPresentation` stores rectangular F₂ matrices with rational
  generator and relation grades in two coordinates. `validate` checks graded support on the
  raw entries, and `ValidatedPresentation.toMatrixPresentation` interprets the grades in
  `Fin 2 → ℝ`; row and column permutations preserve the presented module, slice barcodes and
  matching distance. `RationalBottleneck.exactBottleneck` scales finite rational diagrams to
  integer presentations with one positive denominator and runs the exact integer search.
  A returned `Candidate` witness has the reported cost (`run_witness_cost`), the value is `⊤`
  exactly when the essential counts differ (`exactBottleneck_top_iff`), and
  `exactBottleneck_correct` identifies the rational value with the real diagram bottleneck.

- `TDA.Persistence.AffineRatioArrangement` models finite families of affine cuts on a
  nondegenerate closed box. For a continuous function with an absolute-affine over
  positive-affine formula on each open sign class, `openCell_formula_extends_to_closed_compatible`
  extends that formula to the compatible closed cell, including the box faces.
  `lineWalk_bound` bounds each value by values at transverse cut intersections;
  `Box.candidatePoints` is the finite set of box-contained Cramer intersections of
  pairs with independent linear parts. `exists_candidate_dominating` and
  `sSup_on_box_eq_candidate_sup` give the pointwise bound and maximum formula. The
  exported helper theorems include `AffineForm.eval_interpolate`,
  `AffineForm.eval_linePoint`, `Box.contains_interpolate`, `Box.center_mem_openContains`,
  `affineQuotient_monotoneOn`, `affineQuotient_antitoneOn`,
  `abs_affineQuotient_le_max_endpoints`, `sign_interpolate`, `interpolate_openBox`,
  `interpolate_openBox_and_sign`, `closure_formula`, `inwardPush`,
  `weaklyCompatible_pushSign`, `intersectionPoint_on_both_forms`, `mem_candidatePoints_iff` and
  `candidatePoints_nonempty`. Zero, repeated, parallel, concurrent and repeated-side
  cuts are allowed.

- `facePrefixModuleOrderFreeCrossUniverse`, its
  `facePrefixModuleOrderFreeCrossUniverse_obj` and
  `facePrefixModuleOrderFreeCrossUniverse_map` theorems, and
  `facePivotBarcodeOrderFreeCrossUniverse` expose order-free prefix homology and its pivot
  barcode for independently sized vertex and field universes.
  `nonempty_facePrefixModuleOrderFreeCrossUniverseIsoPivotBarcodeOrderFree` identifies the
  original indexed prefix module with the interval module after the explicit carrier lift, and
  `facePivotBarcodeOrderFreeCrossUniverse_eq_facePivotBarcodeOrderFree` states same-order
  barcode agreement when the universes agree. `simplicialComplexULift`,
  `simplicialComplexULift_mono`, `simplicialHomologyOrderFreeULiftIso`, and
  `simplicialHomologyOrderFreeULiftIso_naturality` provide the public homology comparison used
  by the companion.

- Finite coefficient-matrix presentations use finite generator and relation occurrences,
  regrade along arbitrary monotone maps, and identify positive affine slice barcodes
  with the actual one-dimensional barcodes of entrance-regraded presentations. The
  normalized slope-intercept API records its exact entrance and `AffineSwitch.cost`
  identities. Two support-compatible height assignments on the same matrix, within a
  labelwise radius, give an actual real interleaving and a bottleneck bound for the
  corresponding ordinary diagrams, including tied and empty label families. The
  exported contracts include `relationVector_apply`, `toPresentation_generators`,
  `toPresentation_relations`, `toPresentation_relation_at_birth`, `toPresentation_finite`,
  `finitelyPresented`, `regrade_coefficients`, `regradeLabels`, `pairedLabelRegrade`,
  `pairedLabelRegrade_first`, `pairedLabelRegrade_second`, `regradeLabels_eq_regrade`,
  `finitelyPresented_fromReal`,
  `toPresentation_regrade_relationMap_square`, `presented_regrade_iso`,
  `ordinarySliceBarcode_eq_matrixRegradeBarcode`, `height₂_le_height₁_add`,
  `matrixRelationShiftSquare`, `matrixGeneratorShiftInterleaving`, `regrade_interleaving`,
  `regrade_continuity`, `monotone_regrade_continuity`, `regrading_continuity`,
  `slopeIntercept_normalized`,
  `slopeIntercept_offset_zero`, `slopeIntercept_offset_one`, `slopeIntercept_slope_zero`,
  `slopeIntercept_slope_one`, `slopeIntercept_minSlope`, `slopeIntercept_entrance`,
  `slopeIntercept_weightedHeightDifference`, `slopeIntercept_endpointCost`,
  `slopeIntercept_diagonalCost`, `actual_interval_matrix_barcode`,
  `concreteLine_generator_height`, `concreteLine_relation_height`,
  `concrete_slice_barcode_eq_regraded`, `tied_actual_barcode_eq_empty`,
  `tied_regrading_bottleneck_le_one`, `tied_regrading_actual_barcode_fixture` and
  `tiedSourceSplit_bottleneck_le_one`.
  The affine-switch arrangement preserves the order, including ties, of presentation
  heights on each cell, where a fixed label-pair `SliceBarcodeTemplate` evaluates to the
  actual ordinary slice barcode. Endpoint labels are supported on generator births and
  relation deaths. Essential multiplicity on every positive line is the finrank of the
  full coefficient cokernel, and unequal essential counts give infinite weighted slice
  bottleneck. The exported declarations include `SameCell.sign_push_sub_eq`,
  `ordinaryBarcode_endpoint_labels`, `exists_sliceBarcodeTemplate_on_cell`,
  `coefficientMap`, `coefficientCokernel`, `ordinaryBarcode_essential_count`,
  `ordinarySliceBarcode_essential_count` and
  `weightedSliceBottleneck_eq_top_of_coefficientCokernel_finrank_ne`; `SameCell.mono_of_subset`
  restricts arrangement cells to subsets of their grade sets, so one union cell carries the
  templates for both presentations. `weightedSliceBottleneck_active_cost_on_cell` identifies
  the actual weighted bottleneck on each positive union cell as zero or one fixed endpoint or
  deletion cost, with one occurrence matching attaining it throughout the cell; its branch
  numerator is the difference of the active affine forms and its denominator is
  `δ * max 1 m` for `δ ∈ {1, 2}`. `ordinaryBarcode_regrade_orderIso` transports the actual
  ordinary barcode through any real order isomorphism; the actual transport fixture
  `MatrixPresentationSliceActiveCostExamples.ordinaryBarcode_transport_addRight_one` applies
  it to translation by one. Actual-diagram
  fixtures cover a finite bar disappearing at a tie, repeated endpoints, empty and zero
  presentations, and equal and unequal essential counts. The strict-cell fixture exposes
  its `(0,0)` token, while the right-cell template is empty.

- `TDA.Persistence.Reduction.PresentationBarcode` orders rational-height generator and
  relation occurrences with generators first at equal heights; `eventOrder_get` identifies
  each list entry with the inverse of its reducer position. `blockDifferential` embeds a
  rectangular coefficient matrix as a two-term boundary that squares to zero; it is strictly
  upper triangular for support-compatible heights (`blockDifferential_strictBoundary`).
  `barcodeOutput` returns finite birth-death pairs and essential birth heights from one
  generic square-matrix replay, retaining repeated occurrences and omitting zero-length pairs.
  `barcodeOutputDiagram_eq_ordinaryBarcode` identifies its cast diagram with the ordinary
  barcode of every support-compatible regraded `MatrixPresentation`.

- `FiniteCostSelection` selects one fixed entry for finite maxima, minima and min--max
  expressions of `ℝ≥0∞`-valued functions when comparisons among the finite family members are
  constant on a set. Ties are allowed, and the empty maximum and minimum are `0` and `⊤`.
  `TokenDiagramData` builds diagrams from finite and essential token multisets, retaining
  repeated occurrences; finite tokens must have strictly ordered birth and death heights.
  `bottleneck_eq_iInf_iSup_tokenCostTerms` identifies the library bottleneck of two such
  diagrams with the minimum over occurrence matchings of their maximum selected endpoint and
  deletion costs. Unequal essential counts give `⊤`, and an unmatched finite token pays half
  its lifetime; the min--max formula evaluates to `0` when all finite and essential token
  multisets are empty.
  `exists_fixed_cost_and_matching_on` assumes equal essential counts, strict finite-token
  heights and a positive weight. When positively weighted term comparisons are constant, it
  returns one matching that attains the bottleneck throughout the parameter set and shows that
  the value is zero or one fixed cost term selected by that matching; it also identifies the
  weighted bottleneck with that term's weighted value. The matrix-presentation application
  includes comparisons with zero and ties, and its deletion fixture demonstrates that removing
  the half-length factor changes the weighted bottleneck in
  `MatrixPresentationSliceActiveCostExamples.activeDeletion_keeps_half_length`.
  The exported declarations include `FiniteCostSelection.sup_empty_eq_zero`,
  `FiniteCostSelection.inf_empty_eq_top`,
  `FiniteCostSelection.exists_sup_eq_of_constant_le`,
  `FiniteCostSelection.exists_inf_eq_of_constant_le`,
  `FiniteCostSelection.exists_inf_sup_eq_of_constant_le`,
  `TokenDiagramData.finitePart_toDiagram`, `TokenDiagramData.essentialPart_toDiagram`,
  `OccurrenceMatching.cost_eq_iSup_tokenCostTerms`,
  `TokenDiagramData.bottleneck_eq_iInf_iSup_tokenCostTerms`,
  `TokenDiagramData.bottleneck_eq_top_iff_essential_card_ne`,
  `TokenDiagramData.exists_attaining_token_matching_iff` and
  `TokenDiagramData.exists_fixed_cost_and_matching_on`.

- Caller-instance companions `interMemberPreimageMapWithDecidableEq`,
  `refinementFaceMapWithDecidableEq` and `multiNerveMapWithDecidableEq` use the supplied
  decidable equality for image labels. The preimage map retains injectivity
  (`interMemberPreimageMapWithDecidableEq_injective`), and the refinement maps retain their
  representative, face-commutation (`refinementFaceMapWithDecidableEq_faceMap`) and cell
  (`multiNerveMapWithDecidableEq_mk`) formulas.
  Classical compatibility is stated through the component map induced by identity inclusion
  between the two image intersections.

- `exists_continuous_follower_of_finiteReebData` produces a continuous map from
  the realization of finite Reeb data to any same-universe topological space,
  following any natural transformation of interval-component functors into a
  smoothing, for every positive radius. `exists_continuousMap_of_paths` glues
  the finite path data on each closed edge interval. The client fixtures
  `singleEdge_component_follower_fixture`,
  `isolatedVertex_component_follower_fixture` and
  `parallelEdges_component_follower_fixture` apply the follower theorem.

- `RGraph.exists_heightMapPair_of_geometricInterleaving` turns every actual
  geometric interleaving of graph objects into a `HeightMapPair` at radius
  `ε + σ` for every positive `σ`. Its one pair has both height bounds and both
  centred return paths. The proof uses the open-interval component comparison,
  finite-realization followers and height-preserving transport.
  `followsWithin_comp_homeomorph_symm` preserves the interval witnesses and slack
  when transporting a follower across a height-preserving homeomorphism.

- `FunctionalDistortionWitness.ofHeightMapPair` turns a height-map pair on arbitrary
  topological spaces into a functional-distortion witness at three times its radius,
  with the same maps and a closed-band path comparison.
  `heightPathDistance_eq_heightPathBandDistance` identifies the path distance between two
  points with the infimum of the widths of closed height bands that contain the heights of a
  path between them. Conversely,
  `FunctionalDistortionWitness.toHeightMapPair` turns a witness at `r` into a
  `HeightMapPair` at every radius strictly larger than `r`. For all `X Y : RGraphCat`,
  `RGraph.dFD_le_three_mul_geometricInterleavingDistance` completes the comparison
  with `RGraph.geometricInterleavingDistance_le_dFD` in `ℝ≥0∞`, including empty
  objects and pairs with no finite interleaving.

- For q-tame left-bounded real persistence modules over a field,
  `realInterleavingDistance_eq_bottleneck_of_leftBounded_qTame` identifies the extended
  interleaving distance with the bottleneck distance of the existing finite-birth decorated
  diagrams, with no finiteness or attainment assumption. Examples cover a non-pfd module with
  an essential interval, modules with different essential counts, and an endpoint-decoration
  difference.

- `followsWithin` records that a map follows a natural transformation on path components
  through an open interval containing the source height inside its closed `σ`-neighbourhood;
  the target value represents the transformed component. `followsWithin_mono` enlarges its
  slack, and `followsWithin_height_bound` gives the height bound `ε + σ`. For arbitrary
  topological spaces in one universe,
  `HeightMapPair.ofInterleavingFollowers` turns continuous maps following the two maps of an
  `ε`-interleaving within `σ` into a pair at radius `ε + σ`, using exactly those maps and
  providing both return paths with deviation at most `2(ε + σ)`.

- `IntervalMatching.MatchingDatum` records a partial bijection between arbitrary families
  of order-connected real supports. Its `forward`, `backward` and `matches_iff` fields give
  the partial bijection; `close_of_forward`, `thin_of_forward_none` and
  `thin_of_backward_none` require symmetric `epsilonClose` conditions on matched supports
  and `twoThin` conditions on unmatched supports. `directedClose` and `epsilonClose`
  express the support conditions, and `transition_eq_zero_of_twoThin` gives the zero
  transition used for unmatched intervals. `matchedSupportInterleaving` handles a matched
  pair, while `realInterleaving_of_matchingDatum` constructs an actual `RealInterleaving`
  between arbitrary algebraic sums of `SupportInterval.module`s at the same radius.
  The fixtures `closed_open_endpoint_fixture`,
  `two_sided_unmatched_fixture` and `infinite_family_fixture` cover different endpoint
  decorations, unmatched short intervals on both sides, and an infinite matched family.
  The support lemmas `boolLeftSupport_ordConnected`,
  `boolRightSupport_ordConnected`, `infiniteLeftSupport_ordConnected` and
  `infiniteRightSupport_ordConnected` establish the support hypotheses in those fixtures;
  `boolLeftSupport`, `boolRightSupport`, `infiniteLeftSupport` and `infiniteRightSupport`
  give their interval families.

- For left-bounded pointwise finite-dimensional real modules over a field,
  `canonicalLeftBoundedPfdDiagram` abbreviates
  `LocallyFiniteDecoratedDiagram.ofQModule (PModule.qTame_of_finiteDimensional M _)`.
  `FiniteScalarOccurrences` and `EssentialScalarOccurrences` are the positive-width scalar
  indices with finite and infinite death cuts. `finiteOccurrenceScalarEquiv` and
  `essentialOccurrenceScalarEquiv` identify the canonical occurrence tokens while preserving
  exact decorated cut pairs; `finiteOccurrenceScalarEquiv_preserves_cuts` and
  `essentialOccurrenceScalarEquiv_preserves_cuts` retain both cuts.
  `support_subset_Icc_cutEndpoint_of_mem_cutCell`,
  `Ioo_cutEndpoint_subset_support_of_mem_cutCell`,
  `support_subset_Ici_cutEndpoint_of_mem_cutCell` and
  `Ioi_cutEndpoint_subset_support_of_mem_cutCell` bound supports for all finite decorations
  and the infinite death cut. `LocallyFiniteDecoratedDiagram.finitePairCost_le_matchingCost`,
  `LocallyFiniteDecoratedDiagram.unmatchedSourceDiagonal_le_matchingCost` and
  `LocallyFiniteDecoratedDiagram.unmatchedTargetDiagonal_le_matchingCost` and
  `LocallyFiniteDecoratedDiagram.essentialPairCost_le_matchingCost` project occurrence costs
  from the global matching cost.
  `matchingDatum_of_occurrenceMatching` converts a strict global matching-cost bound into
  matching data on all scalar indices; `realInterleaving_of_occurrenceMatching` constructs an
  interleaving at that same radius, and
  `realInterleavingDistance_le_bottleneck_of_leftBounded_pfd` bounds the module distance by
  the bottleneck of the canonical diagrams.
  `LeftBoundedPfdInterleavingExamples.zero_bottleneck_bound` applies the capstone to zero
  modules.

- For a left-bounded pointwise finite-dimensional algebraic family of nonempty support interval
  modules, `leftBounded_pfd_multiplicity_eq_card_family` identifies each canonical decorated
  multiplicity with the cardinality of the indices having that exact support and positive width,
  including infinite index types with finite active fibres. The examples apply it to actual
  canonical diagrams with repeated bars, unmatched finite occurrences, a singleton summand,
  finite-birth essential intervals, an infinite family, endpoint decorations `[0,1]` and `(0,1]`,
  and unequal essential multiplicities. `matchingCost_le_of_pointwise_bounds` bounds one
  occurrence matching from uniform bounds on all of its source, target and essential terms.

- `CenteredImageSmoothing.module` forms the image of each structure map across
  `[t−η, t+η]`, with natural projection and inclusion maps, both commuting squares,
  and an actual `η`-interleaving for every real persistence module. Its fibers are
  finite-dimensional, and the smoothing is q-tame, for positive `η` and q-tame input;
  left bounds shift by `η`. For every `s ≤ t`, `eRank_eq` identifies the `ℕ∞` rank
  of the structure map of `CenteredImageSmoothing.module η M` from `s` to `t` with
  the rank of `M_(s−η → t+η)`, including diagonal ranks and without finiteness
  assumptions, while
  `finrank_eq_of_qTame` gives the natural-valued identity for q-tame input at positive
  radius. Interval, ray and infinite singleton-sum examples check the boundary cases.

- `RationalPLPipelineCorrectness` identifies each nonzero-direction row cost with the squared
  graded-barcode matching distance of the actual bounded projected images. Its successful-run
  theorem preserves row order and repetitions and bounds the squared supremum by the squared
  planar convolution distance. `RationalPLPipelineCorrectnessExamples` records the exact
  projected barcode supports and distance bounds for the triangle, path and cloud fixtures.
  This is a finite reference computation with no operation-count or running-time bound; the
  operation-count bounds of `RationalSliceMatching.polynomialRunCounted` concern the separate
  rational two-parameter slice-matching evaluator.

- For a nonempty list of nonzero rational directions, `RationalPLPipeline.run` returns, in
  input order, one row per direction with the two lists of unscaled decorated F₂ bars and their
  matching cost squared and normalized to the Euclidean unit direction, together with the
  maximum of these costs. `invalid` shows that it returns `none` exactly for an empty list or
  a list containing the zero direction. `ranks_of_restrictions` certifies span
  minima for paths of dimension at most two with the specified diagonal, projection,
  identity and zero matrices. The exact examples include `run_axes`, `run_clouds`,
  `run_repeat`, `run_T_C`, `run_T_D`, `run_D_C`, `run_P_Q`, `run_P_D`, `run_R_Q` and `run_P_R`.

- `RationalPLBarcode.bars` computes decorated graded bars of a rational PL projection
  over F₂. The theorems `stars_dim` and `stars_mat` give the dimensions and successful
  restrictions in the diagram. At every positive scale, `decorate_ok` identifies
  supports with unions of strata, `stars_ok` identifies the direct image barcode,
  and `bars_ok` gives its support multiset in every integer degree. The theorems
  `gridConstructible`, `facetAmplitude` and `bars_degree` give the grid and degree bounds.

- `RationalGraded.dropCost` and `pair` compute exact rational charges with infinity for
  nonempty interval endpoint data and integer degrees. `dropCost_nonneg` and `pair_nonneg`
  give nonnegativity. At a common positive real scale, `drop_ok` and `pair_ok` identify
  the charges with the real band interval costs. The interpretation preserves infinity in
  both directions (`scale_eq_top_iff`), preserves zero (`scale_zero`), and is monotone
  at positive scales (`scale_mono`).
- `RationalGraded.best` computes the exact minimum of the maximum charge over partial
  matchings of two lists of bar occurrences. `score_le_iff` characterizes a score bound
  using paired and unmatched positions on both sides. `best_optimal` gives attainment
  and a lower bound for every legal matching, and `best_nonneg` gives nonnegativity.

- `RationalGraded.Presents` identifies list positions with individual graded interval
  occurrences by degree and scaled support. For two presentations on independent real
  grids, `best_ok` identifies the scaled rational optimum with the graded matching
  distance over `ZMod 2`, including infinity. `scale_squareDiv` certifies the exact
  rational squared cost at the reciprocal square root scale.
- `RationalPLBarcode.bars_present` identifies the computed bars with the barcode
  occurrences of the bounded direct image of the scaled projected height.
  `bars_best_ok` realizes the graded matching distance of two such image barcodes
  from their rational optimum at a common positive scale.

- `RationalPointProjection.squaredDistance` computes the exact squared distance between
  rational planar point multisets in the Euclidean unit direction. `squaredDistance_zero`
  rejects zero covectors. For nonzero covectors, `squaredDistance_of_card_ne` gives
  infinity for unequal cardinalities and `squaredDistance_of_card_eq` gives the finite
  value for equal cardinalities.
  `directionSq_pos` gives positivity of the denominator for nonzero covectors.
  The projected enumeration satisfies `multiset_ofFn_sortedHeight` and
  `monotone_sortedHeight`. The cost laws are `maxGap_le_iff`, `maxGap_nonneg` and
  `maxGap_eq_zero_or_exists`. The sorted pairing is optimal by `maxGap_sorted_le` and
  `sortedHeight_maxGap_isLeast`.
- `directionNorm_pos` gives positivity of the Euclidean norm of a nonzero rational
  covector. `cast_dot_eq_inner` identifies the cast rational dot product with the
  Euclidean inner product of the cast covector and point.
- `unitDirection_norm` and `multiset_ofFn_unitHeight` certify the real unit projections.
  `matchingDistance_unitHeight`, `matchingDistance_unitHeight_card_ne` and
  `squaredDistance_finite_iff` give the correspondence with graded matching of degree-zero
  skyscrapers. `distance_skyscraper_biproduct` gives the band distance of their finite sums.
- For the complementary diagonals of the unit square, `fixture_pair_costs` gives the
  two unnormalized costs. For nonzero rational covectors, `fixture_all_directions` and
  `fixture_half_iff` give the squared distance formula and the equality case at one half,
  and `fixture_le_half` bounds the finite result by one half. `fixture_horizontal`,
  `fixture_vertical` and `fixture_diagonal` give the exact squared distances `0`, `0` and `1/2`.
- `RealPointProjectionFixture.pair_costs` gives both unnormalized pairing costs for the
  complementary diagonals. `squaredDistance_isLeast` identifies the attained minimum
  squared normalized cost. For nonzero real directions, `squaredDistance_eq` gives its
  formula, `squaredDistance_le_half` gives the upper bound, and `squaredDistance_half_iff`
  characterizes equality by equal absolute coordinates.

- `RationalPLStars` projects labelled rational PL data to exact rational heights and
  distinct cuts (`cuts_pairwise`, `mem_cuts`, `cuts_ok`). `mem_K` and `singleton_mem_K`
  describe the generated complex. `mem_Ω`, `contains_iff` and `win_ok` identify the
  strict endpoint tests and windows with real open stars at positive scale.
  `star_le_star_iff` and `win_le_win` give inclusions with restrictions from the larger
  window to the smaller one. Positive dilation transports membership and inclusions
  (`scale_Ω`, `scale_star`, `scale_stratum`, `scale_star_le_iff`), and
  `scale_Ω_le_iff` treats inclusions between arbitrary rational windows.
  `realizationHeight_preimage_Ω` and `realizationHeight_opensMap_Ω` identify the preimage
  sets and opens. `scaleDerivedSectionsIso` compares derived sections of the two height
  images on corresponding windows, compatibly with restriction
  (`scaleDerivedSectionsIso_restrict`).

- For a 1-Lipschitz map from a finite-dimensional real normed space to ℝ,
  `NormedBand.projectWitness` transports any closed-band witness between bounded-below
  complexes of sheaves over a ring to their derived direct images at the same radius.
  `projectWitness_maps` gives each arrow as the band comparison followed by the
  derived direct image of the corresponding source arrow.

- For a 1-Lipschitz map from a finite-dimensional real normed space to ℝ,
  `NormedBand.project_admissible` includes the closed-ball convolution witness radii
  of arbitrary bounded-below derived objects of sheaves over a field in the real-line
  band witness radii of their derived direct images. `NormedBand.distance_project_le`
  bounds the projected band distance by the source closed-ball convolution distance.

- `SubdivisionRealization.comp_realize` identifies linear postcomposition of a finite
  affine realization with the realization of the projected vertex placement at any
  subdivision depth. On `EuclideanSpace ℝ (Fin 2)`, `abs_sub_le_of_opNorm_le_one`
  bounds the absolute output displacement of a continuous linear functional of operator
  norm at most one by the Euclidean input displacement, and `abs_inner_sub_le_of_norm_eq_one`
  gives the bound for inner products with a Euclidean unit vector.
- For a 1-Lipschitz map ℓ from a normed additive commutative group E to ℝ and any real
  radius r, `NormedBand.projectionComparison` maps the real band functor after derived
  direct image along ℓ to derived direct image after the band functor on E. It acts on
  bounded-below complexes of sheaves over any ring. Its transpose is computed along
  every map into the source band and characterizes the comparison on the whole band.
- For a 1-Lipschitz map from a normed additive commutative group to ℝ, `projectBand_incl`
  commutes projection with inclusion. Over a ring, `projectionComparison_transport` computes
  the comparison against the transported counits, and `bandMate_injective` detects equality
  when the direct image of the restriction component is mono. The comparison commutes with
  radius restrictions (`comparison_restr`), the units at zero (`comparison_zero`) and
  augmentation (`comparison_aug`). Over a field, `projectionComparison_point_ne_zero` detects
  a nonzero component on the direct image of the constant sheaf on a point at every
  nonnegative radius (`projectionComparison_ne_zero`).
- For any real radii `a` and `b`, `NormedBand.projectChain` applies a 1-Lipschitz map
  from a normed additive commutative group to ℝ to all three coordinates of a closed-band
  chain. The equations `projectChain_pr₁₂`, `projectChain_pr₂₃` and `projectChain_pr₁₃`
  identify the three pair projections with the corresponding band maps at `a`, `b`
  and `a + b`.
- For a 1-Lipschitz map from a finite-dimensional real normed space to ℝ and nonnegative
  radii a and b, `NormedBand.comparison_transposes` equates the transposes of
  `successive` and `total` on the two-step band chain. These compare bounded-below
  derived direct images over any ring at a then b, or at a + b after composing real bands.
- For a 1-Lipschitz map from a finite-dimensional real normed space to ℝ and nonnegative
  radii a and b, `NormedBand.comparison_comp` identifies the successive and total band
  comparisons as natural transformations on bounded-below derived categories over a ring.
  `comparison_comp_app` and `comparison_comp_inv_app` give the component equations with
  the forward and inverse band composition isomorphisms, respectively.
- For a finite planar PL map and a Euclidean unit direction, `planeMap_comp` identifies
  the scalar projection with the affine height of the projected vertices. Over a ring,
  `projectedIso` compares the iterated derived direct image of constant coefficients
  with the height image. `projectedAmplitude` bounds its degrees by zero and the face
  count minus one. The bounded comparison `projectedIsoB` recovers `projectedIso` under
  inclusion (`mapIso_projectedIsoB`). Over a field, `projectedConstructible` gives
  constructible cohomology on the sorted distinct projected vertex heights.
- `FiniteClosedResolution.C` resolves a sheaf of left modules over a ring on any space
  covered by finitely many closed sets. The diagonal is a quasi-isomorphism in natural
  degrees and after extension by zero (`quasi_a`, `quasi_aPlus`). On every stalk the
  complex has the signed coboundary of the simplex on the labels through the point
  (`stalkEquiv_delta`, `exact_st`, `exact_aug`). Rational interval examples test the
  signs at a triple intersection and the loss of a label at an endpoint.

- `projectedMatching` compares the graded barcodes of two finite planar PL maps
  projected onto a Euclidean unit direction over a field. It uses each complex's own
  breakpoints and degree range. `projectedIsometryB` and `projectedIsometry` give the
  band distance of the bounded and bounded-below projected images. The theorems
  `point_verticalEdge`, `isolatedPoints_point`, `triangleBoundary_varying_constant`
  and `point_constantTriangleBoundary` compute examples with different grids,
  coincident isolated vertices and adjacent cohomological degrees.

- `directionMax` takes the maximum graded-barcode matching distance of two finite
  planar PL derived images projected onto a nonempty finite set of Euclidean unit
  directions. `directionMax_mono` gives monotonicity under inclusion and
  `axisMap_nonexpanding` certifies the scalar projections as 1-Lipschitz.
  `directionMax_le_convolutionDistance` gives the planar convolution lower bound.
  `directionMax_le_displacement` bounds the maximum by uniform displacement for
  two placements of the same complex.

- `positiveAcyclic` and `acyclicClass_positive` give the acyclic class for a left exact
  additive functor with enough injectives in the source. For complexes in natural
  degrees, `mapNat`, `extendPlus`, `modelHomologyIso` and `modelHomologyIso_naturality`
  relate termwise application to cohomology after extension by zero and localization.
  `directImageRestrictionIso` compares constant coefficients on a closed subspace
  under a composite direct image. Over a field, `coeffIso` and `pieceUnit` give scalar
  sections compatible with restrictions of real windows and of subspaces
  (`pieceUnit_comp_res`, `pieceUnit_comp_piece`).

- For a finite closed cover, `FiniteClosedResolution.compare` identifies the cohomology
  of derived sections of the derived direct image on an adapted real window with the
  cohomology of the section complex `B` in natural degrees. The comparison respects
  restriction (`compare_res`). Closed faces under an affine height satisfy this
  hypothesis on order-connected opens over a field (`locus_faces`, `adapted_faces`).
  On nonempty label sets the scalar map identifies coefficients on hits
  (`hit_faces_iff`, `isIso_u_faces`), respects both restrictions (`u_face`, `u_res`)
  and lands in zero on misses (`isZero_sections_of_miss`).

- Over a field, `FiniteClosedResolution.E` identifies the section complex with dual
  simplicial cochains under `coordinates`, compatibly with restriction (`E_res`).
  For a finite closed-face cover and affine height, `cech` computes window cohomology
  of the constant-coefficient derived direct image by dual nerve homology on every
  order-connected real open. The square `cech_res` identifies restriction with the
  dual of inclusion on homology. `RationalPLNerve.cech` and `RationalPLNerve.cech_res`
  specialize to the facet nerve. On the three arms, `shapes` and `threeArms` test
  the successive nerves and the degree-zero restrictions, including their composite.

- The three arms form an adapted closed cover (`arms_closed`, `cover`, `adapted_window`).
  The theorems `nested`, `triple_hit`, `triple_miss`, `arm_hit`
  and `endpoint_miss` test the windows `(-1,2) ⊇ (0,2) ⊇ (1,2)`. The rational scalar
  maps (`triple_scalar`, `arm_scalar`) witness loss of the center and tips
  (`triple_restrict`, `arm_restrict`). The first restriction on degree-two cochains has a
  nonzero kernel (`triple_cochain_loss`). The examples check both scalar restrictions
  (`surviving_scalar_compatibility`) and the derived comparison (`window_square`).

- `AlternatingDiagram.PathData.rank` computes the limit-to-colimit rank on any nonempty
  closed subinterval of a small F₂ matrix diagram with arbitrary arrow orientations.
  `rank_correct` applies to any limiting cone and colimiting cocone. `rankAt` accepts a
  finite barcode interval and a live vertex (`rankAt_ok`). The model and its restriction
  preserve generators (`model_map_gen`, `inclusion_step`), and `finiteDimensional_model`
  supplies the barcode instance. The comparison is canonical and vertex-independent
  (`induced_eq`, `comparison_eq`, `rankThrough_correct`, `rankThrough_eq`).
  `KernelQuotient.rank_eq` gives the block formula over a field (`rank_add`, `rank_le`).
  The F₂ computation transports rank to coordinates and bounds the subtracted terms
  (`execRank_eq`, `execRank_matrixOf`, `matrix_rank_add`, `diagonal_le`).
- `AlternatingDiagram.Recovery.recover` lists the bars of small F₂ matrix diagrams for
  any path orientation, with multiset equality to the library barcode (`recover_ok`).
  The limit-to-colimit rank counts covering occurrences (`rho_ok`). Four neighbouring
  ranks give each multiplicity as a nonnegative integer (`delta_ok`, `delta_nonneg`).
  The proof uses additivity over direct sums (`crossRank_biproduct`, `crossRank_biprod`)
  and the single-bar calculation (`crossRank_of_split`, `crossRank_interval`).
  `crossRank_eq_countP` and `rho_eq_crossRank` connect the comparison to the executable
  rank table (`rankTable_apply`). `twice_recovery` checks two copies on one vertex.
  On `0 ← 1 → 2` with two full bars and one singleton at each end, the full rank is two
  (`span_ranks`, `span_no_path`, `span_multiplicities`, `span_recovery`).

- `RationalPLNerve` indexes the maximal faces of a rational PL input once across all windows.
  `facets_nodup` and `mem_facets` characterize the list. For valid identifiers,
  `τ_mem_facets` and `facet_mem` give list and complex membership. The theorem `facet_cover`
  gives coverage of the realization. `locus_eq`, `mem_N` and `simplex_iff`
  describe the common closed-face locus, nerve membership and the vertex-height interval test.
  The exact rational oracle `encode` enumerates nerve faces in grade zero. At positive real scale,
  `meets_iff` verifies the clipping test and `encode_ok` identifies the valid input's grade-zero
  sublevel with the nerve. `ord_Ω` gives order-connectedness of scaled windows. For nested opens,
  `incl` gives nerve inclusion and `nested_vertexMapInput` validates the identity on labels
  for the encodings.

- `NormedBand.convolutionDistance` takes the extended infimum of closed-ball witness
  radii on bounded-below objects over a field on a finite-dimensional real normed space.
  `convolutionDistance_eq_band` gives the band presentation, and
  `distance_le_convolutionDistance_of_transport` bounds the real-line band distance by
  the source convolution distance when a real-line band witness exists at every
  admissible source radius.
  `convolutionDistance_eq_top_iff` characterizes infinity by the empty witness family.
  `convolutionDistance_congr` and `convolutionDistance_self` give isomorphism invariance
  and the diagonal law.
  `convolutionDistance_le_of_directImage` gives the uniform displacement bound for
  derived images of the same input. `convolutionDistance_real` gives the real-line
  comparison. `convolutionDistance_real_skyscraper_zero` gives infinite distance
  from the skyscraper with coefficients in ℚ at the origin to zero.

- `RationalPLNerve.res` computes F₂ restrictions by transposing the finite homology
  rows in the active grade-zero bases. `res_ok` gives the transpose, `res_entry` gives
  its swapped row lookup, and `res_correct` identifies its action on the dual bases.
  `nested_run` and `nested_res` certify success for nested rational PL windows at
  positive scale. `res_comp` and `res_id` give composition and identity.

- `RationalPLNerve.coord` identifies the natural-degree cohomology of derived
  sections of the scaled height image of the constant F₂ sheaf on each rational
  window at positive scale with the dual coordinates of its computed homology
  basis. The squares `coords_res` and `coords_res_comp` identify derived
  restriction and composition with the returned matrices and their product.

- Over a field, a 1-Lipschitz map from a finite-dimensional real normed space to ℝ
  transports a closed-ball convolution witness between bounded-below objects to an
  interval convolution witness of the same radius between their derived direct images
  (`NormedBand.projectConvolutionWitness`). `projectIntervalBand` gives its interval band
  presentation. `projectConvolutionWitness_maps` gives both arrows, and
  `projectConvolutionWitness_composites` identifies the two composites with the interval
  convolution augmentations at twice the radius.

- `heightPathDistance` is the `ℝ≥0∞` infimum of height oscillations over paths, with an
  equivalent closed-band form. `FunctionalDistortionWitness` records continuous maps, pointwise
  height bounds and two-sided path-distance bounds on the full union correspondence. On finite
  real graph objects, `RGraph.dFD` is the infimum of finite witness radii, and
  `RGraph.geometricInterleavingDistance_le_dFD` proves the one-sided bound without connectivity
  or nonemptiness assumptions. The translated-edge, peak-path, disconnected and empty fixtures
  give exact values or bounds for the corresponding cases.

- The compact chart regrades each fixed finite matrix presentation by
  `compactSliceHeight` on the closed slope interval and all real shears. `compactSliceChartValue`
  is the inverse-normalized bottleneck of the two actual ordinary barcodes. On the open slope
  interval it equals the actual weighted slice bottleneck, and
  `sliceMatchingDistance_eq_compactChart_open_sup` accounts for every normalized positive line.
  Equal essential counts give finite continuous chart values and identify the matching distance
  with the supremum over the closed cutoff box; unequal counts give `⊤` on the open strip.
  `bottleneck_affine_map` proves the common positive affine transformation law, including common
  translation. The grade-radius cutoff and `compactSliceChartValue_shear_clamp` preserve values
  on both shear tails; the no-grade cutoff is one. The checked F₂ fixture has value `1/2` at
  `(1/2, 0)`, zero at `(0, 0)` and `(1, 0)`, and zero positive-slope limits along `q = 0`.
  The single-deletion fixture has value one at `(0, 0)`; the coordinate-swapped fixture has
  value one at `(1, 0)`, with positive-slope limits one along `q = 0`. The no-grade, unequal-tail,
  and upper and lower tail-shear fixtures exercise the degenerate cases.
  The chart definitions include `CompactSliceParameter`, `compactSliceParameterOfOpen`,
  `compactSliceHeightOrderHom`, `compactSliceRegrade`, and `compactChartAffineOrderIso`,
  together with `compactSlicePresentationGradeRadius`, `compactSliceGradeRadius`,
  `compactSliceShearBound` and `compactSliceClamp`. The F₂ data are
  `f2ZeroPresentation`, `f2SharedRelationPresentation`, `f2CenterParameter`,
  `f2CenterPresentation`, `f2CenterIntervalDiagram`,
  `f2SharedRelation_leftAxisPresentation` and
  `f2SharedRelation_rightAxisPresentation`. The boundary and degenerate data are
  `boundaryZeroPresentation`, `boundaryDeletionPresentation`,
  `boundaryDeletionSwappedPresentation`, `boundaryDeletionIntervalDiagram`,
  `boundaryDeletionLeftPresentation`, `boundaryDeletionRightPresentation`,
  `compactSliceNoGradePresentation` and `compactSliceUnequalTailPresentation`.
  The exported theorem declarations are `compactChartFromPlane_toPlane`,
  `compactChartToPlane_fromPlane`, `compactSliceNormalization_ge_half`,
  `compactSliceHeight_monotone`, `bottleneck_affine_map`,
  `NormalizedAffineLine.exists_slopeIntercept`,
  `compactSliceChartValue_eq_weightedSliceBottleneck`,
  `sliceMatchingDistance_eq_slopeIntercept_sup`,
  `sliceMatchingDistance_eq_compactChart_open_sup`,
  `compactSliceChartValue_ne_top_of_cokernel_finrank_eq`,
  `compactSliceChartValue_continuous_of_cokernel_finrank_eq`,
  `compactSliceChartValue_eq_top_of_cokernel_finrank_ne`,
  `compactSliceChartValue_eq_of_upper_shear`,
  `compactSliceChartValue_eq_of_lower_shear`, `compactSliceChartValue_shear_clamp`,
  `compactSliceShearBound_eq_one_of_no_grades`, and
  `sliceMatchingDistance_eq_compactBox_sup`.
  The F₂ fixture declarations are `f2SharedRelation_coefficientMap_surjective`,
  `f2SharedRelation_coefficientCokernel_finrank`, `f2SharedRelation_tiedAtCenter`,
  `f2SharedRelation_centerFiberFinrank`, `f2SharedRelation_centerBarcode`,
  `f2SharedRelation_centerValue`, `f2SharedRelation_leftAxisFiber_finrank_zero`,
  `f2SharedRelation_rightAxisFiber_finrank_zero`,
  `f2SharedRelation_leftAxisBarcode_empty`, `f2SharedRelation_rightAxisBarcode_empty`,
  `f2SharedRelation_leftAxisValue`, `f2SharedRelation_rightAxisValue`,
  `f2SharedRelation_leftBoundaryApproach`, and
  `f2SharedRelation_rightBoundaryApproach`.
  The boundary and degenerate fixture declarations are
  `boundaryZero_coefficientCokernel_finrank`,
  `boundaryDeletion_coefficientMap_surjective`,
  `boundaryDeletion_coefficientCokernel_finrank`,
  `boundaryDeletionSwapped_coefficientCokernel_finrank`,
  `boundaryDeletion_leftAxisFiber_finrank_one`,
  `boundaryDeletion_rightAxisFiber_finrank_one`, `boundaryDeletion_leftAxisBarcode`,
  `boundaryDeletion_rightAxisBarcode`, `boundaryDeletion_leftAxisValue`,
  `boundaryDeletion_rightAxisValue`, `boundaryDeletion_leftBoundaryApproach`,
  `boundaryDeletion_rightBoundaryApproach`,
  `compactSliceNoGrade_coefficientCokernel_finrank`,
  `compactSliceUnequalTail_coefficientCokernel_finrank`, `compactSliceNoGradeValue`,
  `compactSliceNoGradeShearBound`, `compactSliceUnequalTailValue`,
  `compactSliceF2UpperTailShear`, and `compactSliceF2LowerTailShear`.

- `compactSliceCandidateForms` pulls the finite `AffineSwitch.cuts` arrangement into the
  closed compact chart, adds the normalization cut and box sides, and
  `compactSliceCandidatePoints` enumerates the box-contained intersections of independent
  affine forms. `compactSliceCandidateRealValue_has_open_cell_formula` gives the open-cell
  affine quotient form with a positive denominator on its weakly compatible closed cell;
  `sliceMatchingDistance_eq_compactSliceCandidateSup` identifies the full matching-distance
  supremum with the maximum over this explicit nonempty finite set when the coefficient
  cokernel finranks agree. Unequal finranks give `⊤` separately. The candidate evaluator
  exposes the compact label heights and ordinary barcodes for rational instantiations, and
  its two axis values are limits of actual positive-line values. The F₂, left and right
  boundary-deletion and no-grade fixtures compute the full supremum over the compact box and
  obtain the equal finite maximum from `sliceMatchingDistance_eq_compactSliceCandidateSup`;
  the unequal-tail fixture gives `⊤`. Zero, repeated, parallel and concurrent cuts need no
  general-position condition.

- Declarations that were private in v0.6.0 are public in the same namespaces:
  `TDA.Simplicial.simplexOn`, `TDA.Simplicial.simplexOn_mono`,
  `TDA.Sheaf.isIso_stalk_subspaceRestrictionUnit`, `TDA.Sheaf.isZero_stalk_subspaceRestriction`,
  `TDA.Sheaf.BandConvolution.positiveAcyclic`, `TDA.Sheaf.BandConvolution.acyclicClass_positive`,
  `TDA.Sheaf.BandConvolution.directImageRestrictionIso`, `TDA.Sheaf.SingularCochains.mapNat`,
  `TDA.Sheaf.SingularCochains.extendPlus`, `TDA.Sheaf.SingularCochains.modelHomologyIso` and
  `TDA.Sheaf.SingularCochains.modelHomologyIso_naturality`. The private `matchingCost_le_of`
  is public as `TDA.Persistence.LocallyFiniteDecoratedDiagram.matchingCost_le_of_pointwise_bounds`.
  A downstream declaration of the same full name now clashes, and unqualified references in
  code that opens these namespaces can resolve to them or become ambiguous.

Lean: `leanprover/lean4:v4.35.0`, as in v0.6.0. All v0.6.0 modules and theorem pins
retain their names. See the release notes for migration and review details.

## v0.6.0

Published 2026-12-12. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.6.0)
· [Versioned API guide](https://github.com/uda-lab/tda-lib/blob/v0.6.0/docs/api.md).

- `intervalSingularHomologyInterleaving_self f` and
  `intervalSingularHomologyInterleaving_trans hfg hgh` default to the pointwise self-bound
  and triangle bound, respectively. Both laws also accept an explicit final proof.
- `RaySheafInterleaving.distance_le` bounds the ray-sheaf distance by the witness radius.
  For any `SpaceTranslation`, `interleavingDistance_self` gives zero distance from a sheaf
  to itself. On a strictly increasing real breakpoint grid, `intervalSet_injective` recovers
  the finite interval from its real support. On bounded complexes, `restrB_comp_augB_app`
  identifies restriction from radius `b` to `a` followed by augmentation with augmentation
  at `b` for `0 ≤ a ≤ b`.
- `isIso_locallyClosedConstantRestrict_app_of_closed` gives invertible restriction between
  nested closed order-connected real sets on any order-connected open meeting the smaller set.
- `dist_realizationHeight_le_of_vertex_bound` extends a uniform real distance bound at the
  vertices of a finite complex to its realization, and
  `distanceB_realizationHeight_eq_matchingDistance_allFaces` identifies the band distance of
  two heights on a common finite complex with graded barcode matching over degrees `0` through
  the number of faces minus one.
- `Witness.intervalMVInterleaving_realizationHeight` turns a band witness between the
  bounded-below constant-coefficient derived direct images of two finite PL heights over a field
  into a signed interval Mayer–Vietoris interleaving, and
  `windowCohomologyInterleaving_of_realizationHeight` turns a family of interval singular homology
  interleavings in every natural degree into opposite window cohomology interleavings of those
  direct images in each integer degree, in both cases at the input radius.
- `convolutionPlusStalkIso` identifies the derived stalk at `y` of convolution at real parameter
  `a` naturally with derived sections of the input restricted to `[y - a, y + a]`.
- `isZero_stalk_homology_pushforwardPlus_of_notMem_range` gives vanishing cohomology stalks
  of a bounded-below direct image along a closed embedding outside its image.
- `boxGeneratorWitness` gives a band witness between derived strict plane births at a radius
  bounding their sup-norm distance, and `boxGeneratorWitness_maps` identifies its two arrows
  with the canonical box generators.
- `transportedBoundaryAndSwap` exhibits a degree-one class for the triangle boundary over `ℚ`
  whose connecting boundary and radius-`1/8` forward image change sign on swapping the cover members,
  with nonzero forward and backward boundary outputs.
- Over `ℚ` and breakpoints `0, 1`, `nonSplitPresentation` is the two-term complex of extended
  interval sheaves `[2,5) → [1,4)` on strata indices, with
  `nonSplitPresentation_differential_nonzero`, `nonSplitPresentation_kernel_nonzero` and
  `nonSplitPresentation_cokernel_nonzero` giving nonvanishing, `nonSplitPresentation_gradedBarcode`
  giving singleton barcodes `{[4,5)}` and `{[1,2)}` in degrees `0` and `1` and empty barcodes
  elsewhere, and `nonSplitPresentation_derivedSplitting` giving the isomorphism to the direct sum
  of the corresponding interval sheaves in those degrees.
- The fixture instances `instFintypeTotalFaceNatComplexTriangle` and
  `TDA.Simplicial.Graph.Examples.completeFaces` enumerate the vertices and edges of the triangle
  boundary on natural-number labels and the complete graph on `Fin n`, respectively, and
  `instDecidableEqForkPoint` supplies decidable equality for the three-point fork used in the
  rational two-injective presentation fixture.

- The Persistence documentation states the Rips confidence and log-diagram hypotheses,
  the face enumeration and resolution evaluation requirements, and the prefix barcode
  coordinates and guarded query contracts. It also specifies the boundary costs, degree-two
  total persistence loss, and kernel evaluation of Morse diagrams.
- The source register maps Bjerkevik's rectangle Hom, Hall, matching and sharpness results
  to their finite bounded Lean counterparts.

- `OccurrenceMatching.cost_le_of_cases` bounds the cost from separate paired and deleted
  source costs, together with the target and essential cost bounds.
- `BoundaryTransport.atomicMeasure_isFinite` is an instance for native finite weighted diagrams.
  `BoundaryTransport.atomicMeasure_firstDiagonalMoment_lt_top` gives their finite first diagonal
  moment. Existing explicit calls to `atomicMeasure_isFinite D` continue to work.
- `alphaRadiusDiagramOrderFree_eq_cech_diagram` identifies the order-free radius α and Čech
  diagrams degree by degree for finite labels in a finite-dimensional real inner product space.
- `GradedFree.finitelyPresented_kernel_lan_finiteHookDeflation` gives finite presentation of the
  actual Kan-extended hook-deflation kernel of a pointwise finite-dimensional grid module.
- `Reduction.facePrefixModuleOrderFree_finiteDimensional` infers finite dimensionality of
  each prefix homology fiber over the coefficient field for a finite face set.
- `Reduction.FiniteInput.cycleInput_sub` admits the difference of two supplied cycles on valid
  input at their common degree and grade. `Reduction.FiniteInput.runCycleFilling_sub_exists_iff`
  characterizes successful filling of the difference by equality of their raw coordinates.
- `barcodeOccurrenceGenerator` selects the unit coordinate of an alive finite barcode occurrence.
  `barcodeOccurrenceGenerator_ne_zero` proves the resulting vector is nonzero.
- `finiteImagePrecomp` is componentwise injective (`finiteImagePrecomp_injective`) and
  `finiteImagePostcomp` is componentwise surjective (`finiteImagePostcomp_surjective`).
  Their composites with the image inclusions are given by
  `finiteImagePrecomp_comp_fromFiniteImage` and `finiteImagePostcomp_comp_fromFiniteImage`.
- `MinimalFiniteRankProjectiveResolution.ofIso` transports a minimal resolution along a module
  isomorphism. `MinimalFiniteRankProjectiveResolution.ofIso_termAt` gives equality of its
  zero-padded degree terms on real coordinate grades.
- `FilterFunction.mapOrderHom` applies a monotone map to the face values as given by
  `FilterFunction.mapOrderHom_value`. `dgm_points_map_orderHom` maps the resulting diagram's
  endpoints from the original diagram and discards finite diagonal pairs.

**Persistence migration from v0.5.0**

- `RectangleStabilityGeometry.reverse_value_of_alphaLE` takes the selected endpoint `j`
  immediately after `δ`. Pass `fun i _ => hf i` for an old forward bound `hf`, and convert
  the old `ha : alphaLE R S` to the endpoint-sum inequality with
  `ha.elim le_of_lt (fun h => h.1.le)`.
- For `Cech.finitePMatchingCost_dgm_abs_sub_bottleneck_le_uniformBound` and
  `Cech.finitePBoundaryTransportCost_dgm_abs_sub_bottleneck_le_uniformBound`, and for
  `Cech.finitePMatchingCost_dgm_abs_sub_bottleneck_le_uniformBound_allDegrees` and
  `Cech.finitePBoundaryTransportCost_dgm_abs_sub_bottleneck_le_uniformBound_allDegrees`,
  drop `hR : 0 ≤ R` before the displacement bound.
- For explicit `@Rips.measure_bottleneck_qTameSampleDiagram_gt_le` and
  `@Rips.measure_bottleneck_qTameSampleDiagram_carrier_gt_le` calls, drop the
  `SecondCountableTopology X` instance after `BorelSpace X`. The order-free variants
  `Rips.measure_bottleneck_qTameSampleDiagramOrderFree_gt_le` and
  `Rips.measure_bottleneck_qTameSampleDiagramOrderFree_carrier_gt_le` likewise use
  the metric and Borel structure.
- For `PersistenceImage.norm_finiteDiagramImage_sub_le_card_mul_bottleneck`,
  `WeightedKernel.norm_diagramGaussianFeature_sub_le_finiteFirstOrderMatchingCost` and
  `Cech.norm_diagramGaussianFeature_sub_le_displacement`, pass the bundled weight
  directly in place of the old argument sequence `hA hB w`.
- For `faceLossHessianCoefficient_symmetric`, drop `(U := …)` if supplied and remove
  the two arguments for basepoint membership and ordering equivalence before the loss.
  In explicit `@` calls, remove the set argument as well.
- For `totalPersistence_le_card_mul_pow`, drop the final proof `0 ≤ M`.
- For `Reduction.originalHomologyMap_rank_formula` and
  `Reduction.matrixReductionTrace_originalHomologyMap_rank_formula`, drop the final
  proof `t ≤ m`.
- For `Reduction.FiniteInput.basisTransition_comp`, drop the validity proof after the
  input list.
- For `OccurrenceMatching.norm_featureSum_sub_le`, drop the proof `0 ≤ L` after `L`.
- For `Morse.Cancellation.reducedDifferential_eq_projection_mul_inclusion`, pass
  `hp.coeff` in place of the old `hp : IsUnitPair D a b`.
- For `Morse.ReducerDiagram.diagram_isPositive`, pass `hstrict hgrade p` in place
  of `hD2 hstrict hdegree hgrade p`.
- `TwoInjectivePresentation` works over finite partial orders. For explicit `@` calls
  below, replace the `Lattice S` instance with `PartialOrder S` and keep `Finite S`.
  - In `firstInjective`, `firstEmbedding`, `quotient`, `quotientProjection` and
    `secondInjective`, this is the only instance-slot change.
  - In `quotientProjection_surjective`, `quotient_finiteDimensional`, `secondEmbedding`,
    `differential`, `differential_eq`, `firstEmbedding_comp_differential`,
    `firstEmbedding_comp_differential_assoc`, `firstInjective_injective`,
    `secondInjective_injective`, `firstEmbedding_mono`, `secondEmbedding_mono`,
    `firstEmbedding_π`, `firstEmbedding_π_assoc`, `firstEmbedding_π_app_val`,
    `cokernelRow`, `range_firstEmbedding_eq_ker_differential`, `shortComplex`
    and `shortComplex_exact`, also remove the `OrderBot S` and `OrderTop S` slots
    immediately after `Finite S`.
- For explicit `@radius_lt_coordinateInterleavingDistance_of_rank_violation` calls,
  drop the two pointwise `FiniteDimensional` instances between the radius and the
  finite presentations.


**v0.5.0 migrations for unchanged source signatures**

- `GraphPLConstructibleExamples.c4_quotientIsoOfIso_eq` uses
  `TopologicalSpace.NoetherianSpace.compactSpace` via the finite Noetherian-space instance
  for the presentation edge spaces, replacing `Finite.compactSpace`.
- The pixel disjointness premises in `CechWeightedKernelExamples.ThreePoints.arctan_bounds`,
  `Repeated.cech_bounds`, `empty_coincide` and `self_bounds` infer the partial order on sets
  through `ChainCompletePartialOrder` from the complete lattice.
- `FiniteInducedMatchingExamples.zero_matching` infers the quiver for the zero transformation
  through `CategoryTheory.catToReflQuiver` and `ReflQuiver.toQuiver`.
- The three actual-cover-kernel statements in `FinitePresentationHookKernel.Examples`
  infer finite biproducts of persistence modules indexed by `Fin n → ℝ` from the private
  instance in `AffineSliceRank`. This affects
  `characteristic_two_presentation_actual_cover_kernel_finitelyPresented`,
  `rational_presentation_actual_cover_kernel_finitelyPresented` and
  `finitelyPresented_actual_cover_kernel_finiteDimensional`.
- The broader finite-partial-order signatures in `TwoInjectivePresentation` feed into
  `TwoInjectiveHomDimension.homCokernelProjection`, `homDifferential`, `homImageFactor`,
  `homImageInclusion`, `homMaps_exact_at`, `hom_firstEmbedding_mono`,
  `hom_firstInjective_hasProjectiveDimensionLE` and
  `hom_secondInjective_hasProjectiveDimensionLE`. The Hom layer still takes its lattice and
  bound instances. `TwoInjectiveHomDimensionExamples.scalarLine_presentation_laws` uses the
  same presentation generalization at the fixed index type `Fin 2`.
- Scalar multiplication in `squareLinear_fderiv`, `squareLinear_hasFDerivAt`,
  `squareLinear_hasFDerivAt_fderiv`, `squaredSignedFiniteEndpointDifference_hasFDerivAt`,
  `quadraticEssentialDiagram_scalar_hasFDerivAt_fderiv` and
  `sublevelQuadraticSingletonDiagram_scalar_hasFDerivAt_fderiv` infers the scalar
  `DistribSMul` through `NonUnitalNonAssocSemiring.toDistribSMul` in place of `instDistribSMul`.
- `TDA.Topology.refinementFaceMap_mk` uses the inferred decidable equality on the target labels
  for the new instance argument of `interMember_image_subset`. In `TDA.Topology.NerveContiguity`,
  explicit references to `TDA.Topology.instDecidableEq_tDA_2` become
  `TDA.Topology.instDecidableEq_tDA_1`.

The tested v0.5.0 application forms still elaborate for all 25 declarations above,
including Hom calls with explicit lattice and order-bound instances.

- `kernelSuppliedGrades` enumerates the supplied rational α grade table for kernel
  evaluation. `kernelSuppliedGrades_eq_suppliedGrades` identifies it with `suppliedGrades`.
- `VertexMap.ofFaceImage` and `contiguous_iff_faceImage_union` use the caller's decidable
  equality for face-image checks. `VertexMap.ofFaceImage_apply` evaluates the constructor.
- `empiricalPMF_apply_of_decidableEq` gives the atom mass of a nonempty training tuple
  as its occurrence count divided by the training size, using the caller's decidable equality.
- `SupNormWitness.interleaving_left_of_borelSpace` and
  `SupNormWitness.interleaving_right_of_borelSpace` restrict the finite GP witness
  interleaving to the uniform multicover diagrams with the caller's Borel measurable space
  on the finite sup-norm product.
- `exists_eventually_iterate_singularSubdivision_mem_range_smallChainsCoverι` and
  `exists_eventually_iterate_singularSubdivision_mem_range_smallChainsι` give a cutoff per
  singular chain for an indexed cover and a pair, respectively, when the interiors cover.
  Every subdivision at or above the cutoff is small for the cover.


- `sparseFilter_positiveOnEdges` takes a finite metric vertex type. For explicit
  `@sparseFilter_positiveOnEdges` calls migrating from v0.5.0, drop the `LinearOrder V`
  instance argument immediately before the seed.

- The Reeb documentation specifies the translation and transport hypotheses, the
  constructibility and quotient absorption of thickenings, and the witness-radius
  threshold for geometric interleaving distance. It also records the zero-radius
  addition laws, the projection and slice contracts, and the nonemptiness and
  `Nat.card` hypotheses of the distance results.
- The Mapper documentation specifies the translation and canonical-list hypotheses,
  survival from stage `1`, the centred tower example with left-open homology,
  the capped stages on empty and nonempty grids, and diagram equality across supplied orders.
- `exists_heightSeparating_uniformCover` takes a finite vertex type and a positive
  resolution bound. Drop the former height-range argument and pass `(m := m) (M := M)`
  when the goal does not infer the window. `heightSeparating_covers_range` uses the
  height-range premise to give coverage.
- `le_bottleneck_stepMapperDiagram_of_finrank_lt` infers finite-dimensionality at the
  selected middle stage from finite faces. Change each premise witness
  `⟨t, h, hfin, hlt⟩` to `⟨t, h, hlt⟩`.

- `RGraph.bijective_cosheafFunctor_map_geometricSmoothingUnit_app_top` gives the bijection
  induced by the smoothing unit on whole-graph components at every nonnegative radius.
- `Thickening.pairThickHomeomorph_realize_pairBotIncl` and
  `Thickening.pairThickHomeomorph_realize_pairTopIncl` identify the realized strip inclusions
  with insertion of the corresponding endpoint coordinate on the shifted pair grid.
- `constructibleThickeningValueEquiv_apply_mk` and
  `constructibleThickeningQuotientValueEquiv_apply_mk` send the interval component of a
  thickened point or its Reeb class to the component of its projection over the thickened
  interval.
- `IsConstructibleCosheaf.finite_obj` gives finiteness at every interval.
  `RGraph.geometricInterleavingDistance_ofCosheafFunctor` identifies the geometric distance
  of reconstructed graphs with the interleaving distance of the underlying precosheaves
  of two universe-zero constructible cosheaves.
- `GraphPL.edgeActive_dartEdge_ioo_iff` tests bounded open-window activity using the window
  bounds and the minimum and maximum of the dart's endpoint heights.
- `coverResolution_le_iff` characterizes a resolution bound by the width of each member of
  a finite interval family.
- `cappedCentredHomologyPModule` names the degree-wise real step module using stagewise
  component orders. `bottleneck_cappedCentredDiagram_eq_homologyPModule` expresses the
  capped centred diagram isometry using these modules, with finite faces in the chosen
  degree on both grids.

- `isUpperSet_finiteUpsetSupport` gives upward closure of a support generated by any finite
  birth family. `Cech.measurableSet_bottleneck_sampleDiagram_gt` gives measurability of the
  strict exceedance event for a fixed diagram and extended radius under the sample-space
  hypotheses of `Cech.measurable_sampleDiagram`.
- For `p ≥ 1`, `Diagram.finitePBoundaryTransportCost` is the rooted cost on the finite
  occurrences of the two diagrams, retaining multiplicities.
- `barcodeRankInteger_eq_zero_of_invalid` gives zero outside the ordered integer pairs
  `0 ≤ i ≤ j < N`. `barcode_decomposition_unique_of_iso` equates the multisets of two finite
  barcode realizations of one module, using the first isomorphism for fiber finiteness.
- `MatrixSequence.conjugate` keeps the dimensions and applies `P j * A.step i j h * Q i` to
  each adjacent transition over a commutative ring. Over a field,
  `MatrixSequence.barcode_conjugate` preserves the barcode when the stage matrices are
  mutually inverse. `MatrixSequence.barcode_ofBases_eq_rankBarcode` obtains the rank
  barcode from supplied finite bases. `MatrixSequence.positiveStageBarcode` takes the rank
  barcode of the stages selected by the successor embedding, and
  `MatrixSequence.realDiagram_eq_ofIndexBars_positiveStageBarcode` maps its endpoints to the
  supplied real grid via `ofIndexBars`.

- `moduleEssentialMultiplicity_eq_card_occurrences` takes `ℓ ∈ cutCell a b` as its
  birth-strip hypothesis and derives q-tameness from the finite-dimensional fibres.
  `moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence` now takes `b < c` and
  `p ∈ rectangleCell a b c d` as its rectangle hypotheses.

- `exists_common_face_card_bound` gives an `N : ℕ` such that every face of either of two
  geometric simplicial complexes over ℝ in the same real module has at most `N + 1` vertices,
  when both vertex sets are finite. The directional simplicial and singular Betti inversion
  proofs use this bound on their lower-star subcomplexes.
- `unitSquareVertex_injective` gives injectivity of the corner labelling of the unit square.
  `unitSquare_faces` enumerates the two triangulations' faces via the images of the labelled
  faces, using `unitSquareBDTriangles` for the BD triangulation.
- `stdSimplex_restrict_eq_self_of_support_subset` identifies the restriction of real barycentric
  weights to a set containing their support with the original weights, given a witness of
  nonzero weight in the set. The lower-star and vertex-cover constructions use this identity.
- `finrank_singularHomology_zero_of_pathConnectedSpace` gives dimension `1` for degree-zero
  singular homology of a path-connected space with coefficients in a division ring in the
  universe of the space.

- `TDA.Topology.DirectionalSingularBettiInversion` recovers the support of a geometric simplicial
  complex with finitely many vertices in a finite-dimensional real inner product space `E` with
  `0 < finrank ℝ E` from the dimensions over a division ring `k` in the universe of `E`
  of the singular homology of its geometric height sublevels
  `(geometricSublevelFiltration u).obj t`, for every unit vector `u`, every `t : ℝ` and every
  degree (`space_eq_of_finrank_singularHomology_geometricSublevel_eq`), and from isomorphic
  singular homology functors of the geometric sublevel filtrations
  (`space_eq_of_singularHomology_geometricSublevelFiltration_iso`). Along the way,
  `bijOn_image_val_faces_labelSubcomplex` and `finsum_faces_labelSubcomplex` identify the faces of
  `labelSubcomplex K u t` with those of `complex K u t`, and the singular homology of a geometric
  sublevel vanishes above the face dimension (`isZero_singularHomology_geometricSublevel`), is
  finite-dimensional (`finiteDimensional_singularHomology_geometricSublevel`), and has alternating
  sum of dimensions `eulerCurve K u t` (`sum_finrank_singularHomology_geometricSublevel`).
  `TDA.Topology.DirectionalSingularBettiInversionExamples` checks these on the two triangulations of
  the filled unit square and its boundary. `TDA.Topology.DirectionalSquareExamples` checks that
  the geometric sublevel of the square boundary at first-coordinate threshold `0` has singular
  Euler sum `1` over degrees `0, 1` for a division ring `k : Type`.
- `eulerCurve_eq_of_space_eq` gives equal directional Euler curve values for all directions and
  thresholds when two geometric simplicial complexes with finitely many vertices in the same
  real normed inner product space have equal supports.
  `space_eq_of_finrank_singularHomology_geometricSublevel_eq_of_le` recovers equality of supports
  from equal singular Betti ranks of the geometric sublevels for every unit vector, real
  threshold and degree `n ≤ N`, when every face of either input complex has at most `N + 1`
  vertices. It uses the same ambient, vertex finiteness and coefficient hypotheses as the
  all-degree theorem.
- `TDA.Topology.RealizationEulerPoincare` states, for a complex `K` on a finite type whose faces
  have at most `N + 1` vertices, that the singular homology of `Realization K` vanishes in every
  degree above `N` (`isZero_singularHomology_realization`), is finite-dimensional over a division
  ring (`finiteDimensional_singularHomology_realization`), and has alternating sum of dimensions
  over the degrees `0, …, N` equal to the alternating face count of `K`
  (`sum_finrank_singularHomology_realization`); over a field this alternating sum equals that of
  `simplicialHomologyOrderFree K k n`
  (`sum_finrank_singularHomology_realization_eq_sum_finrank_simplicialHomologyOrderFree`).
  `TDA.Simplicial.finsum_faces_eq_deletion_add_one_sub_link` gives the recursion of the
  alternating face count along a vertex. `TDA.Topology.RealizationEulerPoincareExamples` obtains
  the values `0` over degrees `0, 1` for the boundary of a triangle, `1` over degrees `0, 1, 2`
  for the filled triangle, and `1` over degrees `0, 1` for a filled edge.
- `TDA.Topology.SingularHomologyBasic` states, for singular homology with coefficients in any
  object of a preadditive category with homology and coproducts, that homotopy equivalences
  induce isomorphisms (`isIso_singularHomologyFunctor_map_of_homotopyEquiv`,
  `singularHomologyIsoOfHomotopyEquiv`), that contractible spaces have zero homology in nonzero
  degrees (`isZero_singularHomology_of_contractibleSpace`) and that empty spaces have zero
  homology (`isZero_singularHomology_of_isEmpty`); over a division ring `k`, `H_0` of a
  contractible space with coefficients in `k` has dimension `1`
  (`finrank_singularHomology_zero_of_contractibleSpace`). The Mayer–Vietoris sequence of
  `TDA.Topology.SmallChainsQuasiIso` ends with an epimorphism onto `H_0(X)`
  (`epi_mayerVietorisSumMap_zero`). `TDA.Topology.MayerVietorisEuler` derives from it, for subsets
  `s` and `t` whose interiors cover `X`, degreewise vanishing
  (`isZero_singularHomology_succ_of_mayerVietoris`) and finiteness
  (`finiteDimensional_singularHomology_succ_of_mayerVietoris`) of `H_n(X)` from those of
  `H_n(s)`, `H_n(t)` and `H_{n-1}(s ∩ t)`, and the Euler identity
  `sum_finrank_singularHomology_of_mayerVietoris`: over a division ring, if the homology of `s`,
  `t` and `s ∩ t` is finite-dimensional and that of `s` and `t` vanishes above degree `N`, the
  alternating sum of the dimensions of `H_n(X)` over `n ≤ N + 1` is that of `s` plus that of `t`
  minus that of `s ∩ t`, each over `n ≤ N`. `TDA.Topology.MayerVietorisEulerExamples` computes
  this sum for the real line covered by two open rays and for the discrete space `Bool` covered by
  its two open singletons.
- `TDA.Simplicial.Link` defines the link `link K v` of a label `v` in a preabstract simplicial
  complex `K`, with faces the nonempty `σ` with `v ∉ σ` and `insert v σ ∈ K` (`mem_link`), and
  `link_le_deletion`. `TDA.Topology.VertexCover` covers `Realization K` by the open sets
  `vertexComplement K v` (weight at `v` less than one) and `coordinateStar K v`
  (`vertexComplement_union_coordinateStar`,
  `interior_vertexComplement_union_interior_coordinateStar`). For a finite label type,
  `deletionHomotopyEquiv` is a homotopy equivalence from `vertexComplement K v` to
  `Realization (deletion K {v})`, with decidable equality of labels `linkHomotopyEquiv` is one
  from `vertexComplement K v ∩ coordinateStar K v` to `Realization (link K v)`, and
  `contractibleSpace_coordinateStar` states that `coordinateStar K v` is contractible when
  `{v} ∈ K`. `TDA.Topology.VertexCoverExamples` checks the link and the deletion of a vertex of
  the boundary of a triangle on faces.
- `TDA.Simplicial.EulerPoincare` proves the Euler–Poincaré formula for a preabstract simplicial
  complex with finitely many faces: its alternating face count is the alternating sum of the
  dimensions over a field of its unreduced simplicial homology in degrees `0, …, N`, for every
  `N` bounding the face dimensions (`finsum_faces_eq_sum_finrank_simplicialHomology`, and
  `finsum_faces_eq_sum_finrank_simplicialHomologyOrderFree` for an arbitrary vertex type).
  `TDA.Topology.DirectionalBettiInversion` specializes it to `eulerChar` of a geometric
  simplicial complex with finitely many faces
  (`eulerChar_eq_sum_finrank_simplicialHomologyOrderFree`) and recovers supports;
  `complex_eq_self_of_forall_height_le` identifies the closed lower-star subcomplex at a
  threshold at or above every vertex height with the whole complex. For a geometric simplicial
  complex `K` with finitely many vertices in a finite-dimensional real inner product space `E`
  and a finite family of normals `n` containing `v - x` for every vertex `v` of `K`,
  `space_indicator_eq` recovers `K.space.indicator 1 x` from `eulerChar K` and
  `signCellEulerSum K n x`. For geometric simplicial complexes `K` and `L` with finitely many
  vertices in such a space `E` with `0 < finrank ℝ E`,
  `space_eq_of_finrank_simplicialHomologyOrderFree_eq` gives `K.space = L.space` when the closed
  lower-star subcomplexes `complex K u t` and `complex L u t` have unreduced simplicial homology
  of equal dimension over a field for every unit vector `u`, every `t : ℝ` and every degree
  `n : ℕ`, and `space_eq_of_eulerCurve_eq` gives the same conclusion from equal directional Euler
  curves.
  `DirectionalLowerStar.faces_finite` states that a geometric simplicial complex with finitely
  many vertices has finitely many faces.
  `TDA.Topology.DirectionalBettiInversionExamples` obtains `eulerChar unitSegment = 1` from the
  homology of its face complex (`unitSegment_finrank_simplicialHomologyOrderFree`,
  `unitSegment_eulerChar_eq_one`). `TDA.Topology.DirectionalSquareExamples` tests the inversion
  step at the midpoint of the filled unit square. In the unit direction `diagonalDirection`
  (`norm_diagonalDirection`), the lower-star
  subcomplexes of the two diagonal triangulations differ (`unitSquare_lowerStar_ne_at_midpoint`),
  their Euler curves at the midpoint height agree in every direction
  (`unitSquare_eulerCurve_midpoint_eq`), their recovered indicators are both `1`
  (`unitSquare_recoveredIndicator_midpoint`, `unitSquare_midpoint_mem_space`), and the recovered
  indicator of the boundary of the square is `0`
  (`unitSquareBoundary_recoveredIndicator_midpoint`, `unitSquare_midpoint_notMem_boundary`).

- `TDA.Topology.SignCell` defines the sign patterns of unit directions against a finite family
  of normals in a real inner product space, their equality subspaces, the cell weights
  `1 - (-1) ^ dim W` (all-zero pattern) and `(-1) ^ (dim W - 1)` (patterns with a strict sign),
  and the weighted sign-cell sum `cellSum`. In finite dimension, `cellSum_eq_of_isCellConstant`
  shows that the sum of a function constant on the cells of two finite families is the same for
  both, `cellSum_one` gives the total weight `1 - (-1) ^ finrank ℝ E`, and
  `cellSum_openHemispheres` gives the weight of the intersection on the unit sphere of the
  open hemispheres specified by the normals in a nonempty finset `A` from the family. The weight
  is `(-1) ^ (finrank ℝ E - 1)` for a nonempty intersection and `0` for an empty intersection.
  `openHemispheresIndicator A` is the integer-valued indicator on `E` of the vectors with
  positive inner product against every normal in `A`.
  `cellSum_openHemispheresIndicator` evaluates its sum under the same hypotheses as
  `cellSum_openHemispheres`. `cellSum_congr_of_norm_eq_one` gives equality of sums for
  functions agreeing on the unit sphere, for any index type and ambient dimension.
  `TDA.Topology.DirectionalEulerInversion` defines `eulerChar`, `eulerCurve` and
  `signCellEulerSum`; for a geometric simplicial complex `K` with finitely many vertices in a
  finite-dimensional real inner product space and any finite family of normals containing
  `v - x` for every vertex `v`, `signCellEulerSum_eq` states
  `signCellEulerSum K n x = eulerChar K - (-1) ^ finrank ℝ E * K.space.indicator 1 x`.

- For a pointwise finite-dimensional real module `M` over a field and `t : ℝ`,
  `persistenceImage_finrank_add_eq_add_card_singleton` gives `s₀ < t < u₀` such that for all
  `s₀ ≤ s < t < u ≤ u₀` the structure-map ranks satisfy
  `r(t,t) + r(s,u) = r(s,t) + r(t,u) + m({t})` in `ℕ`, where `m({t})` is the number of
  occurrences of the selected scalar decomposition whose support is exactly `{t}`.
  `scalarSupport_eq_singleton_finite` proves those occurrences finite, and
  `scalarSupport_eq_singleton_iff` identifies support `{t}` with the decorated cut pair
  `(minusCut t, plusCut t)`. `ScalarSingletonRankExamples` evaluates the formula at `t = 0`,
  `s = -1/2`, `u = 1/2` on the direct sum of the interval modules on `{0}`, `[-1,0]`, `[0,1]` and
  `[-1,1]`, and at `t = 2`, where no summand is active.

- For a pointwise finite-dimensional real module `M` over a field and `t : ℝ`,
  `persistenceImage_finrank_eq_card_support_univ` gives `s₀ < t < u₀` such that for all
  `s ≤ s₀` and `u ≥ u₀` the rank of the structure map of `M` from `s` to `u` is the number
  `Nat.card {j : ScalarIndex M // scalarSupport M j = Set.univ}` of occurrences of the selected
  scalar decomposition whose support is all of `ℝ`. The tail inequalities supply the order
  proof for the map. `scalarSupport_eq_univ_finite` proves those
  occurrences finite, and `exists_scalarCrossing_eq_support_univ` gives `s₀ < t < u₀` such that
  for all `s ≤ s₀` and `u ≥ u₀` the crossing set `scalarCrossing M s u` is that set of occurrences.
  `ScalarWholeLineRankExamples` evaluates the rank `2` at `s = -2`, `u = 2` on the direct sum of
  two copies of the constant interval module on `ℝ` and the interval modules on `(-∞,0]`,
  `[0,∞)` and `[-1,1]`, all five of whose occurrences are active at `t = 0`.

- `TDA.Basic` provides `finitePositivePartMax` for the directed coordinate differences used
  by Mapper's `coverResolution` and Persistence's `finiteUpsetPairCost`, with a coordinatewise
  upper-bound criterion and value zero for empty index types.

- `PModule.IsLeftBounded` states that a real persistence module has zero fibres below some real
  parameter. `PModule.isLeftBounded_of_forall_isZero` gives it for a module with zero fibres,
  `PModule.IsLeftBounded.of_iso` transports it along a natural isomorphism, and
  `FiniteConstructible.IsConstructible.isLeftBounded` derives it from finite constructibility
  on any grid, the empty grid included.

- For a left-bounded pointwise finite-dimensional real module `M` over a field,
  `leftBounded_pfd_multiplicity_eq_card` identifies, at every decorated cut pair `p`, the
  canonical finite-birth multiplicity `moduleExtendedDiagramMultiplicity M _ p` with the
  cardinality of `PositiveScalarOccurrence M p`, the positive-width occurrences of the selected
  scalar decomposition whose exact decorated cut pair is `p`. Both are zero at every pair with
  death cut `infinityCut` whose birth cut lies in no finite decorated cell, and at every pair
  with another death cut that lies in no strict rectangle cell.
  `not_mem_scalarSupport_of_isZero` excludes every occurrence of the selected scalar
  decomposition from a parameter with zero fibre. If the fibres vanish below `T`,
  `birthCut_mem_cutCell_of_zero_left` places the birth cut of an occurrence of the selected
  scalar decomposition supported at `s` in `cutCell a s` for every `a < T`. In a left-bounded
  module, `exists_cutCell_birth_of_isLeftBounded` places the birth cut of every occurrence of
  the selected scalar decomposition in a finite decorated cell, and
  `exists_rectangleCell_of_positiveScalarWidth` places the exact decorated cut pair of a
  positive-width occurrence whose death cut differs from `infinityCut` in a strict rectangle
  cell. `RectangleMeasure.upper_nonempty_of_ne_infinityCut` gives a real parameter in the upper
  part of a real cut other than `infinityCut`. `leftBounded_pfd_multiplicity_pos_iff`
  characterises positive canonical finite-birth multiplicity at `p` by the existence of a
  positive-width occurrence of the selected scalar decomposition with exact decorated cut pair
  `p`. If the fibres vanish below `T`, `le_cutEndpoint_birth_of_positiveScalarOccurrence` gives
  `T ≤ cutEndpoint p.1` for every decorated cut pair `p` that is the exact pair of a
  positive-width occurrence.

- `cutPair_eq_of_support_eq` shows that two decorated cut pairs with the same nonempty support
  are equal. For a pointwise finite-dimensional real module over a field,
  the presentation results use direct sums of nonempty interval modules indexed by `J : Type`.
  For any support predicate `P`, `scalarIndex_card_eq_card_family` equates the `Nat.card` of
  selected occurrences and supplied summands satisfying `P`. This function returns zero on
  infinite types. `AlgebraicFamily.exists_equiv_support_of_iso_of_iso` gives a support-preserving
  bijection. `positiveScalarOccurrence_card_eq_card_family` equates the `Nat.card` of selected
  positive-width occurrences at `p` and of supplied summands with support `Cut.support p.1 p.2`
  containing two parameters `s < t`. The selected fibre is finite by
  `PositiveScalarOccurrence.finite`. `positiveScalarOccurrence_card_eq_of_iso` equates the counts
  at each exact decorated cut pair for naturally isomorphic pointwise finite-dimensional real
  modules over a field.

- Migration (#1440): `positiveScalarOccurrence_card_eq_of_iso` is in
  `TDA.Persistence.ScalarOccurrencePresentation` and takes no left-boundedness hypothesis;
  callers drop the argument `hL`. `RectangleMeasure.persistenceTailMeasureValue_self` is in
  `TDA.Persistence.PersistenceMeasureEssential`, takes `hac : a ≤ c` instead of `a < c`, and
  needs no finite-dimensional fibres. `PositiveScalarOccurrence.finite` is in
  `TDA.Persistence.PositiveScalarOccurrences`.

- `LeftBoundedMultiplicityExamples.constant_not_isLeftBounded` shows that the constant scalar
  module on the whole real line is not left bounded, and `constant_multiplicity_ne_card` gives a
  decorated cut pair at which its canonical finite-birth multiplicity differs from the number of
  positive-width occurrences of its selected scalar decomposition.
  `FiniteConstructibleExamples.twisted_nonidentity_positiveOccurrence_card_eq` shows that
  `stepModule` and `twistedStep`, which are related by a nonidentity natural isomorphism, have
  equally many positive-width occurrences of their selected scalar decompositions at every exact
  decorated cut pair, with a positive count at some pair.

- For pointwise finite-dimensional real modules,
  `persistenceMeasureValue_eq_card_scalarRectangle` counts the occurrences of the selected
  scalar decomposition in a strict decorated rectangle, and `scalarRectangle_finite` proves
  that set of occurrences finite for `b ≤ c`. Given `b < c` and `p ∈ rectangleCell a b c d`,
  `moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence` identifies the canonical
  multiplicity with the cardinality of its positive-width occurrence fibre.

- `PositiveScalarWidth` identifies selected scalar occurrences whose supports contain real
  parameters `s < t`. `PositiveScalarOccurrence` selects these occurrences at an exact
  decorated cut pair and retains their basis indices. For pointwise finite-dimensional real
  modules, `positiveScalarOccurrence_finite` proves each exact fibre finite,
  `PositiveScalarOccurrence.finite` is its `Finite` instance, and
  `positiveScalarOccurrences_countable` proves countability of the whole positive-width family.
  `not_positiveScalarWidth_of_subsingleton_support` excludes singleton supports.
  `scalarCrossing M s t` is the set of selected scalar occurrences whose support contains both
  `s` and `t`; `mem_scalarCrossing` is its membership lemma and `scalarCrossing_finite` proves
  it finite. `multiset_filter_map_card_eq_ncard` counts a filtered multiset image of a finite
  set by `Set.ncard`.

- For pointwise finite-dimensional real modules,
  `persistenceTailMeasureValue_eq_ncard_scalarBirthStrip` counts selected scalar occurrences
  in a finite-target tail rectangle, and `scalarBirthStrip_finite` proves that set of
  occurrences finite. For every real persistence module over a field,
  `persistenceTailMeasureValue_self` gives zero for equal birth edges.
  For a pointwise finite-dimensional real module over a field, any birth edges `a, b` and any
  starting target `c₀`, `scalarTail_eventually_eq_infiniteDeaths` gives `C ≥ c₀` such that at
  every `c ≥ C` the survivors are exactly the selected occurrences with birth cut in `cutCell a b`
  and death cut `infinityCut`. This set is finite by
  `essentialScalarBirthStrip_finite`. For `a ≤ b`, `essentialMeasureValue_eq_essentialScalarCount`
  identifies its size with the canonical essential strip content. For `ℓ ∈ cutCell a b`,
  `moduleEssentialMultiplicity_eq_card_occurrences` identifies the canonical essential
  multiplicity at `ℓ` with `Nat.card (PositiveScalarOccurrence M (ℓ, infinityCut))`. The
  q-tameness proof in that multiplicity is `PModule.qTame_of_finiteDimensional M …`.

- `Graph.cayleyTree_count` counts labelled simple trees on `Fin k` for `k ≥ 1`,
  using the word equivalence `cayleyPruferEquiv` for two or more vertices.
  `cayleyTree_count_finset` transports the count to any chosen vertex finset.
  `completeGraphEdgeSetEquiv` identifies all subsets of complete-graph edges with spanning graphs.
  `cayleyTree_completeGraphEdgeSet_count` counts those that are trees.
  `completeGraphEdgeSetEquiv_apply` and `mem_completeGraphEdgeSetEquiv_symm` describe both maps.
  `cayleyTree_count_one`,
  `cayleyTree_count_two`, `cayleyTree_count_three` and `cayleyTree_count_four` give
  the first four counts, 1, 1, 3 and 16.

- `finiteUpsetSupport` and `finiteUpsetModule` define the upper set and its indicator module for
  finite indexed families over a ring. The pair cost `finiteUpsetPairCost` is zero in dimension
  zero. The directed max-min cost `directedFiniteUpsetCost` takes two nonempty generator
  families, in any dimension. Over a field, `finiteUpsetCoordinateInterleaving_iff`
  characterizes interleavings of their indicator modules by the maximum of the directed costs
  in the two directions.
  `finiteUpsetPairCost_le_iff`, `directedFiniteUpsetCost_le_iff`,
  `finiteUpsetInterleavingBound_le_iff_supports`, `mem_finiteUpsetSupport_iff` and
  `mem_shiftedFiniteUpsetSupport_iff` characterize the finite support and cost inequalities.
  Applying `finiteUpsetCoordinateInterleaving_iff` at the bound gives an interleaving, and
  `coordinateInterleavingDistance_finiteUpsetModule_eq` proves the extended distance equals the
  bound. The two-birth fixture has directed costs `0` and `2`. Its checks are
  `twoBirths_directed_costs`, `twoBirths_interleave_at_two`, `twoBirths_do_not_interleave_at_zero`
  and `twoBirths_distance_is_two`. Two nonempty presentations of different sizes in dimension zero
  have zero directed costs and distance, and interleave at radius zero.

- `TDA.Topology.DirectionalLowerStar` defines closed geometric lower-star subcomplexes for
  linear height functions, including tied vertices. `mem_labelSubcomplex_iff`,
  `faceHeight_le_iff` and `mem_complex_iff` characterize the closed faces; `range_barycentricMap`
  states that the image of the barycentric map equals the geometric support.
  For complexes with finitely many vertices and Hausdorff geometric support,
  `lowerStarRealizationHomotopyEquiv` compares each lower-star realization with the geometric
  sublevel, and
  `lowerStarRealizationHomotopyEquiv_toFun_eq_inclusion` identifies its forward map with the
  inclusion. `lowerStarHomologyComparison` and `lowerStarHomologyComparison_hom` give the natural
  singular homology isomorphism for a coefficient object in any category meeting the singular
  homology functor's hypotheses. The unit-square theorem `unitSquare_xPlusY_thresholdOne` checks
  that the two diagonal lower-star carriers differ while their geometric sublevels agree;
  `unitSquare_vertices_finite` records the finite vertex sets, and
  `unitSquare_integerDegreeZeroComparison_maps` checks the degree-zero comparison maps over `ℤ`.

- `Graph.homologyComponentEquiv` identifies degree-zero homology of a finite graph complex
  with the free module on connected components, and `homologyComponentEquiv_vertex` gives the
  image of each vertex class. `finrank_homology_eq_natCard_connectedComponent` identifies the
  H₀ dimension with `Nat.card G.ConnectedComponent`. `complex_eq_mathlib_ofSimpleGraph` relates
  the graph complex to Mathlib, and `edge_pair_mem` constructs a face from an adjacency.
  `cycleIncl_zero_bijective` gives the degree-zero cycle inclusion bijection when the source
  contains every ambient singleton face.
  `edgeSetWeightFilter` puts vertices at zero and edges at their nonnegative weights;
  `thresholdGraph_complex_eq_sublevel` identifies its nonnegative sublevels with threshold
  graphs. The edge-face API includes endpoint pairs. `TDA.Simplicial.vertexChain`,
  `TDA.Simplicial.edgeEnds`, `TDA.Simplicial.signed_boundary_edge` and
  `TDA.Simplicial.signed_path_boundary` give vertex chains, ordered endpoints, edge boundaries
  and path differences. `GraphH0Examples.twoVertexThreshold_example` checks a unit-weight edge
  insertion and the resulting H₀ image rank.

- `SimpleGraph.IsAcyclic.card_edgeSet_add_card_connectedComponent` counts the edges and
  components of a forest on a finite vertex type. `TDA.Simplicial.Graph.acceptedGraph` represents
  a finite edge set without requiring a finite vertex type, with adjacency, subgraph-inclusion,
  edge-set and edge-count results in `TDA.Simplicial.Graph.acceptedGraph_adj_iff`,
  `TDA.Simplicial.Graph.acceptedGraph_mono`, `TDA.Simplicial.Graph.acceptedGraph_le`,
  `TDA.Simplicial.Graph.acceptedGraph_edgeSet`, and
  `TDA.Simplicial.Graph.acceptedGraph_card_edgeSet`. The `kruskalAccepted` and `kruskalGraph`
  constructions accept edges in nondecreasing weight order, with equal weights ordered by edge
  position in the chosen finite enumeration. The resulting graph is acyclic and preserves
  reachability, so it is connected exactly when the input is connected. For every
  threshold, the accepted low-weight edge count plus the threshold graph's component count
  equals the vertex count, including tied weights. For a finite ordered vertex type and field
  coefficients, `edgeSetWeightFilter G w hw` with nonnegative weights gives an H₀ sublevel map
  from `t` to `s` whose rank equals the component count at `s` when `0 ≤ t ≤ s`.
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
  `TDA.Simplicial.Graph.edgeSetWeightFilter_sublevelH0Rank_eq_card` state these graph and
  homology correspondences.

- For finite connected graphs with nonnegative edge weights and field coefficients,
  `kruskalAccepted_card` counts the accepted spanning-tree edges, and
  `connectedComponentNatCardEqOne` gives the component count of a connected graph.
  `kruskalThreshold_component_count` gives the threshold component count from
  accepted edges above the threshold, and `kruskalThreshold_component_count_drop_at_weight`
  equates the component-count drop across a gap-free threshold pair with the number
  of accepted edges at that weight. `kruskalH0Barcode` defines the predicted ordinary H₀
  diagram, and `kruskalH0Barcode_finitePart` gives its finite-point multiset.
  `dgm_edgeSetWeightFilter_eq_kruskalH0Barcode` identifies ordinary H₀ as one essential class
  and finite bars at positive accepted Kruskal edge weights, retaining multiplicity; the
  diagram, total-persistence, triangle, and zero-weight theorems accept a caller's
  graph-complex face enumeration.
  Zero-weight edges add no finite bars. `totalPersistence_one_eq_kruskalAccepted_weight` sums the
  finite bar lengths as the accepted edge-weight sum. `spanningTreeWeight` defines a tree's
  weight, and `spanningTreeWeight_eq_edgeFinset_sum` gives its edge-sum formula
  for a subgraph using the caller's `Fintype T.edgeSet` instance.
  `kruskalGraph_le` states subgraph inclusion, and
  `kruskalGraph_weight_eq_accepted_sum` computes Kruskal's tree weight from its accepted
  edges. `kruskalGraph_weight_le` proves minimality among spanning trees;
  `kruskalGraph_isMinimumSpanningTree` packages the result.
  `totalPersistence_one_eq_mst_weight` identifies the finite H₀ lifetime sum with the
  minimum spanning tree weight, and `totalPersistence_one_le_spanningTreeWeight` bounds it
  by every spanning-tree weight. `triangle_edge_weights`, `triangleWeight_nonneg` and
  `triangle_1_1_2` state the triangle data and tied-weight result;
  `zeroWeight_edges_produce_no_finite_bar` states the zero-weight fixture.
  `TDA.Persistence.Internal.bottomMapRank_zero` and
  `TDA.Persistence.Internal.incl_rank_congr` share zero-source and equal-endpoint
  homology-map rank calculations within the library. `Internal.finitePart_add` and
  `Internal.finitePart_top_singleton` share finite-part multiset calculations.

- For finite simple graphs on a nonempty vertex type, `componentCountContribution` gives
  the number of components minus one for each spanning edge subset. The polynomial
  `componentCountPolynomial` weights these contributions by $p^{|A|}(1-p)^{m-|A|}$,
  and `componentCountPolynomial_eval` gives the real evaluation formula.
  `componentCountPolynomial_eval_of_fintype` uses the caller's edge enumeration in the sum.
  `componentCountPolynomial_integral_eq_oracle` gives its integral over $[0,1]$ as the real
  cast of `componentCountOracle`, using the coefficient integral `integral_pow_mul_one_sub_pow`.
  `componentCountLayerTotal` sums the contributions within each edge-count layer.
  `componentCountLayerMean` divides by the layer size, and
  `componentCountOracle_eq_sum_layerMeans` averages those means.
  `componentCountOracle_of_card_edgeSet_eq_zero` gives $|V|-1$
  when the graph has no edges. The complete-graph theorems
  `componentCountOracle_completeGraph_fin_one`, `componentCountOracle_completeGraph_fin_two`
  and `componentCountOracle_completeGraph_fin_three` give $0$, $1/2$ and $3/4$.

- `uniformWeightMeasure` is the law of independent uniform $[0,1]$ weights on a finite index
  type: the product of Lebesgue measure restricted to $[0,1]$, a probability measure
  (`uniformWeightMeasure_isProbabilityMeasure`) with box masses `uniformWeightMeasure_pi`,
  cube mass `uniformWeightMeasure_cube` and almost sure cube membership
  `ae_uniformWeightMeasure_mem_Icc`. `thresholdEdgePattern` collects the indices of weight at
  most a threshold (`mem_thresholdEdgePattern`); its level events are measurable
  (`measurableSet_thresholdEdgePattern_prod`, `measurableSet_thresholdEdgePattern`), meet the
  cube in a rectangle (`thresholdEdgePattern_eq_inter_cube`) and have probability
  $p^{|A|}(1-p)^{|E|-|A|}$ for $p ∈ [0,1]$ (`uniformWeightMeasure_thresholdEdgePattern`,
  `uniformWeightMeasure_real_thresholdEdgePattern`).
  `thresholdComponentExcess` is the number of connected components of a weight-threshold graph
  minus one, with bounds `thresholdComponentExcess_nonneg` and `thresholdComponentExcess_le`.
  `intervalIntegral_zero_one_ite_lt` integrates a strict indicator over $[0,1]$, and
  `intervalIntegral_thresholdComponentExcess_eq_mst_weight` integrates the excess of a connected
  graph with weights in $[0,1]$ to Kruskal's minimum spanning tree weight.
  `weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern` and
  `thresholdComponentExcess_eq_componentCountContribution` express the threshold graph and its
  excess through the threshold edge pattern; `measurable_thresholdComponentExcess` and
  `integrable_thresholdComponentExcess` give joint measurability and integrability.
  `intervalIntegrable_integral_thresholdComponentExcess` gives interval integrability of the
  expected excess under the uniform edge-weight law for every $0 ≤ a ≤ b ≤ 1$ on a finite,
  nonempty vertex type with a finite edge enumeration.
  `integral_thresholdComponentExcess_eq_eval_componentCountPolynomial` gives the expectation at
  a fixed threshold in $[0,1]$. For a connected finite graph with independent uniform $[0,1]$ edge
  weights, `integral_mst_weight_eq_integral_thresholdComponentExcess` writes the expected
  minimum spanning tree weight as the integral over $p ∈ [0,1]$ of the expected threshold
  component excess, and `integral_mst_weight_eq_componentCountOracle` identifies it with the
  real cast of `componentCountOracle`.
  `integral_totalPersistence_one_eq_componentCountOracle` identifies the expected sum of
  finite H₀ lifetimes on the weights clamped to $[0,1]$ by `clampUnitWeight` with the same cast
  (`clampUnitWeight_nonneg`, `clampUnitWeight_le_one`, `clampUnitWeight_eq_self`,
  `ae_clampUnitWeight_eq_self`); `integrable_mst_weight` and `integrable_totalPersistence_one`
  give integrability. The H₀ expectation theorems use caller-supplied
  `Fintype G.edgeSet` and `Fintype (TotalFace (complex G))` instances. The two oracle
  equalities derive vertex nonemptiness from connectivity.
  The complete-graph theorems `integral_mst_weight_completeGraph_fin_one`,
  `integral_mst_weight_completeGraph_fin_two`, `integral_mst_weight_completeGraph_fin_three`,
  `integral_totalPersistence_one_completeGraph_fin_one`,
  `integral_totalPersistence_one_completeGraph_fin_two` and
  `integral_totalPersistence_one_completeGraph_fin_three` give $0$, $1/2$ and $3/4$.

- In positional `@` applications of `integral_mst_weight_eq_componentCountOracle`,
  `integral_totalPersistence_one_eq_componentCountOracle` and
  `integral_thresholdComponentExcess_top_div_card_mem_Icc`, drop the `Nonempty V` argument.
  The first two use the connectedness proof. The third derives positive cardinality from
  $40 ≤ np$ and $p ∈ [0,1]$.

- Under `uniformWeightMeasure E`, the law of independent uniform $[0,1]$ weights on a finite
  index type `E`, and for $p ∈ [0,1]$ (endpoints included),
  `uniformWeightMeasure_real_thresholdEdgePattern_cylinder` gives probability
  $p^{|F_1|}(1-p)^{|F_0|}$ to the event that every coordinate of a finset $F_1$ is $≤ p$ and
  every coordinate of a disjoint finset $F_0$ is $> p$, the other coordinates being
  unrestricted. For the `≤`-threshold pattern `thresholdEdgePattern ω p` and every real $p$,
  `measurableSet_thresholdEdgePattern_mem` makes every set of patterns a measurable event,
  `integrable_comp_thresholdEdgePattern` makes every real function of the pattern integrable,
  and `integral_card_filter_thresholdEdgePattern` writes the expected number of indices of a
  finite family whose pattern predicate holds as the sum of the probabilities; for
  $p ∈ [0,1]$, `integral_comp_thresholdEdgePattern` writes the expectation of a function of
  the pattern as the sum over patterns $A$ of its value times $p^{|A|}(1-p)^{|E|-|A|}$.
  For a simple graph `H`, `componentCountOfSize H k` is the number of connected components
  with exactly $k$ vertices and `treeComponentCountOfSize H k` the number of those whose
  induced graph is a tree. On a finite vertex type with $n$ vertices,
  `treeComponentCountOfSize_le_componentCountOfSize` compares the two,
  `componentCountOfSize_zero` and `componentCountOfSize_eq_zero_of_lt` give zero for $k = 0$
  and $k > n$, `card_connectedComponent_eq_sum_componentCountOfSize` writes the number of
  connected components as the sum of `componentCountOfSize H k` over $1 ≤ k ≤ n$, and
  `sum_mul_componentCountOfSize` gives $n$ as the sum of $k$ times that count.
  `exists_connectedComponent_supp_eq_iff` characterizes the vertex sets of connected
  components as the sets whose induced graph is connected and which no edge leaves, and
  `exists_connectedComponent_supp_eq_and_isTree_iff` does the same for components whose
  induced graph is a tree; on a finite vertex type,
  `ncard_connectedComponent_supp_eq_card_filter`, `componentCountOfSize_eq_card_filter` and
  `treeComponentCountOfSize_eq_card_filter` count such components through $k$-element vertex
  finsets.
  Let the edges of the complete graph `⊤ : SimpleGraph V` on a finite vertex type with $n$
  vertices have the law `uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet` on the actual edge
  subtype, with the caller's `Fintype` instance, and let `weightThresholdGraph ⊤ ω p` keep all
  vertices and the edges of weight $≤ p$. For $k ≥ 1$ and $p ∈ [0,1]$ (endpoints included),
  `integral_treeComponentCountOfSize_weightThresholdGraph_top` identifies the expectation of
  `treeComponentCountOfSize (weightThresholdGraph ⊤ ω p) k`, the number of connected
  components with exactly $k$ vertices whose induced graph is a tree, with
  `expectedTreeComponentCount n k p`, that is
  $\binom{n}{k} k^{k-2} p^{k-1} (1-p)^{b}$ with $b$ = `treeComponentAbsentEdgeCount n k`
  $= k(n-k) + (\binom{k}{2} - (k-1))$ in natural numbers. At $k = 0$ the polynomial is $1$
  and the tree-component count is $0$. For a set `S` of $k ≥ 1$ vertices,
  `uniformWeightMeasure_real_isTree_induce_weightThresholdGraph_top` gives probability
  $k^{k-2} p^{k-1} (1-p)^{b}$ to the event that the threshold graph induces a tree on `S` and
  has no edge leaving `S`, and `uniformWeightMeasure_real_exists_treeComponent_supp_eq` gives
  the same probability to the event that `S` is the vertex set of a connected component whose
  induced graph is a tree; for an edge set `B` of the complete graph on the vertices of `S`,
  `uniformWeightMeasure_real_restrictEdgePattern_eq` gives probability
  $p^{|B|}(1-p)^{\binom{|S|}{2}-|B|+|S|(n-|S|)}$ to the event that the edges of weight $≤ p$
  with both endpoints in `S` are exactly those of `B` and no edge of weight $≤ p$ has exactly
  one endpoint in `S`. The edge bookkeeping for a finset `S` of vertices is
  `completeGraphEdgeEmbedding`, `completeGraphEdgeEmbedding_val`, `restrictEdgePattern`,
  `mem_restrictEdgePattern`, `restrictEdgePattern_eq_iff`, `induce_acceptedGraph_top`,
  `completeGraphCrossEdges`, `mem_completeGraphCrossEdges`, `card_completeGraphCrossEdges`,
  `disjoint_completeGraphCrossEdges_iff`, `disjoint_map_completeGraphEdgeEmbedding_crossEdges`,
  `natCard_edgeSet_top_coe` and `card_of_isTree_acceptedGraph_top`.
  For all natural numbers $n$ and $k$, `intervalIntegral_expectedTreeComponentCount`
  integrates $p ↦$ `expectedTreeComponentCount n k p` over $[0,1]$ to
  `integratedTreeComponentCount n k` $= \binom{n}{k} k^{k-2} (k-1)!\, b!/(b+k)!$, and for each
  fixed $k ≥ 1$, `tendsto_integratedTreeComponentCount` proves that
  `integratedTreeComponentCount n k` tends to $1/k^3$ as $n → ∞$. `pred_le_choose_two` gives
  $k - 1 ≤ \binom{k}{2}$; `treeComponentAbsentEdgeCount_one`,
  `expectedTreeComponentCount_one` and `integratedTreeComponentCount_one` (the last for
  $n ≥ 1$) evaluate the three quantities at $k = 1$, `treeComponentAbsentEdgeCount_self`,
  `expectedTreeComponentCount_self` and `integratedTreeComponentCount_self` at $k = n$, and
  `expectedTreeComponentCount_one_one` gives the value $1$ at $n = k = 1$;
  `expectedTreeComponentCount_eq_zero_of_lt` and `integratedTreeComponentCount_eq_zero_of_lt`
  give zero for $n < k$; `expectedTreeComponentCount_nonneg` (for $p ∈ [0,1]$),
  `integratedTreeComponentCount_nonneg` and `continuous_expectedTreeComponentCount` give
  nonnegativity and continuity in $p$. `integratedTreeComponentCount_one_one`,
  `integratedTreeComponentCount_two_one`, `integratedTreeComponentCount_two_two`,
  `integratedTreeComponentCount_three_one`, `integratedTreeComponentCount_three_two` and
  `integratedTreeComponentCount_three_three` give the values $1$; $1$, $1/2$; $1$, $1/4$,
  $1/4$ of `integratedTreeComponentCount n k` at $(n,k) = (1,1)$; $(2,1)$, $(2,2)$; $(3,1)$,
  $(3,2)$, $(3,3)$. On the complete graphs on one, two, two and three vertices and for
  $k = 1, 2, 1, 3$, `integral_treeComponentCountOfSize_one_completeGraph_fin_one`,
  `integral_treeComponentCountOfSize_two_completeGraph_fin_two`,
  `integral_treeComponentCountOfSize_one_completeGraph_fin_two` and
  `integral_treeComponentCountOfSize_three_completeGraph_fin_three` evaluate the expected
  number of $k$-vertex tree components of the threshold graph at $p ∈ [0,1]$ to $1$, $p$,
  $2(1-p)$ and $3p^2(1-p)$.

- For a simple graph `H`, `nonTreeComponentCountOfSize H k` is the number of connected
  components with exactly $k$ vertices whose induced graph is not a tree
  (`componentCountOfSize_eq_treeComponentCountOfSize_add`,
  `nonTreeComponentCountOfSize_eq_card_filter`, on a finite vertex type). On a finite vertex
  type with $n$ vertices and for every natural number $K$,
  `card_connectedComponent_eq_sum_Icc_add_sum_Ioc` splits the number of connected components
  at size $K$, `succ_mul_sum_Ioc_componentCountOfSize_le` and
  `sum_Ioc_componentCountOfSize_le_div` bound the number of components with more than $K$
  vertices by $n/(K+1)$, `sum_componentCountOfSize_of_card_lt_two_mul_le_one` states that at
  most one component has more than $n/2$ vertices, and
  `card_connectedComponent_le_one_add_sum` bounds the number of components by one plus the
  number of components with at most $n/2$ vertices.
  Let the edges of the complete graph `⊤ : SimpleGraph V` on a finite vertex type with $n$
  vertices have the law `uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet` on the actual edge
  subtype, with the caller's `Fintype` instance, let `weightThresholdGraph ⊤ ω p` keep all
  vertices and the edges of weight $≤ p$, and let $p ∈ [0,1]$, endpoints included. For a set
  `S` of $k ≥ 1$ vertices,
  `uniformWeightMeasure_real_connected_induce_weightThresholdGraph_top_le` bounds by
  $k^{k-2} p^{k-1} (1-p)^{k(n-k)}$ the probability that the threshold graph induces a
  connected graph on `S` and has no edge leaving `S`; for a set `S` of $k$ vertices,
  `uniformWeightMeasure_real_connected_not_isTree_induce_weightThresholdGraph_top_le` bounds
  by $\binom{\binom{k}{2}}{k} p^k$ the probability that it induces on `S` a connected graph
  that is not a tree (`val_mem_edgeSet_acceptedGraph_top_iff`).
  `integral_componentCountOfSize_weightThresholdGraph_top_le` bounds the expected number of
  connected components with exactly $k ≥ 1$ vertices by
  $\binom{n}{k} k^{k-2} p^{k-1} (1-p)^{k(n-k)}$, and
  `integral_nonTreeComponentCountOfSize_weightThresholdGraph_top_le` bounds the expected
  number of components with exactly $k$ vertices whose induced graph is not a tree by
  $\binom{n}{k}\binom{\binom{k}{2}}{k} p^k$, for every $k$. For the expected threshold
  component excess $h(p)$ (expected number of connected components minus one) and
  $T_{n,k}(p)$ = `expectedTreeComponentCount n k p`:
  `abs_integral_thresholdComponentExcess_top_sub_sum_le` gives
  $|h(p) - \sum_{k=1}^{K} T_{n,k}(p)| ≤ 1 + n/(K+1) + \sum_{k=1}^{K}
  \binom{n}{k}\binom{\binom{k}{2}}{k} p^k$ for every natural number $K$
  (`neg_one_le_integral_thresholdComponentExcess_top_sub_sum` and
  `integral_thresholdComponentExcess_top_sub_sum_le` are the lower bound $-1$ and the upper
  bound with $-1$ kept), `abs_integral_thresholdComponentExcess_top_sub_sum_card_le` gives the
  same bound for $|h(p) - \sum_{k=1}^{n} T_{n,k}(p)|$,
  `sum_Ioc_expectedTreeComponentCount_le` gives $\sum_{K<k≤n} T_{n,k}(p) ≤ n/(K+1)$ for all
  natural numbers $n$ and $K$, and `integral_thresholdComponentExcess_top_le_sum` gives
  $h(p) ≤ \sum_{1≤k,\,2k≤n} \binom{n}{k} k^{k-2} p^{k-1} (1-p)^{k(n-k)}$.
  `integrable_comp_weightThresholdGraph` (every real function of the threshold graph of a
  graph with a finite edge type is integrable, for every real $p$) and
  `integral_thresholdComponentExcess_nonneg` (nonempty finite vertex type, every real $p$)
  hold for every simple graph.
  With $C(A,K)$ = `nonTreeComponentConstant A K`
  $= \sum_{k=1}^{K} \binom{\binom{k}{2}}{k} A^k/k!$ (`nonTreeComponentConstant_nonneg` for
  $A ≥ 0$): `abs_integral_thresholdComponentExcess_top_sub_sum_le_of_mul_le` gives
  $|h(p) - \sum_{k=1}^{K} T_{n,k}(p)| ≤ 1 + n/(K+1) + C(A,K)$ for $p ∈ [0,1]$ and $np ≤ A$,
  `abs_integral_thresholdComponentExcess_top_sub_sum_card_le_of_mul_le` gives the same bound
  for $|h(p) - \sum_{k=1}^{n} T_{n,k}(p)|$,
  and `integral_thresholdComponentExcess_top_le_exp` gives $h(p) ≤ 2e\,n\,e^{-np/3}$ for
  $p ∈ [0,1]$ and $np ≥ 40$; `sum_expectedTreeComponentCount_le_exp` gives the same bound
  for $\sum_{k=1}^{n} T_{n,k}(p)$, for every natural number $n$, $p ∈ [0,1]$ and $np ≥ 40$.
  Their forms divided by $n$ in the rescaled
  threshold $x = np$ are `abs_integral_thresholdComponentExcess_top_sub_sum_div_card_le`
  ($1/n + 1/(K+1) + C(A,K)/n$, nonempty vertex type, $x ≤ A$),
  `integral_thresholdComponentExcess_top_div_card_mem_Icc` ($h(p)/n ∈ [0, 2e\,e^{-x/3}]$,
  $x ≥ 40$, which forces $n > 0$) and `sum_expectedTreeComponentCount_div_mem_Icc`
  ($\sum_{k=1}^{n} T_{n,k}(p)/n$ in the same interval, every natural number $n$, $x ≥ 40$).
  `integral_thresholdComponentExcess_top_sub_sum_eq` is the exact decomposition:
  $h(p) - \sum_{k=1}^{K} T_{n,k}(p)$ equals the expected number of components with at most
  $K$ vertices whose induced graph is not a tree, plus the expected number of components with
  more than $K$ vertices, minus one, for $p ∈ [0,1]$ and every natural number $K$. The supporting
  elementary estimates are `choose_mul_pow_le_pow_div_factorial`
  ($\binom{n}{k} p^k ≤ (np)^k/k!$, $p ≥ 0$),
  `sum_choose_mul_choose_mul_pow_le_nonTreeComponentConstant` ($p ≥ 0$, $np ≤ A$),
  `mul_le_three_mul_treeComponentAbsentEdgeCount` ($kn ≤ 3b$ for $n ≥ 9$, $1 ≤ k ≤ n$, $b$ =
  `treeComponentAbsentEdgeCount n k`), `mul_le_three_mul_mul_sub` ($kn ≤ 3k(n-k)$ for
  $2k ≤ n$), `treeCount_div_factorial_le_exp` ($k^{k-2}/k! ≤ e^k$ for every natural $k$),
  `exp_one_mul_mul_exp_neg_div_three_le_half` ($e\,x\,e^{-x/3} ≤ 1/2$ for
  $x ≥ 40$), `choose_mul_treeCount_mul_pow_mul_one_sub_pow_le`
  ($\binom{n}{k} k^{k-2} p^{k-1}(1-p)^m ≤ n\,e\,e^{-np/3}(e\,np\,e^{-np/3})^{k-1}$ for
  $k ≥ 1$, $kn ≤ 3m$, $p ∈ [0,1]$), `sum_Icc_geometric_exp_le` ($np ≥ 40$),
  `sum_filter_choose_mul_treeCount_mul_pow_le_exp` ($p ∈ [0,1]$, $np ≥ 40$, every $n$) and
  `intervalIntegral_exp_tail_le`
  ($\int_a^1 2e\,n\,e^{-np/3}\,dp ≤ 6e\,e^{-na/3}$ for every natural $n$ and real $a$).
  `natCard_edgeSet_top` counts the $\binom{|W|}{2}$ edges of the complete graph on any finite
  type `W`. `nonTreeComponentConstant_two` and `nonTreeComponentConstant_three` give
  $C(A,2) = 0$ and $C(A,3) = A^3/6$ for every real $A$, and
  `integral_thresholdComponentExcess_completeGraph_fin_two_sub_sum` shows that the lower bound
  $-1$ is attained on the complete graph on two vertices:
  $h(p) - (T_{2,1}(p) + T_{2,2}(p)) = -1$ for every $p ∈ [0,1]$.

- **The ζ(3) limit for the complete graph.** Let each edge of the complete graph on $n$
  vertices carry an independent uniform $[0,1]$ weight: the weights have the law
  `uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet` on the actual edge subtype, with the
  caller's `Fintype` instances for every $n$. `tendsto_integral_mst_weight_completeGraph`
  proves that the expectation of `spanningTreeWeight ⊤ ω (kruskalGraph ⊤ ω)`, the weight of
  Kruskal's minimum spanning tree, tends as $n → ∞$ to the real number
  `∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3`, that is $\sum_{k ≥ 1} 1/k^3 = ζ(3)$ with the index
  shifted to start at $0$; `tendsto_integral_totalPersistence_one_completeGraph` proves the
  same limit for the expectation of
  `Diagram.totalPersistence 1 (dgm k (edgeSetWeightFilter ⊤ (clampUnitWeight ω) _) 0)`, the
  sum of the finite H₀ lifetimes of the edge-weight filtration of the complete graph, with
  all vertices born at zero, on the weights clamped to $[0,1]$, over a field `k : Type` (a
  field in the universe of the vertex types `Fin n`), with the caller's `Fintype` instances
  on the faces of the graph complexes. Both sequences are indexed
  by the number $n$ of vertices; the term at $n = 0$ does not affect the limit, and the terms
  for $n ≥ 1$ are `(componentCountOracle ⊤ : ℝ)`;
  `tendsto_componentCountOracle_completeGraph` proves that
  `(componentCountOracle (⊤ : SimpleGraph (Fin (n + 1))) : ℝ)` tends to the same series value.
  `summable_one_div_succ_pow_three` proves that the series is summable,
  `sum_Icc_one_div_pow_three_eq_sum_range` identifies $\sum_{k=1}^{K} 1/k^3$ with its $K$-th
  partial sum, `tsum_one_div_succ_pow_three_eq_riemannZeta` identifies the coercion of its
  sum to `ℂ` with `riemannZeta 3`, and `tsum_one_div_succ_pow_three_eq_re_riemannZeta`
  identifies the sum with `(riemannZeta 3).re`;
  `tendsto_integral_mst_weight_completeGraph_riemannZeta` states the first limit and
  `tendsto_integral_totalPersistence_one_completeGraph_riemannZeta`, which again takes a
  field `k : Type`, the second, for the same law, observables and indexing, with that value.
  With $I_{n,k}$ = `integratedTreeComponentCount n k` and $C(A,K)$ =
  `nonTreeComponentConstant A K`, for a natural number $n$, a real $A$ with $40 ≤ A ≤ n$ and
  every natural number $K$: `sum_Ioc_integratedTreeComponentCount_le` gives
  $\sum_{K<k≤n} I_{n,k} ≤ A/(K+1) + 6e\,e^{-A/3}$;
  on a nonempty finite vertex type with $n$ vertices,
  `abs_componentCountOracle_top_sub_sum_integratedTreeComponentCount_le` gives
  $|$`componentCountOracle ⊤`$ - \sum_{k=1}^{n} I_{n,k}| ≤ A(1 + C(A,K))/n + A/(K+1) +
  6e\,e^{-A/3}$, and
  `abs_componentCountOracle_top_sub_sum_Icc_integratedTreeComponentCount_le` gives
  $|$`componentCountOracle ⊤`$ - \sum_{k=1}^{K} I_{n,k}| ≤ A(1 + C(A,K))/n + 2A/(K+1) +
  12e\,e^{-A/3}$. On a nonempty finite vertex type with $n$ vertices and with the caller's
  `Fintype` instance on the edge subtype,
  `componentCountOracle_top_sub_sum_eq_intervalIntegral_nonTree` identifies
  `componentCountOracle ⊤` minus $\sum_{k=1}^{n} I_{n,k}$ with the integral over $p ∈ [0,1]$
  of the expected number, under independent uniform $[0,1]$ edge weights, of connected
  components of the threshold graph (edges of weight $≤ p$) whose induced graph is not a
  tree, minus one;
  `tendsto_componentCountOracle_completeGraph_sub_sum_integratedTreeComponentCount` proves
  that this quantity tends to $0$ along `Fin (n + 1)`,
  `tendsto_intervalIntegral_nonTreeComponentCount_sub_one_completeGraph` states the same limit
  for the complete graph on $n$ vertices, with the law
  `uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet` and indexed by the number $n$ of
  vertices, as the limit of that integral, with the subtraction of one inside the integral
  over the whole threshold interval, and
  `exists_forall_sum_Ioc_integratedTreeComponentCount_le` gives, for every $ε > 0$, natural
  numbers $K_0$ and $N$ with $\sum_{K<k≤n} I_{n,k} ≤ ε$ for all $K ≥ K_0$ and $n ≥ N$.
  `nine_eighths_le_tsum_one_div_succ_pow_three` and
  `tsum_one_div_succ_pow_three_le_five_fourths` give the bounds $9/8$ and $5/4$ for the limit
  value `∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3`.

- For field coefficients, `NormedBand.convolutionWitnessEquiv` identifies each band witness
  with a closed-ball convolution witness, with both equations at twice the radius.
  For nonnegative radius on the real line over a field, `realConvolutionWitnessEquiv_maps`
  identifies both maps of the resulting real witness by precomposition with the inverse
  comparison of convolution functors. `convolutionDirectImageWitness` and
  `convolutionProperSupportDirectImageWitness` give the
  ordinary and proper-support direct-image applications.

- For each Euclidean inverse image of an orthant sheaf, restriction of the closed-box
  correspondence to its lower corner is invertible (`isIso_cornerEvaluation_inverseImage`).
  The proof contracts the box along its ordered segments. The correspondence lemmas
  `isIso_restrict_section` and `restrict_section_factors` compute restrictions along a
  deformation and along any second section. The API includes `pushforwardSpecializes`,
  `pushforwardSpecializes_refl`, `pushforwardSpecializes_trans`, `pullbackSpecializes`,
  `pullbackSpecializes_refl`, `pullbackSpecializes_trans`, `conjugate_leftAdjointUniq`,
  `pullbackSpecializes_comp`, `pullbackSpecializesPlus`, `pullbackSpecializesPlus_refl`,
  `pullbackSpecializesPlus_trans` and `pullbackSpecializesPlus_comp`.
  `specializeInput`, `isIso_restrictAlong`, `corrPullbackInputIso`,
  `corrRestr_pullbackInput_app`, `corrRestrAlong_pullbackInput_app`,
  `corrRestrAlong_comp` and `corrRestrAlong_congr` support restrictions of correspondences;
  `specializes_toOrthant`, `upperInput`, `specializes_lower` and
  `isIso_lower_restriction` establish the lower-corner comparison. The image-class
  conclusion is `isIso_cornerEvaluation_of_mem_essImage`.

- The inverse-image functor on ordinary positive-orthant sheaves is fully faithful
  (`fullyFaithfulPullback`); its degree-zero derived image is fully faithful as well
  (`fullyFaithfulInverseImage`). The local-section theorem
  `exists_pullback_section_representative` supports the stalk argument. The germ maps
  `germAtGeneralization` and `isLocallyConstant_germAtGeneralization` track sections along
  continuous families; `germ_eq_zero_of_le` propagates vanishing and `exists_lower_mem`
  supplies strictly lower points in Euclidean open sets. Over a field, `bandSourceShiftIso`
  identifies the finite-radius band with the inverse image of the orthant source shift.

- In finite real dimension, `NormedBand.convolutionCompPlus` composes two closed-ball
  convolutions at nonnegative radii. The map uses proper base change and restriction along
  addition of the two increments. `bandIsoConvolutionPlus_comp` identifies it with the band
  composition isomorphism.

- For sup-norm boxes on finite coordinate space, `cornerEvaluation` restricts the band
  to the graph of its lower corner. Two successive evaluations factor through the band
  compositor and the lower corner at the sum radius (`iteratedCornerEvaluation_eq`).
  The intermediate point at that endpoint is unique (`middle_eq_lower`).

- A `EuclideanOrthantImage.Presentation` identifies a Euclidean object with the degree-zero
  inverse image of an orthant quotient and requires proper addition on its closed support
  times the positive orthant. The criterion `hasProperImagePresentation_iff` tests compactness
  of lower clippings. The images of the plane line module and zero have empty support and
  admit `imageWitness_lineModule_zero` at every radius. The raw modules admit no witness at zero.

- Over a field, `NormedBand.bandIsoConvolutionPlus` identifies the band functor of a proper
  normed additive commutative group with convolution by the constant sheaf on a closed ball.
  The comparison respects scalar restriction and augmentation. For finite-dimensional real
  normed `E`, `NormedBand.isGE_isLE_convolutionPlus_obj` sends cohomological bounds `[m, n]`
  to `[m, n + finrank ℝ E]` at every real radius. On the real line,
  `BandConvolution.isGE_isLE_convolutionPlus_obj` gives the bounds `[m, n + 1]`.

- For a constant sheaf on the real line with value `N` on the point, `ordinaryH0RealLineIso`
  identifies ordinary degree-zero cohomology with `N`. With proper support, degree zero vanishes
  (`isZero_compactSupportH0RealLine`) and degree one is `N` (`compactSupportH1RealLineIso`).
  The boundary for the two closed rays gives the latter isomorphism.
  `mem_properSupportSections_toPt_iff` characterizes properly supported global sections
  by vanishing of their germs outside a compact subset.

- The sup-norm band comparison takes radius restriction to restriction of the scalar box
  kernel (`bandIsoConvolution_restr`). The diagonal unit and augmentation correspond to
  `convolutionZeroIso` and `convolutionAug` (`bandIsoConvolution_aug` at each nonnegative radius).
  For nonnegative radii on `Fin n → ℝ` over a field, `bandIsoConvolution_comp` carries
  the band composition isomorphism to `convolutionComp` for the sum of the two radii.

- On `Fin n → ℝ`, `ClosedBoxConvolution.bandIsoConvolution` identifies the sup-norm band
  with convolution by the scalar sheaf of the closed coordinate box. The gauge inequality
  and the displacement test describe the kernel (`mem_box_iff_gauge_le`,
  `mem_band_iff_sub_mem_box`). The `shear` identifies input, output, and nested boxes via
  `shear_input`, `shear_output`, and `incl_shear`. Addition on the support cylinder is proper
  (`isProperMap_output`), giving the proper-support comparison `convolutionIsoCylinder`.

- `NormedBand.properSupportDirectImageWitness` gives a radius-`r` band witness for maps
  to a finite-dimensional real normed space with displacement at most `r ≥ 0` on a common
  closed support of the input cohomology sheaves. Properness of one restriction implies
  properness of the other by `isProperMap_of_dist_le`. The comparison
  `properSupportImageIsoRestricted` identifies each proper-support image with the ordinary
  image of the restriction. Both witness composites are the augmentations at `r + r`.

- For two principal births in the plane, the coordinate witness threshold is the sup norm
  of their difference, including equality. Their Euclidean inverse images are constant sheaves
  on the strict birth orthants extended by zero. The lower corners of two successive box bands
  compose under `NormedBand.TComp`. At the coordinate bound, `boxGeneratorPair` constructs
  both derived sheaf arrows. The nonempty closed complement in each box fibre has the derived
  cohomology of a point for constant coefficients. On such a box the derived sections of the
  open extension vanish, including at a boundary face. On a box inside the birth open, corner
  evaluation preserves the constant generator. The map `cornerEvaluation` is an isomorphism
  at every nonnegative radius. Under the resulting birth isomorphism, the radius map is
  the inclusion of the corresponding translated birth opens. Every two-birth band witness
  bounds the sup-norm distance of the births by its radius. Two successive lower corners
  shift the birth by the sum of the radii through the band compositor. Box generators from
  one convolved birth agree after inclusion of their targets into the scalar sheaf.
  At fixed radius, `boxBirthIso_hom_inclusion` identifies the band transform of a birth
  inclusion with the inclusion between the translated strict orthants. The two successive
  birth isomorphisms compose to the iterated corner isomorphism after reassociating the
  coordinate shifts (`boxBirthIso_comp`). Every box generator intertwines the inverse
  birth corrections at its source and target (`boxGenerator_correction`).
  The corrected pair gives a band witness (`exists_boxWitness_corrected`). Such a witness
  exists exactly at radii bounding the sup-norm distance (`nonempty_boxWitness_iff`),
  including radius one for the diagonal births at zero and one.

- On orthant sheaves, `inverseTranslationAdjunction` identifies arrows out of pushforward
  by the positive diagonal translation with arrows into the orthant shift.
  `inverseTranslationAdjunction_homEquiv_app` evaluates the adjoint on any open.
  `homEquiv_sourceTransition`, `sourceTransition_zero_app`, and `homEquiv_radiusMap` describe
  restrictions. `homEquiv_sourceComposite` and `sourceComposite_eq_iff` give the two
  witness equations in `sourceInterleavingEquiv`, with the coordinate distance recovered by
  `iInf_sourceInterleaving_orthantQ`. The preimage of a basic open is computed by
  `map_inverseTranslation_orthant`. The diagonal gauge body and its sup norm are given by
  `diagonal_gaugeBody_eq_Icc` and `gauge_diagonal_cube`.

- `OrthantClipping.isProperMap_addOn_iff` characterizes properness of addition on
  `A ×ˢ Ici 0` for closed coordinate sets `A` by compactness of their lower clippings.
  For a translated positive orthant the clipping is a compact box. With the negative
  orthant the fibre over the birth contains an unbounded diagonal ray in positive dimension.

- `BandConvolution.bandIsoConvolutionPlus` identifies the real-line band
  correspondence with convolution by the closed interval kernel on the
  bounded-below derived category. The isomorphism respects scalar restriction
  by `bandIsoConvolutionPlus_restr` and the zero-radius unit by
  `bandIsoConvolutionPlus_unit`.

- `TDA.Sheaf.ClosedExternalTensor` identifies the external tensor with a closed
  scalar kernel with the direct image of the second projection pullback on the
  closed cylinder. `closedKernelExternalTensorIso_stalk_tmul` computes the
  comparison as scalar multiplication on the cylinder, and
  `closedKernelExternalTensorPlusIso_restrict` identifies derived scalar
  restriction with the inclusion unit.

- `TDA.Sheaf.SheafTensor` constructs tensor and external products of module
  sheaves. The natural stalk comparisons `stalkSheafTensorIso` and
  `stalkExternalTensorIso` identify the germ of a tensor of sections with the
  tensor of their germs. Over a field, `externalTensorLeft_exact` gives exactness
  with a fixed first factor and `externalTensorLeftPlus` acts on bounded-below
  derived objects.

- `IntervalEndpoints.finrank_intervalExtOne` and
  `IntervalEndpoints.finrank_gradedInterval_hom_adjacent` compute the adjacent
  morphism dimension by the decidable endpoint test `extOneAllowed`.
  `bandComposite_eq_zero_of_ne_normalized_block` gives vanishing of a composite term
  built from two maps of radius `r ≥ 0` when the outer labels agree in effective degree
  and normalized endpoint type and the middle label differs in either. The common
  normalization radius `s ≥ 0` has `2 * s` strictly above all three thresholds.
  `convolveRadiusMap_comp`
  identifies common convolution of an individual composite with the composite
  of the convolved maps. `Witness.convolve_hom_eq_convolveRadiusMap` gives the
  comparison on the forward map of a witness.

- `TDA.Sheaf.BandIntervalRawExt` computes first extension groups of real interval
  sheaves on a common stratification by the point-to-cell coboundary. For graded
  interval sheaves the endpoint cuts give the dimension in equal degrees, and
  morphisms vanish outside degree differences zero and one.

- `TDA.Sheaf.BandIntervalMVReverse` proves the reverse finite PL bound
  `distanceB_realizationHeight_le_intervalMVDistance` and the equality
  `intervalMVDistance_eq_distanceB_realizationHeight` over a field.
  `Witness.exists_gradedMatching_cost_le_of_normalized` transfers matching costs
  from a normalized band witness to the original occurrences, and
  `HasWindowCohomologyInterleaving.exists_gradedMatching_cost_le` applies the
  transfer to an ordinary cohomological window interleaving.
  `intervalMVDistance_realizationHeight_eq_zero_iff_nonempty_iso` and
  `intervalMVDistance_realizationHeight_eq_zero_iff_gradedBarcodeSets` classify
  distance zero by the bounded direct image up to isomorphism and the graded
  multisets of interval supports. The triangle boundary fixture uses the
  equality to compute the interval Mayer–Vietoris distance under translation.

- `TDA.Sheaf.BandWindowWitness` constructs a band witness on normalized interval
  sums from `HasWindowCohomologyInterleaving`, the common-radius cohomological
  window equations in all integer degrees. `HasWindowCohomologyInterleaving.congr`
  transports the equations along isomorphisms, and
  `HasWindowCohomologyInterleaving.exists_normalized_biproduct` lifts them after
  common convolution above the bounded-open thresholds. The window pull
  respects inclusions by `windowPull_restrict`, composition by
  `windowPull_comp_map`, and augmentation by `windowPull_aug`.

- `TDA.Sheaf.IntervalWindowCohomology` gives `windowSectionsHomEquiv` for
  reconstructing real-line sheaf morphisms from natural maps of interval sections.
  `windowSectionsHomEquiv_apply` and `windowSectionsHomEquiv_symm_apply` compute
  the two directions on each window. `windowCohomologySingleIso` identifies the
  cohomology in the degree of a single with ordinary sections and intertwines
  pure maps by `windowCohomologySingleIso_naturality`.
  `windowCohomology_additive` gives additivity on derived morphisms.
  `isZero_windowCohomology_gradedInterval` gives vanishing outside the sheaf
  degree for each interval with at most one omitted endpoint.

- `TDA.Sheaf.ProperBaseChange` proves that the derived base-change mate of
  a proper map from a regular Hausdorff space to a Hausdorff space is
  invertible in every pullback square (`isIso_baseChange_of_isProperMap`).
  `isIso_baseChange_of_compactFibre` gives the derived point comparison
  with sections on the compact Hausdorff fibre. The fixtures
  `isIso_baseChange_compactProjection` and `isIso_baseChange_intervalFibre`
  apply the comparisons to compact projections and interval fibrations.

- `TDA.Sheaf.SoftAcyclic` defines softness on compact subsets (`IsSoft`).
  `isSoft_pullback_of_isFlasque` and `isSoft_of_isFlasque` give softness from
  flasqueness. On a compact Hausdorff space, `exists_lift_near_compact_of_isSoft`,
  `surjective_globalSections_of_isSoft`, and `isSoft_of_shortExact` give lifting
  and quotient results. `acyclicClass_isSoft` gives the acyclic class for global
  sections, `isIso_rightDerivedFunctorPlusUnit_app_toPt_of_isSoft` computes
  derived sections of bounded-below soft complexes, and `isZero_H_of_isSoft`
  gives positive-degree vanishing. Unit-interval fixtures are
  `isSoft_pullback_unitInterval` and `isZero_H1_pullback_unitInterval`.

- `TDA.Sheaf.CompactSections` identifies sections of an inverse-image sheaf on a compact
  subset of a regular space with the filtered colimit over its open neighbourhoods.
  `OpenNhdsOfImage` is nonempty (`instNonemptyOpenNhdsOfImage`).
  `openNhdsSections` and `compactSectionsCocone` give the diagram and comparison maps.
  `exists_pullbackUnitRes_eq_of_compactSpace` gives neighbourhood
  representatives, and `isColimit_compactSectionsCocone` and
  `isColimit_compactSubsetSectionsCocone` give the colimit property.
  `isIso_baseChangeSheaf_app_of_compactFibre` gives the underived point base-change
  isomorphism for a closed map when the compact fibre has its topology induced from a
  regular space. The fixtures are `isColimit_unitInterval`, `isColimit_empty`, and
  `isIso_baseChangeSheaf_app_projection`.

- `bandOpen_toOpens`, `bandOpen_sup`, and `bandOpen_inf` identify the thickened
  windows of an interval cover. The inverse comparisons `bandWindowCohomologyIso`
  commute with the signed connecting maps by `bandWindowCohomologyIso_inv_openMVδ`.
  `Witness.intervalMVInterleaving` turns a band witness on constant-coefficient
  direct images into a graded interval Mayer–Vietoris witness at the same radius.
  The resulting bound is `intervalMVDistance_le_distance` and, for finite PL heights,
  `intervalMVDistance_le_distanceB_realizationHeight`.
  `TriangleBarcodeExamples.intervalMVDistance_translate` identifies the
  Mayer–Vietoris, band, and graded barcode matching distances with `|t|`
  for translation of the triangle boundary height.

- `TDA.Sheaf.TriangleBarcodeExamples.gradedBarcode_eq` computes the two degree-zero
  bars `[t, t + 2]` and `(t, t + 2)` for the triangle boundary with vertex heights
  `t`, `t + 1`, and `t + 2`. `distanceB_translate` gives the exact band distance `|t|`
  from the height with vertices `0`, `1`, and `2`.

- For an order-connected open `I` and a nonnegative radius `r`, `bandWindowSectionsIso`
  identifies derived sections of the band convolution on `I` with derived sections of the
  input on `bandOpen r I`. Through `bandWindowH0Edge`, `bandWindowSectionsIso_homologyZero`
  recovers `H0TSectionsIso`. The cochain formula is `bandWindowSectionsIso_inv_fac`.
  Window and radius restrictions commute by `bandWindowSectionsIso_restrict` and
  `bandWindowSectionsIso_radius`. Augmentation restricts to the original window by
  `bandWindowSectionsIso_aug`. For successive convolutions, `bandWindowSectionsIso_comp`
  uses the equality of opens `bandOpen_bandOpen`.
  The correspondence maps `corrSheaf` and `corrComparison` have the formulas
  `corrComparison_restr` on complexes and `corrSheaf_unitRes` on sections.
  `singleComparison_comp_fac` factors successive derived comparisons on single objects.

- `hasConstructibleCohomology_boundedDirectImageRealizationHeight` gives constructibility
  at the sorted values of `vertexHeights`, and `hasConstructibleCohomology_realizationHeight`
  allows any stratification containing those heights. For two heights on the same complex,
  `distanceB_realizationHeight_eq_matchingDistance` computes the band distance from their
  graded barcodes in the amplitude of a closed-face cover.
  `height_mem_range_closedFaceHeight` and `range_closedFaceHeight_eq_Icc_vertexHeights`
  identify the vertex values and the endpoints of a face range. The intersection test on windows
  is invariant under `inter_heightRange_nonempty_iff_of_tau_eq` and its nested-window form
  `inter_heightRange_nonempty_iff_of_le`. The value in degree zero is given by
  `closedFaceWindowH0Iso` and `isZero_closedFaceWindowH0`, with invertible restrictions
  `isIso_closedFaceWindowH0_restrict` and unit formula `closedFaceWindowH0Iso_inv_restrict`.
  `closedFaceWindowH0Iso_inv_restrict_assoc` composes the formula with a further map.
  `isZero_closedFaceWindow_of_ne` gives vanishing in other degrees.
  `nonempty_closedFaceIntervalIso` identifies the face image with its closed-bar sheaf.
  `closedFace_cover_induction` extends the window calculation to finite covers,
  yielding `isIso_realizationHeight_basicWindow_restrict` over a ring for nested opens
  basic for the same finite set of breakpoints containing all vertex heights and meeting
  exactly the same breakpoints. Over a field,
  `finiteDimensional_realizationHeight_basicWindow` gives finite-dimensional cohomology
  in each integer degree, and `finiteDimensional_realizationHeight_window` works on any
  order-connected open.
  `nonempty_basicWindowCohomologyIso` compares the cohomology of `basicWindowSections`
  with the sections of the cohomology sheaf on the basis.

- `openSections` and `openSectionsRestr` give evaluation and restriction on opens.
  Evaluation is additive by `openSections_additive` and left exact by
  `openSections_preservesFiniteLimits`.
  `openSections_point_preservesFiniteColimits` gives exactness on the point.
  `derivedSections` has derived restrictions
  `derivedSectionsRestr` with `derivedSectionsRestr_id`, `derivedSectionsRestr_comp`,
  and the termwise formula `derivedSectionsRestr_fac_app`.
  `derivedSectionsH0Iso` and `derivedSectionsH0Iso_restrict` identify degree zero
  and its restrictions on single sheaves. `acyclicClass_openSections` and
  `isIso_derivedSections_comparison_of_isFlasque` compute derived sections on
  flasque complexes. `derivedGlobalSectionsIso` and `derivedSectionsOpenIso` give
  the comparisons to global sections on the point and on open subspaces.
  `derivedSectionsPushforwardIso` identifies sections of a derived direct image with
  sections on the preimage, with the model formula
  `derivedSectionsPushforwardIso_inv_fac_app`, restriction law
  `derivedSectionsPushforwardIso_restrict`, and composition law
  `derivedSectionsPushforwardIso_comp`. The single-complex comparison laws are
  `singlePlusFunctorCompIso_inv_app_ι_map`, `singlePlusFunctorCompIso_inv_app_comp`,
  `singleRightDerivedComparison_naturality`,
  and `homologyZero_single_comparison_naturality`.
  The restriction and model equations can be postcomposed via
  `derivedSectionsRestr_comp_assoc`, `derivedSectionsRestr_fac_app_assoc`,
  `derivedSectionsH0Iso_restrict_assoc`, `derivedSectionsPushforwardIso_inv_fac_app_assoc`,
  and `derivedSectionsPushforwardIso_restrict_assoc`.
- Degreewise sheafification of ordinary singular cochains gives a resolution of the
  constant sheaf over a field on spaces with a basis of contractible opens. Finite
  simplicial realizations and their open subspaces have such a basis.
- `smallSimplicesCover` and `smallChainsCover` give the small simplices and chains of an
  indexed family. If each member is contained in a member of another family,
  `smallSimplicesCover_mono` gives the corresponding inclusion of singular subcomplexes.
  If the interiors cover the space, `quasiIso_smallChainsCoverι` identifies
  their homology with singular homology. `smallChainsCoverMap_comp_ι` gives the
  commutative square for maps carrying each member into a target member.
- `TDA.Topology.DualCochains` gives the unsigned transpose cochain complex and its
  natural pairing with homology. Over a field, `evaluationNatIso` identifies cohomology
  with the dual of homology, and `evaluation_connecting_apply` pairs the dual connecting
  map with the chain connecting map with positive sign. In finite-dimensional homology,
  `homologyDualCohomologyEquiv` recovers homology by double-dual evaluation, and
  `homologyDualCohomologyEquiv_naturality` commutes with any chain map over the field
  when source and target homology in the selected degree are reflexive.
- For a Hausdorff topological space `E` with `AddCommMonoid E` and `Module ℝ E`,
  projections of compact convex subsets of `E × ℝ` or `E × (V → ℝ)` with `V` finite
  onto their first-coordinate images have invertible derived units.
  Closed embeddings have exact direct image. The restriction sequence for two closed
  pieces is short exact for constant coefficients.
- A closed face has degree-zero direct image given by the constant sheaf on its closed
  height interval, with a skyscraper for a singleton range. A cover by `N` closed faces
  gives amplitude `[0, N - 1]`, and the empty realization gives the zero object.
  `boundedDirectImageRealizationHeight` and `distanceB_boundedDirectImageRealizationHeight_le`
  give bounded representatives and their extended sup stability bound.
- `IntervalEndpoints.nonempty_witness_iff_totalPairCost_le` and
  `IntervalEndpoints.nonempty_witness_zero_iff_deletionCost_le` characterize witness radii
  by the endpoint costs. `nonempty_witness_biproduct_iff_distance_le`,
  `nonempty_witness_of_iso_biproduct_iff_distance_le` and
  `nonempty_witnessB_iff_distanceB_le` give the radius criterion for finite graded interval
  sums, objects presented as such sums, and bounded objects with constructible cohomology.
  `nonempty_witness_biproduct_at_distance`, `nonempty_witness_of_iso_biproduct_at_distance`
  and `nonempty_witnessB_at_distanceB` realize each finite distance by a witness.
- `Witness.card_le_neighbors_of_stable` gives the Hall bound for subsets of occurrences
  with deletion costs strictly above the witness radius, when every endpoint label on
  both sides has `hasDegreeOneOutput = false`. Edges require equal degrees and endpoint
  types and an absolute difference at most the radius in each signed coordinate.
  `Witness.exists_gradedMatching_cost_le` uses common normalization to include bounded
  open summands and gives a matching from a finite witness at its own radius.
  `matchingDistance_le_distance_biproduct`, `distance_biproduct_eq_matchingDistance`,
  `distance_eq_matchingDistance_of_iso` and
  `distanceB_eq_gradedBarcodeMatchingDistance` identify band distance with the least
  graded matching cost for interval sums and bounded constructible objects.
  `IntervalEndpoints.support_nonempty`, `openWindow`, `mem_openWindow`,
  `ordConnected_openWindow`, `closure_inter_openWindow_subset` and `bandOpen_openWindow_le`
  describe the interval windows. `bandCohomologySectionsIso_hom_map` commutes with
  restriction. `IntervalEndpoints.convolved_add`, `convolved_openWindow_le_of_homAllowed`
  and `outer_overlap_of_score_le` give the endpoint bounds for a two-step product.
- For two families of bounded derived sheaves of modules on the real line over a ring,
  `distanceB_biproduct_le` bounds the band distance of their finite biproducts by the supremum
  of corresponding summand distances over the common finite index type.
- Over a field, `distanceB_le_gradedBarcodeMatchingDistance` bounds the band distance of
  bounded real sheaf complexes with constructible cohomology for their respective strictly
  increasing breakpoint sequences by the matching distance of their graded interval
  occurrences, taken over the respective inclusive degree bounds.
- `Witness.biproductHom` gives the component of a finite biproduct witness.
  `Witness.sum_homology_biproductHom_in_block` projects its two-step equation to
  intermediate labels of the outer labels' cohomological degree and endpoint type.
  `homology_band_augmentation_ne_zero_of_lt_deletionCost` gives a nonzero diagonal
  for an occurrence whose deletion cost exceeds the radius. The supporting interfaces
  are `homology_map_bijective_of_iso_single`, `IntervalEndpoints.convolved`,
  `exists_iso_convolved_endpoints`, `IntervalEndpoints.sameType_convolved_left`,
  `IntervalEndpoints.sameType_convolved_right` and `IntervalEndpoints.normalized_deletionCost`.
- `exists_normalizing_radius` gives a common radius beyond the bounded-open thresholds.
  `IntervalEndpoints.normalizationThreshold`, `normalized` and `effectiveDegree` describe
  the resulting support and degree. The type preserves degree under further convolution by
  `normalized_hasDegreeOneOutput`. `exists_iso_normalized` and
  `Witness.exists_normalized_biproduct` realize these supports and degrees on the convolved
  breakpoint families, with the witness radius preserved. `IntervalEndpoints.normalizedEdge`
  compares the effective degrees, endpoint types and signed coordinates.
  `totalPairCost_le_iff_normalizedEdge_or_deletable` characterizes affordable pairs by these
  edges and joint deletion.
- `FiniteOccurrenceMatching.neighbors` and `mem_neighbors` describe neighbours of finite
  selections. `exists_two_sided_of_hall` covers both selections in one partial matching under
  their Hall inequalities. `FiniteMatchingRank.card_le_of_restricted_triangular_product`
  bounds the number of labels by the number of retained intermediate indices.
  `lt_of_abs_sub_gt` and `sum_lt_of_sup_abs_sub_gt` give the strict score increase in one
  and two coordinates.
- `IntervalEndpoints.homAllowed` tests overlap and endpoint compatibility.
  `hom_eq_zero_of_not_homAllowed` gives vanishing, and `bijective_stalkMap_of_homAllowed`
  evaluates allowed morphisms on any common stalk via `bijective_stalkMap_interval_of_arrows`.
  `finrank_hom_of_homAllowed` gives dimension one. `hom_comp_eq_zero_of_different_type` gives
  vanishing through a different endpoint type. The signed `IntervalEndpoints.coordinates`
  satisfy the componentwise radius bounds in `coordinates_le_add_of_nonzero_band_hom`.
  `bandCohomologySectionsIso`, `bandCohomologySectionsIso_app_zero` and
  `bandCohomologyGlobalSectionsIso` identify section maps in a common degree.
  `bandCohomologyStalkIso` and `bandCohomologyStalkIso_hom_naturality` give the stalk
  comparison when the section-to-stalk germs are isomorphisms.
  `bandCohomologyStalkIso_hom_eq_of_le` compares these identifications under restriction.
  `IntervalEndpoints.coefficientPoint` and `coefficientPoint_mem_inter` specify the original
  stalk for translating supports. `exists_band_coefficient_window` supplies a comparison
  open for both sheaves.
- `isLocallyConstantOn_iff_locally_iso_constantSheaf` characterizes interval-local constancy
  on the real line by local isomorphisms to Mathlib's `constantSheaf`. On a convex open `N`,
  `isoConstantSheafOfIsLocallyConstantOn` identifies a locally constant sheaf restricted to
  `N` with the constant sheaf on `F(N)`. `pullbackConstantSheafIso` preserves the value under
  pullback, and `constShIsoConstantSheaf` compares the two models of constant sheaves.
  `isIso_constSh_unitRes` computes sections over nonempty preconnected opens, and
  `isIso_restrict_constSh` and `isIso_restrict_constantSheaf` identify their restriction maps
  as isomorphisms. `isIso_constantSheaf_counit_of_isIso_Γgerm` detects constancy from global
  germs. Fixtures cover the constant sheaf and the closed left ray sheaf on the punctured line,
  where its local constant values differ across the two components.
- `IntervalEndpoints.totalPairCost` and `IntervalEndpoints.distance_eq_totalPairCost` compute
  the band distance for graded interval sheaves from endpoint and degree data.
  `IntervalEndpoints.ofInterval` supplies endpoint data for finite strata intervals, and
  `IntervalEndpoints.support_ofInterval` gives their support.
  `IntervalEndpoints.pairCost` wraps the numeric cost in `some` for use with
  `GradedMatching.cost_le_iff_of_pairCost`. In a common degree, `distance_interval_Icc_Icc`
  and `distance_interval_Ioo_Ioo` give the maximum absolute endpoint difference.
  `distance_interval_Ico_Ico` and `distance_interval_Ioc_Ioc` give the minimum of this
  endpoint cost and the cost of deleting both intervals. `distance_interval_Ici_Ici`,
  `distance_interval_Iic_Iic`, `distance_interval_Ioi_Ioi` and `distance_interval_Iio_Iio`
  give the absolute endpoint difference for rays of the same type.
  `distance_interval_univ_univ` gives cost zero for the whole-line pair.
  `IntervalEndpoints.sameType` compares endpoint types, and
  `distance_interval_of_different_endpoint_types` gives the larger deletion cost for
  different types in a common degree. A bounded half-open interval can be deleted at
  half its length. The distinct-degree costs include bounded open to closed matches
  in adjacent degrees.
- Real direct images of a fixed bounded-below coefficient complex satisfy extended
  sup stability. `directImageGraph`, `directImageComparison`, and
  `directImageComparison_adjoint` give the graph restriction and its adjoint.
  `corrRestr_map_adjoint` and `transportCounit_TCompOfEq` compute the adjoints of
  correspondence restriction and band composition. `directImageComparison_comp`
  composes comparisons at the summed radius, and `directImageWitness` gives the
  two witness maps. `distance_directImage_le_of_dist_le` and
  `distance_directImage_le` give the radius and extended sup bounds.
  `distanceB_directImage_le` gives the bound for bounded representatives.
  For `realizationHeight` on a finite simplicial realization with
  `constantCoefficients`, `distance_directImage_realizationHeight_le` and
  `distanceB_directImage_realizationHeight_le` specialize these bounds.
  `directImageConstantPointIso` identifies the point image with the skyscraper,
  and `distance_directImage_constantPoint` shows that the point maps attain the bound.

- Finite graded matching bounds the real-band convolution distance. A common-radius
  witness assembles from pair and deletion witnesses on the finite biproduct.
  The matching cost is the supremum of the paired band distances and the distances
  to zero for unmatched copies. Its minimum bounds the distance between the bounded
  constructible complexes reconstructed from their graded barcode occurrences.
  The open interval in degree zero and its midpoint skyscraper in degree one have
  distance equal to half the interval length. Skyscrapers in every cohomological degree have
  infinite deletion cost.

- Extended band convolution distance on the real line. `Witness.symm`, `Witness.mono`,
  and `Witness.trans` exchange, enlarge, and compose band witnesses.
  `Witness.iso`, `Witness.ofIso`, and `Witness.nonempty_zero_iff` give the zero-radius
  isomorphism criterion. `distance` takes the extended infimum of witness radii.
  `Witness.distance_le`, `le_distance_iff`, and `distance_lt_iff` relate bounds to
  witnesses. `distance_eq_top_iff`, `Witness.distance_eq_zero`, and
  `distance_eq_zero_iff` describe infinite and zero distances.
  `distance_self`, `distance_comm`, `distance_triangle`, and `distance_congr` give
  the diagonal, symmetry, triangle, and isomorphism laws. `WitnessB.toPlus`,
  `WitnessB.ofPlus`, and `nonempty_witnessB_iff` compare bounded witnesses with witnesses
  in the bounded-below category. `distanceB`, `distanceB_eq_iInf`, and
  `WitnessB.distance_le` give the bounded distance and its witness bound.
  `WitnessB.symm`, `WitnessB.mono`, `WitnessB.trans`, and `WitnessB.nonempty_zero_iff`
  give the bounded witness laws. `distanceB_self`, `distanceB_comm`,
  `distanceB_triangle`, and `distanceB_congr` give the bounded distance laws.
  For `skyscraperSheaf` in degree zero (`skyscraper`), `exists_iso_T_skyscraper`
  identifies the closed-band interval. `skyscraperStalkIso` and `skyscraperBandStalkIso`
  identify the supported stalks, and `stalk_map_H0Aug_skyscraper` gives the augmentation
  at the support point. `stalk_map_H0Restr_skyscraper` identifies the radius restriction
  on the common band. `aug_skyscraper_ne_zero` and `hom_T_skyscraper_eq_zero`
  give nonvanishing of the augmentation and Hom vanishing beyond the band.
  `nonempty_witness_skyscraper_iff` detects witnesses by absolute separation.
  `distance_skyscraper` gives this separation as the distance, and
  `distance_skyscraper_zero` gives infinite distance to zero.
- Threshold augmentation for the open interval `(a, b)` at `2 * ε = b - a`.
  `aug_interval_Ioo_threshold_ne_zero` proves nonvanishing in `D⁺`, and
  `homologyFunctor_map_aug_interval_Ioo_threshold` gives zero on cohomology sheaves.
  `exists_ext_one_aug_interval_Ioo_threshold` identifies the map with a nonzero
  `Ext¹` class from the midpoint sheaf to the open interval sheaf.
  `hom_extension_interval_eq_zero_of_not_subset` gives Hom vanishing for closed
  interval sheaves when the target interval is not contained in the source.
  `derivedUnit_commShift`, `corrRestr_commShift`, `restr_commShift`, and
  `aug_commShift` give commutation with integer shifts.
- Derived convolution of real interval sheaves. `gradedBarcodeSets_T_interval` gives
  one bar in the degree of the nonempty output set, with exclusivity given by
  `outSet0_eq_empty_of_outSet1_nonempty`. `gradedBarcodeSets_T_decomposition` adds
  the outputs for a finite interval decomposition with multiplicities.
  `nonempty_iso_T_interval_zero` and `nonempty_iso_T_interval_one` identify the shifted
  interval sheaf in the bounded-below derived category. At nonnegative radius,
  `interval_output_nonempty` guarantees an output in degree zero or one.
  `exists_intervalSheaf_T` selects its realization on the sorted shifted breakpoints.
  The endpoint formulas are `exists_intervalSheaf_T_Icc`, `exists_intervalSheaf_T_Ico`,
  `exists_intervalSheaf_T_Ioc`, `exists_intervalSheaf_T_Ioo_below`,
  `exists_intervalSheaf_T_Ioo_threshold`,
  `exists_intervalSheaf_T_Ioo_above`, `exists_intervalSheaf_T_Ici`, `exists_intervalSheaf_T_Ioi`,
  `exists_intervalSheaf_T_Iic`, `exists_intervalSheaf_T_Iio`, `exists_intervalSheaf_T_univ`,
  and `exists_intervalSheaf_T_singleton`. `H0Aug_interval_ne_zero_iff` tests whether
  `H0Aug` is nonzero by intersecting the degree-zero output with the input interval.
  `H0TSectionsIso_hom_aug` and `H0TSectionsIso_hom_aug_assoc` express `H0Aug`
  on order-connected opens by restriction from the thickened open to the open.
  `outSet0_zero` identifies the radius-zero output with the input set.
- Degree-zero radius maps for real band convolution. Under `H0TSectionsIso`,
  `H0Restr` acts over an order-connected open by restriction from the larger thickening
  to the smaller one for real radii `δ ≤ ε`
  (`H0TSectionsIso_hom_restr`, `H0TSectionsIso_hom_restr_assoc`).
  For an interval sheaf over a field and `0 ≤ δ ≤ ε`, `H0Restr_interval_ne_zero_iff` tests
  nonvanishing by intersection of the two degree-zero output intervals.
  `homologyZeroRightDerivedSingleIso_inv_naturality` and
  `homologyZeroRightDerivedSingleIso_inv_naturality_assoc` identify degree zero of a
  derived natural transformation on single complexes with the underived transformation
  for additive left exact functors.
- Degree-one band convolution of real interval sheaves over a field and at nonnegative
  radius. `nonempty_iso_H1T_interval` identifies the sheaf with the interval sheaf of any
  realization of `outSet1`. `exists_intervalSheaf_H1T` gives the isomorphism on the shifted
  breakpoints for a nonempty output. `isConstructible_H1T_interval` gives degree-one
  constructibility and `hasConstructibleCohomology_T_interval` gives constructibility in every
  degree. `hasConstructibleCohomology_T` applies to any constructible sheaf placed in degree
  zero. `exists_mem_inter_subset` gives a point of a basic open equal to every breakpoint
  in that open.
- At any real radius, the degree-one endpoint formulas give `[b - ε, a + ε]` for
  bounded open support with `a < b`, including the midpoint singleton at the threshold.
  Over a field, `isZero_fibreCohomology_one_interval` gives fibre vanishing outside
  `outSet1` using derived category instances for the window and the point. The
  stalk and fibre comparisons and `isZero_stalk_H1T_interval` also use instances
  for the line and each band space. `isZero_homology_T_single` uses the line, band
  spaces, point and all closed windows to give vanishing outside degrees zero and
  one for convolution of a sheaf in degree zero. At nonnegative radius the
  degree-zero and degree-one fibre stalk formulas give the coefficient module
  at centres in `outSet0` and `outSet1`, respectively
  (`nonempty_iso_fibreCohomology_zero_interval`, `nonempty_iso_fibreCohomology_one_interval`),
  and `isZero_fibreCohomology_zero_interval` gives zero degree-zero fibre stalk off `outSet0`
  at nonnegative radius.
- Recognition and degree-zero band convolution of real interval sheaves.
  `nonempty_iso_interval_of_finrank` recognizes interval diagrams by their vertex dimensions and
  internal arrow isomorphisms. `exists_intervalSet_of_strata` represents a nonempty order-connected
  union of strata as an interval set. `nonempty_iso_extension_interval_of_sections` recognizes
  interval sheaves by sections and restrictions on basic opens tested by `MeetsClosed`.
  `outSet0` records the centres where the closed band window meets the interval in a nonempty
  closed set, with endpoint formulas `outSet0_Icc`, `outSet0_Ico`, `outSet0_Ioc`, `outSet0_Ioo`,
  `outSet0_Ici`, `outSet0_Ioi`, `outSet0_Iic`, `outSet0_Iio`, `outSet0_singleton` and
  `outSet0_univ`. For a locally closed order-connected input and an order-connected open,
  `meetsClosed_outSet0_iff` connects the output test on the open to the input test on
  its thickening at any real radius. Over a ring, `H0TSectionsIso_hom_map` and
  `H0TSectionsIso_hom_map_assoc` identify restriction between nested order-connected opens
  in degree-zero convolution with restriction between their thickenings at any real radius.
  `nonempty_iso_H0T_interval` identifies the degree-zero sheaf for an interval set equal to
  the output. `exists_intervalSet_outSet0` and `exists_intervalSheaf_H0T`
  give the interval set and sheaf for a nonempty output on the shifted `bandBreakpoints`;
  `isZero_H0T_interval` handles the empty output. `isConstructible_H0T_interval` gives
  constructibility on those breakpoints, using `isConstructible_of_isZero` for the zero case.
- Restriction of interval sheaf sections along nested order-connected opens via
  `isIso_map_extension_interval` uses relative closedness in the larger open and a point
  of the support in the smaller open. The half-open deletion and bounded pair cost
  formulas recover endpoint order from support equalities via `intervalSet_nonempty`.
  The open-interval to midpoint skyscraper formulas use `intervalSet p J = Set.Ioo a b`
  and `2 * ε = b - a`. The witness criterion also takes `0 ≤ δ` for the witness radius.
- Associativity of band composition (#1175). `TComp_assoc_hom` and `TCompB_assoc_hom` compare
  the two compositions of three nonnegative radii on `D⁺` and `Dᵇ`, using the functor associator
  and `TCompOfEq` for the equality of sums. `hcomp_augB_TCompB_hom` identifies the horizontal
  composite of the bounded augmentations with the augmentation of the sum through `TCompB`.
  Rational fixtures are `TComp_assoc_one_two_three`, `not_isZero_H0_stalk_TTT_one_two_three`,
  `TCompB_assoc_zero_one_two` and `hcomp_augB_TCompB_one_one`.
- Uniqueness of interval decompositions of real persistence modules with index types
  `J J' : Type` of unrestricted cardinality (#1255). `SupportInterval` has `exists_smul_id` and
  `endRingEquiv` (every endomorphism of an interval module over a linear order is a scalar, and
  `End ≃+* k` for a nonempty support) and `comp_eq_zero_of_ne` (a composite
  `module S ⟶ module T ⟶ module S'` vanishes for `S ≠ T`, `S' = S`).
  `AlgebraicFamily.projection` with `inclusion_comp_projection_self` and
  `inclusion_comp_projection_ne` is the coordinate projection of an algebraic sum.
  `AlgebraicFamily.blockMap` and `blockMap_injective` give the injection of the block of
  summands with a given support. For every `S : Set ℝ`, `mk_support_fiber_eq_of_iso` equates
  `Cardinal.mk` of the fibres of summands with support `S` in isomorphic algebraic sums of
  nonempty interval modules. `exists_equiv_support_of_iso` and
  `exists_equiv_support_of_iso_of_iso` give a bijection of the index types preserving supports,
  for an isomorphism of two sums and for two decompositions of one module. The module
  `Persistence.IntervalDecompositionUniquenessClientExamples` states them for closed, open and
  half-open unit intervals and for a client decomposition of a pointwise finite-dimensional
  module, matched with `RealIntervalDecomposition.exists_interval_decomposition` and shown to have
  finite activity.
- Downstream-use audit, family 17 (#1308, #1207): the pivot barcode of the simplicial adapter with
  the vertex order chosen internally. `Persistence.Reduction.SimplicialAdapterOrderFree` has
  `facePrefixBarcode_congr_linearOrder` and `facePivotBarcode_congr_linearOrder` (the barcodes
  agree for two linear orders on the vertex type, given as explicit arguments),
  `facePrefixModuleOrderFree` with `facePrefixModuleOrderFree_obj`, `facePivotBarcodeOrderFree` with
  `facePivotBarcodeOrderFree_eq_facePivotBarcode`, and
  `nonempty_facePrefixModuleOrderFreeIsoPivotBarcodeOrderFree` and
  `nonempty_facePrefixModuleOrderFreeIsoPivotBarcode` (the isomorphism of
  `nonempty_facePrefixHomologyIsoPivotBarcode` for the order-free module). The module
  `Persistence.SimplicialAdapterOrderFreeClientExamples` states them for finite subsets of the
  plane over `ZMod 2`.
- Downstream-use audit, family 16 (#1300, #1207): simplicial homology and diagram bounds with the
  vertex order chosen internally. `Simplicial.HomologyOrderFree` has `simplicialHomologyOrderFree` (the
  order chosen classically), `simplicialHomologyOrderFreeIso` (the isomorphism to
  `simplicialHomology` for every supplied order), `simplicialHomologyIso_of_linearOrder` (homology
  for two orders on the vertices), `simplicialHomologyMapOrderFree` with its naturality against the
  comparison isomorphisms (`simplicialHomologyMapOrderFree_iso_naturality` for a vertex map
  between complexes with supplied vertex orders in the same universe, in each degree over a
  ring), and `finrank_simplicialHomologyOrderFree_eq` and
  `finrank_simplicialHomologyOrderFree_top_zero`. `Persistence.DiagramBoundsOrderFree` has
  `Rips.totalPersistence_diagram_le`, `Cech.diagram` (labels and field in independent universes,
  pseudometric ambient space) with `Cech.diagram_eq_dgm`,
  `Cech.totalPersistence_diagram_le_diameter`,
  `Cech.bottleneck_rips_cech_diagram_le_half_diameter_real`, `alphaRadiusDiagramOrderFree` with
  `alphaRadiusDiagramOrderFree_eq_alphaRadiusDiagram` and
  `bottleneck_alphaRadiusDiagramOrderFree_le_displacement`. The modules
  `Simplicial.HomologyOrderFreeClientExamples` and
  `Persistence.DiagramBoundsOrderFreeClientExamples` state the companions for finite subsets of the
  plane and for labels and field in different universes.
- Downstream-use audit, family 15 (#1301, #1207): transport companions for carriers outside
  universe `0`. `IsRGraph`, `IsConstructibleSpace`, `geometricInterleavingDistance`,
  `constructibleInterleavingDistance` and the graph-PL Reeb statements live over
  `Over (TopCat.of ℝ)` with carriers and vertex types in universe `0`. Between two such carriers,
  a homeomorphism compatible with the heights gives the slice isomorphism
  `RGraph.overIsoOfHomeomorph`, constructibility invariance
  `RGraph.isConstructibleSpace_iff_of_homeomorph` and distance invariance
  `RGraph.constructibleInterleavingDistance_eq_of_homeomorph`.
  For `e : X ≃ₜ Z` with `X : Type u` and `Z : Type`,
  `RGraph.constructibleInterleavingDistance_le_edist_of_homeomorph` bounds the distance
  between the constructible heights transported along `e` by
  `edist (UniformFun.ofFun f) (UniformFun.ofFun g)` on the original heights `f g : C(X, ℝ)`.
  For a vertex type `V : Type u` and an equivalence `e : V ≃ W` with finite `W : Type`,
  `GraphPL.graphPLReebGraph_le_of_equiv`,
  `GraphPL.graphPLReebGraph_le_edist_of_equiv` and
  `exists_graphPLMapperReconstruction_error_le_of_equiv` state the vertex-budget bound, the
  uniform-distance bound and the Mapper reconstruction estimate for `G.comap e.symm` and
  `h ∘ e.symm`. The modules are `Reeb.ConstructibleTransport` and `Mapper.GraphPLTransport`;
  `Reeb.ConstructibleTransportClientExamples` (carrier `ULift.{1} Unit`) and
  `Mapper.GraphPLTransportClientExamples` (vertices `ULift.{1} (Fin 4)`) hold the client checks.
- Downstream-use audit, family 14 (#1291, #1207): public `Fintype` instances on abbreviations of
  mathlib types. `CoordinateGrid.pointFintype` is mathlib's `Pi.instFintype` on
  `∀ i : Fin n, {x : ℝ // x ∈ G i}`, an instance that computes. `Rips.sampleFintype`
  (`Fintype (Set.range t)`) and `FiniteInjectivePresentation.indexFintype`
  (`Fintype (Σ p : P, Fin (finrank k (M.obj p)))` for `[Finite P]`) are ordinary definitions; a
  client obtains them by `letI := sampleFintype t` or `letI := indexFintype M`. After
  `import TDA`, `Fintype (Set.range t)` under `[DecidableEq X]` is `Set.fintypeRange` and
  `Fintype (Σ p : P, Fin (finrank k (M.obj p)))` under `[Fintype P]` is `Sigma.instFintype`.
  `Rips.sampleDiagram_eq_diagram` identifies `sampleDiagram k t d` with the Rips diagram of
  `Set.range t` for every `Fintype` structure on it. The module
  `Persistence.GlobalInstanceClientExamples` holds the client checks.
- Downstream-use audit, family 13 (#1288, #1207): data-carrying instances declared on types
  without a library constant. The `MetricSpace`, `LinearOrder`, `PseudoMetricSpace`,
  `SmallCategory`, `Decidable`, `Fintype`, `OrderBot` and `OrderTop` instances of
  `FiniteLatticeComplementCardinality`, `H1Examples`, `CriticalValuesExamples`,
  `SublevelDiagramExamples`, `SublevelDiagramTransportExamples`,
  `RipsQTameInfiniteMetricStabilityExamples`, `CechFinitePBottleneckAllDegreesExamples`,
  `FiniteInjectiveRankDimensionExamples` and `GeneratedUpsetResolutionExamples`, together with
  `Decidable (s ∈ ⊤)` on `Fin 2`, are local to their files. After `import TDA`,
  `Fintype (Fin 3 → Bool)` is mathlib's `Pi.instFintype`, `Category (Bool × Bool)` is mathlib's
  product category, and `Fin 4`, `Option (Fin 3)` and membership in the top complex of `Fin 2`
  carry no metric, order or decidability instance from the library. The modules
  `Filtration.GlobalInstanceClientExamples` and `Persistence.GlobalInstanceClientExamples` hold
  the client checks.
- Downstream-use audit, family 12 (#1286, #1207): statements with arbitrary decidable equality in
  Simplicial, Mapper, Filtration and Persistence. `map_le_iff`, `VertexMap.map_le_iff`,
  `mapperOneSkeleton_adj_iff`, `mem_mapper_iff_supported_singleton_or_adjacent_pair`, the two
  graph-PL relabelling statements `GraphPL.mem_mapper_iff_incidenceMapper_image` and
  `GraphPL.mem_incidenceMapper_iff_mapper_image_symm`, `componentCover_interMember_subset_preimage`,
  `support_multiNerveMapperMap`, `multiNerveMapper_projection_multiNerveMapperMap`, the eight
  sparse Rips statements `image_union_mem_relaxedComplex`, `GreedyNet.prefix_succ`,
  `exists_assigned_vertex`, `mem_laterNeighbors`, `mem_orientedEdges`,
  `pair_mem_carrier_iff_oriented`, `deletionMap_image_later` and `image_mem_later_of_noDeletion`,
  and `Rips.mem_tupleFilter_iff` take a decidable equality on their vertex or index type as an
  instance argument. `VertexMap.map_face_image` is the form of the field `VertexMap.map_face`, and
  `OccurrenceMatching.target_le_cost_decidable` and `OccurrenceMatching.cost_le_of_decidable` are
  the forms of `target_le_cost` and `cost_le_of`, for any decidability of the matched-target
  condition. The modules
  `VertexMapClientExamples`, `ComponentIndexClientExamples`, `DecidableEqClientExamples` and
  `OccurrenceMatchingClientExamples` are the downstream regression fixtures that hold the client
  statements.
- Downstream-use audit, family 11 (#1281, #1207): nerve relabelling lemmas with arbitrary
  decidable equality. `mem_nerve_relabel_iff`, `interMember_image_subset` and
  `MeasureBifiltration.mem_largeFaceNerve_iff` take the decidable equality of the index type as
  an instance argument (`[DecidableEq J]`, `[DecidableEq V]`), so their finite images and unions
  are stated with the instance of the client's index type. `TDA.Topology.MultiNerveMap` proves
  `support_multiNerveMap_eq_image`, `multiNerveMap_face_image` and
  `projection_multiNerveMap_eq_image`, the forms of `support_multiNerveMap`,
  `multiNerveMap_face` and `projection_multiNerveMap` for any `[DecidableEq J]`; the downstream
  regression fixture `NerveRelabelClientExamples`.
- Downstream-use audit, family 10 (#1277, #1207): deleted faces of an attached simplex on
  explicit vertices. `TDA.Simplicial.DeletedFaceValues` proves `deletedFace_val` and
  `SimplexAttachment.oldDeletedFace_val` (the underlying finsets), the edge case `{a, b}` with
  `a < b` (`orderEmbOfFin_pair_zero`, `orderEmbOfFin_pair_one`, `deletedFace_val_pair_zero`,
  `deletedFace_val_pair_one`, `SimplexAttachment.oldDeletedFace_val_pair_zero`,
  `SimplexAttachment.oldDeletedFace_val_pair_one`) and forms of the two separated-vertices
  theorems for a vertex predicate constant along edges
  (`SimplexAttachment.attachingHomologyClass_ne_zero_of_separated_edge`,
  `quotientIncl_injective_of_separated_vertices`); the downstream regression fixture
  `SimplexAttachmentClientExamples`.
- Downstream-use audit, family 9 (#1272, #1207): capped centred Mapper diagrams without
  supplied component orders. `TDA.Mapper.RefinementHomologyOrderFree` proves
  `stepMapperDiagram_eq_of_homeomorph` and `cappedCentredDiagram_eq_of_homeomorph` (equal
  diagrams for homeomorphic domains with independent component orders, hence for any two
  families of orders on one domain), defines `cappedCentredDiagramOrderFree` with
  `cappedCentredDiagramOrderFree_eq`, and gives the perturbation bound
  `bottleneck_cappedCentredDiagramOrderFree_le`. For two PL heights on a common finite graph with
  pointwise vertex displacement at most `ε`, a shared finite label window and grid, and a field
  in the same universe as the vertices and labels, the bottleneck bounds are `ε + μ` for
  adjacent grid gaps at most `μ` (`bottleneck_cappedCentredDiagramOrderFree_plHeight_le`) and `ε`
  for positive uniform spacing `h` with `ε` a natural multiple of `h`
  (`bottleneck_cappedCentredDiagramOrderFree_plHeight_uniformGrid_le`).
  `CappedMapperClientExamples` exercises the bounds.
- Downstream-use audit, family 8 (#1270, #1207): total persistence as a differentiable
  diagram loss. `TDA.Persistence.TotalPersistenceRegularity` proves `totalPersistence_orderedQ`
  (the value on an ordered presentation, for a nonzero exponent) and
  `totalPersistence_crThroughAllRepresentatives` for even positive exponents, with the `C¹`
  and `C²` forms that the sublevel-diagram loss calculus takes as hypotheses; the downstream
  regression fixture `TotalPersistenceLossClientExamples`.
- Downstream-use audit, family 7 (#1268, #1207): the certified Rips reduction and the integer
  bottleneck search now compose. `IntegerBottleneck.Presentation.ofPoints`,
  `IntegerBottleneck.diagram_ofPoints_points` and
  `IntegerBottleneck.bottleneck_eq_of_points_of_twiceDistance` read the search on two lists
  of integer points as the bottleneck distance of real diagrams with those points.
  If both tables return records in the same degree,
  `Reduction.DistanceTable.bottleneck_rips_dgm_eq_of_twiceDistance` and
  `Reduction.DistanceTable.bottleneck_rips_dgm_eq_top_of_twiceDistance` supply validity proofs
  and give that degree's F₂ Rips diagram distance as half the finite search value or `⊤`
  for an infinite search value, respectively. `Reduction.RipsInputBottleneckExamples` computes
  instances of this comparison.
- Downstream-use audit, family 6 (#1266, #1207): Rips sampling confidence bounds on a metric
  space with no `LinearOrder` instance: `Rips.qTameSampleDiagramOrderFree`,
  `Rips.qTameCompactCarrierDiagramOrderFree`, their agreement with every supplied order, and
  `Rips.measure_bottleneck_qTameSampleDiagramOrderFree_gt_le` and its `_carrier_gt_le` form.
  For a compactly supported Borel probability on a second-countable metric space,
  `Rips.measure_bottleneck_qTameSampleDiagramOrderFree_support_gt_le` bounds the probability
  that the sample-to-support bottleneck over a field exceeds `2 * r` in a given degree, for
  `n > 0` iid draws and a finite nonempty strict `r / 2`-net in the support (`r > 0`).
  The bound is the number of net indices times the `n`th power of one minus the least mass
  of a net ball of radius `r / 2`. The support event is measurable.
  `RipsConfidenceClientExamples` exercises the confidence API.
- Downstream-use audit, family 5 (#1263, #1207): `MatrixSequence.Hom.isoOfInverse` (mutually
  inverse matrix morphisms give a natural isomorphism of the modules) and
  `MatrixSequence.barcode_eq_of_inverse_homs`; the downstream regression fixture
  `MatrixSequenceClientExamples`.
- Downstream-use audit, family 4 (#1259, #1207): `bottleneck_dgm_eq_realInterleavingDistance`
  and `nonempty_sublevelInterleaving_iff` now take filters on two finite complexes (statement
  generalised; calls with one complex are unaffected), and
  `bottleneck_dgm_le_of_sublevelInterleaving` bounds the bottleneck distance of the diagrams
  by the parameter of a sublevel interleaving; the downstream regression fixture
  `InterleavingIsometryClientExamples`.
- Downstream-use audit, family 3 (#1252, #1207): `RealBarcode.realization_unique` and
  `RealBarcode.diagram_eq_of_realize_iso` (two positive real barcode realizations of one
  module are the same diagram), the real-line counterpart of `barcode_decomposition_unique`;
  the downstream regression fixture `BarcodeUniquenessClientExamples`.
- Downstream-use audit, family 2 (#1249, #1207): for filter functions on a finite complex,
  `faceSupDifference_le_iff` (the maximal face-value difference is bounded exactly by a
  nonnegative pointwise bound), `faceSupDifference_comm`, the pointwise diagram bound
  `bottleneck_dgm_le_of_abs_sub_le`, its threshold form
  `exists_lt_abs_sub_of_ofReal_lt_bottleneck_dgm` and the downstream regression fixture
  `FilterStabilityClientExamples`. The threshold premise is
  `ENNReal.ofReal ε < bottleneck (dgm k f n) (dgm k g n)`, with zero on the left for
  negative real `ε`.
- Claude cloud setup snapshot: `scripts/claude-cloud-setup.sh` also copies the companion skills
  `github-driven-workflow`, `github-loop-engineering` and `lean-formalization-discipline` from
  `t-uda/skills` at a pinned commit into `~/.claude/skills`, so that `scripts/preflight.sh` finds
  them in a hosted session. `STATUS.txt` records the commit and a per-skill result separately from
  the cache `state` (#683); `docs/claude-cloud-setup.md` adds `GIT_OPTIONAL_LOCKS=0` guidance for
  readers of the shared packages.
- Repository guidance is harness-neutral (#1423, ADR 0004): `CONTRIBUTING.md` states the
  ordinary workflow and its merge gates for every contributor; `AGENTS.md`,
  `docs/orchestration.md` and the skills under `.agents/skills/` assign authority to the
  maintainer role and state review as a requirement on evidence (an independent review of the
  final head, recorded on the PR). `docs/orchestration.md` § Harness adapters lists the
  launcher, command hooks, discovery links and hosted-session setup that the repository ships
  for particular harnesses. `scripts/preflight.sh` reports the stop file as `stop_file`.
- Canonical squared-grade α–Čech comparison (#1138): `Alpha.filtration_le_squaredCech`,
  `Alpha.inclusion_natural_squaredCech` and `isIso_alpha_filtration_le_squaredCech` (every
  grade) target `Alpha.squaredCechFiltration`, which is empty below zero. The legacy
  `Alpha.filtration_le_cech` and `Alpha.inclusion_natural` keep their statements and their
  radius-zero Čech target below zero (not deprecated yet). Migration: replace them by the
  canonical counterparts; the targets agree at `t ≥ 0`
  (`Alpha.reindex_radius_cech_eq_squaredCech_of_nonneg`), and the module docstrings now state the
  negative-grade and nerve-form conventions.
- `RealIntervalObservation`: the scalar crossing count holds for `s ≤ t`
  (`persistenceImage_finrank_eq_scalar_crossing_of_le`,
  `scalar_crossing_card_eq_of_iso_of_le`); at `s = t` it counts the occurrences active at
  `s`. The strict theorems keep their statements and are now corollaries.
- Weaker-hypothesis and attainment variants beside existing statements (#1147):
  `eRankOfStructureMap_le_eRankOfStructureMap_iff_of_finiteDimensional` (finite-dimensional
  images instead of source fibers); `AlphaInput.injective_of_run_eq_some` and
  `AlphaInput.run_correct_of_fintype` (no separate injectivity hypothesis, any `Fintype`
  instance); `simplicialHomologyIncl_zero_isIso_of_edge_reachable_of_ring` (any ring);
  erosion at the exact distance for the scaled families
  (`scaledTranslatedHomology_rankErosion_min`, `scaledTranslatedHomology_eRankErosion_min`,
  `scaledHomology_rankErosion_zero`, `scaledHomology_eRankErosion_zero`).
- Rational α follow-ups (#1208): `rational_cover_from_signed_boundary_of_triangle_sites`
  gives the conclusions of `rational_cover_from_signed_boundary` without injectivity of the
  sites and the hull cycle and with hull membership only for triangle labels; `kernelGrade?`
  (`kernelGrade?_eq_grade?`) is a kernel-reducible form of `grade?`. New fixtures obtain the
  certificate of `supplied_realStage_iff` from `cornerHullCheck` (`trapezoid_checked_stages`,
  `inner_checked_stages`), give the exact α entry `25/4` of an interior edge that is not
  Gabriel (`inner_nonGabriel_cutoff`, `interior_nonGabriel_grade`), and show that the radius
  stability bound is attained (`square_stability_attained`).
- Documentation of behaviour on invalid input (#1149): the unguarded executable entry points of
  the Morse lane, the finite-input outputs, `imageBarcode`, `GraphPLIncidence.label`,
  `incircle` and the collapse-certificate checkers now say in their docstrings that they are
  total and meaningful only under their validity hypothesis, and name the guarded entry point.
  The matchings note records the four invalid Morse inputs and their results. New guarded
  `Option`-valued entry points in the Morse lane return `none` exactly when the input is not
  valid: `check?`, `criticalReport?`, `generate?`, `morseOccurrences?`, `morseDiagram?`, each
  with theorems characterising `none` and `some`. No existing statement changed.
- Signed fixtures for unit cancellation (#1151): an instance over `ℤ` (the filled triangle with
  the usual boundary) with negative entries of the reduced differential, projection and
  inclusion written by hand, a direct evaluation of the homotopy identity, and a negative
  control for incidence `-1`. No statement changed.
- Discrete Morse fixtures with negative controls (#1151): a disc on which the greedy matching is
  not of maximum cardinality; two tie orders with different occurrence lists and equal diagrams;
  the hollow triangle as a complex with no free pair that does not collapse to a point. Two
  `rfl` comparisons of the obtuse-triangle persistence examples are documented as definitional.
  No statement changed.
- Topology (#1148, first stage): `isIso_iteratedLastVertex`, `isIso_flagLastVertex`,
  `chainHomotopy_labeling_lastVertex`, `exists_common_chain_comparisons` and
  `exists_contiguous_apexMap` can be stated and applied from a client file with no scope and
  no local instance, at a literal depth such as `1`; `LastVertexClientExamples` checks this.
  The file-local orders on `Finset I` and the file-local classical `DecidableEq` that their
  statements mentioned are removed. `RationalAlpha.castPoint_apply_zero` and
  `castPoint_apply_one` give the coordinates of `castPoint`.
- Migration (#1148): `SubdivisionRealization.Vertex` is a plain `def`, no longer reducible,
  so instances on `Finset` no longer apply to `Vertex V (n + 1)`; ascribe `Finset (Vertex V n)`
  or `change` where a proof needs them. `vertexLinearOrder` and `vertexNonempty` are global
  instances instead of scoped ones (`open scoped TDA.Topology.SubdivisionRealization` is no
  longer needed). The new instance `flagVertexLinearOrder` orders `Vertex (Finset X) n`.
  Elaborated types: in `isIso_flagLastVertex`, `chainHomotopy_labeling_lastVertex` and
  `exists_common_chain_comparisons` the order on `Vertex (Finset I) n` is
  `flagVertexLinearOrder I n` instead of `vertexLinearOrder` over the removed file-local
  instance `instLinearOrderFinset_tDA` (the same order, `faceLinearOrder I` at depth `0`);
  `exists_contiguous_apexMap` takes `[DecidableEq I]` after `{N}` instead of using the
  removed `ConvexNerve.instDecidableEq_tDA`. Explicit arguments are unchanged.
- Interface follow-ups (#1148, second stage): the classification statements of
  `IncidenceQuotientSimple` can be stated from a client file with no scope, since
  `diagonalIdealTwoSided` is now a global instance (`IncidenceQuotientSimpleClientExamples`
  checks this). The example data of the integer bottleneck, finite constructible, incidence
  quotient, supplied rational α and finite-input matching fixtures are public, so a client can
  state those fixtures; copies duplicated across the rational α and matching fixture files are
  merged into one public definition each. One common lemma replaces repeated proofs:
  `TDA.Simplicial.exists_flag_extrema` (least and greatest member of a flag) and
  `Cancellation.sublevelSupported_iff_prefixSupported_of_iff`, from which both
  `sublevelSupported_iff_prefixSupported` now follow. `FiniteInterval.fiber_eq_classical`,
  `intervalMap_eq_classical` and `intervalModule_obj_eq_classical` relate the executable
  interval definitions to their v0.4.0 classical bodies. The file-local classical
  `DecidableEq` of `SubdivisionRealization` is removed; no statement mentioned it.
- Migration (#1148, second stage): `Alpha.singleton_mem_labelledComplex` no longer takes the
  unused `[DecidableEq V]`; only a call through `@` with that argument changes. Elaborated
  types of fixtures: the supplied rational α fixtures name `SuppliedCarrierExamples.quadSites`,
  `SuppliedCarrierExamples.squareSplit`, `SuppliedGradeEnumerationExamples.innerSites` and
  `SuppliedGradeEnumerationExamples.innerSplit` instead of file-private copies with the same
  bodies, and the generation fixtures name `FiniteInputMatchingExamples.pr`; in the other
  fixture files the private definitions became public under the same names.
- Native erosion fixture (#1063): the non-default Lake target `erosion-fixture` and
  `scripts/run-erosion-fixture.sh` run `RatGradedInput.runErosion` on `triangle` against
  `shiftedTriangle` in degree one as a compiled executable. Radius 0 reports the witness of
  `triangle_runErosion_zero`, radius 49/100 fails and radius 1/2 passes, in about 303 to 324 s on
  the measured host, with the time in `rankAt`; `docs/math/rank-erosion.md` records the host,
  the counts and the phase breakdown. No runtime bound is claimed.
- Exact erosion distance of two uniformly scaled tetrahedron-boundary PH₁ modules (#1048,
  `TDA.Persistence.FiniteSimplicialErosionTwoScales`): for `0 < c` and `0 < c'` over any field,
  erosion between `scaledHomology k (fun _ => c) _` and `scaledHomology k (fun _ => c') _` fails
  below `min (2 * |c - c'|) (max c c' / 2)` by an actual surviving map against a zero fibre, and
  both erosion distances equal `ENNReal.ofReal` of that value
  (`rankErosionDistance_scaledHomology_const`, `eRankErosionDistance_scaledHomology_const`);
  the maximal grade error is `2 * |c - c'|` exactly, and a lifetime-cap lemma holds for
  anisotropic scales. No equality with the interleaving distance is claimed. Fixtures:
  failing radius `3/4` between the scales `1` and `2` with its failure certificate, and both
  regimes (`1` and `2` over `ℚ`, `1` and `5/4` over `ZMod 2`).
- Rips Gromov–Hausdorff stability, client-facing forms (#1206):
  `half_lt_ghDist_of_ofReal_lt_qTameLocallyFiniteDiagram_bottleneck` (threshold form, no sign
  condition) and `qTameLocallyFiniteDiagram_bottleneck_le_ofReal_of_ghDist_le_half`;
  `qTameLocallyFiniteDiagram_congr_linearOrder` (the diagram does not depend on the vertex
  order); the order-free diagram `qTameLocallyFiniteDiagramOrderFree` with
  `qTameLocallyFiniteDiagramOrderFree_eq`, `qTameLocallyFiniteDiagramOrderFree_eq_of_isometryEquiv`,
  `qTameLocallyFiniteDiagramOrderFree_bottleneck_le_two_mul_ghDist` and
  `half_lt_ghDist_of_ofReal_lt_qTameLocallyFiniteDiagramOrderFree_bottleneck` (no `LinearOrder`
  instance); event inclusions `setOf_ofReal_lt_bottleneck_subset_setOf_half_lt_ghDist` and
  `setOf_ofReal_lt_bottleneck_subset_setOf_half_lt_ghDist_of_finite` for random sample metrics;
  and the downstream regression fixture `RipsGHClientExamples`. Existing statements are
  unchanged. The same-universe restriction on the two carriers remains, with its reason
  documented.
- Supplied α carrier for subdivided hull sides (#1213):
  `SuppliedCarrier.alphaCarrier_le_labelComplex_of_subdivided_boundary` and
  `carrier_eq_of_subdivided_boundary` state the carrier equality for a coarse strict hull whose
  sides carry ordered cut labels and for triangles whose chain equals the subdivided hull
  chain, without injectivity of the hull labels. The closed-cover inclusion
  `alphaCarrier_le_labelComplex_of_closed_cover` and `admitted_triangle_contact` are now public
  with their statements unchanged, as are `SubdividedBoundaryExamples.coarse_certificate`,
  `ordered_cuts` and `sites_contained`. `SuppliedCarrierExamples.split_carrier`,
  `split_side_faces` and `splitEmb` give a split-side fixture.
- Consumer fixtures for the executable finite-input fixtures (#1195 D-9, residual of #1150): the
  tetrahedral `sphere` and `ball` inputs now state their degree-two bar about the actual diagram
  and homology (`Examples.sphere_H2_dgm`, `Examples.ball_H2_dgm` through `outputDiagram_eq_dgm`;
  `Examples.sphere_H2_homology_finrank`, `Examples.ball_H2_homology_finrank` through
  `card_essentialPart_dgm_eq_finrank`), and `ImageBarcodeExamples.ComponentMerger` applies
  `runImageBarcode_correct` to its three runs (`image_actual`, `source_actual`, `target_actual`,
  `actual_barcodes_separated`). Fixtures only: no library statement changes.
- Grades and stages for supplied triangulations with subdivided hull sides (#1214): the new
  module `SubdividedStages` gives `subdivided_hull_dual` (a `HullDual` for every refined side),
  `subdivided_edge_counts`, `edge_grade_on_subdivided`,
  `suppliedGrades_eq_reference_of_subdivided_boundary`,
  `supplied_hasGradeTable_of_subdivided_boundary`,
  `supplied_realStage_iff_of_subdivided_boundary` and its `_faces` and `_neg` forms, under the
  hypotheses of `carrier_eq_of_subdivided_boundary` and without injectivity of the hull labels.
  The coarse `supplied_hull_dual`, `supplied_interior_dual`, `grade_on_supplied_face` and
  `suppliedGrades_eq_reference` keep their statements; their proofs now call the new public
  hull-free cores `hull_dual_of_supporting_side`, `interior_dual_of_opposite_occurrences`,
  `grade_on_face_of_edge_grades` and `suppliedGrades_eq_reference_of_face_grades`. The lemmas
  `subdivisionEdges_side`, `multiplicity_absent`, `multiplicity_at_most_one` and
  `multiplicity_listed` are now public with their statements unchanged.
  `SubdividedStagesExamples` gives all real stages of the split triangle, with `BC` entering at
  `5/2` and the refined piece `AM` at `1/4`.
  The executable rational test `SignedBoundary.checkOrderedEdgeCuts` with
  `orderedEdgeCuts_of_check` produces `OrderedEdgeCuts` from rational data, and
  `DirectedEdgeIncidence.chain_eq_of_directed_counts` reduces a chain equality to a finite check
  of net directed counts; the split fixture's `ordered_cuts` and `signed_boundary` use them in
  place of hand proofs (statements unchanged).
- Shared rank lookups in the erosion scan (#1218): `F2GridRep.erosionFailureCached?` reads each
  matrix rank through a lazily built two-level table of thunks (an outer list linear in the
  breakpoint grades, rows and ranks built when first read), so each distinct floored pair is
  evaluated at most once and only if reached; the enumeration of `erosionFailure?` is
  unchanged. `F2GridRep.erosionFailure?_eq_cached`, registered with `@[csimp]`, makes the
  compiled `runErosion` use it; `F2GridRep.rankAtWith_rankTable` and `lookup_getD_of_forall`
  show that the lookup is `rankAt`. No definition and no statement changed.
  On the recorded host the native fixture at radius `1/2` took about 5 s instead of 333 s
  (`docs/math/rank-erosion.md` § Measured native run); the `phases` and `split` replays of the
  fixture stay uncached and a `memo` replay was added. No runtime bound is claimed.
- New area `TDA.Sheaf` (#1167): for a preorder `X` with its upper Alexandrov topology and a
  complete category `C`, `TDA.Sheaf.Alexandrov.equivalence : X.Sheaf C ≌ (X ⥤ C)` has functor
  `principalSections` (sections over the principal opens `↑p`, with restriction along
  `↑q ⊆ ↑p` for `p ≤ q`) and inverse `kanSheaf` (the pointwise right Kan extension along
  `Alexandrov.principals X`). Via `counitIso`, the limit projection at `(p, 𝟙)`,
  `principalSections_kanSheaf_map` identifies each map of the recovered diagram with the
  original map conjugated by the counit components. The isomorphism `unitIso`
  compares sections over any open with the limit over the principal opens it contains, and
  `restrictionConeIsLimit` and `isPointwiseRightKanExtension` state this for every sheaf.
  `upperSetEquivalence` specializes to `P ⥤ C` for an unbundled preorder `P` through
  `Topology.WithUpperSet P`, with `upperSetSectionsIso` and its restriction and morphism
  naturality. Fixtures in `TDA.Sheaf.AlexandrovExamples` cover the chain `0 ⟶ ℚ` on `Fin 2`,
  the empty open, the non-principal whole antichain `Unit ⊕ Unit` (a binary product) and
  real-indexed `PModule`s over `ℚ` and `ZMod 2`.
- Finite alternating diagrams in `TDA.Sheaf` (#1182): diagrams of vector spaces on a path with
  arbitrary orientation `o : Fin n → Bool`, as functors `Paths (Vertex o) ⥤ ModuleCat k`.
  `TDA.Sheaf.AlternatingDiagram.exists_decomposition` makes every finite-dimensional diagram a
  biproduct of interval diagrams, `multiset_eq_of_iso` makes the multiset of intervals an
  isomorphism invariant, and `barcode`, `barcodeIso`, `nonempty_iso_iff_barcode_eq` and
  `intervalMultiplicity` package the classification. Over a field,
  `barcode_barcodeDiagram` recovers the input multiset of intervals from its biproduct,
  and `finrank_obj_eq_countP_barcode` counts the barcode intervals alive at each vertex of a
  pointwise finite-dimensional diagram. The proof uses the sink reflection
  `reflectSink` (an additive functor, computed on intervals by `reflectInterval`), the source
  reflection `reflectSource` with `reflectSourceUnitIso`, singleton splitting at a source, and
  the existing chain decomposition and uniqueness through `chainToDiagram`. Fixtures on the fork
  `0 → 1 ← 2` show equal dimensions and arrow ranks with different barcodes, a repeated summand
  and the zero diagram.
- Degree-zero singular homology of interval preimages (#1171): for `f : C(X, ℝ)` and a ring `k`,
  `TDA.Reeb.intervalPreimageTopCat f : OpenInterval ⥤ TopCat` sends `I` to `f ⁻¹ I` and an
  inclusion to the actual `preimageInclusion`; `intervalSingularHomology k n f` composes it with
  singular homology with coefficients `ModuleCat.of k k`, and `linearizedIntervalComponents k f`
  is `intervalComponents f ⋙ sigmaConst.obj (ModuleCat.of k k)`. `intervalSingularHomologyIso₀` is a
  natural isomorphism between them with components `TopCat.singularHomology₀Iso`, proved from
  `singularHomology₀Iso_hom_naturality` (any continuous map, on point representatives) with no
  compactness or tameness assumption. For continuous maps and a coefficient object in a
  preadditive category with homology and coproducts in the spaces' universe,
  `singularHomology₀ε_naturality` commutes the augmentation with the induced map on degree-zero
  singular homology. The map rule
  `intervalClass_comp_map_comp_intervalSingularHomologyIso₀_hom_app` and its linearized form
  send the class of `x` to the injection indexed by `ZerothHomotopy.mk` of the included point.
  Fixtures in `TDA.Reeb.IntervalSingularHomologyExamples`:
  the empty interval, an empty source, the identity of `ℝ`, and `f t = t²`, where the band
  `(1, 4)` into `(-1, 4)` induces the fold `k ⊕ k ⟶ k`. Degree zero only; not a derived equivalence.
- Real Alexandrov translations (#1168): on `upperSpace ℝ`, `TDA.Sheaf.AlexandrovTranslation.sheafShift C ε`
  is `TopCat.Sheaf.pushforward` along `translate ε : x ↦ x - ε` (`WithUpperSet.map`), with
  `(S ε F)(U) = F(U + ε)` (`coe_map_translate`) and `↑t ↦ ↑(t + ε)`. The order maps
  `sheafShiftLE`, the transition `sheafTransition`, and the natural isomorphisms `sheafZeroIso`,
  `sheafCompIso` and `sheafCongrIso` are restrictions along preimage opens, with the `RealShift`
  coherence laws. `shiftComparison R ε : sheafShift ε ⋙ realSections ≅ realSections ⋙ RealShift.shift ε`
  identifies them with `shiftLE`, `transition`, `zeroIso` and `compIso`. `SheafInterleaving`
  has the orientation of `RealInterleaving`; `SheafInterleaving.equivRealInterleaving` is an
  equivalence with real witnesses of the principal sections, `zeroEquivIso` identifies zero
  witnesses with sheaf isomorphisms, and `sheafInterleavingDistance_eq` equates the
  extended-infimum sheaf distance with `realInterleavingDistance`. The instances
  `realSections_full` and `realSections_faithful` give full faithfulness for a target
  category with homs in universe zero and all limits;
  `AlexandrovTranslation.sheafInterleavingDistance_upperSet` identifies the distance of
  the sheaves attached to real-indexed modules with their module distance, and
  `sheafInterleavingDistance_triangle` gives the triangle inequality on these upper-real
  sheaves with `ModuleCat.{0} R` coefficients over a ring. Fixtures in
  `TDA.Sheaf.AlexandrovTranslationExamples`: the shift on `∅`, the whole line and `(t, ∞)`, and the
  upper rays `[0, ∞)`, `[r, ∞)` with `0 ≤ r`, interleaved by modules or sheaves exactly when `r ≤ ε`,
  at sheaf distance `r`.

- Closed-band functors on `D⁺(Sh(ℝ; k))` (#1174): `TDA.Sheaf.DerivedPlus` gives the derived
  inverse and direct images `pullbackPlus` and `pushforwardPlus` of sheaves of modules on
  `DerivedCategory.Plus`, with derived categories as instance arguments, their invertible
  composition comparisons and associativity, and the derived unit `derivedUnit`, invertible
  along homeomorphisms and coherent with composition; `corrRestr` restricts a correspondence
  transform along a map. `TDA.Sheaf.BandConvolution` defines the closed bands `D a`, their proper
  projections `p a` and `q a`, `T a := pullbackPlus (p a) ⋙ pushforwardPlus (q a)`, the radius
  maps `restr : T b ⟶ T a` with `restr_refl` and `restr_trans`, `T0Iso : T 0 ≅ 𝟭` and the
  augmentation `aug`. Fixtures in `TDA.Sheaf.BandConvolutionExamples`.
- Heredity of finite alternating diagrams in `TDA.Sheaf.AlternatingHeredity` (#1182):
  `pathTensor k o i` (Mathlib's `evaluationLeftAdjoint`) gives `P_i ⊗ V`, identified with
  `(vtx o i ⟶ t) →₀ V` at `t` by `pathTensorObjEquiv`; `representable k o i` is
  `P_i = k[paths i → −]` with `representableHomEquiv`. `pathTensorAdjunction` is the evaluation
  Hom adjunction and `projective_pathTensor` makes every `P_i ⊗ V` projective. `resolution M`
  is the standard resolution `⊕_(a : i → j) P_j ⊗ M_i ⟶ ⊕_i P_i ⊗ M_i ⟶ M` with the signs
  `u ↦ u - M(a) u`; it splits at every vertex (`resolutionSplitting`) and is short exact
  (`resolution_shortExact`). Hence `enoughProjectives_diagram`, `hasProjectiveDimensionLT_two`
  and `ext_eq_zero` for `Ext^m` with `2 ≤ m`. Fixtures in
  `TDA.Sheaf.AlternatingHeredityExamples` resolve `[0, 2]` on the fork and use `Ext² = 0`.
- Perturbation stability of interval singular homology (#1173):
  `TDA.Reeb.intervalSingularHomologyInterleaving` gives, for `f g : C(X, ℝ)` with
  `∀ x, |f x - g x| ≤ ε`, an `ε`-interleaving of `intervalSingularHomology k n f` and
  `intervalSingularHomology k n g` in every degree and over every ring, built with `Interleaving.ofApp`
  from singular homology applied to `perturbationInclusion` and its swapped-bound reverse, with
  `_self`, `_symm`, `_mono` and `_trans` laws. At `ε : ℝ≥0` with the same pointwise bound,
  `nonempty_interleaving_intervalSingularHomology` gives witness existence and
  `interleavingDistance_intervalSingularHomology_le` bounds the distance by `ε`.
  `interleavingDistance_intervalSingularHomology_le_edist` gives the uniform extended
  distance bound for the two heights on the same space. In degree zero the witness is the existing
  path-component witness, linearized (`linearizedPerturbationInterleaving`) and conjugated by
  `intervalSingularHomologyIso₀` (`intervalSingularHomologyPerturbation_zero`). Fixtures in
  `TDA.Reeb.IntervalSingularHomologyStabilityExamples`: an empty source, parameter `0`, empty
  preimages, and constant maps from a point at heights `a` and `b`, at distance exactly `|a - b|`
  (`interleavingDistance_const`), over a nontrivial ring.
- Coordinate Alexandrov translations (#1169): on `upperSpace (Fin n → ℝ)` with the product order,
  for every `n`, `TDA.Sheaf.AlexandrovCoordinateTranslation.sheafShift C ε` is
  `TopCat.Sheaf.pushforward` along `translate ε : x ↦ x - ε · 1`, whose preimage of `U` is the
  image of `U` under `CoordinateShift.translation ε` and sends `↑a` to `↑(a + ε · 1)`, proved
  coordinatewise. `sheafShiftLE`, `sheafTransition`, `sheafZeroIso`, `sheafCompIso` and
  `sheafCongrIso` are restrictions along preimage opens; `shiftComparison R ε` identifies them
  under `coordinateSections` with `CoordinateShift.shiftLE`, `transition`, `zeroIso` and
  `compIso`. `SheafInterleaving.equivCoordinateInterleaving` is an equivalence with
  `CoordinateInterleaving` witnesses of the principal sections, `SheafInterleaving.equivUpperSet`
  with witnesses of `M` and `N` for the attached sheaves, and `sheafInterleavingDistance_eq`
  equates the sheaf distance with `coordinateInterleavingDistance`.
  `AlexandrovCoordinateTranslation.sheafInterleavingDistance_upperSet` gives that equality
  for the sheaves attached to coordinate persistence modules valued in `ModuleCat.{0} R`
  over a ring. The restriction identities
  `presheaf_map_eq`, `presheaf_map_comp_map`, `presheaf_map_comp_map_eq`,
  `presheaf_map_comp_map_eq_comp` and `restrictIso` are shared in `TDA.Sheaf.PresheafRestriction`
  by both translation modules, and `TDA.Sheaf.AlexandrovTranslation.SheafInterleaving.equivUpperSet`
  identifies line witnesses of attached sheaves with `RealInterleaving ε M N`. Fixtures in
  `TDA.Sheaf.AlexandrovCoordinateTranslationExamples`: for `n = 0` the shift is the identity and
  the distance is `0` for isomorphic sheaves or modules and `∞` otherwise; for `n = 1` pushforward
  along the homeomorphism `upperSpace (Fin 1 → ℝ) ≃ₜ upperSpace ℝ` carries witnesses bijectively,
  and the square with `CoordinateRealBridge.interleavingEquiv` commutes (`line_square`), with
  equal distances; for `n = 2` the upper set `{x | s < x₀ ∧ s ≤ x₁}` moves to `s + ε`, and
  `(ε, c)` with `0 < ε ≤ c` leaves it while the second coordinate stays at `c`.
- Release-snapshot API docs (#1203, #852): the hosted `docs` job is removed from
  `.github/workflows/ci.yml`; it never succeeded on the hosted runner. API pages are built with
  `scripts/build-docs.sh` at release snapshots in a proven local or self-hosted container, with
  recorded provenance (tag and source SHA, pins, checksum and size, storage and retention,
  navigation, search and source-link checks); this is not a mandatory release gate, and no
  hosting endpoint is chosen. The `check` job, the Pages site and the `release_check` input are
  unchanged. `CONTRIBUTING.md` and the orchestration skill add the merge-time Issue closure
  procedure (#1195 D-10), and `docs/math/references.md` registers four sheaf-roadmap arXiv
  versions as background with the source policy of #1170.
- Real Alexandrov and upper ray sheaves (#1177): `TDA.Sheaf.RaySheaf` puts the ray topology on
  `raySpace := TopCat.of (WithUpper ℝ)`, with `isBasis_ray` giving the basis `ray t = (t, ∞)`
  and `isOpen_ofUpper_preimage_iff` identifying opens with ordinary open upper sets.
  `rayQ` is the Alexandrov sheaf pushed forward along the continuous identity `rayId`,
  and `rayB` reads `F(ray t)`. `rayLimitIso` identifies `BQ(M)(t)` with `lim_{s > t} M(s)`
  with projections `rayProj`, and `rayUnit` is the unit.
  The counit `rayCounitIso : rayB ⋙ rayQ ≅ 𝟭` uses the ray cover of each open.
  `rayShift`, `rayTransition` and `rayCompIso` match `sheafShift` and `RealShift.shift` at the
  same radius (`rayShiftComparison`); `RaySheafInterleaving` witnesses transport along `B` and `Q`.
  For `ε > 0`, `unitInterleaving` is an `ε`-interleaving of `M` and `BQ(M)`, and
  `raySheafInterleavingDistance_rayQ` and `realInterleavingDistance_rayB` equate extended
  distances; `isZero_rayQ_iff` characterises `Q M = 0` by vanishing strict maps. Fixtures in
  `TDA.Sheaf.RaySheafExamples`: the empty open, a singleton module at distance zero from
  `BQ` without a radius-zero witness, and the constant module.
- Stratifications of the real line in `TDA.Sheaf.RealStratification` (#1181, foundation): for
  strictly increasing `p : Fin m → ℝ`, `orient m` points every arrow of the path on `2m + 1`
  strata from a point to an adjacent cell, and its free category is thin
  (`paths_hom_subsingleton`). `IsBasicOpen S U` (nonempty, order-connected, open, meeting `S` in
  at most one point) gives a basis (`isBasis_basicOpen`, `isBasis_range_basicOpen`) closed under
  nonempty intersections (`IsBasicOpen.inf`), with `BasicCat`, `basicIncl` and
  `basicTopology`. Stars `star p v` and strata `tau p U` (`tau_eq_iff`) satisfy the laws of
  `exists_star_tau` and give the functor
  `tauFunctor hp : (BasicCat (breakpoints p))ᵒᵖ ⥤ Paths (Vertex (orient m))`
  (`isIso_tauFunctor_map`). `isSheaf_basic_of_isIso_sameStratum`: a presheaf on basic opens, in
  any category, that inverts every inclusion with the same breakpoints is a sheaf for
  `basicTopology S`; so is `tauFunctor hp ⋙ M` (`isSheaf_tauFunctor_comp`). `basisEquiv S k` is
  Mathlib's comparison equivalence for this basis with `ModuleCat.{0} k`. Fixtures in
  `TDA.Sheaf.RealStratificationExamples`: zero breakpoints, the stars and strata of
  `0 ← 1 → 2`, the constant presheaf, and the point diagram extended to the real line with
  sections of dimension one over `(-1, 1)` and zero over `(1, 2)`.
- Algebraic core of singular Mayer–Vietoris (#1190, part S1), in `TDA.Topology`: small singular
  chains of two arbitrary subsets (`TDA.Topology.SmallChains`: `simplicesIn`,
  `mem_simplicesIn_iff`, `simplicesIn_inter`, `smallSimplices`, `mem_smallSimplices_iff`,
  `smallChains`, `smallChainsι`, `singularChainsSubsetIso` and, for embeddings,
  `range_toSSet_map_eq_simplicesIn`); in `TDA.Topology.SingularMayerVietoris`, the pushout of
  chain complexes of a bicartesian square of subcomplexes (`isPushout_chainComplex`), the reducible
  short complex `mvShortComplex` with maps `(t, -l)` and the sum, `shortExact_mvShortComplex` and
  `shortExact_smallChains` in any abelian category with coproducts, the connecting map `bicartδ`
  with its sign `bicartδ_eq` (the class of `a + b` goes to the class of the chain with image `∂a`
  in the first piece), `bicartδ_flip` (swapping the pieces negates it) and `bicartδ_naturality`;
  and in `TDA.Topology.QuasiIsoOfIterate`, `quasiIso_of_iterate_mem`, which proves that a
  monomorphism of complexes of modules over a ring is a quasi-isomorphism when a homotopic
  endomorphism `S ≃ 𝟙` and its homotopy preserve the subcomplex and every chain is carried into
  it by some iterate of `S`. Fixtures in `TDA.Topology.SingularMayerVietorisExamples` cover two
  rays covering `ℝ`, a segment that is not small, the flip sign over `ℚ` and contractible
  complexes.
- Lean thread default (#1240): an unset or empty `LEAN_NUM_THREADS` is no longer replaced by `1`;
  `scripts/lean.sh` and the other guarded entry points leave it unset, so Lean uses its own
  default (all hardware threads), as `uda-lab/reeb-ordering` already does. An explicit positive
  value is still kept exactly and an invalid one rejected. Start-up lines and session briefs report
  `all (lean-default; N detected)` or `N (explicit; N detected)`. Hosted CI's `check` job now sets `2`
  explicitly (it had been running at the fallback `1`); the cloud setup script keeps `1`.
- Flasque sheaves and section lifting on compact intervals (#1226, parts U1 and U2):
  `TDA.Sheaf.SheafFlasque` proves that injective sheaves of `k`-modules are flasque
  (`isFlasque_of_injective`), introduces `GermSurjective` with `germSurjective_of_isFlasque`,
  `germSurjective_of_injective` and `germSurjective_of_epi`, and gives local preimages along
  exact complexes (`exists_local_preimage_of_exact`). `TDA.Sheaf.IntervalSections` proves the
  extension step for order-connected `S ⊆ ℝ` (`exists_section_lift_extend`, on the opens
  `openIoo S p q`), the lifting of locally liftable global sections on `[u, v]` along an exact
  complex with germ-surjective first term (`exists_section_lift_Icc`) and exactness of global
  sections on `[u, v]` (`sections_exact_Icc`). Fixtures in `TDA.Sheaf.IntervalSectionsExamples`.
- Affine chains and the subdivision diameter bound (#1190, part S2): `TDA.Topology.AffineChains`
  makes the vertex tuples `Fin (n + 1) → X` a simplicial set `affineSSet X`, so its chain
  complex has Mathlib's alternating face differential. The cone `coneMap R b n` puts the apex
  `b` at vertex `0`; `coneMap_d` proves `∂(b · c) = c - b · ∂c` in positive degree and
  `coneMap_zero_d` proves `∂(b · c) = c - ε(c) · b` in degree zero, for coefficients `R` in any
  preadditive category with coproducts. For a convex `K` in `StdSimplex ℝ (Fin (m + 1))`,
  `realize hK σ` is the affine realization (its cone is `AffineMap.cone`, `coe_realize_cons`),
  and `toSingular hK Y e` and `toSingularChains hK Y e R` send affine simplices and chains to
  singular ones through `e : C(K, Y)`. For injective `e`, `mono_toSingular` gives a
  monomorphism of simplicial sets. In
  `TDA.Topology.SubdivisionDiameter`, `IsSubdivisionSimplex hK σ τ` describes the simplices of
  `sd(σ) = b_σ · sd(∂σ)` and `IsIteratedSubdivisionSimplex` their `N`-fold iterates; measured
  through any linear map of the weights into a real normed space, a subdivision simplex lies in
  `σ` and has diameter at most `n / (n + 1)` times that of `σ`, and `(n / (n + 1)) ^ N` after
  `N` steps. Fixtures in `TDA.Topology.AffineChainsExamples`: the cone boundary on a segment
  over any ring and the factor `2 / 3` on the standard `2`-simplex.
- Downstream-use audit, family 1 (#1245, #1207): for finite Čech diagrams,
  `Cech.dgm_eq_of_linearOrder` (independence of the label order) and the threshold forms
  `Cech.exists_lt_dist_of_ofReal_lt_bottleneck_dgm` and
  `Cech.lt_hausdorffDist_of_ofReal_lt_bottleneck_dgm`. The real Hausdorff bound and its
  threshold form require both label types to be nonempty. `CechClientExamples` includes
  transfer of a real Hausdorff tail bound to a bottleneck confidence event.
- Čech stability migration from v0.5.0 (#1476). Explicit `@` calls to
  `Cech.bottleneck_dgm_le_hausdorffEDist`, `Cech.bottleneck_dgm_le_of_hausdorffEDist_le` and
  `Cech.bottleneck_dgm_le_sampling_errors` drop both `Nonempty` instance arguments. The extended
  bounds admit empty labels. The single budget bounds the distance between the ranges, and the
  two sampling budgets bound the distances to a common target set. Calls to
  `Cech.bottleneck_dgm_le_of_dist_le` drop the proof of `0 ≤ ε` and pass the pointwise bound.
  The bottleneck bound is `ENNReal.ofReal ε`.
- On finite labelled samples in a pseudometric ambient space,
  `Cech.lipschitzWith_sampleDiagram` and `Cech.continuous_sampleDiagram` give
  1-Lipschitz continuity from the product sup pseudometric to the extended bottleneck
  metric in every degree. `Cech.measurable_sampleDiagram` gives measurability into
  the bottleneck Borel σ-algebra from a sample σ-algebra containing the open sets.
  `CechClientExamples.fairCoin_sampleDiagram_law` forms the fair two-atom law of the
  distinct degree-zero diagrams of `(0, 0)` and `(0, 2)` on the real line.
- Singular barycentric subdivision (#1190, part S3): `TDA.Topology.AffineSubdivision` defines the
  subdivision chain map `affineSubdivision hK R` on affine chains of a convex subset of a standard
  simplex (`sd(σ) = b_σ · sd(∂σ)`, identity in degree `0`) and its homotopy to the identity
  `affineSubdivisionHomotopy hK R` (`T(σ) = b_σ · (sd(σ) - σ - T(∂σ))`), both natural in affine
  maps, with `d_comp_augmentation` and the generic `chainHomotopyOfSucc`; the subdivision of `σ`
  is an integer combination of `IsSubdivisionSimplex` simplices
  (`ιChainComplex_affineSubdivision_mem_closure`, `comp_affineSubdivision_mem_closure`).
  `TDA.Topology.SingularSubdivision` defines `singularSubdivision R X`, sending a singular simplex
  `σ` to `σ_*` of the subdivision of the model simplex `idSimplex n`, natural in `X`
  (`singularSubdivision_naturality`, `singularSubdivisionNatTrans`) and compatible with `e_*` for
  every continuous `e` from a convex set (`toSingularChains_comp_singularSubdivision`), and the
  natural homotopy `singularSubdivisionHomotopy R X` to the identity. Both preserve the small
  chains of two subsets (`exists_singularSubdivision_f_lift`,
  `singularSubdivision_f_apply_mem_range_smallChainsι`,
  `singularSubdivisionHomotopy_hom_apply_mem_range_smallChainsι`). `toSingularChains` now targets
  `(TopCat.toSSet.obj Y).chainComplex R`. Fixtures in
  `TDA.Topology.SingularSubdivisionExamples`: the two signed half-segments of a singular segment,
  its boundary and a naturality instance.
- Cohomology of compact intervals (#1226, parts U3 and U4): `TDA.Sheaf.StalkPullback` gives the
  stalk of a sheaf inverse image (`stalkPullbackSheafIso`) and its compatibility with the
  adjunction unit (`stalkPullbackSheafIso_unit`); `TDA.Sheaf.PointSheaf` introduces `pt`, `toPt`,
  the constant sheaf `constSh` and `germSurjective_constSh`, with sheaves on the point read on
  global sections; `TDA.Sheaf.RightDerivedHomology` reads right derived homology off injective
  complexes (`homologyRightDerivedIsoOfInjective`, `homologyRightDerivedIsoOfQuasiIso`).
  `TDA.Sheaf.IntervalCohomology` proves `Hⁱ([u, v]; G) = 0` for `2 ≤ i` and every sheaf `G`
  (`isZero_H_Icc`), `Hⁱ([u, v]; constSh N) = 0` for `1 ≤ i` (`isZero_H_constSh_Icc`) and, for
  `u ≤ v`, that the underived and derived units at `N` are isomorphisms
  (`isIso_unit_constSh_Icc`, `isIso_derivedUnit_toPt_Icc`). Fixtures in
  `TDA.Sheaf.IntervalCohomologyExamples`.
- Small chains compute singular homology (#1190, part S4): in `TDA.Topology.SmallChainsQuasiIso`,
  `quasiIso_smallChainsι s t M h` proves that small chains include quasi-isomorphically into all
  singular chains when `interior s ∪ interior t = Set.univ`, for coefficients in any module over a
  ring. The steps are a Lebesgue number for an open cover of the model simplex
  (`exists_isIteratedSubdivisionSimplex_subset`), the transfer to singular simplices
  (`exists_iterate_singularSubdivision_ιChainComplex_mem_range`) and finite support of chains
  (`iSup_range_ιChainComplex`, `exists_iterate_singularSubdivision_mem_range_smallChainsι`). The
  Mayer–Vietoris long exact sequence on `singularHomologyFunctor`: the connecting map
  `mayerVietorisδ`, the maps `mayerVietorisInterMap` (`(inc, -inc)`) and `mayerVietorisSumMap`, the
  vanishing composites and exactness at the three spots (`mayerVietoris_exact_inter`,
  `mayerVietoris_exact_sum`, `mayerVietoris_exact_space`). Fixtures in
  `TDA.Topology.SmallChainsQuasiIsoExamples`: the two open rays of `ℝ`, the eventually small
  subdivisions of a non-small segment and a Lebesgue step on the `1`-simplex.
- Interval-local constancy on the real line (#1181, part L1): `TDA.Sheaf.LocalSystem` defines
  `IsLocallyConstantOn F U` for sheaves of `k`-modules on `realLine` (restriction between nested
  nonempty convex opens near each point is an isomorphism), with `IsLocallyConstantOn.mono`.
  `restrict_isIso_of_isLocallyConstantOn`: on a convex open `W` where `F` is
  locally constant, `F(W) ⟶ F(V)` is an isomorphism for every nonempty convex open `V ⊆ W`.
  Corollaries: the transport isomorphism `transportIso` (`map_comp_transportIso_hom`,
  `transportIso_hom_eq_map`, `transportIso_trans`), germ isomorphisms `isIso_germ_of_isIso_map`
  and `isIso_germ_of_isLocallyConstantOn`. In `TDA.Sheaf.RealStratification`:
  `isIso_map_basisEquiv` and `isBasicOpen_empty`. Fixtures in `TDA.Sheaf.LocalSystemExamples`: the constant sheaf is locally constant on `ℝ`
  (`isLocallyConstantOn_constLineSheaf`, `isIso_constLineSheaf_map_ioo`,
  `finrank_stalk_constLineSheaf`); the point sheaf is locally constant on `(0, ∞)`
  (`isLocallyConstantOn_pointLineSheaf_Ioi`, `finrank_stalk_pointLineSheaf_right`) but not on `ℝ`
  (`finrank_pointLineSheaf_wide`, `not_isLocallyConstantOn_pointLineSheaf_univ`).
- Flasque acyclicity for sheaves of modules (#1225, part A): `TDA.Sheaf.FlasqueAcyclic` proves,
  for sheaves of `k`-modules, that a short exact sequence with flasque kernel is surjective on
  sections over every open (`epi_of_shortExact`, Mathlib's Zorn argument; with
  `sections_exact_of_left_exact`), that the quotient of a flasque sheaf by a flasque
  subsheaf is flasque (`isFlasque_of_shortExact`), that `f_*` keeps such sequences short exact
  (`pushforward_shortExact_of_isFlasque`), bounded below acyclic flasque complexes acyclic
  (`acyclic_pushforward_of_isFlasque`) and quasi-isomorphisms of bounded below flasque complexes
  quasi-isomorphisms (`quasiIso_pushforward_of_isFlasque`), and that the comparison
  `f_* K ⟶ Rf_* K` on `D⁺` is an isomorphism for every bounded below complex of flasque sheaves
  (`isIso_rightDerivedFunctorPlusUnit_app_of_isFlasque`, and
  `isIso_rightDerivedFunctorPlusUnit_app_toPt_of_isFlasque` for global sections); flasqueness is closed under isomorphisms, zero objects and biproducts. The
  section-gluing helpers of `TDA.Sheaf.IntervalSections` are now public in
  `TDA.Sheaf.SheafFlasque` (`presheaf_map_map_apply`, `sheafHom_naturality_apply`,
  `shortComplex_g_f_apply`, `exists_glue₂`), and `isIso_Q_map_comp_rightDerivedFunctorPlusUnit`
  is public in `TDA.Sheaf.RightDerivedHomology`. Fixtures in
  `TDA.Sheaf.FlasqueAcyclicExamples`.
- Constructible sheaves on the real line and finite alternating diagrams (#1181, D1):
  `TDA.Sheaf.RealConstructible` defines `IsConstructible S F` (local constancy on `(↑S)ᶜ` in the
  interval-local sense `IsLocallyConstantOn`, and finite-dimensional stalks)
  and proves `isIso_res_sameStratum` (same-stratum inclusions of basic opens are inverted) and
  `isConstructible_iff`. The section functor `sections` (via `starFunctor`) satisfies
  `sections_obj_obj` and `sections_map_gen`; the extension functor `extension` (via
  `basisSheaf`) has `extensionBasicIso`, `extensionStarIso` and `isConstructible_extension`,
  and `finiteDimensional_sections` holds. The counit `extensionSectionsIso`
  (`extensionSectionsIso_app_app`) and the unit `sectionsExtensionIso` give
  `equivalence : Constructible k p ≌ FinDiagram k m` through `sectionsFin` and `extensionFin`
  (`equivalence_functor_obj_obj`, `equivalence_functor_obj_map_gen`, `equivalence_inverse_obj_obj`). The binary gluing step
  `TDA.Sheaf.LocalSystem.isIso_map_of_le_sup` is now public. Fixtures in
  `TDA.Sheaf.RealConstructibleExamples`: no breakpoints (`p₀`, `p₀_strictMono`,
  `breakpoints_p₀`, `star_p₀`, `isConstructible_p₀_iff`, `sections_p₀`,
  `nonempty_iso_of_iso_top`, `constSheaf₀`, `isConstructible_constSheaf₀`,
  `finrank_constSheaf₀_top`); one breakpoint (`arrow_one_zero`, `arrow_one_two`,
  `intervalSheaf`, `isConstructible_intervalSheaf`, `sectionsIntervalSheafIso`,
  `finrank_intervalSheaf_star`, `not_isIso_intervalSheaf_map`, `segLeft`, `segRight`,
  `leftClosed`, `rightClosed`, `pointSheaf`, `finrank_leftClosed`, `finrank_rightClosed`,
  `not_isIso_leftClosed_right`, `not_isIso_rightClosed_left`, `not_isIso_pointSheaf`); Mathlib's
  skyscraper (`sky`, `skyObjIso`, `isZero_sky_obj`, `isConstructible_sky`, `sectionsSkyIso`,
  `skyIsoPointSheaf`). The derived comparison is out of scope (#1183).
- Interval fibres and transport of interval cohomology (#1226, part U5): `TDA.Sheaf.IntervalFibre`
  gives `H_iso_of_homeo`, `Hⁱ(X; G) ≅ Hⁱ(Y; h_* G)` along a homeomorphism `h`, from
  `pushforwardPlusCompIso`, `comp_toPt` and `rightDerivedFunctorPlusSingleIso` (an exact functor's
  right derived functor on single complexes), with `isIso_derivedUnit_toPt_app_of_homeo` for the
  derived unit. Singleton intervals are homeomorphic to the point (`isIso_toPt_Icc_self`,
  `isIso_derivedUnit_toPt_Icc_self`). The fibre `BandConvolution.fibre a y` of the band projection
  `q a` over `y` is `[y - a, y + a]` (`fibreHomeo`, `coe_fibreHomeo_apply`, `fibreIso`,
  `fibreIso_toPt`); hence `Hⁱ((q a)⁻¹ {y}; G) = 0` for `2 ≤ i` (`isZero_H_fibre`) and, for
  `0 ≤ a`, the derived unit of a constant sheaf on a fibre is an isomorphism
  (`isIso_derivedUnit_toPt_fibre`). Fixtures in `TDA.Sheaf.IntervalFibreExamples`: `half`,
  `fibreHomeo_half`, `isEmpty_fibre_neg`, constant coefficients on a positive-length and a
  one-point fibre (`isIso_derivedUnit_kpt_fibre`, `H0_constSh_kpt_fibre`,
  `isIso_derivedUnit_kpt_fibre_zero`, `isIso_derivedUnit_Icc_two`), and the skyscraper `skyHalf`
  (`isZero_H2_skyHalf`, `H1_skyHalf_iso`).
- Derived stalks (#1224): in `TDA.Sheaf.StalkPullback`, `stalkPullbackSheafIso` is natural in the
  sheaf (`stalkPullbackSheafIso_hom_naturality`, `stalkPullbackSheafIso_hom_naturality_assoc`),
  packaged as the natural isomorphism `stalkPullbackSheafNatIso` (`stalkPullbackSheafNatIso_app`).
  `TDA.Sheaf.DerivedStalks` proves `isIso_iff_isIso_stalk_homology`: a morphism of
  `DerivedCategory.Plus (X.Sheaf (ModuleCat k))` is an isomorphism if and only if every stalk of
  every homology sheaf map is. Both are stated for `TopCat.{0}`, `ModuleCat.{0} k`, `k : Type`.
  Fixtures in
  `TDA.Sheaf.DerivedStalksExamples`: the skyscraper `skyR` on `ℝ` and its inverse image `skyShift`
  along the translation `shift` (`isIso_shift`), with stalks `stalk_skyShift_zero` and
  `isZero_stalk_skyShift_five`, `stalk_skyShift_naturality` and
  `isIso_stalk_homology_derivedUnit_shift`.
- Mayer–Vietoris connecting map: sign and naturality (#1190, part E3a): in
  `TDA.Topology.MayerVietorisSequence`, `mayerVietorisδ_eq_bicartδ` and
  `homologyMap_smallChainsι_comp_mayerVietorisδ` characterise `mayerVietorisδ` through `bicartδ`
  (`isIso_homologyMap_smallChainsι`; `homologySubsetIso`, `smallChainsHomologyIso`,
  `singularChainsSubsetIso_inv_comp_map_inclusion` and
  `singularChainsSubsetIso_hom_comp_homOfLE_comp_smallChainsι` of
  `TDA.Topology.SmallChainsQuasiIso` are now public). The sign lemma `mayerVietorisδ_liftCycles`
  (`δ[a + b] = [x]` when `x` maps to `∂a`) and `mayerVietorisδ_flip`. Naturality for a continuous
  map of covers: `mayerVietorisδ_naturality`, `mayerVietorisInterMap_naturality` and
  `mayerVietorisSumMap_naturality`, with the restriction `subsetRestrict` (`subsetRestrict_apply_val`,
  `subsetRestrict_comp_subsetIncl`, `inclusion_comp_subsetRestrict`) and the instances
  `mono_ofHom_inclusion` and `mono_singularChainComplexFunctor_map`. `singularHomologyIso` and
  `singularHomologyFunctor_obj_map` identify singular homology with the homology of singular
  chains by `rfl`. Fixtures in `TDA.Topology.MayerVietorisSequenceExamples`: `pathChain`,
  `pointChain`, `pathChain_d`, `pathChain_map`, `pathChain_map_d`, `pointChain_map`; the loop
  `lowerPath` + `upperPath` (`upperPath_half`, `lowerChain`, `upperChain`, `quarterPoint`,
  `threeQuarterPoint`, `interChain`, `loop_isCycle`, `loop_boundary`) with the sign lemma
  `mayerVietorisδ_loop`; and naturality for `halfMap` (`halfMap_ne_id`, `halfMap_mapsTo_lowerRay`,
  `halfMap_mapsTo_upperRay`, `mayerVietoris_naturality_halfMap`).
- Mayer–Vietoris sequences of interval squares (#1190, part E3b): `TDA.Reeb.IntervalMayerVietoris`
  defines `intervalAB` (`coe_intervalAB`, `intervalAB_mono`, `coe_intervalAB_inter`,
  `coe_intervalAB_union`, `thicken_intervalAB`) and `IntervalMVSquare` (`sw`, `left`, `right`, `ne`,
  `inter_eq`, `union_eq`; `sw_le_left`, `sw_le_right`, `left_le_ne`, `right_le_ne`, `ofEndpoints`,
  `thickenEndpoints`, `thickenEndpoints_eq`, `Hom`, `hom_ofEndpoints`, `mapsTo_sw`, `mapsTo_ne`,
  `coverSet`, `isOpen_coverSet`, `interior_coverSet_union`, `coverSetIso`,
  `coverSetIso_hom_apply_val`, `leftIso`, `rightIso`, `swIso`). The sequence `intervalMVδ`,
  `intervalMVInterMap`, `intervalMVSumMap` with vanishing composites
  (`intervalMVδ_comp_intervalMVInterMap`, `intervalMVInterMap_comp_intervalMVSumMap`,
  `intervalMVSumMap_comp_intervalMVδ`) and exactness (`intervalMV_exact_inter`,
  `intervalMV_exact_sum`, `intervalMV_exact_ne`). Naturality along `intervalPreimageMap`
  (`intervalPreimageMap_apply_val`, `intervalPreimageTopCat_map_eq`, `perturbationTopHom_eq`;
  `intervalMVδ_comp_map`, `intervalMVInterMap_comp_map`, `intervalMVSumMap_comp_map`), in the square
  (`intervalMVδ_naturality`, `intervalMVInterMap_naturality`, `intervalMVSumMap_naturality`) and
  with E2's thickening witness (`intervalMVδ_comp_perturbation_app`,
  `intervalMVInterMap_comp_perturbation_app`, `intervalMVSumMap_comp_perturbation_app`,
  `intervalMVδ_comp_interleaving_φ`, `intervalMVδ_comp_interleaving_ψ`). Fixtures in
  `TDA.Reeb.Examples.IntervalMayerVietoris`: `exampleSquare`, `exampleSquare'`,
  `exampleSquare_corners`, `exampleSquare_exact`, `exampleSquare_hom`,
  `exampleSquare_intervalMVδ_naturality`, `shiftHalf`, `abs_sub_shiftHalf_le`,
  `exampleSquare_thickenEndpoints`, `exampleSquare_intervalMVδ_comp_interleaving_φ`.
- Circle test for the interval Mayer–Vietoris connecting map (#1190, part E3c):
  `TDA.Reeb.SingularHomologyZero` adds, next to E1's point classes `singularHomology₀Class`,
  `singularHomology₀Class_eq_of_path` (endpoints of a path have the same class in `H₀`) and the
  functional of a locally constant function (`singularHomology₀Desc`,
  `singularHomology₀Class_comp_singularHomology₀Desc`,
  `singularHomology₀Class_comp_singularHomology₀Desc_assoc`).
  `TDA.Reeb.IntervalMayerVietoris` adds `IntervalMVSquare.swap` (`IntervalMVSquare.swap_corners`)
  and `intervalMVδ_swap`. Fixtures in `TDA.Reeb.Examples.CircleMayerVietoris`: `circleHeight`,
  `circleHeight_apply`, `circleSquare`, `circleSquare_corners`, `circleHeight_mem_ne`, `Overlap`,
  `re_ne_zero_of_mem_overlap`, `overlapPos`, `overlapNeg`, `pointPos`, `pointNeg`,
  `circle_overlap_two_components`, `overlapClassDiff`, `overlapClassDiff_comp_intervalMVInterMap`,
  `overlapClassDiff_ne_zero`, `circle_intervalMVδ_ne_zero`, `circle_intervalMVδ_swap_ne`.
- Derived base-change morphism (#1225, part B): `TDA.Sheaf.BaseChange` shows that derived
  functors on `D⁺` stay derived after post-composition
  (`isRightDerivedFunctor_rightDerivedFunctorPlus_comp`), applies the sheaf adjunction termwise
  (`pullbackPushforwardAdjunctionPlus`), adds the instance `isLeftDerivedFunctor_pullbackPlus`,
  the derived counit `derivedCounit` (`derivedCounit_fac_app`, invertible along homeomorphisms:
  `isIso_derivedCounit`) and the derived adjunction `derivedAdjunction : f⁻¹ ⊣ Rf_*` with unit
  `derivedUnit`. For a commutative square `w : g' ≫ f = f' ≫ g`, `pullbackPlusSquare` is the
  isomorphism of inverse images and `baseChange k w : Rf_* ⋙ g⁻¹ ⟶ g'⁻¹ ⋙ Rf'_*` its mate
  (`baseChange_app`, `derivedUnit_baseChange`, `baseChange_naturality`); it is invertible when `f`
  and `f'` are homeomorphisms (`isIso_baseChange_of_isIso`). Fixtures in
  `TDA.Sheaf.BaseChangeExamples` (`isIso_baseChange_id`, `ι_square`, `isIso_baseChange_ι`, with
  `I01` and `ι`). Supporting lemmas: `pullbackPushforwardAdjunctionPlus_unit`,
  `pullbackPushforwardAdjunctionPlus_counit_app_hom_f`, `derivedAdjunction_unit`,
  `derivedAdjunction_counit`, `isIso_pullbackPlusSquare`, `baseChange_eq`, and the reassociated
  forms `derivedCounit_fac_app_assoc`, `derivedUnit_baseChange_assoc`,
  `baseChange_naturality_assoc`.
- Ray sheaves as the localization of persistence modules at ephemeral modules (#1178):
  `TDA.Sheaf.RayLocalization` proves `rayAdjunction : rayQ C ⊣ rayB C` with unit `rayUnit` and
  counit `rayCounitIso.hom` (`rayAdjunction_unit`, `rayAdjunction_counit`,
  `rayAdjunction_homEquiv_apply`, `rayAdjunction_homEquiv_symm_apply`), `rayBFullyFaithful`
  and `rayB_full`, `rayQ_isLocalization` by `Adjunction.isLocalization`, and exactness of `Q`
  (`rayQ_preservesLimits`, `rayQ_preservesColimits`), for `[Category.{0} C] [HasLimits C]`.
  `rayEphemeral C` (vanishing strict maps) is the kernel of `Q` (`rayEphemeral_iff`,
  `rayEphemeral_eq_kernel`, `isZero_rayB_iff`). For `[Abelian C]`, `raySheafAbelian` is the
  abelian structure on ray sheaves from `abelianOfAdjunction`, `rayEphemeral_isSerreClass`
  makes the ephemeral diagrams a Serre class, `rayEphemeral_isoModSerre` and
  `isIso_rayQ_map_iff` identify the morphisms inverted by `Q` as those with ephemeral kernel and
  cokernel, and `rayQ_isLocalization_isoModSerre`, `rayLocalizationEquivalence` and
  `rayLocalizationEquivalenceCompIso` compare Mathlib's localization at
  `(rayEphemeral C).isoModSerre` with `raySpace.Sheaf C`. Fixtures in
  `TDA.Sheaf.RayLocalizationExamples` (`setFiber`, `setMap`, `setModule`,
  `setModule_map_eq_zero`, `setModule_map_apply`, `setFiber_mono`, `setInclusion`,
  `mono_setInclusion`, `epi_setInclusion_app`): the endpoint alteration `alteration` is not an
  isomorphism (`not_isIso_alteration`) and becomes one under `Q`
  (`rayEphemeral_cokernel_alteration`, `isIso_rayQ_map_alteration`), `Q` of the positive
  interval `[0, 1)` is nonzero (`not_isZero_rayQ_setModule_Ico`), and the singleton module is
  ephemeral (`rayEphemeral_pointModule`).
- Acyclic classes, tautness on band fibres and the stalk formula for band projections (#1225,
  part C). `TDA.Sheaf.AcyclicClass`: the structure `AcyclicClass F P` for an additive left exact
  functor and the general statements `acyclic_map_of_acyclicClass`,
  `quasiIso_map_of_acyclicClass` and `isIso_rightDerivedFunctorPlusUnit_app_of_acyclicClass`;
  `TDA.Sheaf.FlasqueAcyclic` derives its flasque statements from the instance
  `acyclicClass_isFlasque`, and `preservesFiniteLimits_pushforward` is public.
  `isZero_H_Icc_of_germSurjective` in `TDA.Sheaf.IntervalCohomology`. `TDA.Sheaf.IntervalAcyclic`:
  `germSurjective_pullback`, `germSurjective_pullback_of_isFlasque`,
  `germSurjective_of_id_eq_add`, `pushforward_toPt_shortExact_Icc`,
  `acyclicClass_germSurjective_Icc`,
  `isIso_rightDerivedFunctorPlusUnit_app_toPt_Icc_of_germSurjective`,
  `isZero_H_Icc_pullback_of_isFlasque`. `TDA.Sheaf.BandStalks`:
  `exists_le_eq_zero_of_pullback_eq_zero`, `exists_unit_eq_of_pt`, and in `BandConvolution`
  `ptAt`, `fibreEmb`, `coe_fibreEmb_apply`, `fibreEmb_eq`, `mem_range_fibreEmb`,
  `fibreEmb_comp_q`, `exists_preimage_q_le`, `exists_preimage_q_le_of_fibreEmb`,
  `exists_unit_eq_fibreEmb`, `stalkComparison`, `stalkComparison_app_top`,
  `stalkComparison_naturality`, `isIso_stalkComparison`, `stalkIso`, `stalkIso_hom_app`,
  `stalkSectionsIso`, `nonempty_stalkFormula`, `nonempty_stalkFormula_homology`,
  `isZero_H_stalk_pushforwardPlus_q`. Fixtures in `TDA.Sheaf.BandStalksExamples`: `constPlus`,
  `germSurjective_constPlus`, `isIso_unit_constPlus`, `kD`, `nonempty_H0_stalk_kD`, `not_isZero_kpt`,
  `not_isZero_H0_stalk_kD`, `isZero_H2_stalk_constSh`.
- Orthant sheaves on coordinate space at the distance level (#1179, part 1):
  `TDA.Sheaf.StrictBasis` states the module–sheaf comparison once for a basis of opens indexed
  by the points of a join-semilattice (`StrictBasis`, `Strict`, `le_of_strict`, `mem_of_le`,
  `strict_of_strict_of_le`, `strict_of_le_of_strict`, `exists_strict_strict`, `iSup_U`,
  `isBasis_U`, `principalOpen_le_map_U`, `basisFunctor`, `B`, `B_obj_obj`, `B_obj_map`,
  `B_map_app`, `Q`, `Q_obj_presheaf_obj`, `Q_map_hom_app`, `proj`, `proj_comp_map`,
  `map_proj`, `proj_ext`, `map_app_proj`, `diagram`, `diagram_obj`, `cone`, `cone_pt`,
  `cone_π_app`, `coneIsLimit`, `limitIso`, `limitIso_hom_π`, `limitIso_inv_proj`, `lift`,
  `lift_proj`, `unit`, `unit_app_app_proj`, `counitIso`, `counitIso_inv_app_hom_app_proj`,
  `counitIso_hom_app_hom_app_map`, `B_faithful`, and `proj_comp_map_assoc`, `map_proj_assoc`,
  `map_app_proj_assoc`, `limitIso_hom_π_assoc`, `limitIso_inv_proj_assoc`, `lift_proj_assoc`,
  `unit_app_app_proj_assoc`, `counitIso_inv_app_hom_app_proj_assoc`,
  `counitIso_hom_app_hom_app_map_assoc`), for `P : Type v`, `X : TopCat.{v}` and
  `[Category.{v} C] [HasLimits C]`. `TDA.Sheaf.SpaceTranslation` does the same for sheaf shifts
  along a family of translations (`SpaceTranslation`, `shift`, `transition`, `compIso`,
  `shift_obj_presheaf_obj`, `shift_map_hom_app`, `transition_app_hom_app`,
  `compIso_hom_app_hom_app`, `compIso_hom_naturality`, `compIso_hom_naturality_assoc`,
  `transition_naturality`, `transition_naturality_assoc`,
  `transition_add`, `Interleaving`, `Interleaving.ext`, `Interleaving.ext_iff`,
  `Interleaving.symm`, `Interleaving.refl`, `Interleaving.congr`, `interleavingDistance`,
  `interleavingDistance_le`, `interleavingDistance_congr`). `TDA.Sheaf.OrthantSheaf` gives
  `Fin n → ℝ` the orthant topology (`WithOrthant`, `toOrthant`, `ofOrthant`,
  `toOrthant_ofOrthant`, `ofOrthant_toOrthant`, `IsOrthantOpen`, `orthantTopology`,
  `orthantSpace`, `isOpen_iff`, `isUpperSet_opens`, `isOpen_ofOrthant_preimage_iff`) with open
  orthants `orthant` (`mem_orthant`, `orthant_antitone`, `orthant_le`), the common finite
  diagonal step `exists_diagonal_step`, the cover `exists_orthant_mem`, meets at the
  coordinatewise maximum `orthant_inf`, `isBasis_orthant` and `eq_generateFrom`; the basis
  `orthantBasis` (`orthantId`, `orthantId_apply`, `orthantBasis_ι`, `orthantBasis_U`,
  `strict_orthantBasis_iff`, `strict_translation`) gives `Q`, `B`, projections, unit and
  `QB ≅ 𝟭` on all-strict coordinates. Shifts by `ε · 1`: `orthantTranslate`,
  `orthantTranslate_apply`, `map_orthantTranslate_orthant`, `orthantTranslation`,
  `orthantTranslation_T`, `translate_comp_orthantId`, `pushforward_map_sheafShift_map`,
  `pushforward_map_sheafTransition`, `pushforward_map_sheafCompIso`,
  `orthantOfSheafInterleaving`, `orthantShiftComparison`, `orthantShiftComparison_hom_app_app`,
  `orthantShiftComparison_hom_naturality`, `orthantShiftComparison_transition`,
  `orthantShiftComparison_compIso`, `orthantShiftComparison_hom_naturality_assoc`,
  `orthantShiftComparison_transition_assoc`, `orthantShiftComparison_compIso_assoc`,
  `orthantB_map_doubleShift`. Radius witnesses
  `orthantToCoordinateInterleaving`, `orthantOfCoordinateInterleaving`, and for `ε > 0` the
  actual interleaving `orthantUnitInterleaving` of `M` and `BQ(M)` (`orthantUnitInterleavingψ`,
  `orthantUnitInterleavingψ_app`, `orthantUnitInterleaving_φ`, `orthantUnitInterleaving_ψ`);
  distances `coordinateInterleavingDistance_orthantB_orthantQ`,
  `coordinateInterleavingDistance_orthantB_le`, `interleavingDistance_orthantQ_le`,
  `interleavingDistance_orthantQ`, `coordinateInterleavingDistance_orthantB`.
- Orthant sheaves as a localization; comparison with ray sheaves (#1179, part 2):
  `TDA.Sheaf.StrictBasisLocalization` proves the localization once for a strict basis:
  `adjunction` (`adjunction_unit`, `adjunction_counit`, `adjunction_homEquiv_apply`,
  `adjunction_homEquiv_symm_apply`), `BFullyFaithful`, `B_full`, `Q_isLocalization`,
  `Q_preservesLimits`, `Q_preservesColimits` for `P : Type v`, `X : TopCat.{v}` and
  `[Category.{v} C] [HasLimits C]`. The predicate `ephemeral` uses `[HasZeroMorphisms C]`
  and means that all strict maps vanish. The kernel and zero-object comparisons
  (`ephemeral_iff`, `ephemeral_eq_kernel`, `isZero_B_iff`) also use `[HasLimits C]`.
  The Serre results use `[Abelian C] [HasLimits C]` and give `sheafAbelian`,
  `ephemeral_isSerreClass`, `ephemeral_isoModSerre`, `isIso_Q_map_iff`,
  `Q_isLocalization_isoModSerre`, `localizationEquivalence` and `localizationEquivalenceCompIso`;
  the identity case of a reflexive strict order (`isIso_unit_app_app_of_strict_refl`,
  `Q_isEquivalence_of_strict_refl`, `ephemeral_iff_isZero_of_strict_refl`); and comparison
  along `Iso` (`Iso.strict_iff`, `Iso.BIso`, `Iso.BIso_hom_app_app`, `Iso.QIso`,
  `Iso.ephemeral_iff`) through `sheafPushforwardEquivalence`
  (`sheafPushforwardEquivalence_functor`, `sheafPushforwardEquivalence_inverse`).
  `TDA.Sheaf.OrthantLocalization` applies it to the orthants: the kernel of `Q` is the
  diagrams whose all-strict maps vanish (`ephemeral_orthantBasis_iff`, `isZero_orthantQ_iff`).
  The ray basis `rayStrictBasis` (`rayStrictBasis_strict_iff`) has `rayStrictBasis_B`,
  `rayStrictBasis_Q`, `rayStrictBasis_proj`, `rayStrictBasis_unit` and
  `rayStrictBasis_ephemeral` by definition; for `n = 1`, `orthantOneRayHomeo`,
  `orthantOneRayIso` (`orthantOneRayIso_hom_apply`) and `orthantOneRayBasisIso` give
  `orthantOneRayBIso` (`orthantOneRayBIso_hom_app_app`), `orthantOneRayQIso` and
  `orthantOne_ephemeral_iff` against `rayB`, `rayQ` and `rayEphemeral`. For `n = 0` every pair
  is all-strict (`strict_orthantBasis_zero`), `Q` is an equivalence
  (`orthantQ_zero_isEquivalence`) and the ephemeral diagrams are zero
  (`ephemeral_orthantBasis_zero_iff`); for `0 < n`, `not_strict_orthantBasis_self`. Fixtures in
  `TDA.Sheaf.OrthantLocalizationExamples` on `Fin 2 → ℝ` (`secondCoord`,
  `pointModule_map_ne_zero`): `lineModule` on a horizontal line has nonzero maps along the line
  (`lineModule_map_ne_zero`, `not_isZero_lineModule`) and zero all-strict maps
  (`lineModule_map_strict`), is ephemeral (`ephemeral_lineModule`) and is killed by `Q`
  (`isZero_orthantQ_lineModule`); `halfPlaneModule` is not
  (`not_isZero_orthantQ_halfPlaneModule`).
- The band functors have amplitude `[0, 1]` and restrict to the bounded derived category
  (#1227). `TDA.Sheaf.BandAmplitude`: `isGE_rightDerivedFunctorPlus_obj`,
  `nonempty_homology_rightDerivedFunctorPlus_of_exact`, `isLE_rightDerivedFunctorPlus_obj_of_exact`,
  `isLE_pushforwardPlus_toPt_Icc`, `isGE_isLE_pushforwardPlus_toPt_Icc`, `boundedToPlus`,
  `PreservesBounded`, `PreservesBounded.id`, `PreservesBounded.comp`, `restrictBounded`,
  `restrictBounded_comp_boundedToPlus`, `restrictBoundedMap`, `restrictBoundedMap_app`,
  `whiskerRight_restrictBoundedMap`, `restrictBoundedMap_id`, `restrictBoundedMap_comp`,
  `restrictBoundedIso`, `restrictBoundedIso_hom`, `restrictBoundedIso_inv`, `restrictBoundedId`,
  `restrictBoundedComp`, `restrictBoundedCompMap`, `whiskerRight_restrictBoundedCompMap`,
  `restrictBoundedCompMapIso`, and in `BandConvolution` `isGE_T_obj`, `isLE_T_obj`,
  `isGE_isLE_T_obj`, `preservesBounded_T`, `TB`, `TB_comp_boundedToPlus`, `restrB`,
  `whiskerRight_restrB`, `restrB_refl`, `restrB_trans`, `T0IsoB`, `whiskerRight_T0IsoB_hom`, `augB`,
  `whiskerRight_augB`, `augB_eq`, `augB_zero`, `restrB_comp_augB`, `compIsoB`,
  `whiskerRight_compIsoB_hom`. Fixtures in `TDA.Sheaf.BandAmplitudeExamples`: `kR`,
  `nonempty_pullbackPlus_p_kR_iso`, `not_isZero_H0_T_kR`, `isGE_isLE_T_kR`, `kRb`, `TB_kRb`,
  `not_isZero_H0_TB_kRb`, `restrB_comp_augB_kRb`.
- Base change on band fibres and pasting of base-change squares (#1225, part D).
  `TDA.Sheaf.BaseChangePasting`: the underived base change `baseChangeSheaf` of a commutative
  square (the mate of `pullbackSquareSheaf`; `isIso_pullbackSquareSheaf`, `baseChangeSheaf_app`,
  `unit_baseChangeSheaf`), its termwise version `baseChangeCochain` with
  `pullbackSquareCochain` (`pullbackSquareCochain_app_hom_f`, `baseChangeCochain_app`,
  `baseChangeCochain_app_hom_f`), `pullbackPlusSquare_fac_app` with `pullbackPlusSquare_fac_app_assoc`, the identification
  `baseChange_app_Q` of `baseChange` on `Q K` with the termwise underived base change, and the
  pasting formula `baseChange_comp_app` for squares stacked along the inverse images.
  `TDA.Sheaf.BandBaseChange`, in `BandConvolution`: `baseChangeSheaf_fibreEmb_app`,
  `baseChangeCochain_fibreEmb_app_hom_f`, `isIso_baseChangeCochain_fibreEmb_app`, proper base
  change on the fibres of `q a` (`isIso_baseChange_fibreEmb`) and the canonical stalk formula
  `stalkFormula` with `stalkFormula_hom` and `stalkFormula_hom_app_Q`. Fixtures in
  `TDA.Sheaf.BandBaseChangeExamples`: `H0StalkIso`, `nonempty_H0_stalk_kD_of_stalkFormula`,
  `not_isZero_H0_stalk_kD_of_stalkFormula`, `inclSquare`, `fibreSquare`, `pastedSquare`,
  `baseChange_pastedSquare_app`, `isIso_baseChange_fibreSquare_app`.
- The extension–sections adjunction on all sheaves of the real line and `Ext` out of star
  sheaves (#1183, part U1). `TDA.Sheaf.RealConstructibleAdjunction`: `starBasic`,
  `starTauAdjunction`, `extensionAdjunction` (`Φ ⊣ Γ` for every sheaf of `k`-modules on `ℝ`),
  `extensionAdjunction_unit`, `toBasis`, `toBasis_app_hom_app`,
  `extensionAdjunction_counit_app_eq`, `extensionAdjunction_counit_app`,
  `equivalence_counitIso_inv_app_hom`, `equivalence_unitIso_inv_app_hom` (D1's `equivalence` is
  the restriction of the adjunction), `extensionFullyFaithful`, `extension_full`,
  `extension_faithful`, `preservesFiniteColimits_extension`, `preservesFiniteLimits_extension`,
  `sections_additive`, `extension_additive`; the universal property of `Φ P_v` on the open star,
  `starGenerator`, `homExtensionRepresentableEquiv` (`_apply`, `_comp`, `_add`, `_zero`) and
  `homExtensionPathTensorEquiv` (`_apply`, `_comp`); `hasExt_sheaf_realLine`, `hasExt_diagram`;
  `ext_extension_eq_zero_of_lift`, `ext_extension_representable_eq_zero`,
  `ext_extension_sumTensor_eq_zero` (D2's sums `⊕_j P_(σ j) ⊗ V_j`); and
  `Ext^{q+1}(Φ P_v, Y)` as the cohomology of the sections of an injective resolution over the
  star, `starCocycles`, `starCoboundaries`, `starCohomology`,
  `homExtensionRepresentableEquiv_symm_comp_d`, `extOfStarCocycle` (`_apply`, `_surjective`,
  `_eq_zero_iff`), `extStarEquiv`, `extStarEquiv_mk`. `TDA.Sheaf.RealConstructible.toBasis` is
  public. Fixtures in `TDA.Sheaf.RealConstructibleAdjunctionExamples`: `skyOne`, `skyOneObjIso`,
  `isZero_skyOne_obj`, `not_isConstructible_skyOne`, `nontrivial_hom_extension_skyOne`,
  `subsingleton_hom_extension_skyOne`.
- Section lifting on order-connected subsets of the real line (#1183, part U2).
  `TDA.Sheaf.IntervalSections`: `exists_glue_monotone`; `exists_section_lift_extend_right` (the
  extension step with germ-surjectivity on the opens above `a'`; `exists_section_lift_extend`
  is its case of a germ-surjective first term) and `exists_section_lift_extend_left` (the
  leftward step, one proof with the rightward one); `exists_section_lift_ordConnected` (every
  locally liftable global section lifts on an order-connected `S`, with the first term
  germ-surjective on the opens avoiding a point `c`: open, half-open, closed and unbounded
  intervals and `ℝ`) and `sections_exact_ordConnected`, of which `exists_section_lift_Icc` and
  `sections_exact_Icc` are the cases `S = [u, v]`. `TDA.Sheaf.IntervalCohomology`:
  `isZero_H_of_germSurjective`, `isZero_H_ordConnected`, `isZero_H_constSh_ordConnected` on every
  order-connected `S`, of which the `[u, v]` statements are cases. Fixtures in
  `TDA.Sheaf.IntervalSectionsExamples`: `skyAt`, `KS`, `germSurjective_skyAt`,
  `section_lift_of_local`, `section_lift_of_exact`, `midIoo`, `zeroIci`, `section_lift_Ioo`,
  `section_lift_Ici`, `section_lift_exact_Ioo`, `section_lift_exact_Ici`.
- Base change on the fibres of interval fibrations and the fibrewise criterion (#1225, part E).
  `TDA.Sheaf.PointSheaf`: `ptOf`, `ptOf_apply`. `TDA.Sheaf.BaseChangePasting`:
  `baseChangeSheaf_app_hom_app_top`, `isIso_baseChangeCochain_app`. `TDA.Sheaf.PointDetection`:
  `rightDerivedFunctorPlusCompHomologyIso`, detection of isomorphisms of `D⁺(Sh X)` at points
  `isIso_iff_forall_isIso_pullbackPlus_pt`, `isIso_baseChange_congr` and the fibrewise criterion
  `isIso_baseChange_of_fibres`. `TDA.Sheaf.IntervalFibration`: `exists_preimage_le_of_isClosedMap`,
  `FibreCoordinate`, `FibreCoordinate.IsFibreParam` with `apply_eq`, `mem_range_iff`,
  `exists_preimage_le`, `exists_unit_eq`, `isIso_baseChangeSheaf_app`,
  `isIso_baseChangeCochain_app`, proper base change on a fibre `isIso_baseChange` and
  `isZero_H_stalk_pushforwardPlus`; `IntervalFibration` with `e_comp`, `t_e`, `mem_range`,
  `apply_e`, `isIso_baseChangeSheaf_app`, `isIso_baseChange`, `stalkFormula`, `stalkFormula_hom`,
  `isZero_H_stalk_pushforwardPlus`; `isIso_baseChange_of_isFibreParam`. The module also holds
  `exists_le_eq_zero_of_pullback_eq_zero` and `exists_unit_eq_of_pt`, with unchanged names and
  statements. `TDA.Sheaf.BandStalks`, in `BandConvolution`: `ptAt_eq`, `fibreCoordinate_q`,
  `fibreCoordinate_q_t`, `isFibreParam_fibreEmb`, `intervalFibration_q`, `intervalFibration_q_e`;
  it also holds `baseChangeSheaf_fibreEmb_app`, with unchanged name and statement, and the band
  statements of parts C and D are proved from the interval-fibration results. Fixtures in
  `TDA.Sheaf.IntervalFibrationExamples`: `constOn`, `H0_stalk_const`, `not_isZero_H0_stalk_const`,
  `isIso_baseChange_q`, `not_isZero_H0_stalk_q`, `wedge`, `isClosed_wedge`, `W`, `wπ`,
  `isProperMap_wπ`, `wedgeEmb`, `intervalFibration_wπ`, `not_isZero_H0_stalk_wedge_zero`,
  `isZero_H2_stalk_wedge`, `shift`, `shiftD`, `shift_square`, `swapShift`, `shiftCoordinate`,
  `isFibreParam_shift`, `isIso_baseChange_shift`.
- The extension functor induces bijections on `Ext`; `Ext` vanishes in degrees at least two for
  constructible sheaves on the real line (#1183, part U3). `TDA.Sheaf.StalkPullback`:
  `pullbackSectionsIso` (sections of the inverse image along an open embedding over `V` are the
  sections over the image of `V`, naturally) and `pullbackOpenSectionsIso` (`Γ(ι⁻¹ F) ≅ F(U)` for
  the inclusion of an open `U`). `TDA.Sheaf.IntervalAcyclic`: `germ_pullback_surjective`, of
  which `germSurjective_pullback` is the case `W = X`. New module
  `TDA.Sheaf.RealConstructibleExt`: `germ_extension_surjective` (`Φ N` is germ-surjective on the
  opens without breakpoints), `exists_forall_mem_star_breakpoints_eq`,
  `germ_pullback_extension_star_surjective`, `sections_exact_star` (sections over a star of an
  injective resolution of `Φ N` are exact in positive degrees),
  `ext_representable_extension_eq_zero`, `ext_sumTensor_extension_eq_zero`,
  `mapExt_bijective_extension` (`Ext^n(M, N) → Ext^n(Φ M, Φ N)` is bijective for all diagrams
  and all `n`), `extensionExtEquiv`, `extensionExtEquiv_apply`,
  `ext_extension_eq_zero_of_two_le`, `ext_constructible_eq_zero_of_two_le`. Fixtures in
  `TDA.Sheaf.RealConstructibleExtExamples` over `ℚ`: `rightCell`, `rightOpen`,
  `nontrivial_ext_one_point_rightCell`, `nontrivial_ext_one_pointSheaf_rightOpen` (a nonzero
  `Ext¹` from the field at `0` to the field on `(0, ∞)`), `ext_two_sky_rightClosed_eq_zero`.
- The derived unit of an interval fibration with nonempty fibres is an isomorphism (#1175,
  part 1a). `TDA.Sheaf.IntervalAcyclic`: `isIso_derivedUnit_Icc`, the derived unit
  `𝟭 ⟶ (toPt [u, v])⁻¹ ⋙ RΓ([u, v]; -)` of `D⁺(Sh pt)` is an isomorphism for `u ≤ v`.
  `TDA.Sheaf.IntervalFibration`: `IntervalFibration.isIso_derivedUnit`, the derived unit
  `𝟭 ⟶ π⁻¹ ⋙ Rπ_*` of an interval fibration with `lo y ≤ hi y` at every `y` is an isomorphism.
  Fixtures in `TDA.Sheaf.IntervalFibrationExamples`: `isIso_derivedUnit_Icc_single_three`,
  `isIso_derivedUnit_q_one`, `isIso_derivedUnit_q_zero`.
- The composition isomorphism of the band functors (#1175, part 1b). `TDA.Sheaf.DerivedPlus`:
  `isIso_corrRestr_of_isIso_derivedUnit`. New module `TDA.Sheaf.BandComposition`, in
  `BandConvolution`: the space `Z a b` (`bandChain`, `mem_bandChain`, `isClosed_bandChain`,
  `dist_le_add_of_mem_bandChain`) with projections `pr₁₂`, `pr₂₃`, `pr₁₃` (`coe_pr₁₂_apply`,
  `coe_pr₂₃_apply`, `coe_pr₁₃_apply`, `pr₁₂_q`, `pr₁₃_p`, `pr₁₃_q`, `isProperMap_pr₂₃`,
  `isProperMap_pr₁₃`); the interval fibrations `intervalFibration_pr₂₃` and
  `intervalFibration_pr₁₃` (`fibreCoordinate_pr₂₃`, `fibreCoordinate_pr₂₃_t`, `fibreEmb₂₃`,
  `coe_fibreEmb₂₃_apply`, `isFibreParam_fibreEmb₂₃`, `intervalFibration_pr₂₃_e`, `lo_le_hi_pr₂₃`,
  `fibreCoordinate_pr₁₃`, `fibreCoordinate_pr₁₃_t`, `fibreEmb₁₃`, `coe_fibreEmb₁₃_apply`,
  `isFibreParam_fibreEmb₁₃`, `intervalFibration_pr₁₃_e`, `lo_le_hi_pr₁₃`); base change on the
  central square `isIso_baseChange_pr₁₂_q`; `isIso_derivedUnit_pr₁₃`; the restriction along `pr₁₃`
  `TCompRestr` with `TCompRestr_eq`, `TCompRestr_app`, `isIso_TCompRestr`; the composition
  isomorphism `TComp : T k a ⋙ T k b ≅ T k (a + b)` for `0 ≤ a`, `0 ≤ b` with
  `TComp_hom_app_TCompRestr` and `TComp_inv_app`. Fixtures in `TDA.Sheaf.BandCompositionExamples`:
  `vEnd`, `vMid`, `lo_pr₁₃_vEnd`, `hi_pr₁₃_vEnd`, `lo_pr₁₃_vMid`, `hi_pr₁₃_vMid`,
  `lo_eq_hi_pr₁₃_zero`, `not_isZero_H0_stalk_pr₁₃_vEnd`, `not_isZero_H0_stalk_pr₁₃_vMid`,
  `isIso_baseChange_one_one`, `isIso_derivedUnit_pr₁₃_one_one`, `isIso_derivedUnit_pr₁₃_zero_zero`,
  `H0_stalk_TT`, `not_isZero_H0_stalk_TT`, `not_isZero_H0_stalk_TT_zero`, `H0_stalk_TT_one_one`.
- Hereditary splitting in the bounded derived category (#1183, part U4a). New module
  `TDA.Sheaf.HereditarySplitting`, for an abelian category `C` with `HasDerivedCategory C`:
  `exists_iso_biproduct_homology` (a `K` with cohomology in `[a, b]` and
  `Ext^{j - i + 1}(Hʲ K, Hⁱ K) = 0` for `a ≤ i < j ≤ b` is `⨁_{i ∈ [a, b]} (Hⁱ K)[-i]`),
  `exists_iso_biproduct_homology_of_two_le` (blanket hypothesis `Ext^{≥ 2} = 0`),
  `singleFunctor_hom_eq_zero_of_ext`, `isIso_homologyMap_truncLTι`, `isIso_homologyMap_truncGEπ`,
  `nonempty_iso_singleFunctor_homology`, `isZero_homology_singleFunctor_obj`,
  `homologyBiproductSingleIso`, `isZero_homology_biproduct_single`,
  `nonempty_iso_homology_of_iso_biproduct_single`, `nonempty_iso_of_iso_biproduct_single`,
  `biproductInsertIso`, `inl_biproductInsertIso_hom`, `inr_biproductInsertIso_hom`,
  `biproductIsoOfIsZero` (`biproductIsoOfIsZero_hom`, `biproductIsoOfIsZero_inv`),
  `isZero_biproduct_of_isZero`. Fixtures in `TDA.Sheaf.HereditarySplittingExamples` over `ℚ`:
  `ext_rat_eq_zero`, `exists_iso_biproduct_homology_rat`, `rel_zero_one`, the two-term complex
  `twoTerm` (`twoTerm_d`, `twoTerm_isStrictlyGE`, `twoTerm_isStrictlyLE`, `twoTermXIso`) with
  cohomology `ℚ` in degrees `0` and `1` (`nonempty_homology_twoTerm_iso`,
  `not_isZero_homology_twoTerm`) and its splitting `nonempty_iso_twoTerm`.
- Splitting and graded barcodes of bounded complexes with constructible cohomology on the real
  line (#1183, part U4b). `TDA.Sheaf.RealConstructible`: `isConstructible_of_iso`.
  `TDA.Sheaf.AlternatingDecomposition`: `barcode_interval`. New module
  `TDA.Sheaf.RealConstructibleDerived`: `HasConstructibleCohomology`,
  `HasConstructibleCohomology.of_iso`, `hasConstructibleCohomology_singleFunctor`,
  `hasConstructibleCohomology_biproduct`, `exists_iso_biproduct_homology_of_constructible`
  (`K ≅ ⨁_{i ∈ [a, b]} (Hⁱ K)[-i]`); `intervalSheafSum` (`intervalSheafSum_nil`,
  `intervalSheafSum_cons`), `extensionIntervalSumIso`, `barcodeSheaf`,
  `extensionBarcodeDiagramIso`, `isConstructible_barcodeSheaf`, `barcode_sections_barcodeSheaf`,
  `barcode_sections_extension_interval`; `gradedBarcode`, `gradedBarcode_eq_of_iso_barcodeDiagram`,
  `gradedBarcode_eq_of_iso`, `gradedBarcode_eq_zero_of_isZero`, `gradedBarcode_eq_zero_of_lt`,
  `gradedBarcode_eq_zero_of_gt`, `gradedBarcode_singleFunctor`,
  `nonempty_homology_iso_barcodeSheaf`, `exists_iso_biproduct_barcodeSheaf` (the decomposition
  `K ≅ ⨁_i ⨁_{J ∈ gradedBarcode K i} (Φ (interval J))[-i]`), `gradedBarcode_eq_of_iso_biproduct`
  and `gradedBarcode_eq_zero_of_iso_biproduct` (uniqueness), `gradedBarcode_biproduct`. Fixtures in
  `TDA.Sheaf.RealConstructibleDerivedExamples` over `ℚ` with one breakpoint:
  `gradedBarcode_pointSheaf_one`, `twoDegreeBarcode`, `twoDegree`,
  `hasConstructibleCohomology_twoDegree`, `gradedBarcode_twoDegree_zero`,
  `gradedBarcode_twoDegree_one`, `gradedBarcode_twoDegree_of_ne`.
- Interval sets of the strata path and stalks of interval sheaves on the real line (#1183, part
  U5a). `TDA.Sheaf.RealConstructible`: `isIso_germ_of_isConstructible`. New module
  `TDA.Sheaf.RealIntervalSets`: strata `stratum` (`mem_stratum`, `stratum_subset_star`,
  `stratum_of_even`, `stratum_odd`, `stratum_nonempty`, `lt_of_mem_stratum`,
  `eq_of_mem_stratum`, `exists_mem_stratum`, `eq_of_mem_star_inter_breakpoints`); interval sets
  `intervalSet` (`mem_intervalSet`, `stratum_subset_intervalSet`, `mem_intervalSet_iff_alive`),
  order-connected (`ordConnected_intervalSet`) and locally closed
  (`isLocallyClosed_intervalSet`), with the explicit forms `intervalSet_eq_univ`,
  `intervalSet_eq_stratum`, `intervalSet_eq_singleton`, `intervalSet_eq_Icc`,
  `intervalSet_eq_Ico`, `intervalSet_eq_Ioc`, `intervalSet_eq_Ioo`, `intervalSet_eq_Iio`,
  `intervalSet_eq_Iic`, `intervalSet_eq_Ioi`, `intervalSet_eq_Ici`; `isIso_interval_map_gen`;
  stalks `isIso_germ_star_of_mem_stratum`, `nonempty_stalk_extension_iso`, and for the interval
  sheaf `Φ (interval J)`, with stalk `k` exactly on `intervalSet p J`,
  `nonempty_stalk_extension_interval_iso`, `isZero_stalk_extension_interval`,
  `finrank_stalk_extension_interval`, `isIso_extension_interval_map`. Fixtures in
  `TDA.Sheaf.RealIntervalSetsExamples` over `ℚ`: `leftCell`, `wholeLine`,
  `intervalSet_pointSegment` (the singleton `{0}`), `intervalSet_leftCell`,
  `intervalSet_rightCell`, `intervalSet_segLeft`, `intervalSet_segRight`, `intervalSet_wholeLine`,
  `intervalSet_p₀` (the unbounded cases), `leftOpen`, `wholeLineSheaf`, `finrank_stalk_pointSheaf`,
  `finrank_stalk_leftOpen`, `finrank_stalk_rightClosed`, `finrank_stalk_wholeLineSheaf`,
  `finrank_stalk_constSheaf₀`, `isIso_rightClosed_right`.
- Graded barcodes on the real line are invariant under refinement of the breakpoints (#1183,
  part U5b). `TDA.Sheaf.RealStratification`: `IsBasicOpen.anti`. `TDA.Sheaf.RealConstructible`:
  `IsConstructible.mono`. `TDA.Sheaf.RealConstructibleDerived`:
  `HasConstructibleCohomology.mono`, `hasConstructibleCohomology_of_isConstructible`. New module
  `TDA.Sheaf.RealConstructibleRefinement`: `refinementVertex`
  (`stratum_subset_stratum_refinementVertex`, `refinementVertex_eq_of_mem`,
  `refinementVertex_mono`, `refinementVertex_surjective`), `refineInterval`
  (`alive_refineInterval`, `intervalSet_refineInterval`), `sortedBreakpoints`
  (`strictMono_sortedBreakpoints`, `breakpoints_sortedBreakpoints`);
  `sectionsExtensionIntervalIso` (`Γ_q (Φ_p (interval J)) ≅ interval (refineInterval J)`),
  `sectionsIntervalSheafSumIso`; refinement invariance `barcode_sections_eq_map_refineInterval`,
  `barcode_sections_map_intervalSet_refine`, `gradedBarcode_eq_map_refineInterval`,
  `gradedBarcode_map_intervalSet_refine`; `gradedBarcodeSets` (`gradedBarcodeSets_refine`,
  `gradedBarcodeSets_eq_of_iso`, `gradedBarcodeSets_eq`); per-degree breakpoints
  `hasConstructibleCohomology_sortedBreakpoints`. Fixtures in
  `TDA.Sheaf.RealConstructibleRefinementExamples` over `ℚ`, a refinement bisecting a constant cell:
  `breakpoints_p₀_subset_p₁`, `barcode_sections_p₀_constSheaf₀`,
  `map_intervalSet_barcode_sections_p₀_constSheaf₀`, `refineInterval_p₀_p₁`,
  `barcode_sections_p₁_constSheaf₀`, `map_intervalSet_barcode_sections_p₁_constSheaf₀`,
  `hasConstructibleCohomology_constSheaf₀`, `gradedBarcode_p₁_constSheaf₀`,
  `gradedBarcodeSets_p₁_constSheaf₀`.
- The composition isomorphism of the band functors is compatible with the radius maps (#1175,
  part 2a). New module `TDA.Sheaf.BaseChangeRestriction`: `derivedCounit_comp_app`,
  `derivedUnit_comp_app_counit`, `derivedUnit_comp_app_pullbackPlusCompIso_inv`,
  `corrRestr_counit`, `corrRestr_app_comp_map`, `pullbackPlusCompIso_transport`,
  `eqToHom_comp_transport`, `pullbackPlusCompIso_hom_app_eqToHom`,
  `pullbackPlusCompIso_inv_app_eqToHom`, `corrRestr_eq_of_eq`, the unit isomorphism `corrUnitIso`
  of a correspondence with equal legs, `pullbackPlus_map_corrUnitIso_inv_app_counit`,
  `pullbackPlus_map_corrUnitIso_inv_app_transport`. New module `TDA.Sheaf.BandCompositionLaws`, in
  `BandConvolution`: `inclZ`, the transported counit `TCompCounit` (`TCompCounit_eq`),
  `TComp_hom_app_TCompRestr_eq`, `TComp_hom_app_TCompRestr_eq_assoc`, `restr_TCompRestr`, the
  radius laws
  `whiskerRight_restr_TComp_hom`, `whiskerLeft_restr_TComp_hom`, `hcomp_restr_TComp_hom`;
  `pr₁₃Of`, `pr₁₃Of_zero_add`, `pr₁₃Of_add_zero`, `eqToHom_TCompRestr`, `TCompOfEq`,
  `TCompOfEq_rfl`, `TCompOfEq_hom`; at `a = 0`, `T0Iso_eq_corrUnitIso`, `T0Iso_inv_TCompCounit`,
  `eqToHom_TCompRestr_zero_add`.
- The composition isomorphism of the band functors on the bounded derived category (#1175, #1227,
  part 2b). `TDA.Sheaf.BandCompositionLaws`: `TCompB : TB k a ⋙ TB k b ≅ TB k (a + b)` with
  `whiskerRight_TCompB_hom`, and the radius laws on `Dᵇ` `whiskerRight_restrB_TCompB_hom`,
  `whiskerLeft_restrB_TCompB_hom`, `hcomp_restrB_TCompB_hom`. Fixtures in the new module
  `TDA.Sheaf.BandCompositionLawsExamples`: `one_le_two_real`, `whiskerRight_restr_TComp_constOn`,
  `not_isZero_H0_stalk_TT_two_one`, `not_isZero_H0_stalk_TT_one_one`,
  `whiskerLeft_restr_TComp_constOn`, `hcomp_restr_TComp_constOn`, `TCompB_one_one`,
  `whiskerRight_restrB_TCompB_one`.
- Statement forms, instances and documentation from the client-test audit (#1306, #1207).
  Restated: `OrthantSheaf.eq_generateFrom : orthantTopology n = generateFrom …`, so
  `rw [eq_generateFrom]` rewrites the topology of `WithOrthant n`;
  `RealConstructible.finrank_stalk_extension_interval` takes an instance argument
  `[Decidable (x ∈ intervalSet p J)]`. New:
  `RealConstructible.finrank_stalk_extension_interval_of_mem` and
  `finrank_stalk_extension_interval_of_notMem`, the stalk dimensions `1` and `0` of an interval
  sheaf from a membership hypothesis; `RealStratification.stratum_odd_of_val`, the stratum of
  a vertex `v` with `v.val = 2 * i.val + 1`; the instances
  `RealConstructible.finiteDimensional_sections_extension` and
  `finiteDimensional_sections_barcodeSheaf`, with which `barcode_sections_extension_interval` and
  `barcode_sections_barcodeSheaf` are stated without a local instance; `isIso_baseChange_of_isIso`
  is an instance. The band modules state their results on `TDA.Sheaf.realLine`, the one
  declaration named `realLine` with `TDA.Sheaf` and `TDA.Sheaf.BandConvolution` open.
  `docs/api.md` and the module docstrings state the `open scoped TDA.Persistence` convention for
  diagrams on `Fin n → ℝ`, the universes of the space-translation, derived, band,
  interval-fibration and interval-section statements, and that `hasExt_sheaf_realLine` and
  `hasExt_diagram` are theorems installed with `attribute [local instance]`. Fixtures in the new
  module `TDA.Sheaf.ClientExamples`: `isOpen_of_isOpen_generateFrom_orthant`,
  `isOpen_generateFrom_orthant`, `inferInstance_eq_generateFrom`, `ephemeral_orthantBasis_iff_two`,
  `isZero_orthantQ_iff_two`, `isZero_orthantQ_iff_structureMap`, `q2`, `q2_strictMono`, `Jc`,
  `Jco`, `stratum_q2_three`, `intervalSet_q2_Jc`, `half_mem_intervalSet_q2_Jc`,
  `two_notMem_intervalSet_q2_Jc`, `finrank_stalk_Jc_half_of_mem`, `finrank_stalk_Jc_two_of_notMem`,
  `decidableMemJc`, `finrank_stalk_Jc_half`, `finrank_stalk_Jc_two`,
  `finrank_stalk_extension_interval_isTrue`,
  `finrank_stalk_extension_interval_classical`, `barcode_sections_extension_Jc`,
  `barcode_sections_barcodeSheaf_Jc_Jco`, `isConstructible_Jc`, `gradedBarcode_singleFunctor_Jc`,
  `ext_representable_extension_Jc`, `isIso_baseChange_id_realLine`, `realLine_eq`,
  `isGE_isLE_T_one`, `TCompOneOne`.
- Universe-polymorphic strict bases and space translations (#1306, #1207). `StrictBasis P X` takes
  `P : Type v` and `X : TopCat.{v}`, with values in `C : Type u` and `[Category.{v} C]`, in
  `TDA.Sheaf.StrictBasis` and `TDA.Sheaf.StrictBasisLocalization`; `SpaceTranslation X` takes
  `X : TopCat.{w}`. The ray and orthant statements are the case of universe `0`.
- The thickening formula for the degree-zero part of the band functors (#1184, part U1). In
  `TDA.Sheaf.StalkPullback`: `pullbackUnitRes`, the adjunction unit of `f⁻¹ ⊣ f_*` on sections
  over `B` followed by restriction to an open `W ≤ f⁻¹ B`, with `germ_pullbackUnitRes`,
  `pullbackUnitRes_naturality`, `pullbackUnitRes_naturality_assoc`, `pullbackUnitRes_map`,
  `pullbackUnitRes_map_assoc`; `injective_pullbackUnitRes` when `f` maps `W` onto `B`;
  `surjective_pullbackUnitRes`, `bijective_pullbackUnitRes` and `isIso_pullbackUnitRes` when
  moreover `f` sends opens inside `W` to opens and has preconnected fibres `W ∩ f⁻¹ {y}`. In
  `TDA.Sheaf.RightDerivedHomology`: `singlePlusFunctor`, `singleFunctorIsoCompQPlus`,
  `singlePlusFunctorCompIso`, `singleRightDerivedFunctorPlusComparison`,
  `singleRightDerivedFunctorPlusComparison_app`, the instance
  `isIso_singleRightDerivedFunctorPlusComparison` for an exact functor,
  `singleRightDerivedFunctorPlusIso`; `quasiIsoAt_zero_map_of_preservesFiniteLimits`,
  `isIso_homologyFunctor_map_rightDerivedFunctorPlusUnit_app`,
  `singleFunctorCompHomologyFunctorIsoPlus`, `toHomologyZeroRightDerivedSingle`,
  `toHomologyZeroRightDerivedSingle_app`, the instance `isIso_toHomologyZeroRightDerivedSingle`,
  and `homologyZeroRightDerivedSingleIso : H⁰(RF(X[0])) ≅ F X` for a left exact `F`, with
  `homologyZeroRightDerivedSingleIso_inv`. In the new module `TDA.Sheaf.BandThickening`:
  `BandConvolution.bandOpen`, `mem_bandOpen`, `bandOpen_zero`, `le_bandOpen`, `bandOpen_mono`,
  `bandOpen_mono_right`, `ordConnected_bandOpen`, `coe_bandOpen_Ioo`, `tube_le_bandOpen`,
  `exists_mem_tube`, `isOpenMap_p`, `isPreconnected_tube_fibre`, `thickening`,
  `thickeningSectionsIso : (thickening k ε F)(U) ≅ F(bandOpen ε U)` for order-connected `U`,
  `thickeningSectionsIso_inv`, `thickeningSectionsIso_inv_naturality`,
  `thickeningSectionsIso_inv_naturality_assoc`, `thickeningSectionsIso_hom_naturality`,
  `thickeningSectionsIso_hom_naturality_assoc`, `thickeningSectionsNatIso`,
  `thickeningSectionsNatIso_app`, `thickeningSectionsIso_inv_map`,
  `thickeningSectionsIso_inv_map_assoc`, `thickeningSectionsIso_hom_map`,
  `thickeningSectionsIso_hom_map_assoc`, `H0TIso : H⁰ ∘ T k ε ∘ (-)[0] ≅ thickening k ε`
  and `H0TIso_inv_app`, and `H0TSectionsIso : H⁰(T k ε (F[0]))(U) ≅ F(bandOpen ε U)`. Fixtures
  in the new module `TDA.Sheaf.BandThickeningExamples`:
  `ordConnected_ioo`, `bandOpen_one_ioo`, `bandOpen_zero_ioo`, `bandOpen_one_ioo_quarter`,
  `thickeningSectionsIoo`, `H0TSectionsIoo`, `ioo_quarter_le`, `thickeningSectionsIoo_map`,
  `thickeningSectionsIoo_naturality`.
- Sections of interval sheaves over convex opens of the real line (#1184, part U2). In the new
  module `TDA.Sheaf.RealIntervalSections`:
  `RealStratification.eq_or_arrow_of_mem_star_of_mem_stratum`;
  `RealConstructible.isIso_germ_star_extension_interval`, `injective_germ_extension_interval`,
  `surjective_germ_extension_interval`, `isIso_germ_extension_interval` (case (a): the germ
  `Φ(J)(U) ⟶ Φ(J)_x` is an isomorphism for order-connected `U` with `closure I ∩ U ⊆ I` and
  `x ∈ U ∩ I`), `isZero_sections_extension_interval_of_inter_eq_empty`,
  `isZero_sections_extension_interval_of_mem_closure`, `isZero_sections_extension_interval`
  (case (b)), `finrank_sections_extension_interval_eq_one`,
  `finrank_sections_extension_interval_eq_zero` and `isIso_map_extension_interval`. Fixtures in
  the new module `TDA.Sheaf.RealIntervalSectionsExamples`: `Joo`, `intervalSet_q2_Jco`,
  `intervalSet_q2_Joo`, `mem_ioo`, `finrank_pointSheaf_ioo_neg_one_one`,
  `finrank_pointSheaf_ioo_one_two`, `sheafJco`, `closure_Jco_inter_subset`,
  `finrank_Jco_ioo_neg_one_one`, `finrank_Jco_ioo_neg_one_two`, `isIso_Jco_restrict`, `sheafJoo`,
  `closure_Joo_inter_subset`, `finrank_Joo_ioo_quarter`, `zero_mem_closure_Joo`,
  `finrank_Joo_ioo_neg_one_half`, `not_isIso_Joo_restrict`, `finrank_thickening_pointSheaf_ioo`,
  `bandOpen_one_ioo_two_three`, `finrank_thickening_pointSheaf_ioo_two_three`,
  `finrank_thickening_Joo_ioo_quarter`, `bandOpen_eighth_ioo_quarter`,
  `finrank_thickening_eighth_Joo_ioo_quarter`, `finrank_thickening_wholeLineSheaf_ioo`.
- Unit laws of the composition isomorphism of the band functors (#1175, part 3a).
  `TDA.Sheaf.BaseChangeRestriction`: `transportCounit`, `transportCounit_app`,
  `whiskerRight_corrUnitIso_inv_transportCounit`, `corrUnitIso_inv_corrRestr`,
  `whiskerLeft_derivedUnit_transportCounit`, `corrUnitIso_corrRestr_transportCounit`.
  `TDA.Sheaf.BandAmplitude`: `whiskerRight_whiskerRight_restrictBounded`,
  `whiskerLeft_restrictBounded_whiskerLeft`. `TDA.Sheaf.BandCompositionLaws`:
  `eq_of_whiskerRight_boundedToPlus` is public. New module `TDA.Sheaf.BandCompositionUnit`:
  `pr₁₂_q_add_zero`, `TCompCounitNT`, `TCompCounitNT_app`, `TCompCounitNT_eq`,
  `whiskerRight_T0Iso_inv_TCompCounitNT`, `TComp_hom_TCompRestr`,
  `whiskerRight_T0Iso_inv_TComp_hom`, `TCompOfEq_zero_left_hom`, `whiskerLeft_T0Iso_inv_TComp_hom`,
  `TCompOfEq_zero_right_hom`, `restr_eqToHom`, `hcomp_aug_TComp_hom`,
  `compIsoB_TCompOfEq_zero_left_hom`, `compIsoB_TCompOfEq_zero_right_hom`. Fixtures in the new
  module `TDA.Sheaf.BandCompositionUnitExamples`: `TCompOfEq_zero_left_one`,
  `TCompOfEq_zero_right_one`, `not_isZero_H0_stalk_TT_zero_one`, `not_isZero_H0_stalk_TT_one_zero`,
  `hcomp_aug_TComp_constOn`, `compIsoB_TCompOfEq_zero_left_one`.

- On an R₁ space with paracompact opens, `surjective_toSheafComplex_app`
  and `surjective_restrict` give `isFlasque_sheafComplex`. The section comparison
  `sectionsMap` is sheafification in each degree (`sectionsMap_f`, `stalkIso_hom_germ`).
  Its kernel consists of locally zero cochains (`toSheafComplex_app_eq_zero_iff`),
  equivalently cochains annihilating the small chains of a cover (`smallCochainRestriction`,
  `smallCochainRestriction_eq_zero_iff`, `sectionsMap_eq_zero_iff_exists_cover`).
  Over a field, `acyclic_kernel_sectionsMap` and `quasiIso_sectionsMap` identify cohomology
  through `sectionsCohomologyIso` and `sectionsCohomologyIso_hom`.
  On a basis of contractible opens, `resolutionPlus` and `resolutionIso` identify the
  constant sheaf with the localized cochain resolution. Its termwise sections give
  `flasqueSectionsIso`, with map `flasqueSectionsIso_hom` and law `flasqueSectionsIso_restrict`.
  The isomorphisms `derivedSectionsCochainIso` and `derivedSectionsDualIso` give singular
  cohomology and the dual of homology, with restrictions `derivedSectionsCochainIso_restrict`
  and `derivedSectionsDualIso_restrict` and pairing `derivedSectionsDualIso_apply`.
  Finite realizations satisfy `Realization.metrizableSpace` and
  `paracompactSpace_subtype_of_pseudoMetrizable`. For a realization height,
  `derivedSectionsPushforwardIso` identifies derived sections of a derived direct image on
  an open with derived sections on its preimage. Over a field, `heightSectionsDualIso` and
  `heightIntervalDualIso` identify the degree-`n` cohomology of derived sections of the
  constant-coefficient derived direct image on an open or open interval with the dual of
  degree-`n` singular homology of its preimage, for `n : ℕ`. The restriction formulas are
  `heightSectionsDualIso_restrict` and `heightIntervalDualIso_restrict`.
  The postcomposition laws are
  `flasqueSectionsIso_restrict_assoc`, `derivedSectionsCochainIso_restrict_assoc`,
  `derivedSectionsDualIso_restrict_assoc`, `heightSectionsDualIso_restrict_assoc`, and
  `heightIntervalDualIso_restrict_assoc`.

- For two opens, `openMV_exact` gives the Mayer–Vietoris sequence of bounded below derived
  sections with the restriction pair `openMVPair`, the left-minus-right difference
  `openMVDifference`, and connecting map `openMVδ`. The boundary is natural in the sheaf
  and agrees with the connecting map of the short exact section sequence on a flasque model.

- For the derived direct image of the constant sheaf, `intervalSectionsDualIso_boundary`
  identifies the connecting map for two ordered windows with the unsigned transpose of
  the singular interval boundary. The restriction pair and difference transpose the sum
  and signed overlap maps. Swapping the windows negates the boundary, and restriction
  along square inclusions commutes with it. On the analytic circle with imaginary-part
  height, `circle_boundary_pairing_one` evaluates both sides of the equation to one over ℚ.

- For finite PL heights over a field, `finiteDimensional_realizationHeight_window` and
  `finite_intervalSingularHomology_realizationHeight` give finite-dimensional cohomology
  and homology on every open interval, including rays, the full line, and the empty set.
  `intervalDerivedSections` gives the restriction functor, and `intervalSectionDual` its
  covariant dual in each degree. The evaluation map `intervalHomologyEvaluation` is given by
  `intervalHomologyEvaluation_apply`. On reflexive homology it is the forward map of
  `intervalHomologySectionDualIso` by `intervalHomologySectionDualIso_hom`.
  The finite PL specialization is `heightIntervalHomologyIso`, with forward transformation
  `heightIntervalHomologyIso_hom` and scalar formula `heightIntervalHomologyIso_apply`.
  On a pair of windows `intervalHomologyPiecesEvaluation`
  is invertible for finite homology by `isIso_intervalHomologyPiecesEvaluation`.
  The squares `intervalHomologyEvaluation_boundary`, `intervalHomologyEvaluation_sum` and
  `intervalHomologyEvaluation_inter` transpose the three Mayer–Vietoris arrows, with positive
  boundary sign. For the derived direct image of the constant field sheaf along a finite
  simplicial realization height, `heightIntervalDualIso_boundary_apply` evaluates the
  sheaf boundary by pairing with the singular interval boundary with positive sign.
  In the interval sections sequence for a bounded-below real sheaf complex over a field,
  `intervalSectionsMVδ_swap` negates the connecting map in each integer degree when the
  left and right intervals of the ordered square are swapped.
  Each E2 witness transposes the restriction `intervalSectionsPerturbation` by
  `intervalHomologyEvaluation_perturbation`. The postcomposition forms are
  `intervalHomologyEvaluation_boundary_assoc`, `intervalHomologyEvaluation_sum_assoc`,
  `intervalHomologyEvaluation_inter_assoc` and `intervalHomologyEvaluation_perturbation_assoc`.

- **Graded Mayer–Vietoris distance.** `IntervalMVInterleaving` uses one radius across all
  homological degrees and commutes with the signed connecting maps for every ordered
  interval cover. `intervalMVDistance` is symmetric, satisfies the triangle inequality,
  bounds each degree's interval homology distance (`interleavingDistance_le_intervalMVDistance`),
  equals `⊤` exactly when every nonnegative real radius has an empty witness type
  (`intervalMVDistance_eq_top_iff`), and is bounded for heights on the same space by the supremum
  of pointwise extended distances (`intervalMVDistance_le_edist`). Over a nontrivial ring,
  translation on a nonempty compact space has distance equal to the absolute displacement,
  and a point and a circle at the same constant height have infinite
  graded distance. Their degree-zero systems are naturally isomorphic over any ring.

- `rayStrictBasis` identifies the ray functors, projections, limit description and unit with the
  `StrictBasis` constructions. `rayTranslation : SpaceTranslation raySpace` supplies the ray
  shift, transition and addition isomorphism; the ray interleaving operations use its general
  construction. The ray adjunction and localization statements are instances of
  `StrictBasisLocalization`, with the existing ray names and types preserved.

- **Open extension by zero.** `extensionByZero` takes sections of the direct image that
  vanish near each point outside an open embedding. Its stalks agree with the original
  stalks on the image and vanish outside it.

- **Constant sheaves on intervals.** `locallyClosedConstant` extends the constant sheaf
  to the closure of a locally closed subset by zero and pushes it forward.
  `extensionIntervalIsoLocallyClosedConstant` identifies this sheaf on an interval set
  with the corresponding strata interval diagram sheaf.

- For nested interval sets of a common strictly monotone breakpoint sequence over a field,
  `extensionIntervalIsoLocallyClosedConstant_restrict` intertwines restriction to the smaller
  interval when relatively closed, and `extensionIntervalIsoLocallyClosedConstant_extend`
  intertwines extension by zero from the smaller interval when relatively open, with the
  corresponding maps of strata interval diagrams.

- `TDA.Sheaf.ProperSupport` constructs `pushforwardWithProperSupport` for
  continuous maps and sheaves of modules over a ring. The closed relative locus
  `sectionGermSupport` (`isClosed_sectionGermSupport`) restricts by preimage
  (`sectionGermSupport_res`). The submodule `properSupportSections` has
  membership and restriction lemmas `mem_properSupportSections_iff` and
  `res_mem_properSupportSections`, and the functor has section comparison
  `pushforwardWithProperSupportSectionsIso`, additivity
  `pushforwardWithProperSupport_additive` and left exactness
  `pushforwardWithProperSupport_preservesFiniteLimits`.
  `pushforwardWithProperSupportInclusion` is the ordinary direct-image
  comparison. Proper maps give `mem_properSupportSections_of_isProperMap`
  and `pushforwardWithProperSupportIsoPushforward`, with its map given by
  `pushforwardWithProperSupportIsoPushforward_hom`. Open embeddings give
  `mem_properSupportSections_iff_mem_extensionByZeroSections` and
  `pushforwardWithProperSupportIsoExtensionByZero`, compatible with the
  inclusion by `pushforwardWithProperSupportIsoExtensionByZero_inclusion`.

- `TDA.Sheaf.DerivedProperSupport` defines `pushforwardWithProperSupportPlus`
  on `D⁺` and its natural map `pushforwardWithProperSupportPlusToPushforward`
  to derived ordinary direct image. For a proper map,
  `pushforwardWithProperSupportPlusIsoPushforward` identifies the two.
  `pushforwardWithProperSupportCompClosedEmbeddingIso` gives composition
  with closed direct image, and
  `pushforwardWithProperSupportPlusCompClosedEmbeddingIso` gives the derived
  composition. Their compatibility with the ordinary direct-image inclusion
  is given by `pushforwardWithProperSupportCompClosedEmbeddingIso_inclusion`
  and `pushforwardWithProperSupportPlusCompClosedEmbeddingIso_inclusion`.
  If the composite map is proper,
  `isIso_pushforwardWithProperSupportPlusToPushforward_app_pushforwardPlus`
  gives invertibility on derived direct images along the embedding.
  The unit criterion `isIso_derivedUnit_of_closedSupport` and
  `isIso_pushforwardWithProperSupportPlusToPushforward_of_closedSupport`
  give the comparison for cohomology supported in that common closed image.
  `mem_sectionGermSupport_pushforward_iff` gives the relative germ support
  formula at image points of an embedding.

- `BandConvolution.convolutionBounded` restricts real-line closed-interval
  convolution to bounded complexes over a field. Inputs in degrees
  `[m,n]` give outputs in degrees `[m,n+1]`. The comparison with the
  bounded band correspondence respects the kernel radius maps and the
  zero-radius unit.

- `BandConvolution.convolutionCompPlus` gives the real-line convolution
  product for nonnegative radii by proper base change on the closed
  addition-coordinate chain and the derived unit of its interval-fibre
  sum map. `bandIsoConvolutionPlus_comp` identifies this product
  with `TComp` through the band-to-convolution comparison.

- `BandConvolution.convolutionCompBounded` restricts the real-line convolution product
  to the bounded derived category. `bandIsoConvolutionBounded_comp` identifies it with
  the bounded band product.

- `BandConvolution.convolutionWitnessEquiv` and `convolutionWitnessBoundedEquiv` identify
  the witnesses for closed-interval convolution with the corresponding band witnesses
  at each nonnegative radius. `convolutionDistance_eq` and `convolutionDistanceBounded_eq`
  identify the extended distances for bounded-below and bounded complexes.

- `NormedBand.band`, `bandChain` and `lens` are the closed band, the chains of two bands and
  the lens `closedBall x a ∩ closedBall z b` in a normed group. `lens_nonempty_iff` shows that,
  in a real normed space with `0 ≤ a` and `0 ≤ b`, the lens is nonempty exactly when
  `dist x z ≤ a + b`, with `lensPoint_mem_lens` giving the point `x + (a / (a + b)) • (z - x)`.
  In a proper space lenses are compact and `isProperMap_forgetFirst` and
  `isProperMap_forgetMiddle` show that the two projections of the chains are proper.

- `isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank` bounds derived sections on a compact
  convex subset `K` of a finite-dimensional real normed space `E`: a complex in degrees `≤ n`
  has `RΓ(K; -)` in degrees `≤ n + finrank ℝ E`, for sheaves of modules over any ring.
  `isGE_isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank` also preserves `IsGE m`
  when given that lower bound, and
  `isLE_pushforwardPlus_toPt_of_isCompact_convex` is the coordinate form with `Nat.card V`.
  `IntervalFibration.isLE_pushforwardPlus_obj` gives the bound `n + 1` along an interval
  fibration, `isLE_pushforwardPlus_obj_of_isClosedEmbedding` the bound `n` along a closed
  embedding, and `isLE_pushforwardPlus_comp_obj` passes a bound to a composite. `plus_isLE_iff`
  characterises `IsLE n` on `D⁺` by vanishing homology above `n`.

- `NormedBand.T k E a = R(q E a)_* (p E a)⁻¹` is the band functor of a normed group `E` on
  bounded-below complexes of sheaves of `k`-modules. `NormedBand.isLE_T_obj` shows that, on a
  finite-dimensional real normed space, it sends degrees `≤ n` to degrees `≤ n + finrank ℝ E`
  for every radius and every ring `k`; `isGE_T_obj` and `isGE_isLE_T_obj` give the lower bound
  and the amplitude `[0, finrank ℝ E]`. `isProperMap_p` and `isProperMap_q` are properness of
  the band projections in a proper space. `isLE_pushforwardPlus_obj_of_compactFibres` gives
  an upper degree bound for a closed map `f : X ⟶ Y` with a common map `r : X ⟶ A` to a
  regular space. Each fibre must be the range of a map `i : K ⟶ X` from a compact Hausdorff
  space with `i ≫ r` inducing. Suppose derived sections on each such `K` send `IsLE n` to
  `IsLE (n + d)` for every bounded-below complex and every integer `n`, with the same
  integer `d` for every fibre. Then `Rf_*` satisfies that bound.

- `NormedBand.isIso_derivedUnit_pr₁₃` shows that, on a finite-dimensional real normed space and
  for `0 ≤ a`, `0 ≤ b`, the derived unit of the projection `pr₁₃ E a b` of band chains onto the
  band of radius `a + b` is an isomorphism, the boundary distance and `a = b = 0` included.
  `isIso_derivedUnit_toPt_of_isCompact_convex` gives the invertible unit of a nonempty compact
  convex set in a finite-dimensional real normed space. For a closed map `f : X ⟶ Y`,
  `isIso_derivedUnit_of_compactFibres` requires a common map `r : X ⟶ A` to a regular space and
  for each fibre a map `i : K ⟶ X` from a compact Hausdorff space with that fibre as its range
  and `i ≫ r` inducing. Invertible derived units of the maps `K ⟶ pt` give an invertible derived
  unit of `f`. `NormedBand.Z`, `pr₁₂`, `pr₂₃`, `pr₁₃` and `lensEmb` are the chain space, its
  projections and the lens fibres.

- `NormedBand.TComp k E ha hb : T k E a ⋙ T k E b ≅ T k E (a + b)` is the composition
  isomorphism of the band functors on a finite-dimensional real normed space, for `0 ≤ a` and
  `0 ≤ b`. `isIso_baseChange_pr₁₂_q` is base change on the central square of the chains, valid
  in a proper space for all radii, `TCompRestr` the restriction along `pr₁₃` with
  `isIso_TCompRestr`, and `TComp_hom_app_TCompRestr` describes the components.

- For normed-space bands, `NormedBand.restr` restricts along a radius inequality and
  `T0Iso` identifies the zero-radius functor with the identity. The augmentation is `aug`.
  A `Witness` consists of two arrows whose composites through `TComp` are the augmentations
  at twice the radius. `transportCounit_TComp` computes the adjoint of composition after
  pullback along any map into the chain space.

- `NormedBand.directImageWitness` gives ordinary derived direct-image stability for maps
  to a finite-dimensional real normed space with pointwise displacement bounded by
  a nonnegative radius `a`.
  For any source space, ring, and bounded-below derived sheaf, both composites of the graph
  comparisons are the augmentations at radius `a + a`. The composition and self-comparison
  identities are `directImageComparison_comp` and `directImageComparison_self`.

- Composition of inverse images carries the associativity equation of the underlying maps
  as an explicit identification of the target. This identification gives the composition
  laws for correspondence restrictions and transported counits.

- On a plane birth, inverse corner evaluation at radius zero followed by the band diagonal
  is the inclusion of the shifted orthant. The correction is the identity, so both arrows
  of the box generator pair satisfy the witness equations at the sup-norm bound
  (`boxGeneratorPair_witness_equations`), with both composites equal to their augmentations
  at twice the nonnegative radius.

- For a plane birth over a field, `closedSupport_openBirth` identifies the closure of the
  nonzero stalk locus with the closed upper orthant of its birth point, and
  `exists_nonzero_boxHom_iff` characterizes existence of a nonzero derived map from the
  box-band image of the birth at `a` to the birth at `b` by `bᵢ ≤ aᵢ + r` in each coordinate
  at radius `r ≥ 0`.

- On `Fin n → ℝ`, `isProperMap_addOn_Ici` gives properness of addition on the translated upper
  orthant `Ici a` times `Ici 0`, and `not_isProperMap_addOn_Iic` gives failure of properness on
  `Ici a` times `Iic 0` when `0 < n`.

- `NormedBand.surjective_forgetMiddle` shows that in a real normed space any pair at distance
  at most `a + b` admits a middle point giving successive distances at most `a` and `b`
  for `a, b ≥ 0`.

- For a finite-dimensional real normed space and a coefficient ring,
  `NormedBand.TComp_inv_app_aug` states that the augmentations at radii `a` and `b` compose
  through the inverse of `TComp` to the augmentation at radius `a + b`.

- Over a field, `bandSourceShiftIso_aug` carries the orthant source transition to the band
  augmentation under the Euclidean inverse-image identification; `bandSourceShiftIso_zero`
  specializes it at radius zero to the diagonal unit isomorphism.

- On Euclidean inverse images with proper positive-orthant closed support,
  `witness_iff_localized` compares the band witnesses with coordinate interleavings of
  the localized modules at each finite radius; `coordinate_iff_witness_of_unitIso` compares
  the raw representatives when both localization units are invertible. The extended infimum
  equals the raw coordinate distance (`iInf_witness_eq_coordinateInterleavingDistance`).

- For outer graded interval maps, `map_T_injective_of_normalized_match` states
  that for `ε, s ≥ 0`, `(T k s).map` is injective on maps
  `(T k (ε + ε)).obj X ⟶ Z` when normalized endpoint types and effective degrees
  match and `2 * s` exceeds both normalization thresholds. The endpoint tests
  `IntervalEndpoints.extOneAllowed_icc_ioo_iff` and
  `IntervalEndpoints.extOneAllowed_icc_icc_iff` characterize the adjacent-degree
  cases. For two graded intervals on a common strictly increasing breakpoint sequence over
  a field with source degree one above target,
  `finrank_gradedInterval_hom_adjacent_add_card` equates the derived Hom dimension plus
  the common-vertex count with the Ext-arrow count plus the ordinary interval-sheaf Hom
  dimension. The degree-zero test is `homology_T_map_single_eq_zero_iff_thickening`, and
  nonvanishing results are
  `map_T_ne_zero_of_stable_hom` and `map_forward_ne_zero`.

Lean: `leanprover/lean4:v4.35.0`, as in v0.5.0. All v0.5.0 modules and theorem pins
retain their names. See the release notes for migration and review details.

## v0.5.0

Published 2026-11-25. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.5.0)
· [Versioned API guide](https://github.com/uda-lab/tda-lib/blob/v0.5.0/docs/api.md).

- Add rationally graded simplicial input and its generated F₂ grid
  representation (`TDA.Persistence.F2GridHomologyInput`): decidable validation,
  sublevel slices in the reduction input format, and a generated `F2GridRep`
  proved valid for every valid input. See
  [rank erosion](docs/math/rank-erosion.md#executable-representations-over-the-two-element-field).
- Prove that the generated F₂ grid representation computes the homology
  (`TDA.Persistence.F2GridHomologyIso`): its Kan extension is canonically
  isomorphic to the actual homology, so generated dimensions, executable ranks
  and rank erosion between two generated representations are those of the actual
  modules. The private Kan-comparison helpers of `FiniteSimplicialPresentation`
  are now public as `CoordinateGrid.kanComparison`, `kanComparison_fac`,
  `kanInclusion_kanComparison`, `kanComparisonIso` and `kanComparisonIso_hom`,
  and `RankErosion` gains `rankErosion_iff_of_iso` and
  `rankErosionDistance_eq_of_iso`. See
  [rank erosion](docs/math/rank-erosion.md#executable-representations-over-the-two-element-field).
- Add the end-to-end erosion test of two rationally graded complexes
  (`TDA.Persistence.F2GridHomologyErosion`): `RatGradedInput.runErosion` reports
  an invalid first or second input or a negative radius separately, and its pass
  and failure are certified for the actual homology modules, including the
  failure's direction, grade pair and exact ranks. Worked example: a triangle
  against its translate by `(1/2, 0)` fails at radius 0 and passes at radius
  1/2, proved rather than evaluated. See
  [testing two rationally graded complexes](docs/math/rank-erosion.md#testing-two-rationally-graded-complexes).
- Add the semantic layer of acyclic matchings for discrete Morse reduction
  (`TDA.Persistence.Morse.AcyclicMatching`): matchings and the modified Hasse
  diagram on all faces, acyclicity proved equivalent to the Mischaikow–Nanda
  Def. 2.2 form, topological ranks for finitely many faces, and filtered acyclic
  matchings for sublevels proved equivalent to acyclic matchings with equal
  grades. See
  [acyclic matchings](docs/math/discrete-morse-matchings.md).
- Check supplied acyclic matchings on finite inputs
  (`TDA.Persistence.Morse.FiniteInputMatching`): `MatchingInput.check` accepts
  exactly an equal-grade list-level matching with a topological rank. For a valid input,
  some rank is accepted exactly for a duplicate-free filtered acyclic matching.
  `CertifiedMatching` reports the critical faces with their dimension and original grade. See
  [checking a supplied matching](docs/math/discrete-morse-matchings.md#checking-a-supplied-matching).
- Generate certified same-grade matchings on finite inputs greedily
  (`TDA.Persistence.Morse.FiniteInputMatchingGeneration`): `MatchingInput.generate`
  is a total `CertifiedMatching` built by one pass over the same-grade cover pairs
  in lexicographic order, so the checker accepts its output and, for a valid
  input, it is a filtered acyclic matching; reduction fixtures cover a tree, a
  filtration barrier, the hollow and the filled triangle and a multi-grade square. No
  maximality or optimality is claimed. See
  [generating a matching greedily](docs/math/discrete-morse-matchings.md#generating-a-matching-greedily).
- Cancel one equal-grade unit pair of a filtered based complex
  (`TDA.Persistence.Morse.UnitCancellation`): an executable reduced differential,
  projection, inclusion and homotopy over any commutative ring, with `d'² = 0`,
  both chain-map equations and `1 - i p = D H + H D` for a unit pair
  (`a ≠ b`, `D a b = 1`) of a square-zero `D`, `p i = 1` from `a ≠ b` alone, and all
  four maps grade-nonincreasing for equal grades. See
  [unit cancellation](docs/math/discrete-morse-cancellation.md).
- Bundle filtered contractions of based complexes
  (`TDA.Persistence.Morse.FilteredContraction`): computable projection, inclusion and homotopy
  matrices with chain-map, homotopy, side-condition, degree and grade fields, composition
  (`trans`), transport of the small complex along a carrier equivalence (`reindex`),
  restatement along equalities (`copy`) and the unit-pair instance (`ofUnitPair`);
  `D' * D' = 0` follows from `D * D = 0`, and the based and filtered differential properties
  transfer to the small complex. Fixtures compose two cancellations on the filled triangle by
  `decide +kernel`. See
  [filtered contractions](docs/math/discrete-morse-cancellation.md#filtered-contractions-and-their-composition).
- Form grade-sublevel homology of filtered based complexes as persistence modules over `ℤ`
  (`TDA.Persistence.Morse.FilteredHomology`): degree-`p` sublevel cycles modulo their
  intersection with the degree-`p` sublevel boundaries at grade `t`.
  For a filtered differential all sublevel boundaries lie in the cycles. A filtered contraction
  induces `sublevelHomologyIso` and equality of `Module.finrank`, even when the original matrix
  does not square to zero. Fixtures over `ZMod 2` transport the dimensions from the critical
  complex of a regraded filled triangle to the triangle. See
  [sublevel homology](docs/math/discrete-morse-cancellation.md#sublevel-homology-and-the-induced-isomorphism).
- Iterate unit cancellation along a supplied pivot schedule
  (`TDA.Persistence.Morse.IteratedCancellation`): `IsPivotSchedule` asks for distinct
  endpoints, unit equal-grade pairs and that no lower generator is a face of a later upper
  generator, and is preserved by cancelling the head pair; `criticalDifferential` is an
  executable reduced differential on the critical generators, and `FilteredContraction.ofSchedule`
  is the composed filtered contraction onto it. Fixtures evaluate the multi-grade square and
  the regraded filled triangle by `decide +kernel`. See
  [iterated cancellation](docs/math/discrete-morse-cancellation.md#iterated-cancellation-along-a-pivot-schedule).
- Derive the pivot schedule of a certified matching on a valid input
  (`TDA.Persistence.Morse.MatchingSchedule`): over `ZMod 2` the finite-input boundary is the
  cover incidence, `CertifiedMatching.schedule` sorts the certified pairs stably by the rank of
  the lower face, and `isPivotSchedule_schedule` proves that it is a pivot schedule for the
  boundary. `CertifiedMatching.morseDifferential` is the executable Morse differential on the
  critical positions, `CertifiedMatching.morseContraction` the filtered contraction of the
  boundary complex onto it, and `CertifiedMatching.morseHomologyIso` the induced isomorphism of
  grade-sublevel homology persistence modules. Fixtures evaluate three certificates on the
  multi-grade square, including a tie in the rank, by `decide +kernel`. See
  [the pivot schedule of a certified matching](docs/math/discrete-morse-cancellation.md#the-pivot-schedule-of-a-certified-matching).
- Bridge the Morse complex of a certified matching to simplicial persistence
  (`TDA.Persistence.Morse.SimplicialBridge`): for a valid finite input,
  `SimplicialBridge.boundaryHomologyIso` is a natural isomorphism from the grade-sublevel
  homology persistence module of its boundary complex to its simplicial sublevel persistence
  module `sublevelModule (ZMod 2) (gradeFilter xs h) p`, and for a certified matching
  `CertifiedMatching.morseSublevelModuleIso` is the natural isomorphism from that simplicial
  module to the persistence module of the Morse complex, with equal dimensions and
  structure-map ranks. Fixtures on the multi-grade square prove the sublevel homology
  dimensions of its Morse complex and of its simplicial sublevels, and that its degree-1
  diagram `dgm` is `{(1, 2)}`. The bridge does not construct an interval decomposition of these
  integer-indexed persistence modules. See
  [the simplicial bridge and the Morse persistence theorem](docs/math/discrete-morse-cancellation.md#the-simplicial-bridge-and-the-morse-persistence-theorem).
- Order the generators of a filtered based complex for the column reducer
  (`TDA.Persistence.Morse.ReducerOrder`): the key (grade, degree, generator) is injective and
  increases along every nonzero entry of a filtered differential, `sortedGenerators` sorts the
  carrier by it with a computable insertion sort, `reducerEquiv` is the resulting enumeration
  by `Fin`, and over a field `reducerMatrix` is strictly upper triangular and lowers the
  transported degree, so `matrixReductionTrace_normalForm_input` applies to it
  (`reducerMatrix_normalForm_input`). Fixtures R1 (the tie-order cancellation F4), R2 (a path
  with a certified matching whose inherited order fails strict triangularity) and R3 (the
  multi-grade square with the certificates `sqCert` and `genCert`) evaluate the reducer
  orders by `decide +kernel`. See
  [the reducer order of a filtered based complex](docs/math/discrete-morse-cancellation.md#the-reducer-order-of-a-filtered-based-complex).
- Read the column reducer's output as a graded diagram and prove its rank semantics
  (`TDA.Persistence.Morse.ReducerDiagram`): over a field, for a square matrix on `Fin m` with
  degrees and integer grades, the builders `pivotPairs`, `essentialIndices`, `occurrences` and
  `diagram` are computable, and on a boundary matrix `occurrences` and `diagram` agree by `rfl`
  with `FiniteInput.occurrences` and `FiniteInput.outputDiagram`. `rankOfStructureMap_eq_countP`
  states that, for a square-zero, strictly upper triangular, degree-lowering matrix with
  monotone grades, the ranks of the grade-sublevel homology persistence module are the slice
  counts of `diagram`. For a filtered
  differential, `reducerDiagram` is the output on `reducerMatrix`, and
  `eq_reducerDiagram_of_rankCounts` states that it is the positive diagram whose slice counts
  are the ranks of the original complex. The uniqueness `Diagram.eq_of_sliceCounts_eq` holds
  over any linear order (`TDA.Persistence.DiagramRankUniqueness`) and now also proves
  `RealBarcode.multiset_eq_of_rankCounts_eq`. Fixtures P1–P3 (a hollow triangle and the
  reducer matrices of the path R2 and the square R3) evaluate the output by `decide +kernel`. See
  [the graded reducer output and its rank semantics](docs/math/discrete-morse-cancellation.md#the-graded-reducer-output-and-its-rank-semantics).
- Run the reducer on the Morse complex of a certified matching
  (`TDA.Persistence.Morse.MorseDiagram`): `morseOccurrences` and `morseDiagram` are the
  computable reducer output on `morseDifferential`. On a valid input, over `ZMod 2`,
  `morseDiagram_eq_dgm` states that the diagram is the sublevel diagram `dgm` of the input,
  `morseDiagram_eq_outputDiagram` that it is the diagram of the ordinary run on the boundary
  matrix, and `morseDiagram_eq_morseDiagram` that two certificates give the same diagrams;
  `morseOccurrences_perm` and `morseOccurrences_perm_of_run_eq_some` state that the occurrence
  list is a permutation of the output of `FiniteInput.run`. For a filtered differential over a
  field, `reducerDiagram_eq_of_linearOrder` and `reducerOccurrences_perm_of_linearOrder` state
  that the reducer output does not depend on the tie order of the reducer order, the occurrence
  list up to permutation. Fixtures Q1–Q6 run the square with `sqCert` and `genCert` (degree-1
  diagram `{(1, 2)}`, degree-0 diagram `{(0, ⊤)}`, occurrences equal to `FiniteInput.run square`),
  the path, the tie-order complex F4 and a reversed tie order by `decide +kernel`. No interval
  decomposition over `ℤ` and no runtime claim. See
  [the reducer run on the Morse complex of a certificate](docs/math/discrete-morse-cancellation.md#the-reducer-run-on-the-morse-complex-of-a-certificate).
- Add elementary collapses of simplicial complexes (`TDA.Simplicial.Collapse`: `IsFreePair`,
  `deletion`, `ElementaryCollapsesTo`, `CollapsesTo`) and verify a Čech-to-α collapse on the
  exact obtuse triangle (`TDA.Filtration.AlphaCollapseExamples`): for `4 ≤ t < 5` the long edge
  is a free face of the triangle in the squared-grade Čech stage and its deletion is the α
  stage; at every other grade the stages are equal, and no fixed set of faces gives every α
  stage from the Čech stage at the same grade. See
  [elementary collapses and the obtuse triangle](docs/math/discrete-morse-matchings.md#elementary-collapses-and-the-obtuse-triangle).
- Prove that collapses induce homology isomorphisms (`TDA.Simplicial.CollapseHomology`):
  deleting a free face is a chain homotopy equivalence whose forward map is the inclusion, so the
  inclusion of the end of a finite collapse sequence is an isomorphism of ordinary homology in
  every degree over every ring. Levelwise collapses between two filtrations make the inclusion
  morphism of their homology persistence modules a natural isomorphism
  (`TDA.Persistence.CollapsePersistence`). On the obtuse triangle this gives the α-to-Čech
  persistence isomorphism in every degree (`TDA.Persistence.CollapsePersistenceExamples`). See
  [homology of collapses](docs/math/discrete-morse-matchings.md#homology-of-collapses).
- Add a checker for supplied collapse sequences on finite face tables
  (`TDA.Simplicial.CollapseCertificate`): a certificate is a list of pairs `(σ, τ)`,
  `checkSteps` accepts it exactly when each pair is free in the current table and the final table
  is the supplied target. For complexes `K` and `L` with face tables `F` and `T`,
  `CollapsesTo K L ↔ ∃ steps, checkSteps F steps T = true`
  (`collapsesTo_iff_exists_checkSteps`). Accepted and rejected certificates are
  evaluated by `decide +kernel` (`TDA.Simplicial.CollapseCertificateExamples`), and the actual
  Čech stage of the obtuse triangle at grade 4 collapses to its α stage through the checker
  (`TDA.Filtration.AlphaCollapseCertificateExamples`). The checker requires a supplied
  certificate. See
  [checking supplied collapse sequences](docs/math/discrete-morse-matchings.md#checking-supplied-collapse-sequences).
- Check supplied collapse certificates across the critical grades of a filtered pair
  (`TDA.Filtration.CollapseCertificateFamily`): for real-indexed filtrations with rational grade
  tables, `checkCertificates` checks one supplied sequence at every grade of either table, with
  exact endpoints, and acceptance gives a collapse at every real grade, including below the first
  grade and on the unbounded tail; conversely levelwise collapses have an accepted family.
  Acceptance makes the inclusion morphism of homology persistence modules a natural isomorphism
  in every degree over every ring (`TDA.Persistence.CollapseCertificatePersistence`). On the
  obtuse triangle the family removing the long edge at grade 4 is accepted, keeping the removal
  at grade 5 is rejected, and the resulting isomorphism is the α-to-Čech one
  (`TDA.Filtration.AlphaCollapseFamilyExamples`,
  `TDA.Persistence.CollapseCertificatePersistenceExamples`). See
  [certificates across critical grades](docs/math/discrete-morse-matchings.md#certificates-across-critical-grades).
- Define the closed squared-grade α filtration for embedded sites
  (`Alpha.complexFiltration`, #1077). In finite-dimensional real inner-product spaces
  `Alpha.isLeast_grade` gives the attained entrance grade and `Alpha.sublevel_eq_complex`
  identifies the closed stages. See [closed α stages](docs/math/alpha-filtration-and-signed-coverage.md#closed-cells-and-squared-entrance-grades).
- Compute the exact rational squared grades of feasible nonempty labelled faces for finite
  distinct rational planar sites (`RationalAlpha.gradedFaces`, #1082). The cast grade and
  sublevel theorems identify the reference with closed α at every real squared grade.
  See [exact rational grades](docs/math/alpha-filtration-and-signed-coverage.md#exact-grades-on-rational-planar-sites).
- Prove the same-label comparison `alphaH0Iso` in ordinary degree zero over a field for
  finite linearly ordered labels in a real normed vector space (#1091). Its α and squared
  Čech stages are empty below zero. See [degree zero](docs/math/alpha-filtration-and-signed-coverage.md#degree-zero-comparison-with-čech).
- Verify the exact rational planar `orient` and `incircle` predicates (#1102).
  `orient_zero_iff_collinear` characterizes zero orientation, and
  `incircle_circumsphere_signs` identifies the orientation-adjusted signs for a
  noncollinear triple. See [signed planar geometry](docs/math/alpha-filtration-and-signed-coverage.md#signed-coverage-of-a-certified-planar-hull).
- For injective rational sites contained in a certified strict hull with an injective
  cycle, `rational_cover_from_signed_boundary` takes a finite CCW triangle family
  with the same signed edge chain as the hull (#1110). It gives closed hull coverage
  and the exact off-edge multiplicity. See [signed coverage](docs/math/alpha-filtration-and-signed-coverage.md#signed-coverage-of-a-certified-planar-hull).
- Produce the hull certificate from rational orientations and cover a hull whose sides are
  subdivided (#1157, #1162, #1164). `hull_polygonCertificate_hullOnly` gives the
  `PolygonCertificate` of a hull cycle from noncollinearity of triples of distinct hull
  positions and the real interior, frontier and left-support hypotheses. For a finite label
  type, `cornerHullCheck` decides `StrictCornerCycle` (every nonincident corner strictly left
  of each directed side) and `HullSitesLeft` (every site weakly left of each side);
  `cornerHullCheck_true_iff` identifies acceptance with a strict corner cycle whose hull
  contains every site, and `cornerHullCheck_sound` gives the certificate
  (`rational_corner_certificate`) and the equality of the corner hull with the convex hull of
  all sites (`siteHull_eq_all_sites`). The weak test accepts a site on a hull side that is not
  a corner (`HullCertificateExamples.midpoint_accepted`).
  `rational_cover_from_subdivided_signed_boundary`
  (`TDA.Filtration.RationalAlpha.SubdividedBoundaryCoverage`) takes the certificate of the
  coarse cycle, cuts on each side satisfying `OrderedEdgeCuts`, CCW triangles with vertices in
  the hull, and equality of the triangle chain with the chain of the subdivided boundary; it
  gives closed hull coverage and the off-edge multiplicity. See
  [signed coverage](docs/math/alpha-filtration-and-signed-coverage.md#signed-coverage-of-a-certified-planar-hull).
- Describe the incidences of a signed-boundary triangle family
  (`TDA.Filtration.RationalAlpha.TriangleIncidence`, `DirectedEdgeIncidence` and
  `TriangulationAssembly`; #1117, #1120, #1123). For injective rational sites, an injective
  certified hull cycle and CCW triangles with the hull's signed edge chain,
  `rational_edge_counts` gives each hull side one forward and no reverse triangle occurrence,
  and each other occurring pair one occurrence in each direction, in two different triangles.
  With every site in the hull and no three distinct sites collinear,
  `triangle_inter_eq_shared_labels_of_signed_boundary` identifies the intersection of two
  distinct closed triangles with the convex hull of their shared sites, and `certifiedComplex`
  assembles the nonempty subfaces `labelComplex` of the triangles into a mathlib
  `Geometry.SimplicialComplex` whose space is the hull (`certified_space_eq_siteHull`). See
  [signed coverage](docs/math/alpha-filtration-and-signed-coverage.md#signed-coverage-of-a-certified-planar-hull).
- Compute the exact α grades of supplied triangles and edges (`IncircleGrade`, `EdgeGrade` and
  `SuppliedEdgeGrade` under `TDA.Filtration.RationalAlpha`; #1125, #1127, #1129). For an
  embedding of rational planar sites and a CCW triangle, `checkIncircle` decides `incircle ≤ 0`
  at every site of a finite label type; `triangle_mem_actual_stage_iff` states that the
  triangle is in the closed α stage at `t` exactly when these inequalities hold and its
  squared circumradius is at most `t`, and `triangle_actual_grade` that the grade of a
  triangle of the α carrier is its squared circumradius. For two distinct sites,
  `edge_actual_grade_projection` gives the grade of a carrier edge as `D / 4 + D * z ^ 2`,
  with `D` the squared length and `z` a feasible parameter on the perpendicular bisector
  closest to the midpoint, and `edge_stage_of_parameter_min` the closed stage threshold.
  For an injective certified hull cycle and CCW triangles with the hull's signed edge chain
  and passing tests, `supplied_hull_dual` gives a `HullDual` for each hull side when every
  site is in the hull (its common cells are the closed outward ray from the circumcenter of
  the incident triangle) and `supplied_interior_dual` an `InteriorDual` for every other
  supplied edge (the segment between the two incident circumcenters), each with its exact
  stage threshold.
  `NoFourIncircleZeros` asks that the incircle determinant of every four distinct sites is
  nonzero, and `GeometricNoFourCocircular` that no point of the plane is equidistant from four
  distinct sites. See
  [signed coverage](docs/math/alpha-filtration-and-signed-coverage.md#signed-coverage-of-a-certified-planar-hull).
- Identify the α carrier, grades and stages of a certified supplied triangulation
  (`SuppliedCarrier`, `SuppliedGradeEnumeration` and `SuppliedStages` under
  `TDA.Filtration.RationalAlpha`; #1141, #1144, #1146). For sites `p : Fin n ↪ ℚ × ℚ`, the
  hypotheses are an injective hull cycle with a `PolygonCertificate`, every site in the hull,
  CCW triangles whose signed edge chain equals that of the hull cycle, a passing
  `checkIncircle` test for every triangle, and
  `GeometricNoFourCocircular p ∨ NoFourIncircleZeros p`; they do not include noncollinearity
  of distinct site triples. `carrier_eq_of_signed_boundary` states
  `Alpha.carrier (realSites p) = labelComplex tri`,
  `suppliedGrades_eq_reference` that the executable rows `suppliedGrades p tri` equal
  `gradedFaces p`, and `supplied_hasGradeTable` and `supplied_realStage_iff` that the faces of
  the rows of grade at most `t` are those of `Alpha.complex (realSites p) t` at every real `t`.
  The triangle chain is compared with the chain of the hull cycle itself, so every hull side is
  an edge of a supplied triangle. See
  [supplied carrier and stages](docs/math/alpha-filtration-and-signed-coverage.md#supplied-carrier-and-stages).
- Prove that small open thickenings keep the nerve of a finite compact family
  (`TDA.Topology.NerveThickening`). For finitely many compact sets in a metric space,
  `exists_pos_nerve_thickening_eq` gives `δ > 0` such that the open `ε`-thickenings have the
  nerve of the family for every `0 < ε ≤ δ`, and `exists_pos_common_nerve_thickening_eq` one
  such `δ` for two families. In a real normed space, `convex_thickening_of_iUnion_eq` states
  that the thickenings of two convex families with `C i ⊆ D i` and equal unions are open,
  convex and nested and have equal unions at every radius;
  `exists_pos_common_convex_thickening` combines both statements for finite compact convex
  families. See
  [realizations, subdivision mesh and convex nerves](docs/api.md#realizations-subdivision-mesh-and-nerves-of-nested-convex-families).
- Add the realization of a labelled simplicial complex and its coordinate stars
  (`TDA.Topology.Realization`): `Realization K` consists of the barycentric weights whose
  support is a face, and `coordinateStar K v` of the points with positive weight at `v`. The
  stars are open and cover the realization, and their nerve is `K` (`nerve_coordinateStar`).
  For a finite vertex type, the intersection of the stars of a face contracts to the
  barycenter of the face (`contraction`, `contractibleSpace_starIntersection`). An inclusion
  `K ≤ L` induces `Realization.incl`, which pulls stars back to stars
  (`pullback_coordinateStar`) and induces the inclusion on their nerves
  (`starNerveInclusion_naturality`). See
  [realizations, subdivision mesh and convex nerves](docs/api.md#realizations-subdivision-mesh-and-nerves-of-nested-convex-families).
- Realize iterated barycentric subdivisions and bound their mesh
  (`TDA.Topology.SubdivisionRealization`, `TDA.Topology.SubdivisionMesh`). For a finite vertex
  type, `complex K n` is the `n`-fold subdivision on labels that depend only on the vertex
  type, `realize p K n` interpolates the iterated barycenters of a placement `p` in a real
  normed space, and it factors through `barycentricProjection K n`
  (`realize_eq_comp_projection`), compatibly with inclusions of complexes
  (`projection_incl`). If every face of `K` has at most `d + 1` vertices and its placed
  vertices are pairwise within `M ≥ 0`, `diam_le` bounds the diameter of every realized face at
  depth `n` by `(d / (d + 1)) ^ n * M` and of every closed star by twice that, and
  `eventually_diam_lt` makes both smaller than a given `ε > 0` from some depth on. See
  [realizations, subdivision mesh and convex nerves](docs/api.md#realizations-subdivision-mesh-and-nerves-of-nested-convex-families).
- Prove that the nerve inclusion of nested convex families with equal unions induces a
  homology isomorphism (`TDA.Topology.ConvexNerveInclusion`). For a finite linearly ordered
  index type and families `C`, `D` of subsets of a real normed space with every `C i` open and
  convex, every `D i` convex, `C i ⊆ D i` and `⋃ i, C i = ⋃ i, D i`,
  `ConvexNerve.isIso_simplicialHomologyIncl` states that `nerve C ≤ nerve D` induces an
  isomorphism of simplicial homology in every degree over every ring.
  `ConvexNerve.isIso_simplicialHomologyIncl_of_compact` has the same conclusion when every
  `C i` and `D i` is compact and convex. The proof uses `TDA.Topology.SubdivisionLastVertex`
  (`isIso_iteratedLastVertex`), `TDA.Topology.NerveStarLabeling` (`exists_common_labeling`)
  and `TDA.Topology.ConeCarrierComparison` (`chainHomotopy_of_contiguous_after_lastVertex`).
  In `ConvexNerveInclusionExamples`, enlarging one of eight open boxes around a square hole
  gives a strict nerve inclusion that induces an isomorphism, with nonzero first homology over
  F₂; enlarging every box to the plane changes the union, and the inclusion is then not an
  isomorphism in degree one over F₂. See
  [realizations, subdivision mesh and convex nerves](docs/api.md#realizations-subdivision-mesh-and-nerves-of-nested-convex-families).
- Prove that the same-label α-to-Čech inclusion induces a natural persistence isomorphism in
  every degree over any ring (`TDA.Persistence.alphaCechIso`, module
  `TDA.Persistence.AlphaCech`), for a site function on a finite linearly ordered label type
  into a finite-dimensional real inner-product space. The five-point fixture
  `AlphaCechExamples.fivePointH1Square` tracks a nonzero F₂ cycle through a strict inclusion
  at squared grade 4 and the structure maps to grade 5. See
  [comparison with Čech](docs/math/alpha-filtration-and-signed-coverage.md#degree-zero-comparison-with-čech).
- Bound the bottleneck distance of radius-indexed α diagrams by the maximum matched-site
  displacement in every degree over a field
  (`TDA.Persistence.bottleneck_alphaRadiusDiagram_le_displacement`, module
  `TDA.Persistence.AlphaRadiusStability`), for two site functions on one finite linearly
  ordered label type into one finite-dimensional real inner-product space; the field lies in
  the universe of the label type. For squares with half-sides 7 and 8, the
  exact H₁ distance over F₂ is √2 on radii and 30 on squared grades
  (`AlphaRadiusStabilityExamples.square_bottlenecks`). See
  [radius displacement](docs/math/alpha-filtration-and-signed-coverage.md#exact-grades-on-rational-planar-sites).
- Add a task-oriented route through the rank-erosion guide and a list of what is
  not provided. See
  [choosing a result](docs/math/rank-erosion.md#choosing-a-result).
- Add erosion bounds for finite graded simplicial homology
  (`TDA.Persistence.FiniteSimplicialErosion`): a coordinatewise grade error
  `δ`, in particular `FiniteGraded.supGradeError`, is an admissible radius for
  `RankErosion` and `ERankErosion` and bounds both erosion distances; a failed
  erosion test at `ε` gives `ε < dE ≤ dI ≤ supGradeError`, with no
  caller-supplied presentation. See
  [rank erosion](docs/math/rank-erosion.md#finite-graded-simplicial-homology).
- Add the exact erosion distance of the uniformly translated tetrahedron-boundary
  family (`TDA.Persistence.FiniteSimplicialErosionTranslation`): erosion fails
  below `min |t-s| (1/2)` by actual surviving maps against zero fibers, so both
  erosion distances equal `min |t-s| (1/2)`, the interleaving distance; the
  radius `1/8` between the translates by `0` and `1/4` instantiates the
  failure certificate.
- Add the exact erosion distance of the coordinate-translated
  tetrahedron-boundary family
  (`TDA.Persistence.FiniteSimplicialErosionCoordinateTranslation`): erosion
  fails below `min (max |v 0 - u 0| |v 1 - u 1|) (1 / 2)` by actual surviving
  maps against zero fibers in one coordinate, so both erosion distances equal
  that value, which is the interleaving distance; the maximal grade error
  equals the coordinate gap, and a failing radius `1/8` with the gap attained
  in a negative coordinate instantiates the failure certificate. The rank
  helpers `one_le_rankOfStructureMap_of_ne_zero` and
  `rankOfStructureMap_eq_zero_of_isZero` are now public in
  `TDA.Persistence.FiniteSimplicialErosion`.
- Add the exact erosion distance of the scaled-translated tetrahedron-boundary
  family (`TDA.Persistence.FiniteSimplicialErosionScaledTranslation`): erosion
  fails below `min |t - u| (scaledLifetime s / 2)` by the actual surviving
  longer-arm map against a zero fiber, so both erosion distances equal that
  value, which is the interleaving distance; the maximal grade error equals
  the delay gap, and a failing radius `1/8` under an anisotropic scale, where
  the shorter arm does not witness the failure, instantiates the failure
  certificate.
- Add the exact erosion distance of the scaled tetrahedron-boundary module
  against zero (`TDA.Persistence.FiniteSimplicialErosionScaling`): erosion
  against the zero module fails below `scaledLifetime s / 2` by the actual
  surviving longer-arm map, so both erosion distances to zero equal
  `scaledLifetime s / 2`, which is the interleaving distance; a failing radius
  `1/8` under an anisotropic scale instantiates the finitely presented failure
  certificate.
- Add one-parameter consumers of the extended image rank
  (`TDA.Persistence.ERankQTame`): a real module is q-tame exactly when its
  strict structure maps, or those of its one-coordinate module, have finite
  extended rank; a real interleaving bounds the extended rank of a doubled-shift
  map by the middle fibre's extended dimension, so it is finite when that fibre
  is finite-dimensional; and a real interleaving gives extended-rank erosion of
  the one-coordinate modules, with the extended erosion distance at most the
  real interleaving distance. An example is q-tame but not pointwise
  finite-dimensional. See
  [rank erosion](docs/math/rank-erosion.md#one-parameter-q-tame-modules-and-real-interleavings).
- Add coordinatewise q-tameness (`TDA.Persistence.CoordinateQTame`), under the
  owner ruling on strictness: `PModule.CoordQTame` asks for finite-dimensional
  images of the structure maps that are strict in every coordinate, equivalently
  of every positive diagonal shift, and agrees with `PModule.QTame` for one
  coordinate; with no coordinate it is pointwise finite dimensionality. A
  coordinate interleaving bounds the extended rank of a doubled-shift map by the
  middle fibre's extended dimension, and maps with a gap above `2ε` in every coordinate have finite
  extended rank when the other module is coordinatewise q-tame. Erosion test
  domains are unchanged; an example is coordinatewise q-tame with an
  axis-parallel map of extended rank `⊤`. See
  [rank erosion](docs/math/rank-erosion.md#several-parameters-coordinatewise-q-tameness).
- Add weak-pair erosion on the extended image rank (`ERankErosion`) and its
  distance `eRankErosionDistance`. Monotonicity in the radius, reflexivity,
  symmetry, the triangle law and the bound by the coordinate interleaving
  distance hold for every module, without finite-dimensional fibers; on
  pointwise finite-dimensional modules the predicate and distance are
  `RankErosion` and `rankErosionDistance`. Examples show that without finite
  dimensionality neither predicate implies the other, and include an
  infinite-dimensional ephemeral module at extended distance `0` (not attained)
  or `⊤` (no coordinate) from zero. The statements are restricted to
  `PModule.{u,0,u}`. See
  [rank erosion](docs/math/rank-erosion.md#erosion-on-extended-ranks).
- Add the extended-natural image rank of a structure map
  (`eRankOfStructureMap`), the `Cardinal.toENat` of the cardinal rank: the
  dimension of the image when finite and `⊤` otherwise, so every infinite
  cardinal is collapsed to `⊤`. The composition and four-point inequalities,
  the zero, diagonal and isomorphism laws hold without finite-dimensional
  fibers. The `ℕ`-valued `rankOfStructureMap` is its truncation sending `⊤` to
  `0`, and the two agree on finite-dimensional images. Examples show that an
  infinite-dimensional constant module has the same `ℕ`-valued ranks as the
  zero module but extended rank `⊤`. See
  [rank erosion](docs/math/rank-erosion.md#extended-image-rank).
- Enclose Gaussian Gram sums and squared RKHS distances by rational arithmetic:
  for two lists of rational birth–death pairs, a rational bandwidth `σ`, a
  rational cap `0 ≤ c` and a rational tolerance `δ > 0`, `gramEnclosure` in
  `TDA.Persistence.Enclosure.Gram` is a rational interval containing the library
  `linearKernel` for the weight `capWeight c`, which is `min c (max 0 persistence)`
  as a `Weight 1 c`, and `sqDistEnclosure` is a rational interval containing
  `‖embedding σ w x - embedding σ w y‖ ^ 2`; both have width at most `δ` for
  all lists, including empty lists and zero total weight. `gramEnclosure?` and
  `sqDistEnclosure?` reject nonpositive `σ`, `c` and `δ`. The executed rational
  weight and exponent are identified with the library weight and kernel
  exponent, and `diagramEmbedding_eq_embedding_realPoints` transfers the
  statements to diagrams whose finite part is the list. The widths are
  absolute, an enclosure decides no equality, only the capped weight is covered
  and the cost is documented, not proved. See
  [Gram sums and the squared RKHS distance](docs/math/kernel-enclosure.md#gram-sums-and-the-squared-rkhs-distance).

- Enclose the exponential at nonpositive rational arguments by rational
  arithmetic: for rational `x ≤ 0` and `δ > 0`, `expEnclosure x δ` in
  `TDA.Persistence.Enclosure.Exp` is a rational interval containing
  `Real.exp x` (`expEnclosure_mem`) of width at most `δ` (`expEnclosure_width`).
  `expEnclosure?` rejects positive arguments and nonpositive tolerances. The
  argument is halved into `[-1, 0]`, a Taylor polynomial is bounded by mathlib's
  remainder estimate and the result is squared back with outward dyadic
  rounding. The width is absolute, not a relative error, and the lower endpoint
  can be `0`. The cost is documented, not proved. This is the scalar step
  of the Gaussian kernel enclosures in the entry above. See
  [Rational enclosures for Gaussian kernel values](docs/math/kernel-enclosure.md).

- Identify the diagram of the executed Rips simplex list with the Rips diagram:
  for a valid `DistanceTable`, `outputDiagram_ripsInput` states that
  `FiniteInput.outputDiagram` of the list, with integer grades read as real
  numbers, is `dgm (ZMod 2)` of `Rips.filter` for the table metric in every
  degree. At integer thresholds, `ripsLabelMap` induces an isomorphism from the
  homology of the Rips complexes to the sublevel homology of the list. `ripsRunInDegree`
  returns the records of one degree and `none` for an invalid table in every degree, and
  relabelled tables have equal diagrams. The new module
  `TDA.Persistence.SublevelDiagramVertexMap` proves `dgm_eq_of_vertexMaps`, the
  invariance of real sublevel diagrams under mutually inverse vertex maps
  between complexes on two vertex types. The four-cycle is a kernel-checked
  fixture with one class of degree one from `1` to `2`. This change proves
  no bound on the cost of the existing reduction. See
  [Diagram and homology of the Rips input](docs/math/finite-ph-computation.md#diagram-and-homology-of-the-rips-input).

- Execute the complete Rips simplex list of an integer distance table in the
  `FiniteInput` format: `DistanceTable`, its decidable `Valid`, `ripsInput`,
  `ripsInput?` and `ripsRun`. `Valid` asks for an integer metric with distinct
  points: nonnegative entries, symmetry, zero diagonal, positive distance
  between distinct labels and every triangle inequality. `ripsInput?` and
  `ripsRun` return `none` for every other table, including tables with
  repeated points or a failed triangle inequality. The
  list is ordered by grade, cardinality and label order, satisfies
  `FiniteInput.Valid`, and its faces and grades are identified with
  `Rips.fullComplex` and `Rips.filter` for the table metric. The list costs
  `O(N² 2 ^ N)` operations; the cost of the existing reduction is separate. See
  [Rips input from an integer distance table](docs/math/finite-ph-computation.md#rips-input-from-an-integer-distance-table).

- Identify each finite-input image structure-map rank with the range dimension
  of the induced simplicial map between sampled sublevels, for global vertex
  maps on monotone integer observations with repeated or negative thresholds
  and collapsed faces allowed. See
  [sampled image persistence](docs/api.md#persistent-homology-results-and-computational-boundary).
- Make the finite discrete interval constructors and `barcodeModuleOfList`
  executable with natural-endpoint decidability instead of classical
  decisions, including in the `List.Perm.idxBij` route that realizes
  repeated intervals at separate coordinates. See
  [executing finite interval and list-barcode modules](docs/math/constructive-finite-intervals.md).
- Compute certified sampled image-persistence barcodes for globally
  grade-preserving vertex maps on nondecreasing integer observations, with
  empty, negative and repeated observations allowed. Barcode endpoints are
  observation indices, with repeated intervals retained; death at the
  observation count records survival through the last sample, without
  inferring a lifetime between or beyond observations. Extraction is
  quadratic in the observation count, using the existing rank evaluation
  exponential in source Betti dimension. See
  [sampled image barcodes](docs/api.md#persistent-homology-results-and-computational-boundary).
- Make the finite-line chronological path construction and its explicit
  matrix-sequence consumer executable: `FiniteLine.path`, `fromFin`,
  `pathEquivalence`, `representationEquivalence` and `moduleOfAdjacent` build
  data directly by finite recursion instead of selecting a path with
  `Classical.choice`, with no new hypothesis on the existing public
  interfaces. See
  [executing chronological finite persistence](docs/math/finite-line-computation.md).
- Expose the executable rank of a rectangular F₂ matrix, `F2Matrix.rank`,
  computed by enumerating the images of all source vectors and proved equal to
  the range dimension and to Mathlib's `Matrix.rank`, for every shape including
  no rows or no columns. The cost is exponential in the number of columns. See
  the [API guide](docs/api.md#persistent-homology-results-and-computational-boundary).
- Reduce weak-pair rank erosion of the Kan extensions of modules on two finite
  coordinate grids to finitely many grades: the predicate holds if and only if
  its inequalities hold at the comparable pairs of points of any finite grid
  containing both grids' values and their shifts by the radius, with no
  finite-dimensionality assumption. This is a criterion over the real numbers,
  not an executable test. See
  [rank erosion](docs/math/rank-erosion.md#finite-test-grids-for-grid-kan-extensions).
- Represent F₂ modules on rational coordinate grids by executable data
  (`F2GridRep`): fiber dimensions and matrices, with a decidable validity
  condition, the actual grid module of a valid representation, and an
  executable rank at rational grades proved equal to the rank of the actual
  Kan extension. Costs are exponential in the fiber dimension and the number
  of coordinates. See
  [rank erosion](docs/math/rank-erosion.md#executable-representations-over-the-two-element-field).
- Test weak-pair rank erosion of two F₂ grid representations at a rational
  radius by execution (`F2GridRep.runErosion`). The test rejects an invalid
  representation or a negative radius. Otherwise it certifies weak-pair erosion
  of the actual Kan extensions at that radius or returns a failed inequality
  with its direction, grades and ranks. In the latter case the tested radius
  is strictly below their erosion distance. See
  [rank erosion](docs/math/rank-erosion.md#a-certified-finite-test).
- Add strict-pair rank erosion (`StrictRankErosion`, `strictRankErosionDistance`)
  on the strict pairs of the product order and compare it with the weak-pair
  predicate: the weak predicate implies the strict one at the same radius; with
  at least one coordinate and finite-dimensional fibers the strict predicate
  implies the weak one at every larger radius and the two distances are equal;
  and a radius at which a predicate fails is a non-strict lower bound of its
  distance. The predicates differ at a fixed radius, as a module supported on a
  closed box shows, and with no coordinates the strict distance is always zero.
  See [rank erosion](docs/math/rank-erosion.md#strict-pairs).
- Prove erosion attainment for modules with original finite presentations
  (`GradedFree.FinitelyPresented`): the rank invariant is locally constant
  under small diagonal moves to the right, a radius at which `RankErosion`
  fails is a strict lower bound of `rankErosionDistance`
  (`GradedFree.finitelyPresented_lt_rankErosionDistance_of_not_rankErosion`),
  the distance is at most a radius exactly when the predicate holds there
  (`GradedFree.finitelyPresented_rankErosionDistance_le_iff_rankErosion`), the
  admissible radii form a closed set, and distance zero is equality of all
  weak-pair ranks. The zero module and the Kan extension of a valid
  `F2GridRep` are finitely presented, so a failing executed test gives a strict
  lower bound of the erosion distance. Examples compute the distance `1/2` of
  the interval `[0, 1)` from zero and show that the module of a closed box is
  not finitely presented. `rankErosionDistance_self` and
  `strictRankErosionDistance_self` no longer assume finite-dimensional fibers.
  See
  [rank erosion](docs/math/rank-erosion.md#attainment-for-finitely-presented-modules).
- Compare the two erosion predicates at a fixed radius and certify failed
  tests for finitely presented modules: with at least one coordinate
  `StrictRankErosion ε M N ↔ RankErosion ε M N`
  (`GradedFree.finitelyPresented_strictRankErosion_iff_rankErosion`); the
  strict distance is at most a radius exactly when the strict predicate holds
  there; and a radius at which erosion fails is strictly below the erosion
  distance, which is at most the interleaving distance
  (`GradedFree.finitelyPresented_rankErosion_failure_certificate`,
  `GradedFree.finitelyPresented_lt_coordinateInterleavingDistance_of_not_rankErosion`).
  For valid `F2GridRep` input, `F2GridRep.runErosion` passes exactly when the
  erosion distance of the actual Kan extensions is at most the tested radius,
  and general statements give what a pass and a failure imply for both
  predicates and for the erosion and interleaving distances. Examples show
  that, with at least one coordinate, the closed box and zero are interleaved
  at every radius above their interleaving distance and not at it, that the
  fixed-radius equivalence fails with no coordinates, and that two finitely
  presented two-parameter modules over the
  two-element field have equal rank invariants, erosion distance zero and
  nonzero interleaving distance. `GradedFree.finitelyPresented_zero` now
  allows an index type in any universe. See
  [rank erosion](docs/math/rank-erosion.md#fixed-radius-certificates-and-nonseparation).
- Compute the incidence lists of graph-PL input by execution
  (`HeightGraph.incidence?`): from a Boolean adjacency function and rational
  vertex heights, the sorted distinct levels, one cell per level component and
  per crossing edge, and the spanning edges of each gap with their endpoint
  cells, retaining distinct edges with the same endpoint cells. Component labels
  are proved to decide reachability in the actual induced level graphs; invalid adjacency is
  rejected. The executed lists are proved isomorphic, as finite Reeb data, to
  `graphPLReebData` at the computed levels, and the Reeb quotient of the
  graph-PL height is identified over `ℝ` with their realization
  (`HeightGraph.reebDataIso`, `HeightGraph.reebQuotientIso`). See
  [executable incidence extraction](docs/math/mapper.md#executable-incidence-extraction).

- Compute certified F₂ barcodes of finite rational planar α filtrations.
  `AlphaInput.run` reuses the finite reducer, returns exact squared-radius
  endpoints, and rejects repeated sites. Its degreewise result agrees with
  actual closed α persistence. See
  [exact planar α barcodes](docs/math/finite-ph-computation.md#exact-planar-α-barcodes).
- Compute the exact bottleneck distance of two finite integer diagram presentations
  (`TDA.Persistence.IntegerBottleneck`, `TDA.Persistence.IntegerBottleneckCorrectness`). A
  `Presentation` lists integer finite pairs and essential births. `run` returns twice the
  distance in `WithTop ℕ` and, when the essential counts agree, an optimal occurrence
  matching on the original list positions; otherwise the value is `⊤`. `run_correct`
  identifies the value with twice the existing real diagram `bottleneck`, and `solve_cost_eq`
  and `solve_optimal` state that the returned matching attains it. The search is exhaustive.
  See [integer bottleneck computation](docs/math/integer-bottleneck.md).
- Add a whole-line example for the finite-birth decorated diagram of q-tame modules
  (`TDA.Persistence.WholeLineObstructionExamples`). Over a field, the constant scalar module on
  `ℝ` and the zero module are q-tame and have the same diagram
  `LocallyFiniteDecoratedDiagram.ofQModule`, so their diagram bottleneck distance is `0`,
  while their real interleaving distance is `⊤`
  (`canonical_zero_but_module_distance_top`). The constant module is nonzero below every
  threshold (`constant_no_zero_left_bound`).
- Count the occurrences of the scalar interval decomposition of a real pointwise
  finite-dimensional module by strict structure-map ranks
  (`TDA.Persistence.RealIntervalObservation`). For `s < t`,
  `persistenceImage_finrank_eq_scalar_crossing` states that the rank of the structure map
  from `s` to `t` is the number of occurrences whose support contains `s` and `t`; this set of
  occurrences is finite (`scalar_crossing_finite`), and isomorphic modules have equal counts
  (`scalar_crossing_card_eq_of_iso`). `RealIntervalObservationExamples` evaluates the count for
  interval modules, the zero module and a whole-line module.
- Migration from v0.4.0: the following released declarations changed in definition or
  computability, and their types are unchanged. `FiniteInput.listEquiv` has a new body whose
  inverse is a finite list search (`listEquiv_symm_val`), and `listEquiv_eq_ofBijective` proves
  it equal to the v0.4.0 body. `listEquiv`, `faceFintype`, `gradeFilter`, `positionEquiv`,
  `compatibleOrder` and `sublevelFaceIndex` are no longer `noncomputable`.
  `homologyMapDimensions` computes its rank with `F2Matrix.rank`, the same number as before;
  `homologyMapDimensions_eq` is unchanged. The `noncomputable` marker was also removed from
  `barcodeEnumerationNatIso` and from `FiniteLine.homMk`, `homOfAdjacent`, `isoOfAdjacent` and
  `adjacentRecovery`, in addition to the declarations named in the two entries above on
  executable interval and finite-line constructions. `FiniteInterval.fiber`, `intervalMap` and
  `intervalModule` decide `FiniteInterval.alive` with the new instance
  `FiniteInterval.decidableAlive` in place of a classical decision. Each equals its v0.4.0 body
  propositionally, so a downstream proof by `rfl` against the old body may need a rewrite.
  In `TDA.Persistence.RipsSamplingEmpiricalExamples`, `repeatedTraining_totalVariation` and
  `repeatedTraining_fullH0_bound` state their bounds with the public
  `TDA.Topology.MeasureBifiltration.uniformPMF (V := Bool)` in place of a private copy of the
  uniform law on `Bool`; the law and the bounds are unchanged (#981).

Lean: `leanprover/lean4:v4.35.0`, unchanged from v0.4.0; seven library areas. No module
of v0.4.0 was removed or renamed, and every theorem pinned at v0.4.0 is still pinned under
the same name. See the release notes for exact hypotheses, source-review limits and
unsupported extensions.

## v0.4.0

Published 2026-11-14. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.4.0)
· [Versioned API guide](https://github.com/uda-lab/tda-lib/blob/v0.4.0/docs/api.md).

- Extend certified finite F₂ computation on valid finite graded simplex lists
  with barcode cycle representatives, complete integer-sublevel homology bases,
  supplied-cycle coordinates and boundary fillings. Add validated vertex-induced
  homology matrices and homology preimages with chain certificates; preimage
  search is exponential in the source Betti dimension. See the
  [finite computation](docs/math/finite-ph-computation.md),
  [induced maps](docs/math/finite-ph-maps.md) and
  [homology lifts](docs/math/finite-ph-lifts.md) guides.
- Compute ranks and nullities of validated finite F₂ homology maps. Rank
  evaluation is exponential in source Betti dimension. See the
  [homology-map dimensions](docs/math/finite-ph-map-dimensions.md) guide.
- Extend constructible-space thickenings, their interval-components cosheaf
  comparison and categorical Mapper reconstruction beyond graph-PL input, under
  the stated constructibility and cover hypotheses. See the
  [Reeb and Mapper guide](docs/README.md#reeb-and-mapper).
- Add positive affine slices and ordinary slice matching distance, rank erosion,
  finite simplicial rank-resolution witnesses and their distance calculations,
  and further finite-presentation and incidence-algebra interfaces. See the
  [multiparameter guide](docs/README.md#multiparameter-persistence).
- Add finite-sample confidence bounds and finite total-variation stability for
  sampled Rips laws, and Gaussian feature bounds under native boundary transport.
  Expose generic q-tame diagram stability, real interleaving rank obstructions and
  native finite-measure boundary-plan interfaces. See the
  [persistence](docs/README.md#persistent-homology-and-computation),
  [transport](docs/README.md#distances-transport-and-representations) and
  [metric input](docs/README.md#metric-inputs-and-sampling) guides.
- Add a repository-internal Comparator agreement check (`ComparatorChallenge`,
  `comparator.json`) to `scripts/check.sh`; it checks agreement with a frozen
  reference, not source fidelity (see `docs/adr/0003-frozen-comparator-contract.md`).
- Add software citation metadata: `CITATION.cff` and the
  [citation guide](docs/citation.md).
- Reorganize README, release history and documentation navigation.
- Publish the curated documentation site at https://uda-lab.github.io/tda-lib/.
- Report the Lean build thread count and the detected CPU count in build
  output, instead of leaving the single-thread default invisible.
- Add a compatibility CI cache-restore key so a `lakefile.toml`-only change
  can still restore the build cache instead of forcing a cold rebuild.
- Share a Lake build-artifact cache across worktrees, so a new worktree
  restores cached build output instead of rebuilding it.

### Breaking changes

- Move the pinned toolchain to `leanprover/lean4:v4.35.0`; mathlib is pinned to
  the matching `56a005855ea17e0b0958f73ec801ae140b0a1679`. Consumers must use
  Lean v4.35.0; the build now emits around 520 deprecation-warning lines and new
  "designed for use with the module system" import warnings. The bump also
  changed two upstream types, and the statements that use them were restated
  without changing their mathematical content. Mathlib's `CategoryTheory.End X` is now a
  one-field structure, so 30 public results on endomorphisms, including the
  `IsRankProjectiveCover.endomorphism_isIso` field, the `Hook`/`HookInfinity`
  `endRingEquiv` lemmas and the `hookMatrixUnit` lemmas, state through `End.asHom` and
  `End.of` (for example `IsIso u.asHom` and `u.asHom ≫ π = π`). `ProbabilityMeasure.map`
  now takes the function, so `MeasureCoupling` (fields `fst_map`/`snd_map`),
  `MeasureCoupling.map`, `MeasureCoupling.sampleLaw`, `Rips.sampleLawMeasure_map_isometry`,
  `map_carrierProbability_val` and `map_supportProbability_val` use `μ.map f`
  ([#942](https://github.com/uda-lab/tda-lib/pull/942)).
- `TDA.Mapper.GraphPL.geometricInterleavingDistance_mergeY_eq_half` no longer
  takes the redundant explicit `hab : a < b` argument; remove that argument at call sites
  ([#820](https://github.com/uda-lab/tda-lib/pull/820)).
- `TDA.Persistence.Rips.diagramOccurrence` is now an `abbrev` for
  `diagramDecoratedPoint`, with the same values
  ([#759](https://github.com/uda-lab/tda-lib/pull/759)).
- Standalone fixtures are no longer imported by `TDA.Persistence` or `TDA.Library`:
  the boundary-transport far-atom fixtures, the two identity Hom-cover examples, and the
  modules `TDA.Persistence.EphemeralIntervalIso`, `CutSubspacesExamples`,
  `FiniteRankProjectiveResolutionKanExamples` and `FiniteHookDeflationExamples`. Import
  the module itself, `TDA.Persistence.Examples` or `TDA`
  ([#783](https://github.com/uda-lab/tda-lib/pull/783), [#785](https://github.com/uda-lab/tda-lib/pull/785),
  [#854](https://github.com/uda-lab/tda-lib/pull/854)).

### Renames and module moves

Fully qualified names, statements and hypotheses are unchanged by the following unless
stated; only defining modules moved. No public declaration was removed or renamed.

- The collapsed half-plane `TDA.Persistence.BoundaryTransport.Space`, its instances,
  `ClosedHalfPlane`, `Interior`, `collapse`, `depth`, `rho` and their lemmas moved from
  `TDA.Persistence.BoundaryTransportGeometry` to `BoundaryTransportGeometryCore`;
  `BoundaryTransport.Reverse.boundaryPlan`, `singlePairReservoirCompetitor` and their
  lemmas moved from `BoundaryTransportReverse` to `BoundaryTransportReverseCore`. The
  far-atom fixtures (`far_points_shortcut`, `far_points_squared_shortcut_and_boundary_legs`,
  `Reverse.farSource`, `Reverse.farTarget` and the `Reverse.far_*` cost results) moved to
  `BoundaryTransportGeometryExamples` and `BoundaryTransportReverseExamples`. The old modules
  import both and are no longer part of `TDA.Persistence`
  ([#854](https://github.com/uda-lab/tda-lib/pull/854)).
- `FiniteRankProjectiveHomCover.Examples.zero_identity_homCover` and
  `principalUpset_identity_homCover` moved to `TDA.Persistence.FiniteRankProjectiveHomCoverExamples`;
  `TDA.Persistence.FiniteRankProjectiveHomCover` no longer provides them
  ([#785](https://github.com/uda-lab/tda-lib/pull/785)).
- The finite-resolution helpers `FiniteRankProjectiveResolution.identity`, `shift`, `tail`,
  `biprod`, `appendZero`, `appendZeros`, `termAt` and their lemmas moved from
  `TDA.Persistence.RankSchanuelResolution` to `FiniteRankProjectiveResolution`, and
  `MinimalFiniteRankProjectiveResolution.termAt_eq_resolution_termAt` from
  `RankSchanuelUnshifted` to `FiniteRankProjectiveResolutionUniqueness`
  ([#795](https://github.com/uda-lab/tda-lib/pull/795)).
- `IsPointwiseShortExact.comp_eq_zero` and `comp_eq_zero_of_range_eq_ker` moved from
  `RankExactKernel` and `RankExactGenerated` to `TDA.Persistence.RankExact`
  ([#841](https://github.com/uda-lab/tda-lib/pull/841)).
- `TDA.Persistence.Diagram.empty` moved from `RipsSamplingMeasure` to
  `TDA.Persistence.Diagram` and is now `noncomputable`
  ([#846](https://github.com/uda-lab/tda-lib/pull/846)).
- `TDA.Mapper.GraphPL.mergeFoldD02`, `mergeFoldD12` and `mergeFoldD23` moved from
  `GraphPLReebMergeFold` to `GraphPLReebMergeHeight`, and `TDA.Reeb.GraphPL.plHeight_smul`
  from `TDA.Mapper.GraphPLReebScaling` to `TDA.Reeb.GraphPLHeight`
  ([#820](https://github.com/uda-lab/tda-lib/pull/820)).
- Deprecated aliases: `TDA.Persistence.GeneratedUpsetResolution.HookInfinity.projective`
  (now a theorem; the instance is `TDA.Persistence.HookInfinity.projective` in
  `TDA.Persistence.HookInfinityProjective`, [#779](https://github.com/uda-lab/tda-lib/pull/779)) and
  `TDA.Mapper.RefinementHomologyDiagramTightnessExamples.nonempty_realInterleaving_of_structureMap_eq_zero`
  (use `TDA.Mapper.nonempty_realInterleaving_of_structureMap_eq_zero`,
  [#820](https://github.com/uda-lab/tda-lib/pull/820)).

Lean: `leanprover/lean4:v4.35.0`; seven library areas. The certified finite F₂
computation is unchanged except for the extensions listed above. See the
release notes for exact bounds, source-review limits and unsupported
extensions.

### Note added after the release

Added on 2026-11-25; the tag and the GitHub Release are unchanged. Between v0.3.0 and
v0.4.0, [#820](https://github.com/uda-lab/tda-lib/pull/820),
[#840](https://github.com/uda-lab/tda-lib/pull/840) and
[#841](https://github.com/uda-lab/tda-lib/pull/841) rewrote the bodies of ten released
definitions without changing their values: `HeightMapPair.natTransSymm`,
`HeightMapPair.interleaving`, `Interleaving.scalePre`, `Interleaving.translatePre`,
`scalePreOneIso`, `scalePreScalePreIso`, `translatePreZeroIso`,
`simpleModule_leftDerivedZeroIso`, `bool_lower_simple_degree_zero_comparison` and
`IsPointwiseShortExact.pushoutQuotient`. The count and the list are those of the
pre-release review recorded in [#1115](https://github.com/uda-lab/tda-lib/issues/1115#issuecomment-7119370760),
which checked each new body against the old one by compiled equalities. These pull requests also added the public
helpers `Interleaving.reindex`, `reindex_φ_app`, `reindex_ψ_app`, `reindexIso` and
`reindexIso_hom_app` (`TDA.Reeb.IntervalTranslation`) and
`leftDerivedZeroIso_of_rightVertexIso` (`TDA.Persistence.IncidenceQuotientSimple`), which
v0.4.0 contains. In the same interval, [#787](https://github.com/uda-lab/tda-lib/pull/787)
changed `diagonalIdealTwoSided` in `TDA.Persistence.IncidenceVertexProjectiveDimension`
from a local instance to an `abbrev`. No migration is needed for these changes.

## v0.3.0

Published 2026-10-29. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.3.0)
· [Versioned API guide](https://github.com/uda-lab/tda-lib/blob/v0.3.0/docs/api.md).

- Add Borel boundary transport on the collapsed half-plane, including attainment
  and metric laws for finite measures and quantization under finite diagonal
  persistence. Identification with an ordinary Wasserstein coupling API is not claimed.
- Add decorated q-tame diagrams and bottleneck stability, real pointwise
  finite-dimensional interval decompositions, and totally bounded Rips consumers.
  Birth-at-minus-infinity strata and finite-diagram compatibility for arbitrary
  q-tame modules are not claimed by this release.
- Add finite rank-exact signed hook barcodes and bottleneck stability for finitely
  presented modules indexed by ℝⁿ over a field with n ≥ 1. The signed dissimilarity can fail
  the triangle inequality; it has no metric instance.
- Add sparse and subdivision-Rips results, Hausdorff and finite-uniform
  Gromov–Prokhorov stability, sampled Rips laws, and simplicial/topological tools.
- Add Reeb height-map pairs, translations, finite-tree results and Mapper homology
  along refinements and step towers, under the release's stated hypotheses.
- Add `TDA.Probability` to `TDA.Library`. The release reports no removed or renamed
  public declarations. Standalone examples remain outside ordinary library imports,
  except the fixture dependencies identified in its release notes.

Lean: `leanprover/lean4:v4.33.1`. The certified finite F₂ computation is unchanged.
See the release notes for exact bounds, source-review limits and unsupported extensions.

## v0.2.0

Published 2026-10-23. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.2.0)
· [Versioned API guide](https://github.com/uda-lab/tda-lib/blob/v0.2.0/docs/api.md).

- Add real-exponent finite matching costs and finite real-weight boundary transport,
  finite-constructible isometry and finite representation interfaces.
- Add Gaussian persistence images and weighted kernels, analytic measure
  embeddings, and finite Rips/Čech stability and sampling results. Finite-pixel
  images are not characteristic; infinite-input diagram stability is not claimed
  by this release.
- Extend bounded Reeb smoothing/interleaving theory and graph-PL ordinary and
  MultiNerve Mapper comparisons and categorical reconstruction, under explicit
  constructibility, cover and height assumptions. These are abstract constructions.

Lean: `leanprover/lean4:v4.33.1`; six library areas. The certified finite F₂
computation is unchanged.

### Renames and module moves

Statements, hypotheses and proofs are unchanged by the following; only identifiers and module paths moved. No compatibility aliases are provided.

- Public names of the form `actual*` / `Actual*` are replaced by names for the represented mathematical objects, for example `ActualLossDerivative` → `SublevelLossDerivative`, `actualBoundaryMatrix` → `faceBoundaryMatrix`, `actualHomologyEquivOriginal` → `prefixHomologyEquivMatrixHomology`, `actualPivotBarcode` → `facePivotBarcode`. The complete old-to-new table is in [PR #473](https://github.com/uda-lab/tda-lib/pull/473). The digests `docs/math/actual-ph-loss-*.md` are now `docs/math/sublevel-loss-derivatives.md` and `docs/math/sublevel-loss-hessians.md`.
- `TDA.Mapper.GraphPL.exists_mem_K_of_mem_Icc` became `TDA.Reeb.CriticalValues.exists_mem_K_of_mem_Icc` (module `TDA.Reeb.CriticalValues`); the shared lemma `TDA.Reeb.GraphPL.dartHeight_injective` (module `TDA.Reeb.GraphPLHeight`) replaces private copies ([#487](https://github.com/uda-lab/tda-lib/pull/487)).
- The generic label-face lemmas `labelFace`, `labelFace_le`, `eq_labelFace_of_le`, `vertexCellsEquiv_labelFace` and `vertexCellsEquiv` moved to `TDA.Mapper.MultiNerveGraphPL` ([#486](https://github.com/uda-lab/tda-lib/pull/486)).
- New module `TDA.Mapper.GraphPLRealizationTopology` holds the barycentric-coordinate, Hausdorffness, edge/vertex equality, local path-connectedness, injectivity and compactness results for graph realizations, moved out of `GraphPLConstructible` and `GraphPLReebQuotient` ([#489](https://github.com/uda-lab/tda-lib/pull/489)).
- New module `TDA.Mapper.GraphPLDataRefinement` holds the graph-PL data refinement maps (`graphPLRefineHom`, `graphPLRefineIso`, the level-vertex and span-edge equivalences, their transitivity lemmas, `range_vertexHeightLevels_subset` and `graphPLRefineToOverIso`), moved out of `TDA.Mapper.GraphPLRefinement`, which keeps the uniform Mapper comparison declarations and still imports everything it did before ([#490](https://github.com/uda-lab/tda-lib/pull/490)).
- `TDA.Persistence.Reduction.FilteredNormalForm` is split into three stage modules: `FilteredNormalForm.NormalMatrix` (pivot pairing, `normalMatrix`, `normalDifferential` and its conjugation of the boundary), `FilteredNormalForm.NormalHomology` (alive coordinates, paired and essential intervals, normal cycles, boundaries, homology and rank formulas) and `FilteredNormalForm.OriginalHomology` (`OriginalCycle`, `OriginalBoundary`, `cycleBasisEquiv`, `originalHomologyEquivAlive` and the `originalHomologyMap` family). `FilteredNormalForm` itself is now an imports-only entry point, so existing imports and fully qualified names keep working ([#491](https://github.com/uda-lab/tda-lib/pull/491)).
- Example fixtures only: the shared rank-example fixtures live in `TDA.Persistence.RankExampleFixtures` ([#488](https://github.com/uda-lab/tda-lib/pull/488)).

## v0.1.0

Published 2026-10-15. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.1.0)
· [Versioned API guide](https://github.com/uda-lab/tda-lib/blob/v0.1.0/docs/api.md).

- First mathematical release: signed simplicial chains and homology,
  finite-chain interval decomposition with pointwise finite-dimensional fibers over
  a field, sublevel diagrams retaining
  multiplicities and essential bars, finite-filter bottleneck stability, and
  local loss derivative/Hessian results under explicit lift hypotheses.
- Add certified executable persistence reduction over F₂ for valid finite graded
  simplex lists; invalid lists are rejected.
- Add bounded Reeb/cosheaf and ordinary Mapper theory interfaces. Unrestricted
  convergence, arbitrary-field executable decomposition and global smoothness
  across arbitrary pairing changes are not claimed by this release.

Lean: `leanprover/lean4:v4.33.1`; six library areas. See the release notes for
source-comparison and geometric scope limits.

## v0.0.2

Published 2026-10-07. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.0.2).

Infrastructure only: shared skills, guarded Lean/Codex commands, optional harness
adapters and develop/main integration policy. Lean sources and dependency pins
are unchanged; no TDA proofs or algorithms are claimed.

## v0.0.1

Published 2026-10-07. [Release notes](https://github.com/uda-lab/tda-lib/releases/tag/v0.0.1).

Initial library scaffold and development infrastructure; no TDA proofs or algorithms.
