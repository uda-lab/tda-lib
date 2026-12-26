-- Live axiom audit pins for Topology. Append new pins here; do not remove existing pins.
-- This file also pins the `TDA.Topology.FiniteGromovProkhorov` theorems declared in the
-- Persistence-area module `TDA/Persistence/GromovProkhorovMulticover.lean`: they were placed by
-- declaration namespace, and existing pins are not moved.
import TDA


-- Generic path-component maps and inverse-image inclusions.
#print axioms TDA.Topology.componentMap_mk
#print axioms TDA.Topology.componentMap_id
#print axioms TDA.Topology.componentMap_comp
#print axioms TDA.Topology.preimageSetInclusion
#print axioms TDA.Topology.preimageSetInclusion_apply
#print axioms TDA.Topology.preimageSetInclusion_id
#print axioms TDA.Topology.preimageSetInclusion_comp
#print axioms TDA.Topology.mk_eq_of_joinedIn


-- Path-local open-cover subdivision (Issue #25).
#print axioms TDA.Topology.exists_subdivision
#print axioms TDA.Topology.exists_subpath_chain
#print axioms TDA.Topology.exists_overlap_chain
#print axioms TDA.Topology.reflTransGen_of_path
#print axioms TDA.Topology.reflTransGen_of_joined
#print axioms TDA.Topology.exists_subdivision_opens
#print axioms TDA.Topology.reflTransGen_preimage
#print axioms TDA.Topology.Examples.twoOpens_isOpen
#print axioms TDA.Topology.Examples.twoOpens_cover
#print axioms TDA.Topology.Examples.segment_chain_exists
#print axioms TDA.Topology.Examples.segment_chain_uses_both
#print axioms TDA.Topology.Examples.refl_subdivision_mem
#print axioms TDA.Topology.Examples.emptyDupCover_isOpen
#print axioms TDA.Topology.Examples.emptyDupCover_never_empty
#print axioms TDA.Topology.Examples.emptyDupCover_duplicates_admissible
#print axioms TDA.Topology.Examples.singletons_no_subdivision

-- Pairwise-intersection cosheaf condition and component gluing (Issue #26).
#print axioms TDA.Topology.coverCocone
#print axioms TDA.Topology.overlapRel
#print axioms TDA.Topology.eqvGen_overlapRel_apply_eq
#print axioms TDA.Topology.nonempty_isColimit_mapCocone_iff
#print axioms TDA.Topology.existsUnique_glue_of_surjective_of_eqvGen
#print axioms TDA.Topology.IsPairwiseCosheaf

-- Smoothing preserves the interval cosheaf condition (Issue #31).
#print axioms TDA.Topology.map_apply_eq_of_thin
#print axioms TDA.Topology.map_map_apply_of_thin

-- Indexed set covers, selected refinements and pullbacks.
#print axioms TDA.Topology.CoverFamily
#print axioms TDA.Topology.Covers
#print axioms TDA.Topology.Refinement
#print axioms TDA.Topology.Refinement.id
#print axioms TDA.Topology.Refinement.comp
#print axioms TDA.Topology.Refinement.id_selector
#print axioms TDA.Topology.Refinement.comp_selector
#print axioms TDA.Topology.Refinement.ext
#print axioms TDA.Topology.Refinement.ext_iff
#print axioms TDA.Topology.Refinement.comp_id
#print axioms TDA.Topology.Refinement.id_comp
#print axioms TDA.Topology.Refinement.comp_assoc
#print axioms TDA.Topology.pullback
#print axioms TDA.Topology.pullbackRefinement
#print axioms TDA.Topology.covers_pullback
#print axioms TDA.Topology.covers_range_pullback
#print axioms TDA.Topology.pullback_id
#print axioms TDA.Topology.pullback_comp
#print axioms TDA.Topology.pullbackRefinement_id
#print axioms TDA.Topology.pullbackRefinement_comp
#print axioms TDA.Topology.pullbackRefinement_refinement_id
#print axioms TDA.Topology.pullbackRefinement_refinement_comp

-- Indexed set-cover fixtures.
#print axioms TDA.Topology.ProbeFixtures.emptyFamily
#print axioms TDA.Topology.ProbeFixtures.emptyFamily_covers_iff
#print axioms TDA.Topology.ProbeFixtures.emptyFamily_not_full
#print axioms TDA.Topology.ProbeFixtures.duplicatedFamily
#print axioms TDA.Topology.ProbeFixtures.singletonFamily
#print axioms TDA.Topology.ProbeFixtures.mergeDuplicated
#print axioms TDA.Topology.ProbeFixtures.duplicated_singleton_fixture
#print axioms TDA.Topology.ProbeFixtures.boolCode
#print axioms TDA.Topology.ProbeFixtures.rangeFamily
#print axioms TDA.Topology.ProbeFixtures.rangeFamily_covers_range
#print axioms TDA.Topology.ProbeFixtures.rangeFamily_not_full
#print axioms TDA.Topology.ProbeFixtures.range_pullback_full
#print axioms TDA.Topology.ProbeFixtures.missingRangeFamily
#print axioms TDA.Topology.ProbeFixtures.missingRange_pullback_empty
#print axioms TDA.Topology.ProbeFixtures.allFamily
#print axioms TDA.Topology.ProbeFixtures.identitySelector
#print axioms TDA.Topology.ProbeFixtures.swappedSelector
#print axioms TDA.Topology.ProbeFixtures.selectors_are_distinct

-- Support-aware ordinary nerves of indexed families.
#print axioms TDA.Topology.nerve
#print axioms TDA.Topology.mem_nerve_iff
#print axioms TDA.Topology.mem_nerve_singleton_iff
#print axioms TDA.Topology.mem_nerve_of_nonempty_subset
#print axioms TDA.Topology.nerve_mono
#print axioms TDA.Topology.nerve_eq_bot_of_isEmpty
#print axioms TDA.Topology.mem_nerve_relabel_iff
#print axioms TDA.Topology.mem_nerve_pullback_iff
#print axioms TDA.Topology.nerve_pullback_le
#print axioms TDA.Topology.nerve_pullback_eq_of_surjective

-- Concrete support-aware ordinary-nerve fixtures.
#print axioms TDA.Topology.NerveExamples.emptyMemberFamily
#print axioms TDA.Topology.NerveExamples.emptyMember_has_no_vertex
#print axioms TDA.Topology.NerveExamples.duplicateFamily
#print axioms TDA.Topology.NerveExamples.duplicateFamily_has_two_vertices
#print axioms TDA.Topology.NerveExamples.duplicateFamily_has_edge
#print axioms TDA.Topology.NerveExamples.pairwiseFamily
#print axioms TDA.Topology.NerveExamples.pairwiseFamily_has_all_edges
#print axioms TDA.Topology.NerveExamples.pairwiseFamily_has_no_triangle
#print axioms TDA.Topology.NerveExamples.disjointFamily
#print axioms TDA.Topology.NerveExamples.constantMap
#print axioms TDA.Topology.NerveExamples.disjointFamily_has_target_vertices
#print axioms TDA.Topology.NerveExamples.constantPullback_has_first_vertex
#print axioms TDA.Topology.NerveExamples.constantPullback_has_no_second_vertex
#print axioms TDA.Topology.NerveExamples.constantPullback_is_proper_subcomplex
#print axioms TDA.Topology.NerveExamples.emptyAmbientFamily
#print axioms TDA.Topology.NerveExamples.emptyAmbient_nerve_is_bot
#print axioms TDA.Topology.NerveExamples.emptyIndexFamily
#print axioms TDA.Topology.NerveExamples.emptyIndex_nerve_is_bot

-- Refinement-induced maps of ordinary nerves.
#print axioms TDA.Topology.nerveMap
#print axioms TDA.Topology.nerveMap_apply
#print axioms TDA.Topology.nerveMap_id
#print axioms TDA.Topology.nerveMap_comp
#print axioms TDA.Topology.reindexRefinement
#print axioms TDA.Topology.reindexRefinement_symm
#print axioms TDA.Topology.nerveMap_reindex_comp
#print axioms TDA.Topology.nerveMap_reindex_symm_comp

-- Refinement-induced nerve-map fixtures.
#print axioms TDA.Topology.NerveMapExamples.duplicate_edge_maps_to_singleton
#print axioms TDA.Topology.NerveMapExamples.permutation_reindex_inverse_fixture
#print axioms TDA.Topology.NerveMapExamples.composable_refinements_have_direct_composite

-- Contiguity of refinement-induced nerve maps.
#print axioms TDA.Topology.nerveMap_contiguous

-- Multinerves of indexed families (Issue #277).
#print axioms TDA.Topology.interMember
#print axioms TDA.Topology.mem_interMember_iff
#print axioms TDA.Topology.interMember_anti
#print axioms TDA.Topology.interMember_subset
#print axioms TDA.Topology.interMember_singleton
#print axioms TDA.Topology.interMember_insert
#print axioms TDA.Topology.faceMap
#print axioms TDA.Topology.faceMap_mk
#print axioms TDA.Topology.faceMap_refl
#print axioms TDA.Topology.faceMap_self
#print axioms TDA.Topology.faceMap_trans
#print axioms TDA.Topology.faceMap_faceMap
#print axioms TDA.Topology.MultiNerveCell
#print axioms TDA.Topology.isEmpty_cellsOver_iff
#print axioms TDA.Topology.MultiNerveCell.mk
#print axioms TDA.Topology.MultiNerveCell.support
#print axioms TDA.Topology.MultiNerveCell.component
#print axioms TDA.Topology.MultiNerveCell.carrier
#print axioms TDA.Topology.MultiNerveCell.support_mk
#print axioms TDA.Topology.MultiNerveCell.component_mk
#print axioms TDA.Topology.MultiNerveCell.support_nonempty
#print axioms TDA.Topology.MultiNerveCell.eta
#print axioms TDA.Topology.MultiNerveCell.ext_of_support_eq
#print axioms TDA.Topology.MultiNerveCell.carrier_subset
#print axioms TDA.Topology.MultiNerveCell.carrier_nonempty
#print axioms TDA.Topology.MultiNerveCell.instPartialOrder
#print axioms TDA.Topology.MultiNerveCell.le_def
#print axioms TDA.Topology.MultiNerveCell.support_mono
#print axioms TDA.Topology.MultiNerveCell.face
#print axioms TDA.Topology.MultiNerveCell.support_face
#print axioms TDA.Topology.MultiNerveCell.face_le
#print axioms TDA.Topology.MultiNerveCell.eq_face_of_le
#print axioms TDA.Topology.MultiNerveCell.face_le_face_iff
#print axioms TDA.Topology.MultiNerveCell.lowerSetOrderIso
#print axioms TDA.Topology.MultiNerveCell.lowerSetOrderIso_apply
#print axioms TDA.Topology.MultiNerveCell.support_mem_nerve
#print axioms TDA.Topology.MultiNerveCell.exists_cell_of_mem_nerve
#print axioms TDA.Topology.projection
#print axioms TDA.Topology.projection_coe
#print axioms TDA.Topology.projection_monotone
#print axioms TDA.Topology.projection_surjective
#print axioms TDA.Topology.cellsOverEquiv
#print axioms TDA.Topology.cellsOverEquiv_symm_apply
#print axioms TDA.Topology.IntersectionsPathSubsingleton
#print axioms TDA.Topology.projection_injective_iff
#print axioms TDA.Topology.multiNerveOrderIso
#print axioms TDA.Topology.coe_multiNerveOrderIso
#print axioms TDA.Topology.subsingleton_zerothHomotopy_of_isPathConnected
#print axioms TDA.Topology.intersectionsPathSubsingleton_of_isPathConnected
#print axioms TDA.Topology.MultiNerveExamples.singletonFamily
#print axioms TDA.Topology.MultiNerveExamples.singletonFamily_interMember_pair
#print axioms TDA.Topology.MultiNerveExamples.singletonFamily_no_cell_over_pair
#print axioms TDA.Topology.MultiNerveExamples.duplicateFamily
#print axioms TDA.Topology.MultiNerveExamples.duplicateCell
#print axioms TDA.Topology.MultiNerveExamples.duplicate_labels_distinct_vertex_cells


-- Refinement-induced maps of multinerves (Issue #289).
#print axioms TDA.Topology.interMember_image_subset
#print axioms TDA.Topology.refinementFaceMap
#print axioms TDA.Topology.refinementFaceMap_mk
#print axioms TDA.Topology.refinementFaceMap_faceMap
#print axioms TDA.Topology.multiNerveMap
#print axioms TDA.Topology.support_multiNerveMap
#print axioms TDA.Topology.multiNerveMap_mk
#print axioms TDA.Topology.multiNerveMap_monotone
#print axioms TDA.Topology.multiNerveMap_face
#print axioms TDA.Topology.multiNerveMap_id
#print axioms TDA.Topology.multiNerveMap_comp
#print axioms TDA.Topology.projection_multiNerveMap
#print axioms TDA.Topology.MultiNerveMapExamples.carrier_subsingleton_of_discrete
#print axioms TDA.Topology.MultiNerveMapExamples.fullFamily
#print axioms TDA.Topology.MultiNerveMapExamples.collapseRefinement
#print axioms TDA.Topology.MultiNerveMapExamples.pointCell
#print axioms TDA.Topology.MultiNerveMapExamples.collapse_nerveMap_not_injective
#print axioms TDA.Topology.MultiNerveMapExamples.collapse_multiNerveMap_separates
#print axioms TDA.Topology.MultiNerveMapExamples.multiNerveMap_id_pointCell

-- Bounded C₀ functionals and compact-support approximation.
#print axioms TDA.Topology.C0MeasureRepresentation.denseRange_compactlySupported
#print axioms TDA.Topology.C0MeasureRepresentation.exists_finite_regular_measure_sub

-- Normalized subdivision-Rips and restricted measure bifiltrations.
#print axioms TDA.Topology.MeasureBifiltration.cross_le_iff
#print axioms TDA.Topology.MeasureBifiltration.stage_mono
#print axioms TDA.Topology.MeasureBifiltration.ball_mass_le
#print axioms TDA.Topology.MeasureBifiltration.stage_cross
#print axioms TDA.Topology.MeasureBifiltration.interleavingDiagram_left
#print axioms TDA.Topology.MeasureBifiltration.interleavingDiagram_right
#print axioms TDA.Topology.MeasureBifiltration.uniformMeasure_apply
#print axioms TDA.Topology.MeasureBifiltration.uniformMeasure_real
#print axioms TDA.Topology.MeasureBifiltration.topologicalInterleaving_left
#print axioms TDA.Topology.MeasureBifiltration.topologicalInterleaving_right
#print axioms TDA.Topology.MeasureBifiltration.interleavingDiagram
#print axioms TDA.Topology.MeasureBifiltration.topologicalInterleaving
#print axioms TDA.Topology.MeasureBifiltration.uniformInterleavingDiagram
#print axioms TDA.Topology.MeasureBifiltration.uniformMeasure_probability
#print axioms TDA.Topology.MeasureBifiltration.interleavingIndex_le_iff

-- Finite uniform GP, outliers and concrete multicover comparisons.
#print axioms TDA.Topology.MeasureBifiltration.labelCount_le_card
#print axioms TDA.Topology.MeasureBifiltration.labelCount_comp_embedding_le
#print axioms TDA.Topology.MeasureBifiltration.uniformMeasure_real_comp_embedding_le
#print axioms TDA.Topology.MeasureBifiltration.levyProkhorovDist_uniform_embedding_le
#print axioms TDA.Topology.MeasureBifiltration.levyProkhorovEDist_uniform_embedding_le
#print axioms TDA.Topology.MeasureBifiltration.uniformOutlierInterleaving
#print axioms TDA.Topology.MeasureBifiltration.uniformOutlierInterleaving_left
#print axioms TDA.Topology.MeasureBifiltration.uniformOutlierInterleaving_right
#print axioms TDA.Topology.MeasureBifiltration.uniformMeasure_apply_le_of_label_mem
#print axioms TDA.Topology.MeasureBifiltration.levyProkhorovDist_uniform_le_of_cross_dist_le
#print axioms TDA.Topology.MeasureBifiltration.levyProkhorovEDist_uniform_le_of_cross_dist_le
#print axioms TDA.Topology.MeasureBifiltration.levyProkhorovEDist_uniform_eq_of_cross_dist_eq
#print axioms TDA.Topology.FiniteGromovProkhorov.CommonAmbient.isometry_left
#print axioms TDA.Topology.FiniteGromovProkhorov.CommonAmbient.isometry_right
#print axioms TDA.Topology.FiniteGromovProkhorov.CommonAmbient.symm
#print axioms TDA.Topology.FiniteGromovProkhorov.disjointAmbient
#print axioms TDA.Topology.FiniteGromovProkhorov.landmarkCoordinates
#print axioms TDA.Topology.FiniteGromovProkhorov.landmarkCoordinates_dist
#print axioms TDA.Topology.FiniteGromovProkhorov.coordinatesAmbient
#print axioms TDA.Topology.FiniteGromovProkhorov.CommonAmbient.cost
#print axioms TDA.Topology.FiniteGromovProkhorov.gromovProkhorovEDist
#print axioms TDA.Topology.FiniteGromovProkhorov.gromovProkhorovEDist_le_cost
#print axioms TDA.Topology.FiniteGromovProkhorov.gromovProkhorovEDist_lt_iff
#print axioms TDA.Topology.FiniteGromovProkhorov.CommonAmbient.cost_symm
#print axioms TDA.Topology.FiniteGromovProkhorov.gromovProkhorovEDist_comm
#print axioms TDA.Topology.FiniteGromovProkhorov.coordinatesAmbient_cost
#print axioms TDA.Topology.FiniteGromovProkhorov.gromovProkhorovEDist_le_ambient
#print axioms TDA.Topology.FiniteGromovProkhorov.CommonAmbient.cost_le_one
#print axioms TDA.Topology.FiniteGromovProkhorov.gromovProkhorovEDist_le_one
#print axioms TDA.Topology.FiniteGromovProkhorov.inclusionAmbient
#print axioms TDA.Topology.FiniteGromovProkhorov.gromovProkhorovEDist_embedding_le
#print axioms TDA.Topology.FiniteGromovProkhorov.gromovProkhorovEDist_self
#print axioms TDA.Topology.MeasureBifiltration.faceRegion
#print axioms TDA.Topology.MeasureBifiltration.mem_stage_uniform_iff_large_face
#print axioms TDA.Topology.MeasureBifiltration.stage_uniform_eq_iUnion_large_face
#print axioms TDA.Topology.MeasureBifiltration.isOpen_faceRegion
#print axioms TDA.Topology.MeasureBifiltration.largeFaceCover
#print axioms TDA.Topology.MeasureBifiltration.largeFaceCover_mono
#print axioms TDA.Topology.MeasureBifiltration.subdivision_openCech_le_largeFaceNerve
#print axioms TDA.Topology.MeasureBifiltration.stage_uniform_eq_iUnion_largeFaceCover
#print axioms TDA.Topology.MeasureBifiltration.mem_largeFaceNerve_iff
#print axioms TDA.Topology.MeasureBifiltration.largeFaceNerveBifiltration
#print axioms TDA.Topology.MeasureBifiltration.isOpen_largeFaceCover
#print axioms TDA.Topology.MeasureBifiltration.convex_faceRegion
#print axioms TDA.Topology.MeasureBifiltration.convex_largeFaceCover
#print axioms TDA.Topology.MeasureBifiltration.contractibleSpace_largeFaceCover_intersection
#print axioms TDA.Topology.MeasureBifiltration.levyProkhorovDist_uniform_le_of_isClosed
#print axioms TDA.Topology.FiniteGromovProkhorov.supNormWitness
#print axioms TDA.Topology.FiniteGromovProkhorov.SupNormWitness.interleaving
#print axioms TDA.Topology.FiniteGromovProkhorov.SupNormWitness.interleaving_left
#print axioms TDA.Topology.FiniteGromovProkhorov.SupNormWitness.interleaving_right

-- Finite GP stability of the normalized subdivision-Rips homology consumer (Issue #504).
#print axioms TDA.Topology.FiniteGromovProkhorov.SupNormWitness.largeFaceNerveHomologyInterleaving_left
#print axioms TDA.Topology.FiniteGromovProkhorov.SupNormWitness.largeFaceNerveHomologyInterleaving_right
#print axioms TDA.Topology.FiniteGromovProkhorov.SupNormWitness.homologyInterleaving_left
#print axioms TDA.Topology.FiniteGromovProkhorov.SupNormWitness.homologyInterleaving_right
#print axioms TDA.Topology.FiniteGromovProkhorov.subdivisionRipsHomologyInterleavingDistance_le_gromovProkhorovEDist
#print axioms TDA.Topology.FiniteGromovProkhorov.subdivisionRipsHomologyInterleaving_of_isometric_embedding
#print axioms TDA.Topology.FiniteGromovProkhorov.subdivisionRipsHomologyInterleavingDistance_le_of_interleaving

-- Quotient maps after products with locally compact or proper factors (Issue #706).
#print axioms TDA.Topology.isQuotientMap_prodMap_id_left
#print axioms TDA.Topology.isQuotientMap_prodMap_id_right
#print axioms TDA.Topology.isQuotientMap_prodMap_id_Icc
#print axioms TDA.Topology.isQuotientMap_prodMap_id_of_isProperMap
#print axioms TDA.Topology.isQuotientMap_prodMap_id_of_compactSpace

-- TDA.Topology.QuotientProductExamples: non-Hausdorff and collapsing quotient fixtures.
#print axioms TDA.Topology.Examples.not_t2Space_Prop
#print axioms TDA.Topology.Examples.posMap
#print axioms TDA.Topology.Examples.continuous_posMap
#print axioms TDA.Topology.Examples.isQuotientMap_posMap
#print axioms TDA.Topology.Examples.isQuotientMap_posMap_prodMap_Icc
#print axioms TDA.Topology.Examples.not_t2Space_Prop_prod_Icc
#print axioms TDA.Topology.Examples.triangle
#print axioms TDA.Topology.Examples.triangleMap
#print axioms TDA.Topology.Examples.continuous_triangleMap
#print axioms TDA.Topology.Examples.triangleMap_surjective
#print axioms TDA.Topology.Examples.triangleMap_collapse
#print axioms TDA.Topology.Examples.isQuotientMap_prodMap_triangleMap

-- Finite compact nerves under open thickening.
#print axioms TDA.Topology.exists_pos_nerve_thickening_eq
#print axioms TDA.Topology.exists_pos_common_convex_thickening
#print axioms TDA.Topology.NerveThickeningExamples.path_and_triangle_preserved
#print axioms TDA.Topology.NerveThickeningExamples.duplicate_edge_and_empty_label

-- Realizations, coordinate-star covers, and the triangle boundary inclusion.
#print axioms TDA.Topology.Realization.incl
#print axioms TDA.Topology.Realization.incl_weights
#print axioms TDA.Topology.Realization.incl_id
#print axioms TDA.Topology.Realization.incl_comp
#print axioms TDA.Topology.Realization.isEmbedding_weights
#print axioms TDA.Topology.Realization.coordinateStar
#print axioms TDA.Topology.Realization.isOpen_coordinateStar
#print axioms TDA.Topology.Realization.mem_coordinateStar_iff
#print axioms TDA.Topology.Realization.covers_coordinateStar
#print axioms TDA.Topology.Realization.isEmpty_bot
#print axioms TDA.Topology.Realization.isEmpty_of_isEmpty
#print axioms TDA.Topology.Realization.coordinateStar_eq_empty
#print axioms TDA.Topology.Realization.faceBarycenter
#print axioms TDA.Topology.Realization.faceBarycenter_weights_of_mem
#print axioms TDA.Topology.Realization.faceBarycenter_support
#print axioms TDA.Topology.Realization.interMember_nonempty_iff
#print axioms TDA.Topology.Realization.nerve_coordinateStar
#print axioms TDA.Topology.Realization.contraction
#print axioms TDA.Topology.Realization.contraction_weights
#print axioms TDA.Topology.Realization.contraction_support_subset
#print axioms TDA.Topology.Realization.contractibleSpace_starIntersection
#print axioms TDA.Topology.Realization.pullback_coordinateStar
#print axioms TDA.Topology.Realization.preimage_interMember
#print axioms TDA.Topology.Realization.starNerveInclusion
#print axioms TDA.Topology.Realization.starNerveInclusion_naturality
#print axioms TDA.Topology.RealizationExamples.triangle_star_intersections
#print axioms TDA.Topology.RealizationExamples.triangle_nerve_square
#print axioms TDA.Topology.RealizationExamples.triangle_incl_not_surjective

-- Barycentric realization, mesh bounds and the triangle boundary.
#print axioms TDA.Topology.SubdivisionRealization.Vertex
#print axioms TDA.Topology.SubdivisionRealization.barycenter
#print axioms TDA.Topology.SubdivisionRealization.complex
#print axioms TDA.Topology.SubdivisionRealization.complex_mono
#print axioms TDA.Topology.SubdivisionRealization.vertexPosition
#print axioms TDA.Topology.SubdivisionRealization.realize
#print axioms TDA.Topology.SubdivisionRealization.realize_incl
#print axioms TDA.Topology.SubdivisionRealization.vertexPoint
#print axioms TDA.Topology.SubdivisionRealization.realize_vertexPoint
#print axioms TDA.Topology.SubdivisionRealization.projectStep
#print axioms TDA.Topology.SubdivisionRealization.projectStep_vertexPoint
#print axioms TDA.Topology.SubdivisionRealization.originalFace
#print axioms TDA.Topology.SubdivisionRealization.barycentricProjection
#print axioms TDA.Topology.SubdivisionRealization.projection_incl
#print axioms TDA.Topology.SubdivisionRealization.realize_eq_comp_projection
#print axioms TDA.Topology.SubdivisionRealization.mem_iff_originalFace_mem
#print axioms TDA.Topology.SubdivisionRealization.projection_support
#print axioms TDA.Topology.SubdivisionRealization.projection_support_mem_iff
#print axioms TDA.Topology.SubdivisionRealization.realize_incl_of_agree
#print axioms TDA.Topology.SubdivisionRealization.faceImage
#print axioms TDA.Topology.SubdivisionRealization.closedStarImage
#print axioms TDA.Topology.SubdivisionRealization.isBounded_faceImage
#print axioms TDA.Topology.SubdivisionRealization.isBounded_closedStarImage
#print axioms TDA.Topology.SubdivisionRealization.diam_le
#print axioms TDA.Topology.SubdivisionRealization.eventually_diam_lt
#print axioms TDA.Topology.SubdivisionRealization.diam_eq_zero_of_card_le_one
#print axioms TDA.Topology.SubdivisionRealization.faceImage_eq_of_mem
#print axioms TDA.Topology.SubdivisionRealization.closedStarImage_mono
#print axioms TDA.Topology.SubdivisionRealization.closedStarImage_subset_of_labels
#print axioms TDA.Topology.SubdivisionRealization.unitVertex
#print axioms TDA.Topology.SubdivisionRealization.dist_unitVertex_le_one
#print axioms TDA.Topology.SubdivisionRealization.realize_unitVertex_apply
#print axioms TDA.Topology.SubdivisionMeshExamples.firstCorner
#print axioms TDA.Topology.SubdivisionMeshExamples.firstEdge
#print axioms TDA.Topology.SubdivisionMeshExamples.cornerEdgeFlag
#print axioms TDA.Topology.SubdivisionMeshExamples.edgePoint
#print axioms TDA.Topology.SubdivisionMeshExamples.flagPoint
#print axioms TDA.Topology.SubdivisionMeshExamples.triangle_edge_coordinates
#print axioms TDA.Topology.SubdivisionMeshExamples.triangle_flag_coordinates
#print axioms TDA.Topology.SubdivisionMeshExamples.triangle_flag_closedStar
#print axioms TDA.Topology.SubdivisionRealization.singleton_mem_subdivision
#print axioms TDA.Topology.SubdivisionRealization.flagUnion
#print axioms TDA.Topology.SubdivisionRealization.flagUnion_mem
#print axioms TDA.Topology.SubdivisionRealization.subset_flagUnion
#print axioms TDA.Topology.SubdivisionRealization.originalFace_mem
#print axioms TDA.Topology.SubdivisionRealization.faceLinearOrder
#print axioms TDA.Topology.SubdivisionRealization.vertexLinearOrder
#print axioms TDA.Topology.SubdivisionRealization.vertexNonempty
#print axioms TDA.Topology.SubdivisionRealization.flagUnion_mono
#print axioms TDA.Topology.SubdivisionRealization.originalFace_mono
#print axioms TDA.Topology.SubdivisionRealization.lastVertexLabel
#print axioms TDA.Topology.SubdivisionRealization.iteratedLastVertex
#print axioms TDA.Topology.SubdivisionRealization.iteratedLastVertex_apply
#print axioms TDA.Topology.SubdivisionRealization.lastVertexLabel_mem
#print axioms TDA.Topology.SubdivisionRealization.iteratedLastVertex_naturality
#print axioms TDA.Topology.SubdivisionRealization.isIso_iteratedLastVertex
#print axioms TDA.Topology.SubdivisionRealization.subdivision_mono
#print axioms TDA.Topology.SubdivisionRealization.subdividedFlags
#print axioms TDA.Topology.SubdivisionRealization.flagLastVertex
#print axioms TDA.Topology.SubdivisionRealization.isIso_flagLastVertex
#print axioms TDA.Topology.SubdivisionRealization.flagLastVertex_naturality
#print axioms TDA.Topology.ConvexNerve.coneCarrier
#print axioms TDA.Topology.ConvexNerve.coneCarrier_mono
#print axioms TDA.Topology.ConvexNerve.coneCarrier_apex
#print axioms TDA.Topology.ConvexNerve.exists_contiguous_apexMap
#print axioms TDA.Topology.ConvexNerve.chainHomotopy_of_contiguous_after_lastVertex
#print axioms TDA.Topology.ConvexNerve.exists_least_face
#print axioms TDA.Topology.ConvexNerve.exists_compatibleWitnesses
#print axioms TDA.Topology.ConvexNerve.exists_vertexMap_of_subordinate
#print axioms TDA.Topology.ConvexNerve.exists_compact_witness_patch
#print axioms TDA.Topology.ConvexNerve.vertexPosition_mem_convex
#print axioms TDA.Topology.ConvexNerve.vertexPosition_mem_convexHull
#print axioms TDA.Topology.ConvexNerve.vertexPosition_mem_closedStarImage
#print axioms TDA.Topology.ConvexNerve.exists_subordinate_closedStars
#print axioms TDA.Topology.ConvexNerve.exists_common_labeling
#print axioms TDA.Topology.ConvexNerve.leastFlagFace
#print axioms TDA.Topology.ConvexNerve.leastFlagFace_spec
#print axioms TDA.Topology.ConvexNerve.chainHomotopy_labeling_lastVertex
#print axioms TDA.Topology.ConvexNerve.exists_common_chain_comparisons
#print axioms TDA.Topology.ConvexNerve.isIso_simplicialHomologyIncl
#print axioms TDA.Topology.ConvexNerveInclusionExamples.pathIntervals
#print axioms TDA.Topology.ConvexNerveInclusionExamples.triangleIntervals
#print axioms TDA.Topology.ConvexNerveInclusionExamples.intervals_subset
#print axioms TDA.Topology.ConvexNerveInclusionExamples.intervals_iUnion_eq
#print axioms TDA.Topology.ConvexNerveInclusionExamples.triple_face_difference
#print axioms TDA.Topology.ConvexNerveInclusionExamples.strict_inclusion_isIso
#print axioms TDA.Topology.ConvexNerve.isIso_simplicialHomologyIncl_of_compact
#print axioms TDA.Topology.exists_pos_common_nerve_thickening_eq
#print axioms TDA.Topology.convex_thickening_of_iUnion_eq
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.boxes
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.enlargedBoxes
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.boxes_subset
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.iUnion_boxes_eq
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.nerve_boxes_lt
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.isIso_simplicialHomologyIncl
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.not_isZero_homology_one
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.planeCover
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.boxes_subset_plane
#print axioms TDA.Topology.ConvexNerveInclusionExamples.Annulus.unequal_union_not_isIso

-- Client-statable last-vertex comparisons (#1148): flag label order and client fixtures.
#print axioms TDA.Topology.SubdivisionRealization.flagVertexLinearOrder
#print axioms TDA.Topology.LastVertexClientExamples.iteratedLastVertex_isIso
#print axioms TDA.Topology.LastVertexClientExamples.iteratedLastVertex_one_isIso
#print axioms TDA.Topology.LastVertexClientExamples.flagLastVertex_isIso
#print axioms TDA.Topology.LastVertexClientExamples.flagLastVertex_one_isIso
#print axioms TDA.Topology.LastVertexClientExamples.triangle_lastVertex_one_isIso
#print axioms TDA.Topology.LastVertexClientExamples.labeling_lastVertex_one
#print axioms TDA.Topology.LastVertexClientExamples.common_chain_comparisons
#print axioms TDA.Topology.LastVertexClientExamples.contiguous_apexMap
#print axioms TDA.Topology.LastVertexClientExamples.contiguous_apexMap_flags_one

-- Algebraic core of singular Mayer–Vietoris (#1190, part S1): small chains, short exactness,
-- the connecting map with its sign, flip and naturality, and the iteration quasi-isomorphism
-- criterion.
#print axioms TDA.Topology.subsetIncl
#print axioms TDA.Topology.subsetIncl_apply
#print axioms TDA.Topology.toSSetObjEquiv_map
#print axioms TDA.Topology.simplicesIn
#print axioms TDA.Topology.mem_simplicesIn_iff
#print axioms TDA.Topology.simplicesIn_mono
#print axioms TDA.Topology.simplicesIn_inter
#print axioms TDA.Topology.simplicesIn_univ
#print axioms TDA.Topology.smallSimplices
#print axioms TDA.Topology.mem_smallSimplices_iff
#print axioms TDA.Topology.mono_toSSet_map_subsetIncl
#print axioms TDA.Topology.toSSetSubsetIso
#print axioms TDA.Topology.toSSetSubsetIso_hom_ι
#print axioms TDA.Topology.toSSetSubsetIso_hom_ι_assoc
#print axioms TDA.Topology.range_toSSet_map_eq_simplicesIn
#print axioms TDA.Topology.smallChains
#print axioms TDA.Topology.smallChainsι
#print axioms TDA.Topology.singularChainsSubsetIso
#print axioms TDA.Topology.singularChainsSubsetIso_hom_comp_chainComplexMap_ι
#print axioms TDA.Topology.singularChainsSubsetIso_hom_comp_chainComplexMap_ι_assoc
#print axioms TDA.Topology.mono_chainComplexMap_homOfLE
#print axioms TDA.Topology.mono_chainComplexMap_ι
#print axioms TDA.Topology.mono_smallChainsι
#print axioms TDA.Topology.isPushout_chainComplex
#print axioms TDA.Topology.mvShortComplex
#print axioms TDA.Topology.shortExact_mvShortComplex
#print axioms TDA.Topology.bicartSq_simplicesIn
#print axioms TDA.Topology.isPushout_smallChains
#print axioms TDA.Topology.shortExact_smallChains
#print axioms TDA.Topology.mvShortComplex_δ_eq
#print axioms TDA.Topology.mvShortComplex_δ_flip
#print axioms TDA.Topology.bicartSq_flip
#print axioms TDA.Topology.shortExact_of_bicartSq
#print axioms TDA.Topology.bicartδ
#print axioms TDA.Topology.bicartδ_eq
#print axioms TDA.Topology.bicartδ_flip
#print axioms TDA.Topology.bicartδ_naturality
#print axioms TDA.Topology.quasiIso_of_iterate_mem
#print axioms TDA.Topology.SingularMayerVietorisExamples.pointSimplex
#print axioms TDA.Topology.SingularMayerVietorisExamples.segmentSimplex
#print axioms TDA.Topology.SingularMayerVietorisExamples.pointSimplex_half_mem_inter
#print axioms TDA.Topology.SingularMayerVietorisExamples.pointSimplex_two_mem_small_not_mem_lower
#print axioms TDA.Topology.SingularMayerVietorisExamples.segmentSimplex_not_mem_smallSimplices
#print axioms TDA.Topology.SingularMayerVietorisExamples.lowerRay_union_upperRay
#print axioms TDA.Topology.SingularMayerVietorisExamples.shortExact_rays
#print axioms TDA.Topology.SingularMayerVietorisExamples.neg_ne_self_of_ne_zero
#print axioms TDA.Topology.SingularMayerVietorisExamples.bicartδ_flip_ne
#print axioms TDA.Topology.SingularMayerVietorisExamples.quasiIso_zero_of_homotopy

-- Affine chains on convex subsets of the standard simplex and the subdivision diameter bound
-- (#1190, part S2).
#print axioms TDA.Topology.AffineChains.affineSSet
#print axioms TDA.Topology.AffineChains.affineSSet.mk
#print axioms TDA.Topology.AffineChains.affineSSet.vertices
#print axioms TDA.Topology.AffineChains.affineSSet.vertices_mk
#print axioms TDA.Topology.AffineChains.affineSSet.mk_vertices
#print axioms TDA.Topology.AffineChains.affineSSet.equiv
#print axioms TDA.Topology.AffineChains.affineSSet.map_mk
#print axioms TDA.Topology.AffineChains.affineSSet.δ_mk
#print axioms TDA.Topology.AffineChains.affineSSet.map
#print axioms TDA.Topology.AffineChains.affineSSet.map_app_mk
#print axioms TDA.Topology.AffineChains.cone
#print axioms TDA.Topology.AffineChains.cone_comp_succAbove_zero
#print axioms TDA.Topology.AffineChains.cone_comp_succAbove_succ
#print axioms TDA.Topology.AffineChains.coneMap
#print axioms TDA.Topology.AffineChains.ιChainComplex_coneMap
#print axioms TDA.Topology.AffineChains.ιChainComplex_coneMap_assoc
#print axioms TDA.Topology.AffineChains.augmentation
#print axioms TDA.Topology.AffineChains.ιChainComplex_augmentation
#print axioms TDA.Topology.AffineChains.ιChainComplex_augmentation_assoc
#print axioms TDA.Topology.AffineChains.ιChainComplex_coneMap_d
#print axioms TDA.Topology.AffineChains.coneMap_d
#print axioms TDA.Topology.AffineChains.coneMap_zero_d
#print axioms TDA.Topology.AffineChains.coneMap_comp_chainComplexMap
#print axioms TDA.Topology.AffineChains.coneMap_comp_chainComplexMap_assoc
#print axioms TDA.Topology.AffineChains.realize
#print axioms TDA.Topology.AffineChains.coe_realize_apply
#print axioms TDA.Topology.AffineChains.realize_single
#print axioms TDA.Topology.AffineChains.realize_comp
#print axioms TDA.Topology.AffineChains.coe_realize_cons
#print axioms TDA.Topology.AffineChains.coe_realize_mapsTo
#print axioms TDA.Topology.AffineChains.realize_injective
#print axioms TDA.Topology.AffineChains.toSingular
#print axioms TDA.Topology.AffineChains.toSingular_app_mk
#print axioms TDA.Topology.AffineChains.toSingular_comp
#print axioms TDA.Topology.AffineChains.mono_toSingular
#print axioms TDA.Topology.AffineChains.toSingularChains
#print axioms TDA.Topology.AffineChains.simplexBarycenter
#print axioms TDA.Topology.AffineChains.simplexBarycenter_mem_range
#print axioms TDA.Topology.AffineChains.simplexBarycenter_mapsTo
#print axioms TDA.Topology.AffineChains.position
#print axioms TDA.Topology.AffineChains.position_realize
#print axioms TDA.Topology.AffineChains.position_simplexBarycenter
#print axioms TDA.Topology.AffineChains.position_realize_mem_convexHull
#print axioms TDA.Topology.AffineChains.isBounded_range_position_realize
#print axioms TDA.Topology.AffineChains.diam_range_position_realize
#print axioms TDA.Topology.AffineChains.dist_position_simplexBarycenter_le
#print axioms TDA.Topology.AffineChains.range_realize_subset
#print axioms TDA.Topology.AffineChains.range_realize_comp_subset
#print axioms TDA.Topology.AffineChains.IsSubdivisionSimplex
#print axioms TDA.Topology.AffineChains.IsSubdivisionSimplex.mem_range_realize
#print axioms TDA.Topology.AffineChains.IsSubdivisionSimplex.range_realize_subset
#print axioms TDA.Topology.AffineChains.IsSubdivisionSimplex.diam_le
#print axioms TDA.Topology.AffineChains.IsSubdivisionSimplex.diam_range_realize_le
#print axioms TDA.Topology.AffineChains.IsSubdivisionSimplex.mapsTo
#print axioms TDA.Topology.AffineChains.IsIteratedSubdivisionSimplex
#print axioms TDA.Topology.AffineChains.IsIteratedSubdivisionSimplex.range_realize_subset
#print axioms TDA.Topology.AffineChains.IsIteratedSubdivisionSimplex.diam_range_realize_le
#print axioms TDA.Topology.AffineChains.IsIteratedSubdivisionSimplex.mapsTo
#print axioms TDA.Topology.AffineChainsExamples.cone_boundary_segment
#print axioms TDA.Topology.AffineChainsExamples.triangle
#print axioms TDA.Topology.AffineChainsExamples.isConvexSet_triangle
#print axioms TDA.Topology.AffineChainsExamples.triangleVertex
#print axioms TDA.Topology.AffineChainsExamples.subdivisionTriangle
#print axioms TDA.Topology.AffineChainsExamples.isSubdivisionSimplex_subdivisionTriangle
#print axioms TDA.Topology.AffineChainsExamples.diam_subdivisionTriangle_le
#print axioms TDA.Topology.AffineChainsExamples.diam_iterated_triangle_le

-- Singular barycentric subdivision, its homotopy to the identity and the small-chain hooks
-- (#1190, part S3).
#print axioms TDA.Topology.chainHomotopyOfSucc
#print axioms TDA.Topology.chainHomotopyOfSucc_hom_succ
#print axioms TDA.Topology.AffineChains.d_comp_augmentation
#print axioms TDA.Topology.AffineChains.d_comp_augmentation_assoc
#print axioms TDA.Topology.AffineChains.affineSubdivision
#print axioms TDA.Topology.AffineChains.affineSubdivision_f_zero
#print axioms TDA.Topology.AffineChains.ιChainComplex_affineSubdivision_f_succ
#print axioms TDA.Topology.AffineChains.ιChainComplex_affineSubdivision_f_succ_assoc
#print axioms TDA.Topology.AffineChains.ιChainComplex_affineSubdivision_f_one
#print axioms TDA.Topology.AffineChains.affineSubdivision_comp_chainComplexMap
#print axioms TDA.Topology.AffineChains.ιChainComplex_affineSubdivision_mem_closure
#print axioms TDA.Topology.AffineChains.comp_affineSubdivision_mem_closure
#print axioms TDA.Topology.AffineChains.affineSubdivisionHomotopy
#print axioms TDA.Topology.AffineChains.affineSubdivisionHomotopy_hom_zero
#print axioms TDA.Topology.AffineChains.ιChainComplex_affineSubdivisionHomotopy_hom_succ
#print axioms TDA.Topology.AffineChains.ιChainComplex_affineSubdivisionHomotopy_hom_succ_assoc
#print axioms TDA.Topology.AffineChains.affineSubdivisionHomotopy_hom_comp_chainComplexMap
#print axioms TDA.Topology.modelSimplex
#print axioms TDA.Topology.isConvexSet_modelSimplex
#print axioms TDA.Topology.idSimplex
#print axioms TDA.Topology.modelMap
#print axioms TDA.Topology.modelMap_apply
#print axioms TDA.Topology.range_modelMap_subset
#print axioms TDA.Topology.realize_idSimplex
#print axioms TDA.Topology.toSingular_idSimplex
#print axioms TDA.Topology.ιChainComplex_idSimplex_toSingularChains
#print axioms TDA.Topology.ιChainComplex_idSimplex_toSingularChains_assoc
#print axioms TDA.Topology.map_comp_toSingular
#print axioms TDA.Topology.range_toSingular_le
#print axioms TDA.Topology.singularSubdivision
#print axioms TDA.Topology.ιChainComplex_singularSubdivision_f
#print axioms TDA.Topology.toSingularChains_comp_singularSubdivision
#print axioms TDA.Topology.toSingularChains_comp_singularSubdivision_assoc
#print axioms TDA.Topology.singularSubdivision_f_zero
#print axioms TDA.Topology.singularSubdivision_naturality
#print axioms TDA.Topology.singularSubdivision_naturality_assoc
#print axioms TDA.Topology.singularSubdivisionNatTrans
#print axioms TDA.Topology.singularSubdivisionNatTrans_app
#print axioms TDA.Topology.singularSubdivisionHomotopy
#print axioms TDA.Topology.ιChainComplex_singularSubdivisionHomotopy_hom
#print axioms TDA.Topology.toSingularChains_comp_singularSubdivisionHomotopy_hom
#print axioms TDA.Topology.toSingularChains_comp_singularSubdivisionHomotopy_hom_assoc
#print axioms TDA.Topology.singularSubdivisionHomotopy_hom_naturality
#print axioms TDA.Topology.singularSubdivisionHomotopy_hom_naturality_assoc
#print axioms TDA.Topology.exists_singularSubdivision_f_lift
#print axioms TDA.Topology.exists_singularSubdivisionHomotopy_hom_lift
#print axioms TDA.Topology.simplicesIn_range_le_smallSimplices
#print axioms TDA.Topology.singularSubdivision_f_apply_mem_range_smallChainsι
#print axioms TDA.Topology.singularSubdivisionHomotopy_hom_apply_mem_range_smallChainsι
#print axioms TDA.Topology.SingularSubdivisionExamples.segmentMidpoint
#print axioms TDA.Topology.SingularSubdivisionExamples.simplexBarycenter_idSimplex_one
#print axioms TDA.Topology.SingularSubdivisionExamples.halfSegment
#print axioms TDA.Topology.SingularSubdivisionExamples.halfSegment_apply_zero
#print axioms TDA.Topology.SingularSubdivisionExamples.halfSegment_apply_one
#print axioms TDA.Topology.SingularSubdivisionExamples.singularSubdivision_segment
#print axioms TDA.Topology.SingularSubdivisionExamples.singularSubdivision_segment_d
#print axioms TDA.Topology.SingularSubdivisionExamples.singularSubdivision_segment_naturality

-- Small chains of a cover are quasi-isomorphic to singular chains, and the Mayer–Vietoris long
-- exact sequence (#1190, part S4).
#print axioms TDA.Topology.exists_isIteratedSubdivisionSimplex_subset
#print axioms TDA.Topology.iSup_range_ιChainComplex
#print axioms TDA.Topology.exists_iterate_singularSubdivision_ιChainComplex_mem_range
#print axioms TDA.Topology.exists_iterate_singularSubdivision_mem_range_smallChainsι
#print axioms TDA.Topology.quasiIso_smallChainsι
#print axioms TDA.Topology.mayerVietorisδ
#print axioms TDA.Topology.mayerVietorisInterMap
#print axioms TDA.Topology.mayerVietorisSumMap
#print axioms TDA.Topology.mayerVietorisδ_comp_mayerVietorisInterMap
#print axioms TDA.Topology.mayerVietorisδ_comp_mayerVietorisInterMap_assoc
#print axioms TDA.Topology.mayerVietorisInterMap_comp_mayerVietorisSumMap
#print axioms TDA.Topology.mayerVietorisInterMap_comp_mayerVietorisSumMap_assoc
#print axioms TDA.Topology.mayerVietorisSumMap_comp_mayerVietorisδ
#print axioms TDA.Topology.mayerVietorisSumMap_comp_mayerVietorisδ_assoc
#print axioms TDA.Topology.mayerVietoris_exact_inter
#print axioms TDA.Topology.mayerVietoris_exact_sum
#print axioms TDA.Topology.mayerVietoris_exact_space
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.interior_lowerRay_union_interior_upperRay
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.quasiIso_smallChainsι_rays
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.segmentSimplex_not_small_and_eventually_small
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.mayerVietoris_exact_rays
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.lowerPart
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.upperPart
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.exists_isIteratedSubdivisionSimplex_one_subset

-- The Mayer–Vietoris connecting map: sign and naturality (#1190, part E3a).
#print axioms TDA.Topology.singularChainsSubsetIso_inv_comp_map_inclusion
#print axioms TDA.Topology.singularChainsSubsetIso_hom_comp_homOfLE_comp_smallChainsι
#print axioms TDA.Topology.homologySubsetIso
#print axioms TDA.Topology.smallChainsHomologyIso
#print axioms TDA.Topology.singularHomologyIso
#print axioms TDA.Topology.singularHomologyFunctor_obj_map
#print axioms TDA.Topology.subsetRestrict
#print axioms TDA.Topology.subsetRestrict_apply_val
#print axioms TDA.Topology.subsetRestrict_comp_subsetIncl
#print axioms TDA.Topology.inclusion_comp_subsetRestrict
#print axioms TDA.Topology.mono_ofHom_inclusion
#print axioms TDA.Topology.mono_singularChainComplexFunctor_map
#print axioms TDA.Topology.isIso_homologyMap_smallChainsι
#print axioms TDA.Topology.homologyMap_smallChainsι_comp_mayerVietorisδ
#print axioms TDA.Topology.mayerVietorisδ_eq_bicartδ
#print axioms TDA.Topology.mayerVietorisδ_liftCycles
#print axioms TDA.Topology.mayerVietorisδ_flip
#print axioms TDA.Topology.mayerVietorisδ_naturality
#print axioms TDA.Topology.mayerVietorisInterMap_naturality
#print axioms TDA.Topology.mayerVietorisSumMap_naturality
#print axioms TDA.Topology.MayerVietorisSequenceExamples.lowerPath
#print axioms TDA.Topology.MayerVietorisSequenceExamples.upperPath
#print axioms TDA.Topology.MayerVietorisSequenceExamples.quarterPoint
#print axioms TDA.Topology.MayerVietorisSequenceExamples.threeQuarterPoint
#print axioms TDA.Topology.MayerVietorisSequenceExamples.upperPath_half
#print axioms TDA.Topology.MayerVietorisSequenceExamples.pathChain
#print axioms TDA.Topology.MayerVietorisSequenceExamples.pointChain
#print axioms TDA.Topology.MayerVietorisSequenceExamples.pathChain_d
#print axioms TDA.Topology.MayerVietorisSequenceExamples.pathChain_map
#print axioms TDA.Topology.MayerVietorisSequenceExamples.pathChain_map_d
#print axioms TDA.Topology.MayerVietorisSequenceExamples.pointChain_map
#print axioms TDA.Topology.MayerVietorisSequenceExamples.lowerChain
#print axioms TDA.Topology.MayerVietorisSequenceExamples.upperChain
#print axioms TDA.Topology.MayerVietorisSequenceExamples.interChain
#print axioms TDA.Topology.MayerVietorisSequenceExamples.loop_isCycle
#print axioms TDA.Topology.MayerVietorisSequenceExamples.loop_boundary
#print axioms TDA.Topology.MayerVietorisSequenceExamples.mayerVietorisδ_loop
#print axioms TDA.Topology.MayerVietorisSequenceExamples.halfMap
#print axioms TDA.Topology.MayerVietorisSequenceExamples.halfMap_ne_id
#print axioms TDA.Topology.MayerVietorisSequenceExamples.halfMap_mapsTo_lowerRay
#print axioms TDA.Topology.MayerVietorisSequenceExamples.halfMap_mapsTo_upperRay
#print axioms TDA.Topology.MayerVietorisSequenceExamples.mayerVietoris_naturality_halfMap
#print axioms TDA.Topology.support_multiNerveMap_eq_image
#print axioms TDA.Topology.multiNerveMap_face_image
#print axioms TDA.Topology.projection_multiNerveMap_eq_image
#print axioms TDA.Topology.NerveRelabelClientExamples.fin_three_mem_nerve_relabel
#print axioms TDA.Topology.NerveRelabelClientExamples.bool_mem_nerve_relabel
#print axioms TDA.Topology.NerveRelabelClientExamples.fin_three_interMember_image_subset
#print axioms TDA.Topology.NerveRelabelClientExamples.fin_three_support_multiNerveMap
#print axioms TDA.Topology.NerveRelabelClientExamples.fin_three_multiNerveMap_face
#print axioms TDA.Topology.NerveRelabelClientExamples.fin_three_projection_multiNerveMap
#print axioms TDA.Topology.NerveRelabelClientExamples.fin_four_mem_largeFaceNerve

-- Dual cochains and evaluation on homology.
#print axioms TDA.Topology.DualCochains.moduleDual
#print axioms TDA.Topology.DualCochains.moduleDual_additive
#print axioms TDA.Topology.DualCochains.dualCochainFunctor
#print axioms TDA.Topology.DualCochains.dualCochainFunctor_additive
#print axioms TDA.Topology.DualCochains.dualCochain
#print axioms TDA.Topology.DualCochains.dualCochainMap
#print axioms TDA.Topology.DualCochains.dualCochain_d_apply
#print axioms TDA.Topology.DualCochains.dualCochainMap_f_apply
#print axioms TDA.Topology.DualCochains.dualCochainHomotopy
#print axioms TDA.Topology.DualCochains.dualCochainHomotopyEquiv
#print axioms TDA.Topology.DualCochains.evaluation
#print axioms TDA.Topology.DualCochains.evaluation_apply
#print axioms TDA.Topology.DualCochains.evaluation_naturality
#print axioms TDA.Topology.DualCochains.evaluation_naturality_assoc
#print axioms TDA.Topology.DualCochains.evaluationNatTrans
#print axioms TDA.Topology.DualCochains.evaluation_isIso
#print axioms TDA.Topology.DualCochains.evaluationIso
#print axioms TDA.Topology.DualCochains.evaluationIso_hom
#print axioms TDA.Topology.DualCochains.evaluationNatIso
#print axioms TDA.Topology.DualCochains.quasiIso_dualCochainMap
#print axioms TDA.Topology.DualCochains.dualSequence
#print axioms TDA.Topology.DualCochains.evaluation_comp_connecting
#print axioms TDA.Topology.DualCochains.evaluation_comp_connecting_assoc
#print axioms TDA.Topology.DualCochains.dualSequence_shortExact
#print axioms TDA.Topology.DualCochains.evaluation_connecting_apply
#print axioms TDA.Topology.DualCochains.homologyDualCohomologyEquiv
#print axioms TDA.Topology.DualCochains.homologyDualCohomologyEquiv_apply
#print axioms TDA.Topology.DualCochains.homologyDualCohomologyEquiv_naturality

-- Small singular chains for an indexed family of subsets.
#print axioms TDA.Topology.smallSimplicesCover
#print axioms TDA.Topology.mem_smallSimplicesCover_iff
#print axioms TDA.Topology.smallSimplicesCover_mono
#print axioms TDA.Topology.smallSimplices_eq_smallSimplicesCover
#print axioms TDA.Topology.simplicesIn_range_le_smallSimplicesCover
#print axioms TDA.Topology.range_le_smallSimplicesCover
#print axioms TDA.Topology.smallChainsCover
#print axioms TDA.Topology.smallChainsCoverι
#print axioms TDA.Topology.mono_smallChainsCoverι
#print axioms TDA.Topology.smallChainsCoverMap
#print axioms TDA.Topology.smallChainsCoverMap_comp_ι
#print axioms TDA.Topology.smallChainsCoverMap_comp_ι_assoc
#print axioms TDA.Topology.singularSubdivision_f_apply_mem_range
#print axioms TDA.Topology.singularSubdivisionHomotopy_hom_apply_mem_range
#print axioms TDA.Topology.exists_iterate_singularSubdivision_ιChainComplex_mem_range_cover
#print axioms TDA.Topology.exists_iterate_singularSubdivision_mem_range_smallChainsCoverι
#print axioms TDA.Topology.quasiIso_smallChainsCoverι
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.integerInterval
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.iUnion_interior_integerInterval
#print axioms TDA.Topology.SmallChainsQuasiIsoExamples.quasiIso_smallChainsCoverι_integerInterval
#print axioms TDA.Topology.Realization.isBasis_contractibleOpens
#print axioms TDA.Topology.isBasis_contractibleOpens_of_isOpenEmbedding
#print axioms TDA.Topology.Realization.isBasis_contractibleOpens_of_isOpen

#print axioms TDA.Topology.Realization.metrizableSpace
#print axioms TDA.Topology.paracompactSpace_subtype_of_pseudoMetrizable

-- Directional lower-star subcomplexes and natural singular homology comparison.
#print axioms TDA.Topology.DirectionalLowerStar.mem_labelSubcomplex_iff
#print axioms TDA.Topology.DirectionalLowerStar.range_barycentricMap
#print axioms TDA.Topology.DirectionalLowerStar.faceHeight_le_iff
#print axioms TDA.Topology.DirectionalLowerStar.mem_complex_iff
#print axioms TDA.Topology.DirectionalLowerStar.lowerStarRealizationHomotopyEquiv
#print axioms TDA.Topology.DirectionalLowerStar.lowerStarHomologyComparison
#print axioms TDA.Topology.DirectionalLowerStar.lowerStarHomologyComparison_hom

-- Unit-square comparison fixture.
#print axioms TDA.Topology.DirectionalLowerStarExamples.unitSquare_xPlusY_thresholdOne

-- Additional directional lower-star map and integer comparison results.
#print axioms TDA.Topology.DirectionalLowerStar.lowerStarRealizationHomotopyEquiv_toFun_eq_inclusion
#print axioms TDA.Topology.DirectionalLowerStarExamples.unitSquare_vertices_finite
#print axioms TDA.Topology.DirectionalLowerStarExamples.unitSquare_integerDegreeZeroComparison_maps

-- Sign cells of a finite family of normals and the directional Euler inversion.
#print axioms TDA.Topology.SignCell.mem_equalitySubspace
#print axioms TDA.Topology.SignCell.norm_cellPoint
#print axioms TDA.Topology.SignCell.signPattern_cellPoint
#print axioms TDA.Topology.SignCell.IsCellConstant.apply_cellPoint
#print axioms TDA.Topology.SignCell.cellSum_eq_of_isCellConstant
#print axioms TDA.Topology.SignCell.cellSum_one
#print axioms TDA.Topology.SignCell.cellSum_openHemispheres
#print axioms TDA.Topology.SignCell.cellSum_add
#print axioms TDA.Topology.SignCell.cellSum_const_mul
#print axioms TDA.Topology.SignCell.cellSum_sum
#print axioms TDA.Topology.SignCell.cellSum_eq_finset_sum
#print axioms TDA.Topology.DirectionalLowerStar.complex_eq_of_signPattern_eq
#print axioms TDA.Topology.DirectionalLowerStar.isCellConstant_eulerCurve
#print axioms TDA.Topology.DirectionalLowerStar.signCellEulerSum_eq

-- Sign-cell Euler inversion fixtures.
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_faces
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_space
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_finiteVertex
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_signCellEulerSum_zero
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_signCellEulerSum_one
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_signCellEulerSum_half
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_signCellEulerSum_two
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_eulerCurve_endpoint
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_signCellEulerSum_zero_direct
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSegment_signCellEulerSum_redundant
#print axioms TDA.Topology.DirectionalEulerInversionExamples.originPoint_faces
#print axioms TDA.Topology.DirectionalEulerInversionExamples.originPoint_signCellEulerSum_direct
#print axioms TDA.Topology.DirectionalEulerInversionExamples.mem_unitSquareBoundary_faces
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSquareAC_signCellEulerSum
#print axioms TDA.Topology.DirectionalEulerInversionExamples.unitSquareBoundary_signCellEulerSum
#print axioms TDA.Topology.SignCell.cellWeight_zero
#print axioms TDA.Topology.SignCell.cellWeight_of_ne_zero

-- Support recovery from directional simplicial Betti numbers.
#print axioms TDA.Topology.DirectionalLowerStar.faces_finite
#print axioms TDA.Topology.DirectionalLowerStar.eulerChar_eq_sum_finrank_simplicialHomologyOrderFree
#print axioms TDA.Topology.DirectionalLowerStar.complex_eq_self_of_forall_height_le
#print axioms TDA.Topology.DirectionalLowerStar.space_indicator_eq
#print axioms TDA.Topology.DirectionalLowerStar.space_eq_of_eulerCurve_eq
#print axioms TDA.Topology.DirectionalLowerStar.space_eq_of_finrank_simplicialHomologyOrderFree_eq
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSegment_finrank_simplicialHomologyOrderFree
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSegment_eulerChar_eq_one
#print axioms TDA.Topology.DirectionalBettiInversionExamples.norm_diagonalDirection
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSquare_lowerStar_ne_at_midpoint
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSquare_eulerCurve_midpoint_eq
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSquare_recoveredIndicator_midpoint
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSquare_midpoint_mem_space
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSquareBoundary_recoveredIndicator_midpoint
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSquare_midpoint_notMem_boundary

-- The vertex cover of a realization: deletion and link up to homotopy.
#print axioms TDA.Topology.Realization.vertexComplement
#print axioms TDA.Topology.Realization.mem_vertexComplement_iff
#print axioms TDA.Topology.Realization.isOpen_vertexComplement
#print axioms TDA.Topology.Realization.vertexComplement_union_coordinateStar
#print axioms TDA.Topology.Realization.interior_vertexComplement_union_interior_coordinateStar
#print axioms TDA.Topology.Realization.contractibleSpace_coordinateStar
#print axioms TDA.Topology.Realization.deletionHomotopyEquiv
#print axioms TDA.Topology.Realization.deletionHomotopyEquiv_apply_weights_self
#print axioms TDA.Topology.Realization.deletionHomotopyEquiv_apply_weights_of_ne
#print axioms TDA.Topology.Realization.deletionHomotopyEquiv_symm_apply
#print axioms TDA.Topology.Realization.linkHomotopyEquiv
#print axioms TDA.Topology.Realization.linkHomotopyEquiv_apply_weights_self
#print axioms TDA.Topology.Realization.linkHomotopyEquiv_apply_weights_of_ne
#print axioms TDA.Topology.Realization.linkHomotopyEquiv_symm_apply_weights_self
#print axioms TDA.Topology.Realization.linkHomotopyEquiv_symm_apply_weights_of_ne
#print axioms TDA.Topology.VertexCoverExamples.triangleBoundary
#print axioms TDA.Topology.VertexCoverExamples.mem_triangleBoundary
#print axioms TDA.Topology.VertexCoverExamples.mem_link_triangleBoundary
#print axioms TDA.Topology.VertexCoverExamples.mem_deletion_triangleBoundary
#print axioms TDA.Topology.VertexCoverExamples.triangleBoundary_vertexCover

-- Singular homology of contractible spaces and Mayer–Vietoris dimension counts.
#print axioms TDA.Topology.isIso_singularHomologyFunctor_map_of_homotopyEquiv
#print axioms TDA.Topology.singularHomologyIsoOfHomotopyEquiv
#print axioms TDA.Topology.singularHomologyIsoOfHomotopyEquiv_hom
#print axioms TDA.Topology.isZero_singularHomology_of_contractibleSpace
#print axioms TDA.Topology.isZero_singularHomology_of_isEmpty
#print axioms TDA.Topology.finrank_singularHomology_eq_of_homotopyEquiv
#print axioms TDA.Topology.finrank_singularHomology_zero_of_contractibleSpace
#print axioms TDA.Topology.finiteDimensional_singularHomology_of_contractibleSpace
#print axioms TDA.Topology.epi_mayerVietorisSumMap_zero
#print axioms TDA.Topology.sum_range_finrank_singularHomology_eq_of_le
#print axioms TDA.Topology.sum_range_finrank_singularHomology_of_contractibleSpace
#print axioms TDA.Topology.isZero_singularHomology_zero_of_mayerVietoris
#print axioms TDA.Topology.isZero_singularHomology_succ_of_mayerVietoris
#print axioms TDA.Topology.isZero_singularHomology_of_mayerVietoris
#print axioms TDA.Topology.finiteDimensional_singularHomology_zero_of_mayerVietoris
#print axioms TDA.Topology.finiteDimensional_singularHomology_succ_of_mayerVietoris
#print axioms TDA.Topology.finiteDimensional_singularHomology_of_mayerVietoris
#print axioms TDA.Topology.sum_finrank_singularHomology_of_mayerVietoris
#print axioms TDA.Topology.MayerVietorisEulerExamples.sum_finrank_singularHomology_line
#print axioms TDA.Topology.MayerVietorisEulerExamples.sum_finrank_singularHomology_bool

-- Singular Euler–Poincaré formula for realizations of finite complexes.
#print axioms TDA.Topology.isZero_singularHomology_realization
#print axioms TDA.Topology.finiteDimensional_singularHomology_realization
#print axioms TDA.Topology.sum_finrank_singularHomology_realization
#print axioms TDA.Topology.sum_finrank_singularHomology_realization_eq_sum_finrank_simplicialHomologyOrderFree
#print axioms TDA.Topology.RealizationEulerPoincareExamples.sum_finrank_singularHomology_triangleBoundary
#print axioms TDA.Topology.RealizationEulerPoincareExamples.sum_finrank_singularHomology_filledTriangle

-- Support recovery from singular homology of geometric height sublevels.
#print axioms TDA.Topology.DirectionalLowerStar.bijOn_image_val_faces_labelSubcomplex
#print axioms TDA.Topology.DirectionalLowerStar.finsum_faces_labelSubcomplex
#print axioms TDA.Topology.DirectionalLowerStar.isZero_singularHomology_geometricSublevel
#print axioms TDA.Topology.DirectionalLowerStar.finiteDimensional_singularHomology_geometricSublevel
#print axioms TDA.Topology.DirectionalLowerStar.sum_finrank_singularHomology_geometricSublevel
#print axioms TDA.Topology.DirectionalLowerStar.space_eq_of_finrank_singularHomology_geometricSublevel_eq
#print axioms TDA.Topology.DirectionalLowerStar.space_eq_of_singularHomology_geometricSublevelFiltration_iso
#print axioms TDA.Topology.DirectionalLowerStarExamples.unitSquare_space_eq
#print axioms TDA.Topology.DirectionalBettiInversionExamples.eulerChar_unitSquareAC
#print axioms TDA.Topology.DirectionalBettiInversionExamples.eulerChar_unitSquareBoundary
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSquareBoundary_vertices_finite
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSquareAC_eulerCurve_of_forall_height_le
#print axioms TDA.Topology.DirectionalBettiInversionExamples.unitSquareBoundary_eulerCurve_of_forall_height_le
#print axioms TDA.Topology.DirectionalSingularBettiInversionExamples.unitSquare_geometricSublevel_eq
#print axioms TDA.Topology.DirectionalSingularBettiInversionExamples.unitSquare_finrank_singularHomology_eq
#print axioms TDA.Topology.DirectionalSingularBettiInversionExamples.norm_xDirection
#print axioms TDA.Topology.DirectionalSingularBettiInversionExamples.unitSquare_sum_finrank_singularHomology_geometricSublevel
#print axioms TDA.Topology.DirectionalSingularBettiInversionExamples.unitSquare_finrank_singularHomology_ne_boundary

#print axioms TDA.Topology.DirectionalLowerStar.exists_common_face_card_bound
#print axioms TDA.Topology.DirectionalLowerStarExamples.unitSquareVertex_injective
#print axioms TDA.Topology.DirectionalLowerStarExamples.unitSquare_faces
#print axioms TDA.Topology.finrank_singularHomology_zero_of_pathConnectedSpace
#print axioms TDA.Topology.stdSimplex_restrict_eq_self_of_support_subset

#print axioms TDA.Topology.SignCell.cellSum_openHemispheresIndicator
#print axioms TDA.Topology.SignCell.cellSum_congr_of_norm_eq_one
#print axioms TDA.Topology.DirectionalLowerStar.eulerCurve_eq_of_space_eq
#print axioms TDA.Topology.DirectionalLowerStar.space_eq_of_finrank_singularHomology_geometricSublevel_eq_of_le
#print axioms TDA.Topology.FiniteGromovProkhorov.SupNormWitness.interleaving_left_of_borelSpace
#print axioms TDA.Topology.FiniteGromovProkhorov.SupNormWitness.interleaving_right_of_borelSpace
#print axioms TDA.Topology.exists_eventually_iterate_singularSubdivision_mem_range_smallChainsCoverι
#print axioms TDA.Topology.exists_eventually_iterate_singularSubdivision_mem_range_smallChainsι

#print axioms TDA.Topology.SubdivisionRealization.comp_realize
#print axioms TDA.Topology.PLProjection.abs_sub_le_of_opNorm_le_one
#print axioms TDA.Topology.PLProjection.abs_inner_sub_le_of_norm_eq_one

-- Multinerve refinement maps with caller-supplied decidable equality.
#print axioms TDA.Topology.refinementFaceMapWithDecidableEq
#print axioms TDA.Topology.refinementFaceMapWithDecidableEq_mk
#print axioms TDA.Topology.refinementFaceMapWithDecidableEq_faceMap
#print axioms TDA.Topology.multiNerveMapWithDecidableEq
#print axioms TDA.Topology.support_multiNerveMapWithDecidableEq
#print axioms TDA.Topology.multiNerveMapWithDecidableEq_mk
#print axioms TDA.Topology.refinementFaceMapClassicalTransport
#print axioms TDA.Topology.refinementFaceMapWithDecidableEq_classical
#print axioms TDA.Topology.refinementFaceMapWithDecidableEq_classical_mk
#print axioms TDA.Topology.multiNerveMapWithDecidableEq_mk_classical
#print axioms TDA.Topology.MultiNerveMapDecidableEqExamples.singletonTargetFamily
#print axioms TDA.Topology.MultiNerveMapDecidableEqExamples.mergeDuplicateLabels
#print axioms TDA.Topology.MultiNerveMapDecidableEqExamples.duplicatePairCell
#print axioms TDA.Topology.MultiNerveMapDecidableEqExamples.sourceFace_is_proper
#print axioms TDA.Topology.MultiNerveMapDecidableEqExamples.faceMap_commutes_with_sourceFace
#print axioms TDA.Topology.MultiNerveMapDecidableEqExamples.faceMap_classical_representative
#print axioms TDA.Topology.MultiNerveMapDecidableEqExamples.mergedCell_formula
#print axioms TDA.Topology.MultiNerveMapDecidableEqExamples.mergedCell_support_is_singleton
#print axioms TDA.Topology.MultiNerveMapDecidableEqExamples.mergedCell_has_nonempty_support
#print axioms TDA.Topology.multiNerveMapWithDecidableEq_eq_multiNerveMap
