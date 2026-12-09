-- Live axiom audit pins for Simplicial. Append new pins here; do not remove existing pins.
import TDA


-- Support-aware simplicial bridge prototype (Issue #13).
#print axioms TDA.Simplicial.chainIncl_id
#print axioms TDA.Simplicial.chainIncl_comp
#print axioms TDA.Simplicial.emptyChain_eq_zero
#print axioms TDA.Simplicial.emptyH0_eq_zero
#print axioms TDA.Simplicial.singletonHigherChain_eq_zero
#print axioms TDA.Simplicial.faceFiniteOfTotalFinite
#print axioms TDA.Simplicial.emptyFaceIsEmpty
#print axioms TDA.Simplicial.singletonFaceZeroSubsingleton
#print axioms TDA.Simplicial.singletonFaceHigherIsEmpty

-- Ordered face boundary (Issue #23).
#print axioms TDA.Simplicial.enumerationAfterDeletion
#print axioms TDA.Simplicial.boundary_single

-- Ordered face square-zero and ordinary chain complex (Issue #39).
#print axioms TDA.Simplicial.boundary_comp_boundary
#print axioms TDA.Simplicial.simplicialChainComplex_X
#print axioms TDA.Simplicial.simplicialChainComplex_d
#print axioms TDA.Simplicial.simplicialChainComplex_d_zero

-- simplicial chain inclusion naturality and chain maps (Issue #86).
#print axioms TDA.Simplicial.simplicialChainIncl
#print axioms TDA.Simplicial.faceIncl_deletedFace
#print axioms TDA.Simplicial.chainIncl_single
#print axioms TDA.Simplicial.boundary_chainIncl
#print axioms TDA.Simplicial.simplicialChainIncl_f
#print axioms TDA.Simplicial.simplicialChainIncl_id
#print axioms TDA.Simplicial.simplicialChainIncl_comp

-- Finite support-aware complex presentations and their exact face conversion (Issue #97).
#print axioms TDA.Simplicial.FiniteComplex.mem_toPre
#print axioms TDA.Simplicial.FiniteComplex.empty_not_mem_faces
#print axioms TDA.Simplicial.FiniteComplex.image_univ_totalFace_val
#print axioms TDA.Simplicial.FiniteComplex.card_totalFace
#print axioms TDA.Simplicial.FiniteComplex.toPre_injective

-- simplicial homology and inclusion (Issue #117).
#print axioms TDA.Simplicial.simplicialHomology
#print axioms TDA.Simplicial.simplicialCycles
#print axioms TDA.Simplicial.simplicialBoundaries
#print axioms TDA.Simplicial.simplicialCycles_zero
#print axioms TDA.Simplicial.simplicialCycles_succ
#print axioms TDA.Simplicial.mem_simplicialBoundaries_iff
#print axioms TDA.Simplicial.simplicialCycleIncl
#print axioms TDA.Simplicial.simplicialCycleIncl_coe
#print axioms TDA.Simplicial.simplicialCycleIncl_id
#print axioms TDA.Simplicial.simplicialCycleIncl_comp
#print axioms TDA.Simplicial.simplicialCycleIncl_toCycles
#print axioms TDA.Simplicial.simplicialBoundaries_le_comap
#print axioms TDA.Simplicial.simplicialQuotientIncl
#print axioms TDA.Simplicial.simplicialQuotientIncl_mkQ
#print axioms TDA.Simplicial.simplicialQuotientIncl_id
#print axioms TDA.Simplicial.simplicialQuotientIncl_comp
#print axioms TDA.Simplicial.simplicialHomologyIncl
#print axioms TDA.Simplicial.simplicialHomologyIncl_id
#print axioms TDA.Simplicial.simplicialHomologyIncl_comp
#print axioms TDA.Simplicial.simplicialHomologyIncl_quotient_naturality
#print axioms TDA.Simplicial.simplicialHomology_bot_zero
#print axioms TDA.Simplicial.simplicialSingletonH0Equiv
#print axioms TDA.Simplicial.simplicialSingletonH0Equiv_symm_one_ne_zero

#print axioms TDA.Simplicial.chainCoordinates_apply
#print axioms TDA.Simplicial.boundaryMatrix_apply
#print axioms TDA.Simplicial.boundaryMatrix_deletedFace
#print axioms TDA.Simplicial.boundaryMatrix_eq_zero_of_not_deletedFace
#print axioms TDA.Simplicial.boundaryMatrix_mulVec
#print axioms TDA.Simplicial.boundaryMatrix_toLin
#print axioms TDA.Simplicial.boundaryMatrix_mul_boundaryMatrix
#print axioms TDA.Simplicial.simplicialChainComplex_d_zero_toMatrix
#print axioms TDA.Simplicial.chainInclusionMatrix_apply
#print axioms TDA.Simplicial.chainInclusionMatrix_mulVec
#print axioms TDA.Simplicial.boundaryMatrix_chainInclusionMatrix

-- Coordinate cycles and incoming boundaries in finite simplicial chains.
#print axioms TDA.Simplicial.coordinateCycles_zero
#print axioms TDA.Simplicial.coordinateCycles_succ
#print axioms TDA.Simplicial.cycleCoordinates_coe
#print axioms TDA.Simplicial.coordinateBoundaryToCycles_coe
#print axioms TDA.Simplicial.mem_coordinateBoundaries_iff
#print axioms TDA.Simplicial.simplicialBoundaries_map_cycleCoordinates
#print axioms TDA.Simplicial.coordinateCycleIncl_coe
#print axioms TDA.Simplicial.cycleCoordinates_naturality
#print axioms TDA.Simplicial.coordinateCycleIncl_boundaryToCycles
#print axioms TDA.Simplicial.coordinateBoundaries_le_comap

-- TDA.Simplicial.FiniteHomology: canonical coordinate quotient and ordinary homology naturality.
#print axioms TDA.Simplicial.coordinateHomology
#print axioms TDA.Simplicial.quotientCoordinates
#print axioms TDA.Simplicial.simplicialHomologyCoordinates
#print axioms TDA.Simplicial.coordinateHomologyIncl
#print axioms TDA.Simplicial.quotientCoordinates_mkQ
#print axioms TDA.Simplicial.simplicialHomologyCoordinates_mkQ
#print axioms TDA.Simplicial.coordinateHomologyIncl_mkQ
#print axioms TDA.Simplicial.quotientCoordinates_naturality
#print axioms TDA.Simplicial.simplicialHomologyCoordinates_naturality
#print axioms TDA.Simplicial.coordinateHomologyIncl_id
#print axioms TDA.Simplicial.coordinateHomologyIncl_comp

-- critical-grade simplicial homology and its canonical finite-index barcode (Issue #146).
#print axioms TDA.Simplicial.simplicialHomology_finiteDimensional

-- one-simplex homology attachment (Issue #183).
#print axioms TDA.Simplicial.SimplexAttachment.inclusion
#print axioms TDA.Simplicial.SimplexAttachment.simplex_mem
#print axioms TDA.Simplicial.SimplexAttachment.faceIncl_injective
#print axioms TDA.Simplicial.SimplexAttachment.newFace_not_range
#print axioms TDA.Simplicial.SimplexAttachment.old_of_ne
#print axioms TDA.Simplicial.SimplexAttachment.old_of_degree_ne
#print axioms TDA.Simplicial.SimplexAttachment.old_face_of_degree_ne
#print axioms TDA.Simplicial.SimplexAttachment.chainIncl_injective
#print axioms TDA.Simplicial.SimplexAttachment.chainIncl_surjective_of_ne
#print axioms TDA.Simplicial.SimplexAttachment.chainIncl_new_coeff
#print axioms TDA.Simplicial.SimplexAttachment.chain_decomposition
#print axioms TDA.Simplicial.SimplexAttachment.chainIncl_range_iff_coeff_zero
#print axioms TDA.Simplicial.SimplexAttachment.cycleIncl_surjective_of_ne
#print axioms TDA.Simplicial.SimplexAttachment.old_cycle_of_included_chain
#print axioms TDA.Simplicial.SimplexAttachment.boundary_new_coeff_zero
#print axioms TDA.Simplicial.SimplexAttachment.boundaries_new_coeff_zero
#print axioms TDA.Simplicial.SimplexAttachment.cycleIncl_surjective_of_coeff_zero
#print axioms TDA.Simplicial.SimplexAttachment.quotientIncl_surjective_of_coeff_zero
#print axioms TDA.Simplicial.SimplexAttachment.new_cycle_class_not_range
#print axioms TDA.Simplicial.SimplexAttachment.quotient_range_sup_birth_span_eq_top
#print axioms TDA.Simplicial.SimplexAttachment.quotientIncl_birth_cokernel_finrank
#print axioms TDA.Simplicial.SimplexAttachment.boundary_reflect_of_ne
#print axioms TDA.Simplicial.SimplexAttachment.quotientIncl_injective_of_ne
#print axioms TDA.Simplicial.SimplexAttachment.quotientIncl_surjective_of_ne
#print axioms TDA.Simplicial.SimplexAttachment.homologyIncl_bijective_of_ne
#print axioms TDA.Simplicial.SimplexAttachment.homologyIncl_injective_of_succ_ne
#print axioms TDA.Simplicial.SimplexAttachment.homologyIncl_surjective_of_quotient
#print axioms TDA.Simplicial.SimplexAttachment.homologyIncl_birth_cokernel_finrank
#print axioms TDA.Simplicial.SimplexAttachment.homologyIncl_birth_generator
#print axioms TDA.Simplicial.SimplexAttachment.oldDeletedFace_incl
#print axioms TDA.Simplicial.SimplexAttachment.attachingBoundary_incl
#print axioms TDA.Simplicial.SimplexAttachment.attachingBoundary_ne_zero
#print axioms TDA.Simplicial.SimplexAttachment.boundary_of_decomposition
#print axioms TDA.Simplicial.SimplexAttachment.boundary_of_chain
#print axioms TDA.Simplicial.SimplexAttachment.attachingQuotientClass_maps_zero
#print axioms TDA.Simplicial.SimplexAttachment.quotientIncl_ker_eq_span_attachingClass
#print axioms TDA.Simplicial.SimplexAttachment.attachingHomologyClass_equiv
#print axioms TDA.Simplicial.SimplexAttachment.homologyIncl_ker_eq_span_attachingClass
#print axioms TDA.Simplicial.SimplexAttachment.homologyIncl_death_kernel_finrank
#print axioms TDA.Simplicial.SimplexAttachment.new_coeff_zero_of_attachingClass_ne_zero
#print axioms TDA.Simplicial.SimplexAttachment.homologyIncl_bijective_of_attachingClass_ne_zero
#print axioms TDA.Simplicial.SimplexAttachment.attachingClass_zero_iff_boundary
#print axioms TDA.Simplicial.SimplexAttachment.attachingClass_ne_zero_of_no_old_coface
#print axioms TDA.Simplicial.SimplexAttachment.birth_cycle_of_attachingClass_zero
#print axioms TDA.Simplicial.SimplexAttachment.isolatedVertexCycle_coeff
#print axioms TDA.Simplicial.SimplexAttachment.isolatedVertex_birth
#print axioms TDA.Simplicial.SimplexAttachment.isolatedVertex_generates
#print axioms TDA.Simplicial.SimplexAttachment.positive_birth
#print axioms TDA.Simplicial.SimplexAttachment.positive_birth_generator
#print axioms TDA.Simplicial.SimplexAttachment.positive_death
#print axioms TDA.Simplicial.SimplexAttachment.chain_decomposition_unique
#print axioms TDA.Simplicial.AttachmentExamples.filled_triangle_H1_birth_and_death
#print axioms TDA.Simplicial.zeroChainSum_single
#print axioms TDA.Simplicial.zeroChainSum_boundary
#print axioms TDA.Simplicial.zeroChainSum_chainIncl
#print axioms TDA.Simplicial.selectedZeroChainSum_single
#print axioms TDA.Simplicial.selectedZeroChainSum_boundary
#print axioms TDA.Simplicial.zeroVertexCycle_not_boundary
#print axioms TDA.Simplicial.vertexCombination_not_boundary_of_selected
#print axioms TDA.Simplicial.zeroShortF_of_no_edges
#print axioms TDA.Simplicial.zeroShortG
#print axioms TDA.Simplicial.finrank_zeroHomology_of_no_edges
#print axioms TDA.Simplicial.finrank_homologyIncl_range_eq_quotientIncl_range
#print axioms TDA.Simplicial.zeroVertexCycle_incl
#print axioms TDA.Simplicial.zeroVertexCycle_incl_not_boundary
#print axioms TDA.Simplicial.finrank_homologyIncl_range_pos_of_vertex
#print axioms TDA.Simplicial.quotientIncl_injective_of_two_vertices_separated
#print axioms TDA.Simplicial.SimplexAttachment.attachingHomologyClass_ne_zero_of_separated_vertices

-- Noninjective simplicial vertex maps.
#print axioms TDA.Simplicial.VertexMap
#print axioms TDA.Simplicial.VertexMap.id
#print axioms TDA.Simplicial.VertexMap.comp
#print axioms TDA.Simplicial.VertexMap.ext
#print axioms TDA.Simplicial.VertexMap.ext_iff
#print axioms TDA.Simplicial.VertexMap.comp_apply
#print axioms TDA.Simplicial.VertexMap.id_apply
#print axioms TDA.Simplicial.VertexMap.id_comp
#print axioms TDA.Simplicial.VertexMap.comp_id
#print axioms TDA.Simplicial.VertexMap.comp_assoc
#print axioms TDA.Simplicial.map_le_iff
#print axioms TDA.Simplicial.VertexMap.map_le_iff

-- Noninjective vertex-map fixtures.
#print axioms TDA.Simplicial.VertexMapExamples.edge_collapse_fixture
#print axioms TDA.Simplicial.VertexMapExamples.permutation_inverse_fixture
#print axioms TDA.Simplicial.VertexMapExamples.ghost_vertices_are_not_forced

-- Contiguity of simplicial vertex maps.
#print axioms TDA.Simplicial.Contiguous
#print axioms TDA.Simplicial.contiguous_refl
#print axioms TDA.Simplicial.Contiguous.symm
#print axioms TDA.Simplicial.Contiguous.precomp
#print axioms TDA.Simplicial.Contiguous.postcomp

-- Apex cones are acyclic (Issue #399).
#print axioms TDA.Simplicial.IsApexCone
#print axioms TDA.Simplicial.isApexCone_top
#print axioms TDA.Simplicial.exists_isApexCone_top
#print axioms TDA.Simplicial.IsApexCone.apexFace
#print axioms TDA.Simplicial.IsApexCone.coneFace
#print axioms TDA.Simplicial.IsApexCone.coneOperator
#print axioms TDA.Simplicial.IsApexCone.coneOperator_single_of_notMem
#print axioms TDA.Simplicial.IsApexCone.coneOperator_single_of_mem
#print axioms TDA.Simplicial.IsApexCone.boundary_coneOperator_add
#print axioms TDA.Simplicial.IsApexCone.boundary_coneOperator_zero
#print axioms TDA.Simplicial.IsApexCone.isZero_simplicialHomology_succ
#print axioms TDA.Simplicial.IsApexCone.finrank_simplicialHomology_zero
#print axioms TDA.Simplicial.isZero_simplicialHomology_top_succ
#print axioms TDA.Simplicial.finrank_simplicialHomology_top_zero

-- Apex-cone fixtures (Issue #399).
#print axioms TDA.Simplicial.ConeExamples.isZero_simplicialHomology_triangle_one
#print axioms TDA.Simplicial.ConeExamples.isZero_simplicialHomology_triangle_two
#print axioms TDA.Simplicial.ConeExamples.finrank_simplicialHomology_triangle_zero
#print axioms TDA.Simplicial.ConeExamples.coneOperator_triangle_face_eq_zero
#print axioms TDA.Simplicial.ConeExamples.boundary_coneOperator_triangle_face
#print axioms TDA.Simplicial.ConeExamples.not_isApexCone_top_one
#print axioms TDA.Simplicial.ConeExamples.not_isApexCone_bot_zero

-- Arbitrary signed vertex maps on chains and homology (Issue #410).
#print axioms TDA.Simplicial.deletedPerm
#print axioms TDA.Simplicial.deletedPerm_succAbove
#print axioms TDA.Simplicial.sign_deletedPerm
#print axioms TDA.Simplicial.tupleFace
#print axioms TDA.Simplicial.orientedTuple
#print axioms TDA.Simplicial.orientedTuple_of_not_injective
#print axioms TDA.Simplicial.orientedTuple_of_injective
#print axioms TDA.Simplicial.orientedTuple_comp_perm
#print axioms TDA.Simplicial.tupleBoundarySum
#print axioms TDA.Simplicial.tupleBoundarySum_comp_perm
#print axioms TDA.Simplicial.tupleBoundarySum_eq_zero_of_adjacent
#print axioms TDA.Simplicial.tupleBoundarySum_eq_zero_of_not_injective
#print axioms TDA.Simplicial.tupleImage_delete_mem
#print axioms TDA.Simplicial.orientedTuple_of_monotone
#print axioms TDA.Simplicial.boundary_orientedTuple
#print axioms TDA.Simplicial.tupleFace_sorted_enumeration
#print axioms TDA.Simplicial.orientedTuple_face
#print axioms TDA.Simplicial.vertexChainMap
#print axioms TDA.Simplicial.vertexChainMap_single
#print axioms TDA.Simplicial.vertexChainMap_orientedTuple
#print axioms TDA.Simplicial.boundary_vertexChainMap
#print axioms TDA.Simplicial.simplicialChainMap
#print axioms TDA.Simplicial.simplicialChainMap_f
#print axioms TDA.Simplicial.vertexChainMap_id
#print axioms TDA.Simplicial.vertexChainMap_comp
#print axioms TDA.Simplicial.simplicialChainMap_id
#print axioms TDA.Simplicial.simplicialChainMap_comp
#print axioms TDA.Simplicial.inclusionVertexMap
#print axioms TDA.Simplicial.vertexChainMap_inclusion
#print axioms TDA.Simplicial.simplicialChainMap_inclusion
#print axioms TDA.Simplicial.simplicialHomologyMap
#print axioms TDA.Simplicial.simplicialHomologyMap_id
#print axioms TDA.Simplicial.simplicialHomologyMap_comp
#print axioms TDA.Simplicial.simplicialHomologyMap_inclusion
#print axioms TDA.Simplicial.vertexChainMap_single_of_not_injective
#print axioms TDA.Simplicial.vertexImageFace
#print axioms TDA.Simplicial.vertexChainMap_single_of_injective
#print axioms TDA.Simplicial.vertexChainMap_vertex
#print axioms TDA.Simplicial.simplicialHomologyClass
#print axioms TDA.Simplicial.simplicialHomologyClass_quotient
#print axioms TDA.Simplicial.simplicialHomologyMap_class
#print axioms TDA.Simplicial.simplicialSingletonH0Equiv_class
#print axioms TDA.Simplicial.VertexChainMapExamples.edge_boundary_nonzero
#print axioms TDA.Simplicial.VertexChainMapExamples.edge_reversal
#print axioms TDA.Simplicial.VertexChainMapExamples.edge_reversal_boundary
#print axioms TDA.Simplicial.VertexChainMapExamples.edge_collapse
#print axioms TDA.Simplicial.VertexChainMapExamples.edge_collapse_boundary
#print axioms TDA.Simplicial.VertexChainMapExamples.triangle_one_pair_collapse
#print axioms TDA.Simplicial.VertexChainMapExamples.triangle_one_pair_boundary
#print axioms TDA.Simplicial.VertexChainMapExamples.triangle_transpositions_compose
#print axioms TDA.Simplicial.VertexChainMapExamples.triangle_second_map_collapses
#print axioms TDA.Simplicial.VertexChainMapExamples.matrix_edge_reversal
#print axioms TDA.Simplicial.VertexChainMapExamples.edge_collapse_simplicialH0
#print axioms TDA.Simplicial.VertexChainMapExamples.ghost_vertex_stays_absent
#print axioms TDA.Simplicial.VertexChainMapExamples.bottom_map_zero
#print axioms TDA.Simplicial.VertexChainMapExamples.empty_ambient_identity
#print axioms TDA.Simplicial.VertexChainMapExamples.proper_inclusion_agrees
#print axioms TDA.Simplicial.VertexChainMapExamples.homology_functor_laws
#print axioms TDA.Simplicial.VertexChainMapExamples.triangle_one_pair_terms
#print axioms TDA.Simplicial.VertexChainMapExamples.triangle_transpositions_image
#print axioms TDA.Simplicial.VertexChainMapExamples.proper_inclusion_missing_vertex
#print axioms TDA.Simplicial.VertexChainMapExamples.matrix_coefficient_noncentral
#print axioms TDA.Simplicial.VertexChainMapExamples.edge_chain_nonzero
#print axioms TDA.Simplicial.VertexChainMapExamples.triangle_composed_collapse
#print axioms TDA.Simplicial.VertexChainMapExamples.empty_ambient_to_singleton
#print axioms TDA.Simplicial.VertexChainMapExamples.triangle_one_pair_boundary_image
#print axioms TDA.Simplicial.Contiguous.prismMap
#print axioms TDA.Simplicial.Contiguous.prismMap_single
#print axioms TDA.Simplicial.Contiguous.boundary_prismMap_zero
#print axioms TDA.Simplicial.Contiguous.boundary_prismMap_succ
#print axioms TDA.Simplicial.Contiguous.chainHomotopy
#print axioms TDA.Simplicial.Contiguous.chainHomotopy_hom_succ
#print axioms TDA.Simplicial.Contiguous.chainHomotopy_hom_eq_zero
#print axioms TDA.Simplicial.Contiguous.simplicialHomologyMap_eq

#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.bottom_cycles_zero
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.edgeVertex_bijective
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.edge_boundary_scalar
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.edge_le_triangle
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.signedUnfilledCoord_not_boundary
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.signedUnfilled_included_boundary
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.signedUnfilled_included_ne_zero
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.singleton_edge_naturality
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.singleton_le_edge
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.singleton_one_not_boundary
#print axioms TDA.Simplicial.InternalFiniteCycleFixtures.unfilled_le_triangle
#print axioms TDA.Simplicial.simplicialHomologyClass_zeroVertexCycle_ne_zero

-- Arbitrary-apex cone and barycentric subdivision homology (Issue #504).
#print axioms TDA.Simplicial.zeroChainCoefficientSum_single
#print axioms TDA.Simplicial.zeroChainCoefficientSum_vertexChainMap
#print axioms TDA.Simplicial.arbitraryApexConeOperator_single
#print axioms TDA.Simplicial.boundary_arbitraryApexConeOperator_add
#print axioms TDA.Simplicial.boundary_arbitraryApexConeOperator_zero
#print axioms TDA.Simplicial.arbitraryApexConeFill_eq_operator
#print axioms TDA.Simplicial.boundary_arbitraryApexConeFill_add
#print axioms TDA.Simplicial.boundary_arbitraryApexConeFill_zero
#print axioms TDA.Simplicial.boundary_arbitraryApexConeFill_add_of_closed
#print axioms TDA.Simplicial.boundary_arbitraryApexConeFill_zero_of_closed
#print axioms TDA.Simplicial.barycentricSubdivisionChainMap_f
#print axioms TDA.Simplicial.barycentricSubdivisionChainMap_lastVertex_eq_id
#print axioms TDA.Simplicial.lastVertexChainMap_f
#print axioms TDA.Simplicial.lastVertex_of_nonempty
#print axioms TDA.Simplicial.lastVertexHomologyMap_naturality
#print axioms TDA.Simplicial.barycentricHomologyIso_naturality
#print axioms TDA.Simplicial.simplicialHomologyMap_eq_of_prismAdmissible
#print axioms TDA.Simplicial.arbitraryApexConeFill_zero
#print axioms TDA.Simplicial.Contiguous.prismAdmissible
#print axioms TDA.Simplicial.simplicialHomologyIncl_isIso_of_eq
#print axioms TDA.Simplicial.isZero_simplicialHomology_bot

-- Degree-zero α–Čech comparison.
#print axioms TDA.Simplicial.simplicialHomologyIncl_zero_isIso_of_edge_reachable

-- Elementary collapses of simplicial complexes (Issue #1044).
#print axioms TDA.Simplicial.IsFreePair
#print axioms TDA.Simplicial.deletion
#print axioms TDA.Simplicial.mem_deletion
#print axioms TDA.Simplicial.deletion_le
#print axioms TDA.Simplicial.IsFreePair.mem_deletion_iff
#print axioms TDA.Simplicial.ElementaryCollapsesTo
#print axioms TDA.Simplicial.IsFreePair.elementaryCollapsesTo
#print axioms TDA.Simplicial.ElementaryCollapsesTo.lt
#print axioms TDA.Simplicial.CollapsesTo
#print axioms TDA.Simplicial.CollapsesTo.le

-- Homology of collapses (Issue #1060, unit 1).
#print axioms TDA.Simplicial.IsFreePair.card_upper
#print axioms TDA.Simplicial.IsFreePair.collapseRetraction
#print axioms TDA.Simplicial.IsFreePair.simplicialChainIncl_comp_collapseRetraction
#print axioms TDA.Simplicial.IsFreePair.collapseHomotopyEquiv
#print axioms TDA.Simplicial.IsFreePair.collapseHomotopyEquiv_hom
#print axioms TDA.Simplicial.IsFreePair.collapseHomotopyEquiv_inv
#print axioms TDA.Simplicial.IsFreePair.isIso_simplicialHomologyIncl
#print axioms TDA.Simplicial.ElementaryCollapsesTo.isIso_simplicialHomologyIncl
#print axioms TDA.Simplicial.CollapsesTo.isIso_simplicialHomologyIncl
#print axioms TDA.Simplicial.CollapsesTo.simplicialHomologyIso
#print axioms TDA.Simplicial.CollapsesTo.simplicialHomologyIso_hom

-- Collapse certificates on face tables (Issue #1060, unit 2).
#print axioms TDA.Simplicial.IsFreePairTable
#print axioms TDA.Simplicial.instDecidableIsFreePairTable
#print axioms TDA.Simplicial.collapseTable
#print axioms TDA.Simplicial.runSteps
#print axioms TDA.Simplicial.checkSteps
#print axioms TDA.Simplicial.checkSteps_eq_true_iff
#print axioms TDA.Simplicial.eq_of_checkSteps
#print axioms TDA.Simplicial.checkSteps_nil
#print axioms TDA.Simplicial.checkSteps_cons
#print axioms TDA.Simplicial.isFreePair_iff_isFreePairTable
#print axioms TDA.Simplicial.mem_deletion_iff_mem_collapseTable
#print axioms TDA.Simplicial.collapsesTo_of_checkSteps
#print axioms TDA.Simplicial.exists_checkSteps_of_collapsesTo
#print axioms TDA.Simplicial.collapsesTo_iff_exists_checkSteps
#print axioms TDA.Simplicial.FiniteComplex.collapsesTo_of_checkSteps
#print axioms TDA.Simplicial.CollapseCertificateExamples.triangle
#print axioms TDA.Simplicial.CollapseCertificateExamples.alphaTable
#print axioms TDA.Simplicial.CollapseCertificateExamples.tetrahedron
#print axioms TDA.Simplicial.CollapseCertificateExamples.simplex4
#print axioms TDA.Simplicial.CollapseCertificateExamples.twoTriangles
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_triangle_alphaTable
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_triangle_vertex
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_tetrahedron_vertex
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_simplex4_vertex
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_triangle_spine
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_twoTriangles_extra_coface
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_alphaTable_not_mem
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_triangle_reversed
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_triangle_codim_two
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_triangle_wrong_order
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_triangle_wrong_endpoint
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_triangle_nil
#print axioms TDA.Simplicial.CollapseCertificateExamples.checkSteps_triangle_repeated
#print axioms TDA.Simplicial.CollapseCertificateExamples.top_collapsesTo_vertex
#print axioms TDA.Simplicial.simplicialHomologyIncl_zero_isIso_of_edge_reachable_of_ring
#print axioms TDA.Simplicial.CollapseCertificateExamples.hollowTriangle
#print axioms TDA.Simplicial.CollapseCertificateExamples.hollowComplex
#print axioms TDA.Simplicial.CollapseCertificateExamples.pointComplex
#print axioms TDA.Simplicial.CollapseCertificateExamples.hollowTriangle_no_free_pair
#print axioms TDA.Simplicial.CollapseCertificateExamples.hollowComplex_no_free_pair
#print axioms TDA.Simplicial.CollapseCertificateExamples.hollowComplex_not_collapsesTo_point
#print axioms TDA.Simplicial.exists_flag_extrema
#print axioms TDA.Simplicial.orderEmbOfFin_pair_zero
#print axioms TDA.Simplicial.orderEmbOfFin_pair_one
#print axioms TDA.Simplicial.deletedFace_val
#print axioms TDA.Simplicial.deletedFace_val_pair_zero
#print axioms TDA.Simplicial.deletedFace_val_pair_one
#print axioms TDA.Simplicial.SimplexAttachment.oldDeletedFace_val
#print axioms TDA.Simplicial.SimplexAttachment.oldDeletedFace_val_pair_zero
#print axioms TDA.Simplicial.SimplexAttachment.oldDeletedFace_val_pair_one
#print axioms TDA.Simplicial.forall_mem_deletedFace_zero_iff_one
#print axioms TDA.Simplicial.SimplexAttachment.attachingHomologyClass_ne_zero_of_separated_edge
#print axioms TDA.Simplicial.quotientIncl_injective_of_separated_vertices
#print axioms TDA.Simplicial.SimplexAttachmentClientExamples.oldDeletedFace_zero
#print axioms TDA.Simplicial.SimplexAttachmentClientExamples.oldDeletedFace_one
#print axioms TDA.Simplicial.SimplexAttachmentClientExamples.attachingHomologyClass_ne_zero
#print axioms TDA.Simplicial.SimplexAttachmentClientExamples.attachingHomologyClass_ne_zero_of_vertices
#print axioms TDA.Simplicial.VertexMap.map_face_image
#print axioms TDA.Simplicial.VertexMapClientExamples.fin_three_map_face
#print axioms TDA.Simplicial.VertexMapClientExamples.fin_three_map_le_iff
#print axioms TDA.Simplicial.VertexMapClientExamples.fin_three_vertexMap_map_le_iff
#print axioms TDA.Simplicial.simplicialHomologyIso_of_linearOrder
#print axioms TDA.Simplicial.simplicialHomologyMap_comp_iso_of_linearOrder
#print axioms TDA.Simplicial.simplicialHomologyOrderFree
#print axioms TDA.Simplicial.simplicialHomologyOrderFreeIso
#print axioms TDA.Simplicial.simplicialHomologyMapOrderFree
#print axioms TDA.Simplicial.simplicialHomologyMapOrderFree_iso_naturality
#print axioms TDA.Simplicial.finrank_simplicialHomologyOrderFree_eq
#print axioms TDA.Simplicial.finrank_simplicialHomologyOrderFree_top_zero
#print axioms TDA.Simplicial.HomologyOrderFreeClientExamples.plane_finrank_top_zero
#print axioms TDA.Simplicial.HomologyOrderFreeClientExamples.plane_homologyOrderFree_nonempty_iso
#print axioms TDA.Simplicial.HomologyOrderFreeClientExamples.plane_homology_nonempty_iso_of_orders
#print axioms TDA.Simplicial.HomologyOrderFreeClientExamples.plane_homologyMapOrderFree_naturality
#print axioms TDA.Simplicial.HomologyOrderFreeClientExamples.universes_finrank_top_zero
#print axioms TDA.Simplicial.HomologyOrderFreeClientExamples.universes_homologyMapOrderFree_naturality

-- Graph complexes and their ordinary H₀ component model.
#print axioms TDA.Simplicial.Graph.complex
#print axioms TDA.Simplicial.Graph.complex_mono
#print axioms TDA.Simplicial.Graph.vertex
#print axioms TDA.Simplicial.Graph.edgeEnds
#print axioms TDA.Simplicial.Graph.edgeEnds_range
#print axioms TDA.Simplicial.Graph.edgeEnds_pair
#print axioms TDA.Simplicial.Graph.edgeEnds_mem
#print axioms TDA.Simplicial.Graph.edgeEnds_ne
#print axioms TDA.Simplicial.Graph.edgeEnds_adj
#print axioms TDA.Simplicial.Graph.homologyComponentEquiv
#print axioms TDA.Simplicial.Graph.homologyComponentEquiv_vertex
#print axioms TDA.Simplicial.Graph.finrank_homology_eq_card_connectedComponent
#print axioms TDA.Simplicial.Graph.finrank_homologyIncl_range_eq_card_connectedComponent

-- Generic degree-zero chain computations for edge paths.
#print axioms TDA.Simplicial.edgeEnds
#print axioms TDA.Simplicial.vertexChain
#print axioms TDA.Simplicial.face_eq_endpoints
#print axioms TDA.Simplicial.signed_boundary_edge
#print axioms TDA.Simplicial.signed_path_boundary
#print axioms TDA.Simplicial.Graph.complex_eq_mathlib_ofSimpleGraph
#print axioms TDA.Simplicial.Graph.edge_pair_mem
#print axioms TDA.Simplicial.cycleIncl_zero_bijective

-- Finite forest edge and component cardinality.
#print axioms SimpleGraph.IsAcyclic.card_edgeSet_add_card_connectedComponent

-- Finite, tie-aware Kruskal edge counts and their H₀ rank interpretation.
#print axioms TDA.Simplicial.Graph.acceptedGraph_adj_iff
#print axioms TDA.Simplicial.Graph.acceptedGraph_mono
#print axioms TDA.Simplicial.Graph.acceptedGraph_le
#print axioms TDA.Simplicial.Graph.acceptedGraph_card_edgeSet
#print axioms TDA.Simplicial.Graph.weightThresholdGraph_adj_iff
#print axioms TDA.Simplicial.Graph.weightThresholdGraph_mono
#print axioms TDA.Simplicial.Graph.weightThresholdGraph_eq_acceptedGraph_filter
#print axioms TDA.Simplicial.Graph.kruskalGraph_isAcyclic
#print axioms TDA.Simplicial.Graph.kruskalGraph_reachable_iff
#print axioms TDA.Simplicial.Graph.kruskalGraph_connected
#print axioms TDA.Simplicial.Graph.kruskalAccepted_filter_card_add_threshold_component_card
#print axioms TDA.Simplicial.Graph.weightThresholdGraph_eq_thresholdGraph
#print axioms TDA.Simplicial.Graph.weightThresholdGraph_complex_eq_sublevel
#print axioms TDA.Simplicial.Graph.thresholdSublevelH0Rank_eq_card
#print axioms TDA.Simplicial.Graph.edgeSetWeightFilter_sublevelH0Rank_eq_card

-- Barcode multiplicities and the minimum-spanning-tree identity (Issue #1415).
#print axioms TDA.Simplicial.Graph.kruskalAccepted_card
#print axioms TDA.Simplicial.Graph.connectedComponentNatCardEqOne
#print axioms TDA.Simplicial.Graph.kruskalThreshold_component_count
#print axioms TDA.Simplicial.Graph.kruskalThreshold_component_count_drop_at_weight
#print axioms TDA.Simplicial.Graph.kruskalH0Barcode
#print axioms TDA.Simplicial.Graph.kruskalH0Barcode_finitePart
#print axioms TDA.Simplicial.Graph.dgm_edgeSetWeightFilter_eq_kruskalH0Barcode
#print axioms TDA.Simplicial.Graph.totalPersistence_one_eq_kruskalAccepted_weight
#print axioms TDA.Simplicial.Graph.spanningTreeWeight
#print axioms TDA.Simplicial.Graph.spanningTreeWeight_eq_edgeFinset_sum
#print axioms TDA.Simplicial.Graph.kruskalGraph_le
#print axioms TDA.Simplicial.Graph.kruskalGraph_weight_eq_accepted_sum
#print axioms TDA.Simplicial.Graph.kruskalGraph_weight_le
#print axioms TDA.Simplicial.Graph.kruskalGraph_isMinimumSpanningTree
#print axioms TDA.Simplicial.Graph.totalPersistence_one_eq_mst_weight
#print axioms TDA.Simplicial.Graph.totalPersistence_one_le_spanningTreeWeight
#print axioms TDA.Simplicial.Graph.Examples.Triangle.triangle_edge_weights
#print axioms TDA.Simplicial.Graph.Examples.Triangle.triangleWeight_nonneg
#print axioms TDA.Simplicial.Graph.Examples.Triangle.triangle_1_1_2
#print axioms TDA.Simplicial.Graph.Examples.ZeroWeight.zeroWeight_edges_produce_no_finite_bar
#print axioms TDA.Simplicial.Graph.acceptedGraph_edgeSet

#print axioms TDA.Simplicial.Graph.cayleyPruferEquiv
#print axioms TDA.Simplicial.Graph.completeGraphEdgeSetEquiv
#print axioms TDA.Simplicial.Graph.cayleyTree_count_one
#print axioms TDA.Simplicial.Graph.cayleyTree_count
#print axioms TDA.Simplicial.Graph.cayleyTree_count_finset
#print axioms TDA.Simplicial.Graph.cayleyTree_completeGraphEdgeSet_count
#print axioms TDA.Simplicial.Graph.cayleyTree_count_two
#print axioms TDA.Simplicial.Graph.cayleyTree_count_three
#print axioms TDA.Simplicial.Graph.cayleyTree_count_four
#print axioms TDA.Simplicial.Graph.completeGraphEdgeSetEquiv_apply
#print axioms TDA.Simplicial.Graph.mem_completeGraphEdgeSetEquiv_symm

-- Finite spanning-subgraph component counts and their integral.
#print axioms TDA.Simplicial.Graph.integral_pow_mul_one_sub_pow
#print axioms TDA.Simplicial.Graph.componentCountContribution
#print axioms TDA.Simplicial.Graph.componentCountPolynomial
#print axioms TDA.Simplicial.Graph.componentCountOracle
#print axioms TDA.Simplicial.Graph.componentCountLayerTotal
#print axioms TDA.Simplicial.Graph.componentCountLayerMean
#print axioms TDA.Simplicial.Graph.componentCountPolynomial_eval
#print axioms TDA.Simplicial.Graph.componentCountPolynomial_integral_eq_oracle
#print axioms TDA.Simplicial.Graph.componentCountOracle_eq_sum_layerMeans
#print axioms TDA.Simplicial.Graph.componentCountOracle_of_card_edgeSet_eq_zero
#print axioms TDA.Simplicial.Graph.Examples.componentCountOracle_completeGraph_fin_one
#print axioms TDA.Simplicial.Graph.Examples.componentCountOracle_completeGraph_fin_two
#print axioms TDA.Simplicial.Graph.Examples.componentCountOracle_completeGraph_fin_three

-- Independent uniform edge weights: threshold patterns, MST and finite H₀ expectations.
#print axioms TDA.Simplicial.Graph.uniformWeightMeasure
#print axioms TDA.Simplicial.Graph.uniformWeightMeasure_isProbabilityMeasure
#print axioms TDA.Simplicial.Graph.uniformWeightMeasure_pi
#print axioms TDA.Simplicial.Graph.uniformWeightMeasure_cube
#print axioms TDA.Simplicial.Graph.ae_uniformWeightMeasure_mem_Icc
#print axioms TDA.Simplicial.Graph.thresholdEdgePattern
#print axioms TDA.Simplicial.Graph.mem_thresholdEdgePattern
#print axioms TDA.Simplicial.Graph.measurableSet_thresholdEdgePattern_prod
#print axioms TDA.Simplicial.Graph.measurableSet_thresholdEdgePattern
#print axioms TDA.Simplicial.Graph.thresholdEdgePattern_eq_inter_cube
#print axioms TDA.Simplicial.Graph.uniformWeightMeasure_thresholdEdgePattern
#print axioms TDA.Simplicial.Graph.uniformWeightMeasure_real_thresholdEdgePattern
#print axioms TDA.Simplicial.Graph.intervalIntegral_zero_one_ite_lt
#print axioms TDA.Simplicial.Graph.thresholdComponentExcess
#print axioms TDA.Simplicial.Graph.thresholdComponentExcess_nonneg
#print axioms TDA.Simplicial.Graph.thresholdComponentExcess_le
#print axioms TDA.Simplicial.Graph.intervalIntegral_thresholdComponentExcess_eq_mst_weight
#print axioms TDA.Simplicial.Graph.weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern
#print axioms TDA.Simplicial.Graph.thresholdComponentExcess_eq_componentCountContribution
#print axioms TDA.Simplicial.Graph.measurable_thresholdComponentExcess
#print axioms TDA.Simplicial.Graph.integrable_thresholdComponentExcess
#print axioms TDA.Simplicial.Graph.integral_thresholdComponentExcess_eq_eval_componentCountPolynomial
#print axioms TDA.Simplicial.Graph.clampUnitWeight
#print axioms TDA.Simplicial.Graph.clampUnitWeight_nonneg
#print axioms TDA.Simplicial.Graph.clampUnitWeight_le_one
#print axioms TDA.Simplicial.Graph.clampUnitWeight_eq_self
#print axioms TDA.Simplicial.Graph.ae_clampUnitWeight_eq_self
#print axioms TDA.Simplicial.Graph.integrable_mst_weight
#print axioms TDA.Simplicial.Graph.integral_mst_weight_eq_integral_thresholdComponentExcess
#print axioms TDA.Simplicial.Graph.integral_mst_weight_eq_componentCountOracle
#print axioms TDA.Simplicial.Graph.integrable_totalPersistence_one
#print axioms TDA.Simplicial.Graph.integral_totalPersistence_one_eq_componentCountOracle
#print axioms TDA.Simplicial.Graph.Examples.integral_mst_weight_completeGraph_fin_one
#print axioms TDA.Simplicial.Graph.Examples.integral_mst_weight_completeGraph_fin_two
#print axioms TDA.Simplicial.Graph.Examples.integral_mst_weight_completeGraph_fin_three
#print axioms TDA.Simplicial.Graph.Examples.integral_totalPersistence_one_completeGraph_fin_one
#print axioms TDA.Simplicial.Graph.Examples.integral_totalPersistence_one_completeGraph_fin_two
#print axioms TDA.Simplicial.Graph.Examples.integral_totalPersistence_one_completeGraph_fin_three
