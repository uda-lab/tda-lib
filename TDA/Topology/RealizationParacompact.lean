import TDA.Topology.RealizationContractibleBasis
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Metrizability of finite realizations

The barycentric coordinate embedding gives a compatible metric topology on a realization
with finitely many vertex labels. Its open subspaces inherit metrizability and paracompactness.
-/

open TopologicalSpace TDA.Simplicial

namespace TDA.Topology

/-- The barycentric coordinate embedding makes a realization with finite labels metrizable. -/
instance Realization.metrizableSpace {V : Type*} [Finite V] (K : PreAbstractSimplicialComplex V) :
    MetrizableSpace (Realization K) :=
  Realization.isEmbedding_weights.metrizableSpace

/-- Every subspace of a pseudometrizable space is paracompact. -/
theorem paracompactSpace_subtype_of_pseudoMetrizable {Y : Type*} [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] (s : Set Y) : ParacompactSpace s := by
  letI := pseudoMetrizableSpacePseudoMetric Y
  infer_instance

end TDA.Topology
