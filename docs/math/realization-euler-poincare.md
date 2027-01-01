# Euler–Poincaré formula for finite simplicial realizations

## Library conventions used by the statement

The statements and conventions described here are the library's own definitions and derived results.

For `V : Type u`, a `PreAbstractSimplicialComplex V` consists of a set `K.faces` of finite
subsets of `V`, called faces. Every face is nonempty, and every nonempty subset of a face is also
a face. The definition does not require every singleton of `V` to be a face. A point of
`StdSimplex ℝ V` is a finitely supported function `V → ℝ` with nonnegative weights summing to
one. The declaration `TDA.Topology.Realization K` is the subtype of these weight vectors whose
support is a face of `K`. In particular, a complex with no faces has empty realization.

For arbitrary `V`, mathlib gives `StdSimplex ℝ V` the supremum of the coinduced topologies along
`StdSimplex.map f`, for maps `f : ι → V` from finite types `ι : Type u`, each `StdSimplex ℝ ι`
carrying the topology induced from `ι → ℝ`; `Realization K` carries the inherited subtype
topology. Under `[Finite V]`, `TDA.Topology.Realization.isEmbedding_weights`,
for any `K : PreAbstractSimplicialComplex V`, states that `x ↦ x.val.weights` embeds
`Realization K` into `V → ℝ`, so its topology is the subspace topology from these coordinates.

Given `k : Type u` with `[DivisionRing k]`, the coefficient object `ModuleCat.of k k` is the
regular left `k`-module. Write

```text
Hₙ(K; k) :=
  ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
    (TopCat.of (Realization K))
```

This is degree-`n` singular homology of the topological realization with coefficients in `k`.

## Singular Euler–Poincaré formula

Let `V : Type u` be finite, let `K : PreAbstractSimplicialComplex V`, and let `N : ℕ` satisfy
`∀ s ∈ K.faces, s.card ≤ N + 1`. For every division ring `k : Type u`, the integer alternating
sum in the declaration `TDA.Topology.sum_finrank_singularHomology_realization` of the singular
homology dimensions in degrees `0` through `N` is the alternating face count:

```text
∑ n ∈ Finset.range (N + 1), (-1 : ℤ)^n * (Module.finrank k (Hₙ(K; k)) : ℤ)
  = ∑ᶠ s ∈ K.faces, (-1 : ℤ)^(s.card - 1)
```

The degree sum includes both endpoints `0` and `N`; `N` may be any bound meeting the stated
face-size hypothesis. Since `V` is finite, the face count is finite. Each face contributes the
sign determined by its cardinality minus one, its simplicial dimension. No nonempty-face
assumption on `K.faces` is needed.
