# Simplicial homology and persistence

`TDA.Simplicial.simplicialChainComplex` is the ordinary, unaugmented chain
complex on the nonempty faces of a `PreAbstractSimplicialComplex` in one
linearly ordered vertex type. Its incoming differential at degree `n` is the
signed deletion boundary `boundary K R n : C_(n+1) → C_n`; its outgoing
degree-zero differential is zero. Coefficients form an arbitrary, possibly
noncommutative ring, and chains are left modules.

`simplicialHomology K R n` is the homology of that chain complex.
`simplicialCycles` is the kernel of its degree-`n` outgoing map, and
`simplicialBoundaries` is the range of the incoming map **inside** that kernel.
Thus the concrete quotient is `Z_n / B_n`. The pre-existing
`homologyKernelQuotient` identifies this quotient with categorical homology.
An inclusion of subcomplexes in the same ambient order sends a face
chain to the identical face chain in the larger complex. The resulting cycle
map preserves boundaries and yields `simplicialQuotientIncl` through
`Submodule.mapQ`. The naturality theorem identifies this map with the map on
homology induced by `simplicialChainIncl`.

The short-complex source for this construction is pinned mathlib's
[`HomologicalComplex.sc` and `homologyMap`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean),
[`moduleCatToCycles` and `moduleCatHomologyIso`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Homology/ShortComplex/ModuleCat.lean),
[`LeftHomologyMapData.homologyMap_comm`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Homology/ShortComplex/Homology.lean),
[`LeftHomologyData.ofZeros`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Homology/ShortComplex/LeftHomology.lean),
and [`Submodule.mapQ`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Basic.lean).
The imported [chain inclusion](../../TDA/Simplicial/Inclusion.lean)
provides the signed boundary square. No separate generic homology foundation
is introduced.

The bottom complex has zero face chains. A singleton complex has one
degree-zero face and no edges. Applying `LeftHomologyData.ofZeros` to their
degree-zero short complexes gives zero bottom homology and a
cross-universe linear equivalence from singleton H₀ to `R`. The equivalence
uses the coefficient of the unique vertex, so the vertex class of coefficient
`a` maps to `a`. Nonzero claims require `Nontrivial R`.

For a preorder-indexed simplicial filtration, monotonicity supplies a
same-ambient inclusion at every arrow. `simplicialHomologyPModule` uses the
resulting homology map in the forward direction. This construction makes no
barcode, rank, finite-dimensionality, reduced-homology, or arbitrary vertex-map
claim.

The persistence-module conventions are given in
[multiparameter-foundations.md](multiparameter-foundations.md#library-conventions-used-by-the-statement).

## Library conventions used by the statement

All statements in this section are the library's own definitions and derived results.

### Homology and the choice of vertex order

Let `V : Type u` be any vertex type, `K : PreAbstractSimplicialComplex V`,
`R : Type v` a ring and `n : ℕ`. The universes `u` and `v` are independent.
`simplicialHomologyOrderFree K R n` is the ordinary homology in
`ModuleCat.{max u v} R` for the internally chosen linear order
`IsWellOrder.linearOrder WellOrderingRel` on `V`. The relation `WellOrderingRel`
is the classical well-order of `V` supplied by choice. For any supplied
`LinearOrder V`, `simplicialHomologyOrderFreeIso K R n` identifies
`simplicialHomologyOrderFree K R n ≅ simplicialHomology K R n`. This is
`simplicialHomologyIso_of_linearOrder` from the chosen order to the supplied
one. Its forward and inverse morphisms are induced by the identity vertex map
in the two directions.

For any `V` with a supplied `LinearOrder V`, any `K` as above, any field
`k : Type v` and every `n : ℕ`, `TDA.Simplicial.finrank_simplicialHomologyOrderFree_eq`
states

```text
Module.finrank k (simplicialHomologyOrderFree K k n) =
  Module.finrank k (simplicialHomology K k n)
```

The equality applies to arbitrary complexes and uses `Module.finrank` at
every dimension, including for infinite-dimensional homology.

### Ordered deletion and boundary

Fix a single linear order on `V : Type u` and a complex
`K : PreAbstractSimplicialComplex V`. Write `D_m(s,i)` for
`deletedFace K m s i`. For each `m : ℕ`, `s : Face K (m + 1)` and
`i : Fin (m + 2)`, let `e` be the increasing enumeration of the underlying
finite set of `s`. The vertex `e(i)` belongs to `s`. Erasing it gives a subset
of `s` of cardinality `(m + 2) − 1 = m + 1 > 0`. This set is nonempty and is
a face of `K` by the relative lower-set property. Thus `D_m(s,i)` has type
`Face K m`. For any proof of the erased set's cardinality `m + 1`,
`enumerationAfterDeletion` says that its increasing enumeration at each
`j : Fin (m + 1)` is `e(i.succAbove j)`.

For any `m : ℕ`, `swapDeletion m` acts on `Fin (m + 2) × Fin (m + 1)` by
`(i,j) ↦ (i.succAbove j, j.predAbove i)`. The first coordinate lifts `j`
to a position skipping `i`. The second is the adjusted position of `i`
after the lifted vertex is erased. On natural-number positions it is `i − 1`
if `j < i`, and `i` otherwise. For every pair `x` in that product,
`swapDeletion_involutive` gives `swapDeletion m (swapDeletion m x) = x`
and `swapDeletion_ne` gives `swapDeletion m x ≠ x`. These three
declarations depend only on the finite index types and `m`.

For each `n : ℕ`, `s : Face K (n + 2)`, `i : Fin (n + 3)` and
`j : Fin (n + 2)`, `deletedFace_twice` gives the following equality in `Face K n`.

```text
D_n(D_(n+1)(s,i),j) = D_n(D_(n+1)(s,i.succAbove j),j.predAbove i)
```

Writing `a = e(i)` and `b = e(i.succAbove j)` in the increasing enumeration
of this `s`, the underlying finite sets are obtained by erasing `a` and then
`b`, or `b` and then `a`. For each `z : V`, their membership propositions
reduce respectively to `z ≠ b ∧ (z ≠ a ∧ z ∈ s)` and
`z ≠ a ∧ (z ≠ b ∧ z ∈ s)`. These propositions are equivalent.

Now take an arbitrary ring `R : Type v`, with `v` independent of `u`. The
chains `Chain K R m = Face K m →₀ R` are left `R`-modules. Write `single(t,c)`
for `Finsupp.single t c`, with coefficient `c` at `t` and zero elsewhere, and
`ε(i)` for `(-1 : R)` raised to the natural-number position of `i`. For each `n : ℕ`,
`s : Face K (n + 2)` and `x = (i,j) : Fin (n + 3) × Fin (n + 2)`,
`doubleTerm K R n s x` is the following element of `Chain K R n`.

```text
single(D_n(D_(n+1)(s,i),j), ε(i) * ε(j))
```

For all such `n`, `s` and `x`, `doubleTerm_pair` gives
`doubleTerm K R n s x + doubleTerm K R n s (swapDeletion (n + 1) x) = 0`.
For every such `n` and `s`, `double_sum_zero` gives
`∑ x : Fin (n + 3) × Fin (n + 2), doubleTerm K R n s x = 0`.
`boundary_on_signed_sum` identifies the same sum before cancellation.

```text
boundary K R n (∑ i : Fin (n + 3), single(D_(n+1)(s,i), ε(i))) =
  ∑ x : Fin (n + 3) × Fin (n + 2), doubleTerm K R n s x
```

Here `boundary K R n` is the linear map from `Chain K R (n + 1)` to
`Chain K R n`, and the product `ε(i) * ε(j)` has the first deletion's
coefficient on the left. In the category of modules the consecutive
differentials satisfy `d (n + 2) (n + 1) ≫ d (n + 1) n = 0` for every
`n : ℕ`.

The degree shape `ComplexShape.down ℕ` relates `i` to `j` by `j + 1 = i`
and uses right cancellation of natural-number addition
(`IsRightCancelAdd ℕ`), so `a + c = b + c` implies `a = b` for all
`a, b, c : ℕ`. For `C = simplicialChainComplex K R` and each
`n : ℕ`, `C.HasHomology n` is the existence of homology data for the short
complex `C.sc n` in `ModuleCat.{max u v} R`. The same existence statement
holds at the source and target of `simplicialHomologyIncl` for every
inclusion `K ≤ L` in the fixed ordered vertex type.

## Apex cones are acyclic

`IsApexCone K v` means that `{v}` is a face, inserting `v` into any face keeps
the result in `K`, and `v ≤ w` for every vertex `w` of every face. The last
condition makes the apex minimal in the fixed vertex order. It puts the apex at
enumeration position zero, so every cone face has the sign `(-1)^0` at the
apex. Without minimality the acyclicity result remains true, but the signs
depend on the apex position; that variant is not covered here.

For an apex cone, `IsApexCone.coneOperator` sends a face basis `s` to
`v ∗ s` when `v ∉ s`, and to zero when `v ∈ s`. The proved identities are
`boundary_coneOperator_add`, which gives `∂h + h∂ = id` in positive degree,
and `boundary_coneOperator_zero`, which gives
`∂h = id − ε(·)[v]` in degree zero, where `ε` is the coefficient sum and
`[v]` is the apex face. Consequently `isZero_simplicialHomology_succ` gives
zero homology in every positive degree over every ring, while
`finrank_simplicialHomology_zero` gives degree-zero rank one over a field.

The full complex `⊤` on a finite linearly ordered vertex type is covered by
`isZero_simplicialHomology_top_succ` without a nonemptiness hypothesis, and by
`finrank_simplicialHomology_top_zero` with a nonempty vertex type. This is a
library-proved result; no external source claim is made here.

`TDA.Simplicial.ConeExamples` checks triangle vanishing in degrees one and two
over `ℤ`, degree-zero rank one over `ZMod 2`, and the concrete signed boundary
calculation on the top triangle face. It also records the two non-cone controls
`not_isApexCone_top_one` and `not_isApexCone_bot_zero`.
