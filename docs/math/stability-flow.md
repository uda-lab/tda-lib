# Strong flows

## Definition

A strong flow `T : TDA.Stability.Flow C` on a category `C` consists of

- endofunctors `T.obj a : C ⥤ C` for `a : ℝ≥0`;
- order maps `T.le h : T.obj a ⟶ T.obj b` for `h : a ≤ b`, functorial in the order
  (`le_id`, `le_comp`);
- a unit isomorphism `T.zeroIso : T.obj 0 ≅ 𝟭 C`;
- composition isomorphisms `T.compIso a b : T.obj b ⋙ T.obj a ≅ T.obj (a + b)`, that is,
  `(T.obj a).obj ((T.obj b).obj X) ≅ (T.obj (a + b)).obj X`.

The coherence laws are stated per object: the composition is natural in its first parameter
(`compIso_hom_le_left`) and in its second parameter (`compIso_hom_le_right`), associative up to
the order map along `a + (b + c) = (a + b) + c` (`assoc`), and compatible with the unit on both
sides up to the order maps along `0 + b = b` and `a + 0 = a` (`zero_left`, `zero_right`). Equal
parameters are identified only by the pair of order maps `Flow.eqIso`; no equality of functors
is used.

The flow is *strong*: the unit and the composition are isomorphisms, not definitional
equalities. The composition orientation is that of the interval smoothing
`TDA.Reeb.smoothingCompIso`, the real shift `TDA.Persistence.RealShift.compIso`, the coordinate
shift `TDA.Persistence.CoordinateShift.compIso` and `TDA.Sheaf.SpaceTranslation.compIso`.
The monoidal structure of the endofunctor category composes in the opposite order, and the
preorder `ℝ≥0` carries no additive monoidal structure in mathlib, so the flow is given by
these explicit fields rather than as a monoidal functor.

## Unit and derived laws

The unit `T.unit a : 𝟭 C ⟶ T.obj a` is `T.zeroIso.inv ≫ T.le (zero_le : 0 ≤ a)`. It is the inverse
unit isomorphism at `a = 0` (`unit_zero`) and is compatible with the order maps
(`unit_comp_le`). The whiskered-unit laws say that the unit at the outer parameter, or the
inner unit mapped by the outer endofunctor, followed by the composition, is the order map into
the sum (`unit_app_obj_comp_compIso_hom_app`, `map_unit_app_comp_compIso_hom_app`); hence two
units compose to the unit at the sum. The two naturality fields combine to naturality in both
parameters at once (`le_app_comp_map_le_app_comp_compIso_hom_app`). `Flow.toFunctor` packages
the endofunctors and order maps as a functor `ℝ≥0 ⥤ (C ⥤ C)`.

## Translation flows

A `TDA.Stability.Translation P` of a preorder `P` is a family of monotone maps
`toFun a : P →o P`, increasing in `a`, with `toFun 0 p` and `p` comparable in both directions,
and `toFun b (toFun a p)` and `toFun (a + b) p` comparable in both directions.
`Flow.ofTranslation τ D` is the strong flow on diagrams `P ⥤ D` in any category `D` given by
precomposition, `(ofTranslation τ D).obj a = (Functor.whiskeringLeft P P D).obj
(τ.toFun a).toFunctor`. Its order maps, unit isomorphism, composition isomorphisms and unit
have the components `F.map (homOfLE _)`, and every coherence law holds because a diagram on a
preorder identifies parallel morphisms. Two-sided inequalities instead of equalities keep every
index identification an image of an order relation.

The existing interval thickening defines `TDA.Stability.intervalThickening`, and its flow
`TDA.Stability.intervalSmoothing C` identifies with interval-precosheaf smoothing through
`intervalSmoothing_obj`, `intervalSmoothing_le`, `intervalSmoothing_zeroIso`,
`intervalSmoothing_compIso` and `intervalSmoothing_unit`. For every pair of precosheaves,
`intervalInterleavingEquiv` identifies witnesses and `interleavingDist_intervalSmoothing`
identifies extended distances with the existing `TDA.Reeb` definitions.

The core module imports only `TDA.Stability.FlowTranslation` and Mathlib. It defines
`TDA.Stability.realTranslation : Translation ℝ` and `realTranslation_apply`. Its agreement with
`TDA.Persistence.RealShift.translation` gives the flow `TDA.Stability.realShift R` on
real-indexed modules. `realInterleavingEquiv` identifies witnesses, and
`interleavingDist_realShift` identifies its extended distance with
`TDA.Persistence.realInterleavingDistance`. Both identifications preserve the existing
concrete APIs; distance zero remains distinct from a zero interleaving.

For coordinate-indexed modules, `coordinateTranslation n` is the diagonal translation of
`Fin n → ℝ`, and `coordinateShift R n` is its strong flow on
`TDA.Persistence.PModule R (Fin n → ℝ)` for a ring `R`. The flow endofunctors, order maps,
zero isomorphisms, composition isomorphisms and units agree with the existing
`TDA.Persistence.CoordinateShift` operations through `coordinateShift_obj`,
`coordinateShift_le_app`, `coordinateShift_zeroIso_app`, `coordinateShift_compIso_app` and
`coordinateShift_unit_app`. `coordinateInterleavingEquiv` identifies witnesses, and
`interleavingDist_coordinateShift` identifies the extended distances with
`TDA.Persistence.coordinateInterleavingDistance`. It includes the empty coordinate set at
`n = 0`. The API does not assume finite presentation or finite-dimensional values.

For sheaves on `X : TopCat`, a space translation `τ : TDA.Sheaf.SpaceTranslation X` gives a
strong flow `τ.toFlow C h0` when its zero preimage map fixes every open, where
`h0 : ∀ V, (Opens.map (τ.T 0)).obj V = V`. The flow uses the existing sheaf shifts and
composition isomorphisms; `interleavingEquiv` identifies witnesses with
`τ.Interleaving`, and `interleavingDistance_eq_interleavingDist` identifies the extended
distances. The triangle law follows for the normalized ray and orthant translations. The
fixed-zero hypothesis is used to build the flow's zero isomorphism by restriction. The
Sierpiński translation shows that the `SpaceTranslation` laws alone do not imply this
normalization.

## Opposite band flow

For a ring `k : Type`, `TDA.Sheaf.BandConvolution.bandOpFlow k` is the strong flow on the
opposite of the bounded-below derived category of sheaves of `k`-modules on the real line.
The construction uses derived category instances on the real line, every band `D a`, every
composition space `Z a b`, the point `pt` and every closed interval `[u, v]`.
The endofunctors are the opposites of the band functors, with order maps given by the
opposites of the band restrictions. The unit is the opposite of the augmentation
(`bandOpFlow_unit`).

For `ε : ℝ` with `hε : 0 ≤ ε`, `bandWitnessEquiv k hε F G` takes a band witness `w` on
`F, G` to an interleaving on `op F, op G` at radius `⟨ε, hε⟩`. Its two maps are
`w.inv.op` and `w.hom.op`. The equality `distance_eq_bandOpFlow` identifies the extended
band distance on `F, G` with the flow interleaving distance on `op F, op G`.

## Interleavings

For a strong flow `T`, an `ε`-interleaving `T.Interleaving ε X Y` consists of
`φ : X ⟶ (T.obj ε).obj Y` and `ψ : Y ⟶ (T.obj ε).obj X` with

```lean
φ ≫ (T.obj ε).map ψ ≫ (T.compIso ε ε).hom.app X = (T.unit (ε + ε)).app X
ψ ≫ (T.obj ε).map φ ≫ (T.compIso ε ε).hom.app Y = (T.unit (ε + ε)).app Y
```

(`T.IsInterleaving ε φ ψ` is the same pair of equations as a proposition). Interleavings are
symmetric (`Interleaving.symm`), the unit `(T.unit ε).app X` is an `ε`-interleaving of `X` with
itself (`Interleaving.refl`), they enlarge along `ε ≤ ε'` by the order maps
(`Interleaving.mono`), are transported along isomorphisms of both objects
(`Interleaving.congr`), and compose: an `ε`-interleaving of `X, Y` and a `δ`-interleaving of
`Y, Z` give the `(ε + δ)`-interleaving `Interleaving.trans` of `X, Z`, with
`φ = i.φ ≫ (T.obj ε).map j.φ ≫ (T.compIso ε δ).hom.app Z` and the reverse map followed by the
order map along `δ + ε = ε + δ`. The proof of `trans` uses the two order-naturality fields and
the whiskered-unit laws, but not associativity.

At parameter `0`, interleavings are equivalent to isomorphisms
(`Interleaving.zeroEquivIso`): an isomorphism followed by the unit at `0` is a
`0`-interleaving, and a `0`-interleaving followed by the unit isomorphism is an isomorphism.

## The interleaving distance

`T.interleavingDist X Y : ℝ≥0∞` is the infimum of the parameters `ε : ℝ≥0` for which an
`ε`-interleaving exists; the infimum of the empty set is `⊤`. It vanishes on isomorphic objects
(`interleavingDist_eq_zero_of_iso`), is symmetric (`interleavingDist_comm`), satisfies the
triangle inequality (`interleavingDist_triangle`, by `ENNReal.le_iInf₂_add_iInf₂`, which covers
empty witness sets and infinite summands) and is invariant under isomorphisms of both arguments
(`interleavingDist_congr`). It is `0` exactly when interleavings exist at every positive
parameter (`interleavingDist_eq_zero_iff`); the infimum need not be attained, so zero distance
does not give a `0`-interleaving or an isomorphism. No `EDist`, `PseudoEMetricSpace` or
`MetricSpace` instance is installed.

## Contraction under compatible functors

For flows `T` on `C` and `T'` on `D`, `T.Compatible T' Φ` equips a functor
`Φ : C ⥤ D` with natural transformations `T.obj a ⋙ Φ ⟶ Φ ⋙ T'.obj a` at each
`a : ℝ≥0`. They satisfy the order, zero and composition equations
`comm_le`, `comm_zero` and `comm_comp`. The identity functor is compatible
(`Flow.Compatible.id`), and compatible functors compose (`Flow.Compatible.comp`).

`Flow.Compatible.mapInterleaving` sends an `ε`-interleaving on `X, Y` over `T` to one on
`Φ.obj X, Φ.obj Y` over `T'` at the same parameter. Thus
`Flow.Compatible.interleavingDist_le` bounds the target extended distance by the source
extended distance. For translation flows, `Translation.compatibleWhiskeringRight` gives
such comparisons for postcomposition by a functor. The instances for interval precosheaves
and real-indexed modules give `intervalInterleavingDistance_postcomp` and
`realInterleavingDistance_postcomp`, respectively.

## Scope

Only strong flows are defined. Two lax variants are excluded, because each fails a
different part of the structure and would need its own coherence data and its own statement
about zero-parameter interleavings:

- a noninvertible unit at parameter `0`, as for the constructible-space smoothing
  `TDA.Reeb.RGraph.constructibleSmoothing`, whose zero smoothing is, up to natural
  isomorphism, the Reeb reflection. Its zero-radius comparison can relate nonisomorphic objects:
  `interval_toQuotient_nonempty` gives a zero interleaving from the constant-height interval to
  its Reeb quotient (which has one point, `interval_quotient_card`), while
  `not_nonempty_interval_iso_point` rules out an isomorphism with the point;
- a noninvertible composition, as for the geometric product thickening, whose addition map at
  parameters `1, 1` is not an isomorphism at the one-point space
  (`TDA.Reeb.GeometricThickening.not_isIso_addNatTrans_app_one_one`, from
  `not_iso_one_one`).
