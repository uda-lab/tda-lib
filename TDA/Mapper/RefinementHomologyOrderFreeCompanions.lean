import TDA.Mapper.RefinementHomologyOrderFree
import TDA.Mapper.RefinementHomologyLowerBound
import TDA.Mapper.RefinementHomologyEssential
import TDA.Simplicial.HomologyOrderFree

set_option autoImplicit false

/-!
# Order-free Mapper homology modules, barcodes and bounds

The Mapper homology module `mapperHomologyPModule`, the step diagram `stepMapperDiagram`, the
finite barcode `mapperBarcode` and the bounds stated for them take one linear order per stage on
the component indices of the pulled-back cover; the orders orient the simplices of the Mapper
complexes and do not change the module up to isomorphism.

The companions of this module take no order.  Each one chooses the orders classically (the
well-ordering `WellOrderingRel`) inside its definition, as `cappedCentredDiagramOrderFree` does:

* `mapperHomologyPModuleOrderFree` is isomorphic to `mapperHomologyPModule` for every supplied
  family of orders (`mapperHomologyPModuleOrderFreeIso`);
* the values and structure maps of `mapperHomologyPModuleOrderFree` are the order-free homology
  of the Mapper complexes and the order-free homology maps of the Mapper vertex maps
  (`mapperHomologyPModuleOrderFree_obj`, `structureMap_mapperHomologyPModuleOrderFree`), and the
  ranks of these maps characterize the barcode (`mapperBarcodeOrderFree_eq_iff`);
* `stepMapperDiagramOrderFree` and `mapperBarcodeOrderFree` equal the ordered diagram and
  barcode for every supplied family of orders (`stepMapperDiagramOrderFree_eq`,
  `mapperBarcodeOrderFree_eq`), and two order-free modules on `Fin N` are isomorphic exactly
  when their barcodes agree (`nonempty_iso_iff_mapperBarcodeOrderFree_eq`);
* the perturbation bound and the rank lower bound along the centred tower, the finite
  bottleneck distance of capped centred diagrams and their essential counts are stated for the
  order-free objects.
-/

namespace TDA.Mapper

open CategoryTheory
open TDA.Topology
open TDA.Simplicial
open TDA.Persistence
open TDA.Persistence.FiniteConstructible

noncomputable section

universe u v w p c

section Module

variable {X : Type u} {Y : Type v} {P : Type p} [TopologicalSpace X] [TopologicalSpace Y]
  [Preorder P]

/-- The Mapper homology persistence module with the component orders chosen classically (the
well-ordering `WellOrderingRel`).  It takes no order instance; by
`mapperHomologyPModuleOrderFreeIso` it is isomorphic to `mapperHomologyPModule` for every
supplied family of orders. -/
def mapperHomologyPModuleOrderFree (R : Type c) [Ring R] (f : C(X, Y)) {Index : P → Type w}
    (cover : (q : P) → Index q → Set Y)
    (r : ∀ {q t : P}, q ≤ t → Refinement (cover q) (cover t)) (n : ℕ) :
    PModule.{c, p, max (max w u) c} R P :=
  letI : ∀ q, LinearOrder (ComponentIndex f (cover q)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  mapperHomologyPModule R f cover r n

/-- Every value of the order-free Mapper homology module over a field is finite-dimensional when
the Mapper complexes have finitely many faces in the given degree. -/
instance mapperHomologyPModuleOrderFree_finiteDimensional (k : Type c) [Field k] (f : C(X, Y))
    {Index : P → Type w} (cover : (q : P) → Index q → Set Y)
    (r : ∀ {q t : P}, q ≤ t → Refinement (cover q) (cover t)) (n : ℕ)
    [∀ q, Finite (Face (mapper f (cover q)) n)] (q : P) :
    FiniteDimensional k ((mapperHomologyPModuleOrderFree k f cover r n).obj q) :=
  letI : ∀ q, LinearOrder (ComponentIndex f (cover q)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  mapperHomologyPModule_finiteDimensional k f cover r n q

/-- The order-free Mapper homology module is isomorphic to the Mapper homology module of every
supplied family of component orders. -/
def mapperHomologyPModuleOrderFreeIso (R : Type c) [Ring R] (f : C(X, Y)) {Index : P → Type w}
    (cover : (q : P) → Index q → Set Y)
    (r : ∀ {q t : P}, q ≤ t → Refinement (cover q) (cover t)) (n : ℕ)
    [o : ∀ q, LinearOrder (ComponentIndex f (cover q))] :
    mapperHomologyPModuleOrderFree R f cover r n ≅ mapperHomologyPModule R f cover r n :=
  @mapperHomologyPModuleIso X X Y P _ _ _ _ R _ f f (Homeomorph.refl X) (fun _ => rfl) Index
    cover (fun _ => IsWellOrder.linearOrder WellOrderingRel) o r n

section Values

variable (R : Type c) [Ring R] (f : C(X, Y)) {Index : P → Type w}
  (cover : (q : P) → Index q → Set Y)
  (r : ∀ {q t : P}, q ≤ t → Refinement (cover q) (cover t)) (n : ℕ)

/-- The value of the order-free Mapper homology module at a parameter is the order-free homology
of the Mapper complex of its family. -/
@[simp]
theorem mapperHomologyPModuleOrderFree_obj (q : P) :
    (mapperHomologyPModuleOrderFree R f cover r n).obj q =
      simplicialHomologyOrderFree (mapper f (cover q)) R n :=
  rfl

/-- The structure map of a comparison is the order-free homology map of the Mapper vertex map of
its selected refinement. -/
theorem structureMap_mapperHomologyPModuleOrderFree {q t : P} (h : q ≤ t) :
    structureMap (mapperHomologyPModuleOrderFree R f cover r n) h =
      simplicialHomologyMapOrderFree R n (mapperMap f (r h)) :=
  rfl

end Values

end Module

section Perturbation

variable {X : Type u} [TopologicalSpace X]

/-- **Perturbation stability, order-free.** Real-valued maps at pointwise distance at most `δ`
have order-free Mapper homology modules along the centred tower of spacing `s` at real
interleaving distance at most `δ`, over any ring and in every degree. -/
theorem realInterleavingDistance_centredMapperHomologyOrderFree_le (R : Type c) [Ring R]
    (s : ℝ) {f g : C(X, ℝ)} {δ : NNReal} (hfg : ∀ x, |f x - g x| ≤ δ) (n : ℕ) :
    realInterleavingDistance
        (mapperHomologyPModuleOrderFree R f (centredCover s) (centredCoverRefinement s) n)
        (mapperHomologyPModuleOrderFree R g (centredCover s) (centredCoverRefinement s) n) ≤
      δ := by
  let : ∀ t, LinearOrder (ComponentIndex f (centredCover s t)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  let : ∀ t, LinearOrder (ComponentIndex g (centredCover s t)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  exact realInterleavingDistance_centredMapperHomology_le R s hfg n

/-- **Centred-tower distance lower bound, order-free.** If for every finite parameter `ε < r`
some structure map of the order-free Mapper homology module of `f` from radius `t` to radius
`t + 2ε` along the centred tower has rank larger than the dimension of the finite-dimensional
value of the order-free module of `g` at radius `t + ε`, then the two order-free modules are at
real interleaving distance at least `r`. -/
theorem le_realInterleavingDistance_centredMapperHomologyOrderFree_of_finrank_lt
    (k : Type c) [Field k] {f g : C(X, ℝ)} (s : ℝ) (n : ℕ) {r : ENNReal}
    (hr : ∀ ε : NNReal, (ε : ENNReal) < r → ∃ (t : ℝ) (h : t ≤ t + ((ε + ε : NNReal) : ℝ)),
      FiniteDimensional k ((mapperHomologyPModuleOrderFree k g (centredCover s)
          (centredCoverRefinement s) n).obj (t + ε)) ∧
        Module.finrank k ((mapperHomologyPModuleOrderFree k g (centredCover s)
            (centredCoverRefinement s) n).obj (t + ε)) <
          Module.finrank k (LinearMap.range (structureMapLinear
            (mapperHomologyPModuleOrderFree k f (centredCover s) (centredCoverRefinement s) n)
            h))) :
    r ≤ realInterleavingDistance
      (mapperHomologyPModuleOrderFree k f (centredCover s) (centredCoverRefinement s) n)
      (mapperHomologyPModuleOrderFree k g (centredCover s) (centredCoverRefinement s) n) :=
  le_realInterleavingDistance_of_finrank_lt hr

end Perturbation

section StepDiagram

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The step diagram of a finite Mapper tower with the component orders chosen classically (the
well-ordering `WellOrderingRel`).  It takes no order instance; by `stepMapperDiagramOrderFree_eq`
it equals `stepMapperDiagram` for every supplied family of orders. -/
def stepMapperDiagramOrderFree (k : Type u) [Field k] (f : C(X, Y)) {m : ℕ} (c : Fin m ↪o ℝ)
    {Index : Fin (m + 1) → Type u} (cover : (i : Fin (m + 1)) → Index i → Set Y)
    (r : ∀ {i j : Fin (m + 1)}, i ≤ j → Refinement (cover i) (cover j)) (n : ℕ)
    [∀ i, Finite (Face (mapper f (cover i)) n)] : Diagram ℝ :=
  letI : ∀ i, LinearOrder (ComponentIndex f (cover i)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  stepMapperDiagram k f c cover r n

/-- The order-free step diagram equals the step diagram of every supplied family of component
orders. -/
theorem stepMapperDiagramOrderFree_eq (k : Type u) [Field k] (f : C(X, Y)) {m : ℕ}
    (c : Fin m ↪o ℝ) {Index : Fin (m + 1) → Type u}
    (cover : (i : Fin (m + 1)) → Index i → Set Y)
    (r : ∀ {i j : Fin (m + 1)}, i ≤ j → Refinement (cover i) (cover j)) (n : ℕ)
    [o : ∀ i, LinearOrder (ComponentIndex f (cover i))]
    [hfin : ∀ i, Finite (Face (mapper f (cover i)) n)] :
    stepMapperDiagramOrderFree k f c cover r n = stepMapperDiagram k f c cover r n :=
  @stepMapperDiagram_eq_of_homeomorph X X Y _ _ _ k _ f f (Homeomorph.refl X) (fun _ => rfl) m c
    Index cover (fun _ => IsWellOrder.linearOrder WellOrderingRel) o r n hfin hfin

end StepDiagram

section Barcode

variable {N : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable (k : Type u) [Field k] (f : C(X, Y)) {Index : Fin N → Type u}
  (cover : (q : Fin N) → Index q → Set Y)
  (r : ∀ {q t : Fin N}, q ≤ t → Refinement (cover q) (cover t)) (n : ℕ)
  [∀ q, Finite (Face (mapper f (cover q)) n)]

/-- The barcode of the degree-`n` order-free Mapper homology module on the finite chain
`Fin N`.  By `mapperBarcodeOrderFree_eq` it equals `mapperBarcode` for every supplied family of
component orders. -/
def mapperBarcodeOrderFree : Multiset (FiniteInterval N) :=
  rankBarcode (mapperHomologyPModuleOrderFree k f cover r n)

/-- The order-free Mapper barcode equals the Mapper barcode of every supplied family of
component orders. -/
theorem mapperBarcodeOrderFree_eq [∀ q, LinearOrder (ComponentIndex f (cover q))] :
    mapperBarcodeOrderFree k f cover r n = mapperBarcode k f cover r n :=
  rankBarcode_eq_of_iso (mapperHomologyPModuleOrderFreeIso k f cover r n)

/-- The order-free Mapper homology module is isomorphic to the realization of its barcode. -/
theorem nonempty_mapperBarcodeOrderFreeIso :
    Nonempty (mapperHomologyPModuleOrderFree k f cover r n ≅
      barcodeModule (k := k) (mapperBarcodeOrderFree k f cover r n)) :=
  nonempty_rankBarcodeIso _

/-- The rank of the order-free homology map of a selected refinement between stages `q ≤ t` is
the number of bars of the order-free Mapper barcode alive at both stages. -/
theorem finrank_range_mapperMap_orderFree {q t : Fin N} (h : q ≤ t) :
    Module.finrank k (LinearMap.range
        (simplicialHomologyMapOrderFree k n (mapperMap f (r h))).hom) =
      (mapperBarcodeOrderFree k f cover r n).countP
        (fun I => I.birth ≤ q.val ∧ t.val < I.death) :=
  letI : ∀ q, LinearOrder (ComponentIndex f (cover q)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  finrank_range_mapperHomologyMap k f cover r n h

/-- A multiset of intervals is the order-free Mapper barcode exactly when it counts the rank of
the order-free homology map of every selected refinement. No component order is supplied. -/
theorem mapperBarcodeOrderFree_eq_iff (B : Multiset (FiniteInterval N)) :
    mapperBarcodeOrderFree k f cover r n = B ↔
      ∀ (q t : Fin N) (h : q ≤ t),
        Module.finrank k (LinearMap.range
            (simplicialHomologyMapOrderFree k n (mapperMap f (r h))).hom) =
          B.countP (fun I => I.birth ≤ q.val ∧ t.val < I.death) :=
  letI : ∀ q, LinearOrder (ComponentIndex f (cover q)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  mapperBarcode_eq_iff k f cover r n B

variable {X' : Type u} {Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']
  (f' : C(X', Y')) {Index' : Fin N → Type u} (cover' : (q : Fin N) → Index' q → Set Y')
  (r' : ∀ {q t : Fin N}, q ≤ t → Refinement (cover' q) (cover' t)) (m : ℕ)
  [∀ q, Finite (Face (mapper f' (cover' q)) m)]

/-- Two order-free finite Mapper homology modules on `Fin N` are isomorphic exactly when their
barcodes agree. -/
theorem nonempty_iso_iff_mapperBarcodeOrderFree_eq :
    Nonempty (mapperHomologyPModuleOrderFree k f cover r n ≅
        mapperHomologyPModuleOrderFree k f' cover' r' m) ↔
      mapperBarcodeOrderFree k f cover r n = mapperBarcodeOrderFree k f' cover' r' m :=
  nonempty_iso_iff_rankBarcode_eq _ _

end Barcode

section Essential

variable {X : Type u} [TopologicalSpace X] {W : Type u} (k : Type u) [Field k]
  (f : C(X, ℝ)) (a s : ℝ) (ℓ : W → ℤ) {m : ℕ} (c : Fin (m + 1) ↪o ℝ)

/-- On a path-connected domain, every order-free capped centred diagram on a nonempty grid and
finite nonempty label window has one degree-zero essential bar. -/
theorem card_essentialPart_cappedCentredDiagramOrderFree_zero [PathConnectedSpace X]
    [Finite W] [Nonempty W]
    [∀ i, Finite (Face (mapper f fun w => (cappedCentredCover a s ℓ c i w : Set ℝ)) 0)] :
    (essentialPart (cappedCentredDiagramOrderFree k f a s ℓ c 0).points).card = 1 := by
  let : ∀ i, LinearOrder (ComponentIndex f fun w =>
      (cappedCentredCover a s ℓ c i w : Set ℝ)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  exact card_essentialPart_cappedCentredDiagram_zero k f a s ℓ c

/-- On a path-connected domain, a finite full cap kills every positive-degree essential bar of
the order-free capped centred diagram. -/
theorem card_essentialPart_cappedCentredDiagramOrderFree_succ [PathConnectedSpace X] [Finite W]
    (n : ℕ)
    [∀ i, Finite (Face (mapper f fun w => (cappedCentredCover a s ℓ c i w : Set ℝ)) (n + 1))] :
    (essentialPart (cappedCentredDiagramOrderFree k f a s ℓ c (n + 1)).points).card = 0 := by
  let : ∀ i, LinearOrder (ComponentIndex f fun w =>
      (cappedCentredCover a s ℓ c i w : Set ℝ)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  exact card_essentialPart_cappedCentredDiagram_succ k f a s ℓ c n

/-- For a single label, a nonempty capped grid records the number of path components in the
degree-zero essential multiplicity of the order-free capped centred diagram. -/
theorem card_essentialPart_cappedCentredDiagramOrderFree_zero_of_unique [Unique W]
    [Finite (ZerothHomotopy X)]
    [∀ i, Finite (Face (mapper f fun w => (cappedCentredCover a s ℓ c i w : Set ℝ)) 0)] :
    (essentialPart (cappedCentredDiagramOrderFree k f a s ℓ c 0).points).card =
      Nat.card (ZerothHomotopy X) := by
  let : ∀ i, LinearOrder (ComponentIndex f fun w =>
      (cappedCentredCover a s ℓ c i w : Set ℝ)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  exact card_essentialPart_cappedCentredDiagram_zero_of_unique k f a s ℓ c

/-- Order-free capped centred diagrams of path-connected inputs have finite bottleneck distance
in every degree, for any nonempty grids and finite nonempty label windows. -/
theorem bottleneck_cappedCentredDiagramOrderFree_lt_top [PathConnectedSpace X] [Finite W]
    [Nonempty W] {X' : Type u} [TopologicalSpace X'] [PathConnectedSpace X']
    {W' : Type u} [Finite W'] [Nonempty W'] (g : C(X', ℝ))
    (a' s' : ℝ) (ℓ' : W' → ℤ) {m' : ℕ} (d : Fin (m' + 1) ↪o ℝ) (n : ℕ)
    [∀ i, Finite (Face (mapper f fun w => (cappedCentredCover a s ℓ c i w : Set ℝ)) n)]
    [∀ i, Finite (Face (mapper g fun w => (cappedCentredCover a' s' ℓ' d i w : Set ℝ)) n)] :
    bottleneck (cappedCentredDiagramOrderFree k f a s ℓ c n)
      (cappedCentredDiagramOrderFree k g a' s' ℓ' d n) < ⊤ := by
  let : ∀ i, LinearOrder (ComponentIndex f fun w =>
      (cappedCentredCover a s ℓ c i w : Set ℝ)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  let : ∀ i, LinearOrder (ComponentIndex g fun w =>
      (cappedCentredCover a' s' ℓ' d i w : Set ℝ)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  exact bottleneck_cappedCentredDiagram_lt_top k f a s ℓ c g a' s' ℓ' d n

end Essential

section GraphPL

variable {V : Type u} [Finite V] (G : SimpleGraph V) (h : V → ℝ)
  {W : Type u} [Finite W] (k : Type u) [Field k]
  (a s : ℝ) (ℓ : W → ℤ) {m : ℕ} (c : Fin (m + 1) ↪o ℝ)

/-- For connected finite graph input, the full cap leaves one degree-zero essential bar and no
positive-degree essential bars in the order-free capped centred diagram of the
piecewise-linear height; all face-finiteness instances are synthesized. -/
theorem card_essentialPart_cappedCentredDiagramOrderFree_plHeight [Nonempty W]
    (hG : G.Connected) (n : ℕ) :
    (essentialPart (cappedCentredDiagramOrderFree k (TDA.Reeb.GraphPL.plHeight G h)
      a s ℓ c n).points).card = if n = 0 then 1 else 0 := by
  let : ∀ i, LinearOrder (ComponentIndex (TDA.Reeb.GraphPL.plHeight G h) fun w =>
      (cappedCentredCover a s ℓ c i w : Set ℝ)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  exact card_essentialPart_cappedCentredDiagram_plHeight G h k a s ℓ c hG n

/-- With one label, the full cap of the order-free capped centred diagram of the
piecewise-linear height counts the connected components of a finite graph. -/
theorem card_essentialPart_cappedCentredDiagramOrderFree_plHeight_zero_of_unique [Unique W] :
    (essentialPart (cappedCentredDiagramOrderFree k (TDA.Reeb.GraphPL.plHeight G h)
      a s ℓ c 0).points).card = Nat.card G.ConnectedComponent := by
  let : ∀ i, LinearOrder (ComponentIndex (TDA.Reeb.GraphPL.plHeight G h) fun w =>
      (cappedCentredCover a s ℓ c i w : Set ℝ)) :=
    fun _ => IsWellOrder.linearOrder WellOrderingRel
  exact card_essentialPart_cappedCentredDiagram_plHeight_zero_of_unique G h k a s ℓ c

end GraphPL

end

end TDA.Mapper
