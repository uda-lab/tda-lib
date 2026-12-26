import TDA.Sheaf.CompactConvexAmplitude
import TDA.Sheaf.NormedBandGeometry
import TDA.Sheaf.ProperBaseChange

/-!
# The band functors on a finite-dimensional normed space

For a normed group `E` in `Type` and `a : ℝ`, `NormedBand.D E a` is the closed band
`{(x, y) | dist x y ≤ a}` as a topological space, with its two projections
`p E a, q E a : D E a ⟶ space E`. In a proper space both are proper maps (`isProperMap_p`,
`isProperMap_q`). The fibre of `q E a` over `y` is the closed ball of radius `a` around `y`,
embedded by `fibreEmb E a y : x ↦ (x, y)` (`range_fibreEmb`, `fibreEmb_comp_q`).

The band functor is `T k E a = R(q E a)_* (p E a)⁻¹` on `D⁺` of sheaves of `k`-modules on `E`,
for a ring `k`.

* `isGE_T_obj`: `T k E a` keeps `IsGE m`.
* `isLE_T_obj`: for a finite-dimensional real normed space `E`, `T k E a` sends `IsLE n` to
  `IsLE (n + finrank ℝ E)`, for every `a : ℝ`. The stalk of `R(q E a)_*` at `y` is `RΓ` of the
  closed ball (`isIso_baseChange_of_compactFibre`), a compact convex set
  (`isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank`).
* `isGE_isLE_T_obj`: amplitude `[0, finrank ℝ E]`.

The fibrewise bound `isLE_pushforwardPlus_obj_of_compactFibres` applies to a closed map
`f : X ⟶ Y` with a common map `r : X ⟶ A` to a regular space. For every fibre there must be a map
`i : K ⟶ X` from a compact Hausdorff space with that fibre as its range and `i ≫ r` inducing.
Suppose derived sections on each such `K` send `IsLE n` to `IsLE (n + d)` for every bounded-below
complex and every integer `n`, with the same integer `d` for every fibre. Then `Rf_*` satisfies
that bound.

Derived categories are instance arguments: on `E`, on every band `D E a` and on the point.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Metric

namespace TDA.Sheaf

section fibres

variable {k : Type} [Ring k] {X Y A : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]

/-- **A fibrewise degree bound for a closed map.** Let `f : X ⟶ Y` be a closed map and
`r : X ⟶ A` a map to a regular space. Suppose that every fibre `f ⁻¹' {y}` is the range of a map
`i : K ⟶ X` from a compact Hausdorff space with `i ≫ r` inducing, and that derived sections on
`K` send `IsLE n` to `IsLE (n + d)`. Then `Rf_*` sends `IsLE n` to `IsLE (n + d)`. -/
theorem isLE_pushforwardPlus_obj_of_compactFibres [RegularSpace A] {f : X ⟶ Y}
    (hf : IsClosedMap f) (r : X ⟶ A) (d : ℤ)
    (hfib : ∀ y : Y, ∃ (K : TopCat.{0}) (_ : CompactSpace K) (_ : T2Space K) (i : K ⟶ X),
      IsInducing (i ≫ r) ∧ Set.range i = f ⁻¹' {y} ∧
        ∀ [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) K)]
          (G' : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) K)) (n : ℤ) [G'.IsLE n],
          ((pushforwardPlus k (toPt K)).obj G').IsLE (n + d))
    (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) X)) (n : ℤ) [G.IsLE n] :
    ((pushforwardPlus k f).obj G).IsLE (n + d) := by
  rw [plus_isLE_iff]
  intro j hj
  let M := (DerivedCategory.Plus.homologyFunctor _ j).obj ((pushforwardPlus k f).obj G)
  refine (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero M.toMathlib).2 ?_
  intro y
  classical
  obtain ⟨K, _, _, i, hi, hrange, hK⟩ := hfib y
  letI := pullback_additive k (ptOf y)
  letI := pullback_preservesFiniteLimits k (ptOf y)
  letI := (TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
    (ptOf y)).leftAdjoint_preservesColimits
  letI := pullback_additive k i
  letI := pullback_preservesFiniteLimits k i
  letI := (TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
    i).leftAdjoint_preservesColimits
  let instK : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) K) := .standard _
  have w : i ≫ f = toPt K ≫ ptOf y := TopCat.ext fun x => by
    have hx : i x ∈ f ⁻¹' {y} := hrange ▸ Set.mem_range_self x
    exact hx
  have := isIso_baseChange_of_compactFibre k hf y i r hi hrange w
  have h : IsZero ((TopologicalSheaf.pullback (ModuleCat.{0} k) (ptOf y)).obj M) := by
    obtain ⟨e₁⟩ := nonempty_homology_rightDerivedFunctorPlus_of_exact
      (TopologicalSheaf.pullback (ModuleCat.{0} k) (ptOf y)) ((pushforwardPlus k f).obj G) j
    let e₂ := (DerivedCategory.Plus.homologyFunctor _ j).mapIso
      ((asIso (baseChange k w)).app G)
    have := isLE_rightDerivedFunctorPlus_obj_of_exact
      (TopologicalSheaf.pullback (ModuleCat.{0} k) i) G n
    have : ((pullbackPlus k i ⋙ pushforwardPlus k (toPt K)).obj G).IsLE (n + d) :=
      hK ((pullbackPlus k i).obj G) n
    exact (DerivedCategory.Plus.isZero_homology_of_isLE _ (n + d) j hj).of_iso (e₁.symm ≪≫ e₂)
  let stalk := TopologicalSheaf.forget (ModuleCat.{0} k) pt ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) PUnit.unit
  let sky := skyscraperSheafFunctor (X := pt) (C := ModuleCat.{0} k) PUnit.unit
  let adj := stalkSkyscraperSheafAdjunction (X := pt) (C := ModuleCat.{0} k) PUnit.unit
  letI : PreservesLimits sky := adj.rightAdjoint_preservesLimits
  letI : sky.Additive := Functor.additive_of_preserves_binary_products sky
  letI : stalk.Additive := adj.left_adjoint_additive
  exact (Functor.map_isZero stalk h).of_iso
    (stalkPullbackSheafIso k (ptOf y) M PUnit.unit)

end fibres

namespace NormedBand

section spaces

variable (E : Type) [NormedAddCommGroup E]

/-- The normed group `E` as a topological space. -/
abbrev space : TopCat.{0} := TopCat.of E

/-- The closed band of radius `a` as a topological space. -/
abbrev D (a : ℝ) : TopCat.{0} := TopCat.of (band E a)

/-- The first projection of the band. -/
def p (a : ℝ) : D E a ⟶ space E := TopCat.ofHom ⟨fun z => z.1.1, by fun_prop⟩

/-- The second projection of the band. -/
def q (a : ℝ) : D E a ⟶ space E := TopCat.ofHom ⟨fun z => z.1.2, by fun_prop⟩

/-- The inclusion of the band into the product. -/
def toProd (a : ℝ) : D E a ⟶ TopCat.of (E × E) := TopCat.ofHom ⟨fun z => z.1, by fun_prop⟩

variable {E}

@[simp]
lemma p_apply (a : ℝ) (z : D E a) : p E a z = z.1.1 := rfl

@[simp]
lemma q_apply (a : ℝ) (z : D E a) : q E a z = z.1.2 := rfl

@[simp]
lemma toProd_apply (a : ℝ) (z : D E a) : toProd E a z = z.1 := rfl

variable (E)

/-- In a proper space the second projection of the band is proper: the band over a compact
`K` lies in the product of the closed `a`-thickening of `K` with `K`. -/
theorem isProperMap_q [ProperSpace E] (a : ℝ) : IsProperMap (q E a) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(q E a).hom.continuous, fun K hK => ?_⟩
  have hc : IsCompact (band E a ∩ Prod.snd ⁻¹' K) :=
    ((hK.cthickening (r := a)).prod hK).of_isClosed_subset
      ((isClosed_band a).inter (hK.isClosed.preimage continuous_snd)) (by
        rintro ⟨x, y⟩ ⟨hxy, hy⟩
        exact ⟨mem_cthickening_of_dist_le x y a _ hy hxy, hy⟩)
  have := (isClosed_band (E := E) a).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  convert this using 1
  ext z
  simp only [mem_preimage, mem_inter_iff]
  exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩

/-- In a proper space the first projection of the band is proper. -/
theorem isProperMap_p [ProperSpace E] (a : ℝ) : IsProperMap (p E a) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(p E a).hom.continuous, fun K hK => ?_⟩
  have hc : IsCompact (band E a ∩ Prod.fst ⁻¹' K) :=
    (hK.prod (hK.cthickening (r := a))).of_isClosed_subset
      ((isClosed_band a).inter (hK.isClosed.preimage continuous_fst)) (by
        rintro ⟨x, y⟩ ⟨hxy, hx⟩
        rw [mem_band, dist_comm] at hxy
        exact ⟨hx, mem_cthickening_of_dist_le y x a _ hx hxy⟩)
  have := (isClosed_band (E := E) a).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  convert this using 1
  ext z
  simp only [mem_preimage, mem_inter_iff]
  exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩

/-- The closed ball of radius `a` around `y`, embedded in the band as the fibre of `q E a` over
`y`. -/
def fibreEmb (a : ℝ) (y : E) : TopCat.of (closedBall y a) ⟶ D E a :=
  TopCat.ofHom ⟨fun x => ⟨(x.1, y), mem_band.2 (mem_closedBall.1 x.2)⟩, by fun_prop⟩

variable {E}

@[simp]
lemma coe_fibreEmb_apply (a : ℝ) (y : E) (x : TopCat.of (closedBall y a)) :
    ((fibreEmb E a y x : band E a) : E × E) = (x.1, y) := rfl

/-- The fibre square of `q E a` at `y`. -/
theorem fibreEmb_comp_q (a : ℝ) (y : E) :
    fibreEmb E a y ≫ q E a = toPt (TopCat.of (closedBall y a)) ≫ ptOf (X := space E) y := rfl

/-- The range of `fibreEmb E a y` is the fibre of `q E a` over `y`. -/
theorem range_fibreEmb (a : ℝ) (y : E) : Set.range (fibreEmb E a y) = q E a ⁻¹' {y} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hz
    have hy : z.1.2 = y := hz
    refine ⟨⟨z.1.1, mem_closedBall.2 (hy ▸ z.2)⟩, Subtype.ext (Prod.ext rfl hy.symm)⟩

/-- `fibreEmb E a y` followed by the inclusion into the product is inducing. -/
theorem isInducing_fibreEmb_toProd (a : ℝ) (y : E) :
    IsInducing (fibreEmb E a y ≫ toProd E a) :=
  ((isEmbedding_prodMkLeft y).isInducing.comp IsInducing.subtypeVal :
    IsInducing ((fun x : E => (x, y)) ∘ (Subtype.val : closedBall y a → E)))

end spaces

section functor

variable (k : Type) [Ring k] (E : Type) [NormedAddCommGroup E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]

/-- The band functor `T k E a = R(q E a)_* (p E a)⁻¹` on `D⁺(Sh E)`. -/
abbrev T (a : ℝ) : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E)) ⥤
    DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E)) :=
  pullbackPlus k (p E a) ⋙ pushforwardPlus k (q E a)

/-- **The band functors do not lower degrees.** -/
theorem isGE_T_obj (a : ℝ) (K : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E)))
    (m : ℤ) [K.IsGE m] : ((T k E a).obj K).IsGE m := by
  have := pullback_additive k (p E a)
  have := pushforward_additive k (q E a)
  have := isGE_rightDerivedFunctorPlus_obj (TopologicalSheaf.pullback (ModuleCat.{0} k) (p E a)) K m
  exact isGE_rightDerivedFunctorPlus_obj (TopologicalSheaf.pushforward (ModuleCat.{0} k) (q E a)) _ m

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

/-- **The band functors raise degrees by at most the dimension.** On a finite-dimensional real
normed space `E`, if `K ∈ D⁺(Sh E)` lies in degrees `≤ n`, then `T k E a K` lies in degrees
`≤ n + finrank ℝ E`, for every `a : ℝ` and sheaves of modules over any ring. -/
theorem isLE_T_obj (a : ℝ) (K : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E)))
    (n : ℤ) [K.IsLE n] : ((T k E a).obj K).IsLE (n + Module.finrank ℝ E) := by
  letI := pullback_additive k (p E a)
  letI := pullback_preservesFiniteLimits k (p E a)
  letI := (TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
    (p E a)).leftAdjoint_preservesColimits
  have := isLE_rightDerivedFunctorPlus_obj_of_exact
    (TopologicalSheaf.pullback (ModuleCat.{0} k) (p E a)) K n
  refine isLE_pushforwardPlus_obj_of_compactFibres (isProperMap_q E a).isClosedMap (toProd E a)
    (Module.finrank ℝ E) (fun y => ?_) ((pullbackPlus k (p E a)).obj K) n
  have hcompact : IsCompact (closedBall y a) := isCompact_closedBall y a
  refine ⟨TopCat.of (closedBall y a), isCompact_iff_compactSpace.mp hcompact, inferInstance,
    fibreEmb E a y, isInducing_fibreEmb_toProd a y, range_fibreEmb a y, ?_⟩
  intro _ G' n' _
  exact isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank k hcompact (convex_closedBall y a)
    G' n'

/-- **Amplitude `[0, finrank ℝ E]` of the band functors.** -/
theorem isGE_isLE_T_obj (a : ℝ) (K : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E)))
    (m n : ℤ) [K.IsGE m] [K.IsLE n] :
    ((T k E a).obj K).IsGE m ∧ ((T k E a).obj K).IsLE (n + Module.finrank ℝ E) :=
  ⟨isGE_T_obj k E a K m, isLE_T_obj k E a K n⟩

end functor

end NormedBand

end TDA.Sheaf
