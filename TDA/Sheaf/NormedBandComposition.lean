import TDA.Sheaf.NormedBandUnit

/-!
# The composition isomorphism of the band functors on a normed space

For a finite-dimensional real normed space `E` in `Type` and `0 ≤ a`, `0 ≤ b`, the band functors
`NormedBand.T k E a` compose: `TComp k E ha hb : T k E a ⋙ T k E b ≅ T k E (a + b)`.

* `chainBallEmb E a b v`: the closed ball of radius `a` around the first point of `v : D E b`,
  embedded in the chains as the fibre of `pr₂₃` over `v` (`range_chainBallEmb`).
* `isIso_baseChange_pr₁₂_q`: in a proper space, for all `a b : ℝ`, the base-change morphism
  `R(q a)_* ⋙ (p b)⁻¹ ⟶ pr₁₂⁻¹ ⋙ R(pr₂₃)_*` of the central square is an isomorphism. The
  projection `pr₁₂` carries the fibre of `pr₂₃` over `(y, z)` onto the fibre of `q E a` over `y`
  (the fibrewise criterion `isIso_baseChange_of_fibres` with `isIso_baseChange_of_compactFibre`).
* `TCompRestr k E a b : T k E (a + b) ⟶ (pr₁₂ ≫ p a)⁻¹ ⋙ R(pr₂₃ ≫ q b)_*` is the restriction
  `corrRestr` along `pr₁₃`; it is invertible for `0 ≤ a`, `0 ≤ b` on a finite-dimensional real
  normed space (`isIso_TCompRestr`, from `isIso_derivedUnit_pr₁₃`).
* `TComp k E ha hb` is the composite of `R(q b)_*` of the base change of the central square, the
  composition isomorphisms of direct and inverse images, and the inverse of `TCompRestr`.
  `TComp_hom_app_TCompRestr` describes its components.

Derived categories are instance arguments: on `E`, on every band `D E a`, on every chain space
`Z E a b`, on the point and on every compact interval.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Metric

namespace TDA.Sheaf.NormedBand

section fibres

variable (E : Type) [NormedAddCommGroup E]

/-- The closed ball of radius `a` around the first point of `v`, embedded in the chains as the
fibre of `pr₂₃` over `v`. -/
def chainBallEmb (a b : ℝ) (v : D E b) : TopCat.of (closedBall v.1.1 a) ⟶ Z E a b :=
  TopCat.ofHom ⟨fun x => ⟨(x.1, v.1.1, v.1.2), mem_closedBall.1 x.2, v.2⟩, by fun_prop⟩

variable {E}

@[simp]
lemma coe_chainBallEmb_apply (a b : ℝ) (v : D E b) (x : TopCat.of (closedBall v.1.1 a)) :
    ((chainBallEmb E a b v x : bandChain E a b) : E × E × E) = (x.1, v.1.1, v.1.2) := rfl

/-- The fibre square of `pr₂₃` at `v`. -/
theorem chainBallEmb_comp_pr₂₃ (a b : ℝ) (v : D E b) :
    chainBallEmb E a b v ≫ pr₂₃ E a b = toPt (TopCat.of (closedBall v.1.1 a)) ≫ ptOf v := rfl

/-- `pr₁₂` carries the fibre of `pr₂₃` over `v` onto the fibre of `q E a` over the first point
of `v`. -/
theorem chainBallEmb_comp_pr₁₂ (a b : ℝ) (v : D E b) :
    chainBallEmb E a b v ≫ pr₁₂ E a b = fibreEmb E a v.1.1 := rfl

/-- The range of `chainBallEmb E a b v` is the fibre of `pr₂₃ E a b` over `v`. -/
theorem range_chainBallEmb (a b : ℝ) (v : D E b) :
    Set.range (chainBallEmb E a b v) = pr₂₃ E a b ⁻¹' {v} := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact Subtype.ext rfl
  · intro hw
    obtain ⟨h, hx⟩ := (forgetFirst_eq_iff w v).1 hw
    have h₁ : w.1.2.1 = v.1.1 := congrArg Prod.fst h
    have h₂ : w.1.2.2 = v.1.2 := congrArg Prod.snd h
    exact ⟨⟨w.1.1, hx⟩, Subtype.ext (Prod.ext rfl (Prod.ext h₁.symm h₂.symm))⟩

/-- `chainBallEmb E a b v` followed by the inclusion into the triple product is inducing. -/
theorem isInducing_chainBallEmb_toProd₃ (a b : ℝ) (v : D E b) :
    IsInducing (chainBallEmb E a b v ≫ toProd₃ E a b) :=
  ((isEmbedding_prodMkLeft (v.1.1, v.1.2)).isInducing.comp IsInducing.subtypeVal :
    IsInducing ((fun x : E => (x, v.1.1, v.1.2)) ∘ (Subtype.val : closedBall v.1.1 a → E)))

end fibres

section composition

variable (k : Type) [Ring k] (E : Type) [NormedAddCommGroup E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]

/-- **Restriction along `pr₁₃`.** `corrRestr k (pr₁₃ E a b) (p E (a + b)) (q E (a + b))`, with
its target written through `pr₁₃_p` and `pr₁₃_q`. -/
def TCompRestr (a b : ℝ) :
    T k E (a + b) ⟶
      pullbackPlus k (pr₁₂ E a b ≫ p E a) ⋙ pushforwardPlus k (pr₂₃ E a b ≫ q E b) :=
  corrRestr k (pr₁₃ E a b) (p E (a + b)) (q E (a + b))

/-- `TCompRestr` is `corrRestr` along `pr₁₃`. -/
lemma TCompRestr_eq (a b : ℝ) :
    TCompRestr k E a b = corrRestr k (pr₁₃ E a b) (p E (a + b)) (q E (a + b)) := rfl

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]

/-- **Base change on the central square.** In a proper space, the base-change morphism of
`pr₁₂ ≫ q a = pr₂₃ ≫ p b`, `R(q a)_* ⋙ (p b)⁻¹ ⟶ pr₁₂⁻¹ ⋙ R(pr₂₃)_*`, is an isomorphism, for all
`a b : ℝ`. -/
theorem isIso_baseChange_pr₁₂_q [ProperSpace E] (a b : ℝ) :
    IsIso (baseChange k (pr₁₂_q E a b)) := by
  let F (v : D E b) : TopCat.{0} := TopCat.of (closedBall v.1.1 a)
  let instF (v : D E b) : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (F v)) := .standard _
  have hcompact (v : D E b) : CompactSpace (F v) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall v.1.1 a)
  refine isIso_baseChange_of_fibres k (pr₁₂_q E a b) F (chainBallEmb E a b)
    (chainBallEmb_comp_pr₂₃ a b) (fun v => ?_) (fun v wz => ?_)
  · exact isIso_baseChange_of_compactFibre k (isProperMap_pr₂₃ E a b).isClosedMap v
      (chainBallEmb E a b v) (toProd₃ E a b) (isInducing_chainBallEmb_toProd₃ a b v)
      (range_chainBallEmb a b v) (chainBallEmb_comp_pr₂₃ a b v)
  · have h := isIso_baseChange_of_compactFibre k (isProperMap_q E a).isClosedMap v.1.1
      (fibreEmb E a v.1.1) (toProd E a) (isInducing_fibreEmb_toProd a v.1.1)
      (range_fibreEmb a v.1.1) (fibreEmb_comp_q a v.1.1)
    exact (isIso_baseChange_congr k (fibreEmb_comp_q a v.1.1) wz rfl rfl).1 h

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

/-- `TCompRestr` is invertible for `0 ≤ a`, `0 ≤ b` (`isIso_derivedUnit_pr₁₃`). -/
theorem isIso_TCompRestr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IsIso (TCompRestr k E a b) :=
  haveI := isIso_derivedUnit_pr₁₃ k E ha hb
  isIso_corrRestr_of_isIso_derivedUnit k (pr₁₃ E a b) (p E (a + b)) (q E (a + b))

/-- **The composition isomorphism of the band functors** `T_a ⋙ T_b ≅ T_{a + b}` on a
finite-dimensional real normed space, for `0 ≤ a`, `0 ≤ b`. It is the composite of `R(q b)_*` of
the base change of the central square (`isIso_baseChange_pr₁₂_q`), the composition isomorphisms
`R(pr₂₃)_* ⋙ R(q b)_* ≅ R(pr₂₃ ≫ q b)_*` and `(p a)⁻¹ ⋙ pr₁₂⁻¹ ≅ (pr₁₂ ≫ p a)⁻¹`, and the inverse
of `TCompRestr k E a b`. -/
def TComp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : T k E a ⋙ T k E b ≅ T k E (a + b) :=
  haveI := isIso_TCompRestr k E ha hb
  haveI := isIso_baseChange_pr₁₂_q k E a b
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pullbackPlus k (p E a)) (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft (pullbackPlus k (p E a))
      (Functor.isoWhiskerRight (asIso (baseChange k (pr₁₂_q E a b)))
        (pushforwardPlus k (q E b))) ≪≫
    Functor.isoWhiskerLeft (pullbackPlus k (p E a)) (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft (pullbackPlus k (p E a) ⋙ pullbackPlus k (pr₁₂ E a b))
      (pushforwardPlusCompIso k (pr₂₃ E a b) (q E b)).symm ≪≫
    Functor.isoWhiskerRight (pullbackPlusCompIso k (pr₁₂ E a b) (p E a))
      (pushforwardPlus k (pr₂₃ E a b ≫ q E b)) ≪≫
    (asIso (TCompRestr k E a b)).symm

/-- **The components of `TComp`, forwards.** At `M`, the composition isomorphism followed by the
restriction `TCompRestr` along `pr₁₃` is `R(q b)_*` of the base change of the central square,
then `R(pr₂₃)_* ⋙ R(q b)_* ≅ R(pr₂₃ ≫ q b)_*`, then `R(pr₂₃ ≫ q b)_*` of
`pr₁₂⁻¹ (p a)⁻¹ ≅ (pr₁₂ ≫ p a)⁻¹`. -/
lemma TComp_hom_app_TCompRestr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    (TComp k E ha hb).hom.app M ≫ (TCompRestr k E a b).app M =
      (pushforwardPlus k (q E b)).map
          ((baseChange k (pr₁₂_q E a b)).app ((pullbackPlus k (p E a)).obj M)) ≫
        (pushforwardPlusCompIso k (pr₂₃ E a b) (q E b)).inv.app
          ((pullbackPlus k (pr₁₂ E a b)).obj ((pullbackPlus k (p E a)).obj M)) ≫
        (pushforwardPlus k (pr₂₃ E a b ≫ q E b)).map
          ((pullbackPlusCompIso k (pr₁₂ E a b) (p E a)).hom.app M) := by
  simp [TComp]

end composition

end TDA.Sheaf.NormedBand
