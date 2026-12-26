import TDA.Sheaf.ClosedBoxCorners
import TDA.Sheaf.EuclideanOrthantImage
import TDA.Sheaf.CorrespondenceSection
import TDA.Sheaf.RightDerivedHomology

/-! # Evaluation of a closed box on inverse images from the orthant topology -/

noncomputable section

open CategoryTheory TopCat Set Topology
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxConvolution

open NormedBand

private abbrev I := TopCat.of (Icc (0 : ℝ) 1)
private abbrev cyl (A : TopCat.{0}) := TopCat.of (A × I)

private def proj (A : TopCat.{0}) : cyl A ⟶ A := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private def timeSection (A : TopCat.{0}) (t : I) : A ⟶ cyl A :=
  TopCat.ofHom ⟨fun x => (x, t), continuous_id.prodMk continuous_const⟩

private theorem timeSection_proj (A : TopCat.{0}) (t : I) : timeSection A t ≫ proj A = 𝟙 A := rfl

attribute [local instance] HasDerivedCategory.standard

private theorem isIso_cylUnit (k : Type) [Field k] (A : TopCat.{0}) :
    IsIso (derivedUnit k (proj A)) := by
  let snd : cyl A ⟶ I := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  apply isIso_derivedUnit_of_compactFibres k (f := proj A) isClosedMap_fst_of_compactSpace snd
  intro y
  let i : I ⟶ cyl A := TopCat.ofHom ⟨fun t => (y, t), continuous_const.prodMk continuous_id⟩
  refine ⟨I, inferInstance, inferInstance, i, IsInducing.id, ?_, ?_⟩
  · ext z
    exact ⟨fun ⟨t, ht⟩ => congrArg Prod.fst ht.symm,
      fun h => ⟨z.2, Prod.ext (show y = z.1 from Eq.symm h) rfl⟩⟩
  · intro inst
    exact isIso_derivedUnit_Icc (k := k) (show (0 : ℝ) ≤ 1 from zero_le_one)

variable (n : ℕ)
local notation "V" => (Fin n → ℝ)

private def move (r : ℝ≥0) (w : D V r) (t : I) : V :=
  fun i => (1 - t.val) * (w.val.2 i - r) + t.val * w.val.1 i

private theorem range_move (r : ℝ≥0) (w : D V r) (t : I) (i : Fin n) :
    w.val.2 i - r ≤ move n r w t i ∧ move n r w t i ≤ w.val.1 i := by
  have h := (dist_pi_le_iff r.coe_nonneg).mp w.property i
  rw [Real.dist_eq, abs_le] at h
  have d : 0 ≤ w.val.1 i - (w.val.2 i - r) := by linarith
  have h₀ := mul_nonneg t.property.1 d
  have h₁ := mul_nonneg (sub_nonneg.mpr t.property.2) d
  dsimp only [move]
  constructor <;> nlinarith

private theorem move_mem (r : ℝ≥0) (w : D V r) (t : I) : dist (move n r w t) w.val.2 ≤ r := by
  rw [dist_pi_le_iff r.coe_nonneg]
  intro i
  have h := (dist_pi_le_iff r.coe_nonneg).mp w.property i
  have e := range_move n r w t i
  rw [Real.dist_eq, abs_le] at h ⊢
  constructor <;> linarith

private def deformation (r : ℝ≥0) : cyl (D V r) ⟶ D V r :=
  TopCat.ofHom ⟨fun z => ⟨(move n r z.1 z.2, z.1.val.2), move_mem n r z.1 z.2⟩, by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      dsimp [move]
      fun_prop
    · fun_prop⟩

private theorem deformation_output (r : ℝ≥0) : deformation n r ≫ q V r = proj _ ≫ q V r := rfl

end TDA.Sheaf.ClosedBoxConvolution

namespace TDA.Sheaf.ClosedBoxConvolution

open NormedBand EuclideanOrthantImage TopCat Set CategoryTheory
open scoped NNReal

attribute [local instance] HasDerivedCategory.standard

variable (n : ℕ) (k : Type) [Field k]
local notation "V" => (Fin n → ℝ)

/-- Coordinatewise order gives specialization in the positive-orthant topology. -/
theorem specializes_toOrthant {x y : V} (h : x ≤ y) :
    toOrthant n y ⤳ toOrthant n x := by
  rw [specializes_iff_forall_open]
  intro U hU hx
  exact OrthantSheaf.isUpperSet_opens
    (⟨U, hU⟩ : TopologicalSpace.Opens (OrthantSheaf.orthantSpace n)) h hx

/-- The input point of the closed band in the orthant topology. -/
def upperInput (r : ℝ≥0) : D V r ⟶ OrthantSheaf.orthantSpace n := p V r ≫ toOrthant n

/-- The input point of each band pair specializes to the lower corner over its output point. -/
theorem specializes_lower (r : ℝ≥0) (x : D V r) :
    upperInput n r x ⤳ (q V r ≫ lower n r ≫ toOrthant n) x := by
  apply specializes_toOrthant
  intro i
  have h := (dist_pi_le_iff r.coe_nonneg).mp x.property i
  rw [Real.dist_eq, abs_le] at h
  change x.val.2 i - r ≤ x.val.1 i
  linarith

/-- Restriction from the band with orthant input to its lower graph is invertible. -/
theorem isIso_lower_restriction (r : ℝ≥0) :
    IsIso (corrRestrAlong k (corner n r) (upperInput n r) (q V r) rfl (corner_q n r)) := by
  let A := D V r
  let z : I := ⟨0, le_refl _, zero_le_one⟩
  let o : I := ⟨1, zero_le_one, le_refl _⟩
  let i₀ := timeSection A z
  let i₁ := timeSection A o
  have e₀ : i₀ ≫ deformation n r = q V r ≫ corner n r := by
    apply TopCat.ext
    intro w
    refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
    change (1 - (0 : ℝ)) * (w.val.2 i - r) + 0 * w.val.1 i = w.val.2 i - r
    ring
  have e₁ : i₁ ≫ deformation n r = 𝟙 A := by
    apply TopCat.ext
    intro w
    refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
    change (1 - (1 : ℝ)) * (w.val.2 i - r) + 1 * w.val.1 i = w.val.1 i
    ring
  have := isIso_cylUnit k A
  refine isIso_restrict_section k (corner n r) (q V r) (corner_q n r) (upperInput n r)
    (proj A) (deformation n r) i₀ i₁ (timeSection_proj _ _) (timeSection_proj _ _)
      e₀ e₁ (deformation_output n r) ?_
  intro u
  exact specializes_toOrthant n (fun i => (range_move n r u.1 u.2 i).2)

private theorem isIso_of_square {C : Type*} [Category* C] {A B D E : C}
    (f : A ⟶ B) (e : B ≅ E) (d : A ≅ D) (g : D ≅ E)
    (w : f ≫ e.hom = d.hom ≫ g.hom) : IsIso f := IsIso.of_isIso_fac_right w

private theorem isIso_cornerEvaluation_pullback (r : ℝ≥0)
    (F : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (OrthantSheaf.orthantSpace n))) :
    IsIso ((cornerEvaluation n k r).app ((pullbackPlus k (toOrthant n)).obj F)) := by
  have := isIso_lower_restriction n k r
  have h : IsIso (corrRestr k (corner n r) (upperInput n r) (q V r)) := by
    exact IsIso.of_isIso_comp_right _
      (corrCast k (rfl : corner n r ≫ upperInput n r = _) (corner_q n r))
  have H := corrRestr_pullbackInput_app k (corner n r) (p V r) (q V r) (toOrthant n) F
  exact isIso_of_square _
    ((corrPullbackInputIso k (corner n r ≫ p V r) (toOrthant n) (corner n r ≫ q V r)).app F)
    ((corrPullbackInputIso k (p V r) (toOrthant n) (q V r)).app F)
    ((@asIso _ _ _ _ _ h).app F) H

end TDA.Sheaf.ClosedBoxConvolution

namespace TDA.Sheaf.ClosedBoxConvolution

open NormedBand EuclideanOrthantImage TopCat CategoryTheory DerivedCategory OrthantSheaf
open scoped NNReal

attribute [local instance] HasDerivedCategory.standard
variable (n : ℕ) (k : Type) [Field k]
local notation "V" => (Fin n → ℝ)

/-- Evaluation at the lower corner is invertible on the degree-zero Euclidean inverse image. -/
theorem isIso_cornerEvaluation_inverseImage (r : ℝ≥0)
    (F : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace n)) :
    IsIso ((cornerEvaluation n k r).app ((inverseImage n k).obj F)) := by
  let e := (singleRightDerivedFunctorPlusIso (TopologicalSheaf.pullback (ModuleCat.{0} k)
    (toOrthant n)) 0).app F
  exact ((cornerEvaluation n k r).isIso_app_iff_of_iso e).mpr
    (isIso_cornerEvaluation_pullback n k r ((Plus.singleFunctor _ 0).obj F))

/-- Evaluation at the lower corner is invertible on objects isomorphic to the inverse image
of an orthant quotient. -/
theorem isIso_cornerEvaluation_of_mem_essImage (r : ℝ≥0)
    {X : Plus (TopologicalSheaf (ModuleCat.{0} k) (space V))} (h : (ofModule n k).essImage X) :
    IsIso ((cornerEvaluation n k r).app X) := by
  obtain ⟨M, ⟨e⟩⟩ := h
  exact ((cornerEvaluation n k r).isIso_app_iff_of_iso e).mp
    (isIso_cornerEvaluation_inverseImage n k r (((orthantBasis n).Q _).obj M))

end TDA.Sheaf.ClosedBoxConvolution
