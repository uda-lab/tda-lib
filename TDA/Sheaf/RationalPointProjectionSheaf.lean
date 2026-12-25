import TDA.Sheaf.RationalPointProjection
import TDA.Filtration.RationalAlpha.Geometry
import TDA.Sheaf.BandMatchingLowerBound
import TDA.Sheaf.BandSkyscraperDistance

/-!
# Graded matching for projected rational point clouds

Each projected occurrence contributes a degree-zero skyscraper.
The distance between two summands is their separation, and deleting
a summand has infinite cost.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TDA.Sheaf.BandConvolution TDA.Sheaf.RealConstructible TDA.Sheaf.RealStratification
open scoped ENNReal BigOperators InnerProductSpace ZeroObject

namespace TDA.Sheaf.RationalPointProjection

open TDA.Filtration.RationalAlpha
  (Plane castPoint castPoint_apply_zero castPoint_apply_one sqDist distSq_cast)

/-- The Euclidean norm of a nonzero rational covector is positive. -/
theorem directionNorm_pos {v : Pt} (hv : v ≠ 0) :
    0 < Real.sqrt (directionSq v : ℝ) :=
  Real.sqrt_pos.2 (by exact_mod_cast directionSq_pos hv)

/-- The Euclidean unit direction of a nonzero rational covector. -/
def unitDirection (v : Pt) : Plane :=
  (Real.sqrt (directionSq v : ℝ))⁻¹ • castPoint v

/-- The rescaled direction of a nonzero covector has Euclidean norm one. -/
theorem unitDirection_norm {v : Pt} (hv : v ≠ 0) : ‖unitDirection v‖ = 1 := by
  have hsq : ‖castPoint v‖ ^ 2 = (directionSq v : ℝ) := by
    have hzero : castPoint 0 = 0 := by
      ext i
      fin_cases i <;> simp [castPoint_apply_zero, castPoint_apply_one]
    simpa [hzero, directionSq, sqDist] using distSq_cast v 0
  have hnorm : ‖castPoint v‖ = Real.sqrt (directionSq v : ℝ) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (directionNorm_pos hv), hnorm]
  exact inv_mul_cancel₀ (ne_of_gt (directionNorm_pos hv))

/-- For a nonzero covector, the real unit-height projection of a sorted occurrence. -/
def unitHeight (v : Pt) (A : PointCloud) (i : Fin A.card) : ℝ :=
  (sortedHeight v A i : ℝ) / Real.sqrt (directionSq v : ℝ)

/-- The cast of the rational dot product equals the Euclidean inner product of the cast
covector and point. -/
theorem cast_dot_eq_inner (v p : Pt) :
    (dot v p : ℝ) = ⟪castPoint v, castPoint p⟫_ℝ := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two, castPoint_apply_zero,
    castPoint_apply_one, mul_comm]

/-- The unit heights enumerate every real inner-product projection, with multiplicities. -/
theorem multiset_ofFn_unitHeight (v : Pt) (A : PointCloud) :
    (List.ofFn (unitHeight v A) : Multiset ℝ) =
      A.map (fun p => ⟪unitDirection v, castPoint p⟫_ℝ) := by
  let scale (r : ℚ) : ℝ := (r : ℝ) / Real.sqrt (directionSq v : ℝ)
  change (List.ofFn (fun i => scale (sortedHeight v A i)) : Multiset ℝ) = _
  rw [List.ofFn_comp' (sortedHeight v A) scale, ← Multiset.map_coe, multiset_ofFn_sortedHeight,
    Multiset.map_map]
  congr 1
  funext p
  simp [scale, Function.comp_apply, cast_dot_eq_inner, unitDirection, real_inner_smul_left,
    div_eq_inv_mul]

private theorem unitHeight_gap (v : Pt) (A B : PointCloud) (hv : v ≠ 0)
    (i : Fin A.card) (j : Fin B.card) :
    |unitHeight v A i - unitHeight v B j| =
      (|sortedHeight v A i - sortedHeight v B j| : ℚ) / Real.sqrt (directionSq v : ℝ) := by
  rw [unitHeight, unitHeight, ← sub_div, abs_div, abs_of_pos (directionNorm_pos hv)]
  push_cast
  rfl

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) realLine)]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Set.Icc u v)))]

private theorem exists_equiv_of_skyscraper_cost_lt_top {I J : Type}
    (x : I → ℝ) (y : J → ℝ) (M : GradedMatching I J)
    (h : M.cost (fun i => skyscraper k (x i)) (fun j => skyscraper k (y j)) < ⊤) :
    ∃ e : I ≃ J, ∀ i, M.finite i = some (e i) := by
  have hp (i : I) : ∃ j, M.finite i = some j :=
    M.exists_partner_of_cost_lt_top i (distance_skyscraper_zero k (x i)) h
  let f (i : I) := (hp i).choose
  have hf (i : I) : M.finite i = some (f i) := (hp i).choose_spec
  have hbij : Function.Bijective f := by
    refine ⟨fun i i' h => M.finite_injective i i' (f i') (h ▸ hf i) (hf i'), ?_⟩
    intro j
    obtain ⟨i, hi⟩ := M.exists_source_of_cost_lt_top
      (X := fun i => skyscraper k (x i)) (Y := fun j => skyscraper k (y j))
      j (distance_skyscraper_zero k (y j)) h
    exact ⟨i, Option.some.inj ((hf i).symm.trans hi)⟩
  exact ⟨Equiv.ofBijective f hbij, hf⟩

private theorem cost_unitHeight_of_equiv (v : Pt) (A B : PointCloud) (hv : v ≠ 0)
    (M : GradedMatching (Fin A.card) (Fin B.card)) (e : Fin A.card ≃ Fin B.card)
    (he : ∀ i, M.finite i = some (e i)) :
    M.cost (fun i => skyscraper k (unitHeight v A i)) (fun j => skyscraper k (unitHeight v B j)) =
      ENNReal.ofReal
        ((maxGap (sortedHeight v A) (sortedHeight v B) e : ℝ) /
          Real.sqrt (directionSq v : ℝ)) := by
  apply le_antisymm
  · refine M.cost_le_iff.mpr ⟨?_, ?_, ?_⟩
    · intro i j hij
      rw [he i] at hij
      cases hij
      rw [distance_skyscraper, unitHeight_gap v A B hv]
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (directionNorm_pos hv).le
      exact_mod_cast ((maxGap_le_iff _ _ e).mp le_rfl).2 i
    · intro i hi
      rw [he i] at hi
      cases hi
    · intro j hj
      exact (hj ⟨e.symm j, by rw [he, e.apply_symm_apply]⟩).elim
  · rcases maxGap_eq_zero_or_exists (sortedHeight v A) (sortedHeight v B) e with h | ⟨i, h⟩
    · simp [h]
    · rw [h]
      have hpair := ((M.cost_le_iff (X := fun i => skyscraper k (unitHeight v A i))
        (Y := fun j => skyscraper k (unitHeight v B j))).mp le_rfl).1 i (e i) (he i)
      rw [distance_skyscraper, unitHeight_gap v A B hv] at hpair
      exact hpair

/-- For equal cardinalities, graded matching of unit-height skyscrapers
has cost equal to the normalized sorted gap. -/
theorem matchingDistance_unitHeight (v : Pt) (A B : PointCloud)
    (hv : v ≠ 0) (h : A.card = B.card) :
    matchingDistance (fun i => skyscraper k (unitHeight v A i))
      (fun j => skyscraper k (unitHeight v B j)) =
      ENNReal.ofReal
        ((maxGap (sortedHeight v A) (sortedHeight v B) (Fin.castOrderIso h).toEquiv : ℝ) /
          Real.sqrt (directionSq v : ℝ)) := by
  let X i := skyscraper k (unitHeight v A i)
  let Y j := skyscraper k (unitHeight v B j)
  let e := (Fin.castOrderIso h).toEquiv
  have hu := (matchingDistance_le_cost (X := X) (Y := Y) (GradedMatching.ofEquiv e)).trans_eq
    (cost_unitHeight_of_equiv k v A B hv _ e (fun _ => rfl))
  refine le_antisymm hu ?_
  obtain ⟨M, hM⟩ := exists_matching_cost_eq X Y
  have hm : M.cost X Y < ⊤ := hM ▸ hu.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨f, hf⟩ := exists_equiv_of_skyscraper_cost_lt_top k _ _ M hm
  rw [← hM, cost_unitHeight_of_equiv k v A B hv M f hf]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (directionNorm_pos hv).le
  exact_mod_cast maxGap_sorted_le (monotone_sortedHeight v A) (monotone_sortedHeight v B) h f

/-- Unequal cardinalities force infinite graded matching cost for the singleton families. -/
theorem matchingDistance_unitHeight_card_ne (v : Pt) (A B : PointCloud)
    (h : A.card ≠ B.card) :
    matchingDistance (fun i => skyscraper k (unitHeight v A i))
      (fun j => skyscraper k (unitHeight v B j)) = ⊤ := by
  obtain ⟨M, hM⟩ := exists_matching_cost_eq
    (fun i => skyscraper k (unitHeight v A i)) (fun j => skyscraper k (unitHeight v B j))
  apply top_unique
  by_contra! hn
  rw [← hM] at hn
  obtain ⟨e, _⟩ := exists_equiv_of_skyscraper_cost_lt_top k _ _ M hn
  exact h (by simpa using Fintype.card_congr e)

/-- The exact rational result represents the square of the finite graded matching distance
in the unit direction. -/
theorem squaredDistance_finite_iff (v : Pt) (A B : PointCloud)
    (hv : v ≠ 0) (h : A.card = B.card) (q : ℚ) :
    squaredDistance v A B = .finite q ↔
      (q : ℝ) =
        (matchingDistance (fun i => skyscraper k (unitHeight v A i))
          (fun j => skyscraper k (unitHeight v B j))).toReal ^ 2 := by
  rw [squaredDistance_of_card_eq hv h, SquaredDistance.finite.injEq,
    matchingDistance_unitHeight k v A B hv h,
    ENNReal.toReal_ofReal (div_nonneg (by exact_mod_cast maxGap_nonneg _ _ _)
      (directionNorm_pos hv).le),
    div_pow, Real.sq_sqrt (by exact_mod_cast (directionSq_pos hv).le)]
  norm_cast
  exact eq_comm

private def pointGrid (a : ℝ) : Fin 1 → ℝ := fun _ => a

private theorem pointGrid_strictMono (a : ℝ) : StrictMono (pointGrid a) :=
  Subsingleton.strictMono _

private def pointBar : GradedInterval 1 := ⟨⟨1, 2, by decide, by decide⟩, 0⟩

omit [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Set.Icc u v)))] in
private def pointBarIso (a : ℝ) :
    pointBar.obj k (pointGrid_strictMono a) ≅ skyscraper k a :=
  (Plus.singleFunctor _ 0).mapIso
    (nonempty_iso_skyscraperSheaf_interval k (pointGrid_strictMono a) pointBar.interval
      (intervalSet_eq_singleton (pointGrid_strictMono a) (i := 0) rfl rfl)).some.symm

/-- Band distance between finite sums of degree-zero skyscrapers equals the graded matching
distance of their occurrence families. -/
theorem distance_skyscraper_biproduct {I J : Type} [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) :
    distance (⨁ fun i => skyscraper k (x i)) (⨁ fun j => skyscraper k (y j)) =
      matchingDistance (fun i => skyscraper k (x i)) (fun j => skyscraper k (y j)) := by
  rw [← distance_congr (biproduct.mapIso (fun i => pointBarIso k (x i)))
    (biproduct.mapIso (fun j => pointBarIso k (y j)))]
  refine (distance_biproduct_eq_matchingDistance
    (fun i => pointGrid_strictMono (x i)) (fun j => pointGrid_strictMono (y j))).trans ?_
  unfold matchingDistance
  congr 1
  funext M
  simp only [GradedMatching.cost,
    distance_congr (pointBarIso k (x _)) (pointBarIso k (y _)),
    distance_congr (pointBarIso k (x _)) (Iso.refl _),
    distance_congr (pointBarIso k (y _)) (Iso.refl _)]

end TDA.Sheaf.RationalPointProjection
