import TDA.Sheaf.RationalGradedCorrectness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt

/-! # Rational presentations and the graded matching distance -/

set_option autoImplicit false

open CategoryTheory TDA.Persistence

namespace TDA.Sheaf.RationalGraded

open BandConvolution RealStratification
open scoped ENNReal

/-- List positions present the occurrence labels of a graded family when a bijection preserves
the cohomological degree and the support at the given positive scale. -/
def Presents {m : ℕ} {p : Fin m → ℝ} {I : Type}
    (a : ℝ) (ha : 0 < a) (xs : List Bar) (_hp : StrictMono p)
    (X : I → GradedInterval m) : Prop :=
  ∃ e : Idx xs ≃ I, ∀ i,
    (X (e i)).degree = (xs.get i).2 ∧
    intervalSet p (X (e i)).interval = (realizeE a ha (xs.get i).1).support

/-- Divide the square of a finite cost by a positive rational squared norm.
An infinite cost remains infinite. -/
def squareDiv (q : ℚ) (c : Cost) : Cost :=
  c.recTopCoe ⊤ (fun t => ↑(t ^ 2 / q))

/-- The rational squared cost realizes the square of the cost at the reciprocal norm scale. -/
theorem scale_squareDiv {q : ℚ} (hq : 0 < q) {c : Cost} (hc : 0 ≤ c) :
    scale 1 (squareDiv q c) = (scale (Real.sqrt (q : ℝ))⁻¹ c) ^ 2 := by
  cases c using WithTop.recTopCoe with
  | top => simp [squareDiv, scale]
  | coe t =>
    have hq' : (0 : ℝ) < q := Rat.cast_pos.mpr hq
    have ht : 0 ≤ (t : ℝ) := Rat.cast_nonneg.mpr (WithTop.coe_nonneg.mp hc)
    change ENNReal.ofReal (1 * ((t ^ 2 / q : ℚ) : ℝ)) =
      ENNReal.ofReal ((Real.sqrt (q : ℝ))⁻¹ * (t : ℝ)) ^ 2
    rw [← ENNReal.ofReal_pow (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ht),
      one_mul, Rat.cast_div, Rat.cast_pow, mul_pow, inv_pow, Real.sq_sqrt hq'.le,
      div_eq_mul_inv, mul_comm]

private theorem scale_score_le_iff {a : ℝ} (ha : 0 < a) (xs ys : List Bar)
    (f : ChoiceMap xs ys) {r : ℝ≥0∞} :
    scale a (score xs ys f) ≤ r ↔
      (∀ i j, f i = some j → scale a (pair (xs.get i) (ys.get j)) ≤ r) ∧
      (∀ i, f i = none → scale a (dropCost (xs.get i).1) ≤ r) ∧
      (∀ j, (∀ i, f i ≠ some j) → scale a (dropCost (ys.get j).1) ≤ r) := by
  constructor
  · intro h
    obtain ⟨_, hp, hl, hr⟩ := (score_le_iff xs ys f).mp le_rfl
    exact ⟨fun i j hij => ((scale_mono ha) (hp i j hij)).trans h,
      fun i hi => ((scale_mono ha) (hl i hi)).trans h,
      fun j hj => ((scale_mono ha) (hr j hj)).trans h⟩
  · rintro ⟨hp, hl, hr⟩
    have hmem : score xs ys f ∈ 0 ::
        (List.ofFn (fun i : Idx xs =>
          match f i with
          | none => dropCost (xs.get i).1
          | some j => pair (xs.get i) (ys.get j)) ++
        List.ofFn (fun j : Idx ys =>
          if ∃ i, f i = some j then 0 else dropCost (ys.get j).1)) :=
      List.max_mem (List.cons_ne_nil _ _)
    simp only [List.mem_cons, List.mem_append, List.mem_ofFn] at hmem
    rcases hmem with hz | ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [hz, scale_zero]
      exact bot_le
    · rw [← hi]
      cases h : f i with
      | none => exact hl i h
      | some j => exact hp i j h
    · rw [← hj]
      split
      · rw [scale_zero]
        exact bot_le
      · exact hr j (not_exists.mp ‹_›)

attribute [local irreducible] score best

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat (ZMod 2)) realLine)]
  [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat (ZMod 2)) (D r))]
  [∀ r s : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat (ZMod 2)) (Z r s))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat (ZMod 2)) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat (ZMod 2)) (TopCat.of (Set.Icc l r)))]

private theorem scale_score_eq_cost {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : StrictMono p) (hq : StrictMono q) {I J : Type}
    (X : I → GradedInterval m) (Y : J → GradedInterval n)
    (xs ys : List Bar) {a : ℝ} (ha : 0 < a)
    (u : Idx xs ≃ I) (v : Idx ys ≃ J)
    (hx : ∀ i, (X (u i)).degree = (xs.get i).2 ∧
      intervalSet p (X (u i)).interval = (realizeE a ha (xs.get i).1).support)
    (hy : ∀ j, (Y (v j)).degree = (ys.get j).2 ∧
      intervalSet q (Y (v j)).interval = (realizeE a ha (ys.get j).1).support)
    (M : GradedMatching I J) :
    scale a (score xs ys (M.relabel u v (Equiv.refl _) (Equiv.refl _)).finite) =
      M.cost (fun i => (X i).obj (ZMod 2) hp) (fun j => (Y j).obj (ZMod 2) hq) := by
  let f := (M.relabel u v (Equiv.refl _) (Equiv.refl _)).finite
  let E (i : I) := realizeE a ha (xs.get (u.symm i)).1
  let G (j : J) := realizeE a ha (ys.get (v.symm j)).1
  let c (i : I) (j : J) := scale a (pair (xs.get (u.symm i)) (ys.get (v.symm j)))
  have hX (i : I) : intervalSet p (X i).interval = (E i).support := by
    simpa only [E, Equiv.apply_symm_apply] using (hx (u.symm i)).2
  have hY (j : J) : intervalSet q (Y j).interval = (G j).support := by
    simpa only [G, Equiv.apply_symm_apply] using (hy (v.symm j)).2
  have hc (i : I) (j : J) : (E i).pairCost (G j) (X i).degree (Y j).degree = some (c i j) := by
    have hdi : (X i).degree = (xs.get (u.symm i)).2 := by
      simpa only [Equiv.apply_symm_apply] using (hx (u.symm i)).1
    have hdj : (Y j).degree = (ys.get (v.symm j)).2 := by
      simpa only [Equiv.apply_symm_apply] using (hy (v.symm j)).1
    rw [IntervalEndpoints.pairCost, hdi, hdj]
    exact congrArg some (pair_ok ha _ _ _ _).symm
  have hit (i : Idx xs) (j : Idx ys) : f i = some j ↔ M.finite (u i) = some (v j) := by
    change (M.finite (u i)).map v.symm = some j ↔ _
    cases M.finite (u i) <;> simp [Equiv.symm_apply_eq]
  have miss (i : Idx xs) : f i = none ↔ M.finite (u i) = none := by
    exact Option.map_eq_none_iff
  apply eq_of_forall_ge_iff
  intro r
  change scale a (score xs ys f) ≤ r ↔ _
  rw [scale_score_le_iff ha, M.cost_le_iff_of_pairCost (ZMod 2) hp hq X Y E G hX hY c
    (fun i j _ => hc i j)]
  refine (u.forall_congr fun i => v.forall_congr fun j => ?_).and
    ((u.forall_congr fun i => ?_).and (v.forall_congr fun j => ?_))
  · simp only [c, Equiv.symm_apply_apply, hit]
  · simp only [E, Equiv.symm_apply_apply, miss, drop_ok ha]
  · rw [not_exists]
    simp only [G, Equiv.symm_apply_apply, drop_ok ha]
    exact imp_congr (u.forall_congr fun i => not_congr (hit i j)) Iff.rfl

/-- At every positive common scale, the rational optimum realizes the graded matching
distance of the presented families on their respective grids. -/
theorem best_ok {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    {hp : StrictMono p} {hq : StrictMono q} {I J : Type} [Fintype I] [Fintype J]
    {X : I → GradedInterval m} {Y : J → GradedInterval n} {xs ys : List Bar}
    {a : ℝ} (ha : 0 < a) (hx : Presents a ha xs hp X) (hy : Presents a ha ys hq Y) :
    scale a (best xs ys) =
      matchingDistance (fun i => (X i).obj (ZMod 2) hp)
        (fun j => (Y j).obj (ZMod 2) hq) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  let e : GradedMatching I J ≃ GradedMatching (Idx xs) (Idx ys) :=
    OccurrenceMatching.relabelEquiv u v (Equiv.refl _) (Equiv.refl _)
  have hcost (M : GradedMatching I J) :
      scale a (score xs ys (e M).finite) =
        M.cost (fun i => (X i).obj (ZMod 2) hp) (fun j => (Y j).obj (ZMod 2) hq) :=
    scale_score_eq_cost hp hq X Y xs ys ha u v hu hv M
  obtain ⟨⟨f, hf, hbest⟩, hmin⟩ := best_optimal xs ys
  apply le_antisymm
  · obtain ⟨M, hM⟩ := exists_matching_cost_eq (fun i => (X i).obj (ZMod 2) hp)
      (fun j => (Y j).obj (ZMod 2) hq)
    exact ((scale_mono ha) (hmin _ (e M).finite_injective)).trans ((hcost M).trans hM).le
  · let N : GradedMatching (Idx xs) (Idx ys) := ⟨f, hf, Equiv.refl _⟩
    have hN := hcost (e.symm N)
    rw [Equiv.apply_symm_apply] at hN
    rw [hbest]
    exact (matchingDistance_le_cost (e.symm N)).trans hN.symm.le

end TDA.Sheaf.RationalGraded
