import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.Option
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sign cells of a finite family of normals on the unit sphere

For a finite family of normals `n : ι → E` in a real inner product space, the sign pattern of a
direction `u` records the sign of `⟪n i, u⟫` for every index. A sign pattern is realizable when
some unit vector has it; the unit vectors with a given realizable pattern form its sign cell. The
equality subspace of a pattern is the common kernel of the normals whose sign is zero.

A cell with a strict sign gets weight `(-1) ^ (dim W - 1)`, where `W` is its equality subspace,
and the all-zero pattern gets weight `1 - (-1) ^ dim W`. These are the compactly supported Euler
characteristics of a relatively open spherical cell and of the great sphere `W ∩ S`. The weighted
cell sum `cellSum n f` of a function `f` evaluates `f` at one point of each realizable cell.

Adding one normal (zero, proportional or arbitrary) splits each cell into at most three cells
with the same total weight. Consequently `cellSum n f = cellSum m f` whenever `f` is constant on
the cells of both families and the total weight is `1 - (-1) ^ finrank ℝ E`. On the unit sphere,
the intersection of the open hemispheres specified by the normals in a nonempty finset `A` from
the family has weight `(-1) ^ (finrank ℝ E - 1)` if the intersection is nonempty and `0` if it is
empty. Two nonzero perpendicular normals in the plane give an open quadrant on the circle.
-/

set_option autoImplicit false

namespace TDA.Topology.SignCell

open Module Filter
open scoped RealInnerProductSpace Classical _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι κ : Type*}

/-- The sign pattern of a direction `u` against a family of normals. -/
noncomputable def signPattern (n : ι → E) (u : E) : ι → SignType :=
  fun i => SignType.sign ⟪n i, u⟫

/-- A sign pattern is realizable when some unit vector has it. -/
def IsRealizable (n : ι → E) (σ : ι → SignType) : Prop :=
  ∃ u : E, ‖u‖ = 1 ∧ signPattern n u = σ

/-- The equality subspace of a sign pattern: the common kernel of the normals whose sign is
zero. -/
def equalitySubspace (n : ι → E) (σ : ι → SignType) : Submodule ℝ E where
  carrier := {w | ∀ i, σ i = 0 → ⟪n i, w⟫ = 0}
  add_mem' {v w} hv hw i hi := by
    rw [inner_add_right, hv i hi, hw i hi, add_zero]
  zero_mem' i _ := inner_zero_right _
  smul_mem' c w hw i hi := by
    rw [inner_smul_right, hw i hi, mul_zero]

/-- Membership in the equality subspace. -/
theorem mem_equalitySubspace {n : ι → E} {σ : ι → SignType} {w : E} :
    w ∈ equalitySubspace n σ ↔ ∀ i, σ i = 0 → ⟪n i, w⟫ = 0 :=
  Iff.rfl

/-- The weight of a sign cell: `1 - (-1) ^ dim W` for the all-zero pattern and
`(-1) ^ (dim W - 1)` for a pattern with a strict sign, where `W` is the equality subspace. -/
noncomputable def cellWeight (n : ι → E) (σ : ι → SignType) : ℤ :=
  if σ = 0 then 1 - (-1) ^ finrank ℝ (equalitySubspace n σ)
  else (-1) ^ (finrank ℝ (equalitySubspace n σ) - 1)

/-- A chosen unit vector of a realizable sign cell (and `0` for a pattern that is not
realizable). -/
noncomputable def cellPoint (n : ι → E) (σ : ι → SignType) : E :=
  if h : IsRealizable n σ then h.choose else 0

/-- The weighted sign-cell sum of `f`: each realizable sign pattern contributes its weight times
the value of `f` at its chosen unit vector. For a finite index type the sum is finite; for an
infinite one the `finsum` convention can give `0`. -/
noncomputable def cellSum (n : ι → E) (f : E → ℤ) : ℤ :=
  ∑ᶠ (σ : ι → SignType) (_ : IsRealizable n σ), cellWeight n σ * f (cellPoint n σ)

/-- The weight of the all-zero pattern. -/
theorem cellWeight_zero (n : ι → E) :
    cellWeight n 0 = 1 - (-1) ^ finrank ℝ (equalitySubspace n 0) := by
  simp [cellWeight]

/-- The weight of a pattern with a strict sign. -/
theorem cellWeight_of_ne_zero (n : ι → E) {σ : ι → SignType} (hσ : σ ≠ 0) :
    cellWeight n σ = (-1) ^ (finrank ℝ (equalitySubspace n σ) - 1) := by
  simp [cellWeight, hσ]

/-- `f` is constant on the sign cells of `n`: unit vectors with the same sign pattern have the
same value. -/
def IsCellConstant (n : ι → E) (f : E → ℤ) : Prop :=
  ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → signPattern n u = signPattern n v → f u = f v

/-- The chosen point of a realizable cell is a unit vector. -/
theorem norm_cellPoint {n : ι → E} {σ : ι → SignType} (h : IsRealizable n σ) :
    ‖cellPoint n σ‖ = 1 := by
  simp only [cellPoint, h, ↓reduceDIte]
  exact h.choose_spec.1

/-- Functions that agree on the unit sphere have equal weighted sign-cell sums. -/
theorem cellSum_congr_of_norm_eq_one (n : ι → E) {f g : E → ℤ}
    (h : ∀ u : E, ‖u‖ = 1 → f u = g u) : cellSum n f = cellSum n g := by
  unfold cellSum
  exact finsum_congr fun σ => finsum_congr fun hσ => by rw [h _ (norm_cellPoint hσ)]

/-- The chosen point of a realizable cell has the cell's sign pattern. -/
theorem signPattern_cellPoint {n : ι → E} {σ : ι → SignType} (h : IsRealizable n σ) :
    signPattern n (cellPoint n σ) = σ := by
  simp only [cellPoint, h, ↓reduceDIte]
  exact h.choose_spec.2

/-- The value of a cell-constant function on a realizable cell does not depend on the chosen
point. -/
theorem IsCellConstant.apply_cellPoint {n : ι → E} {f : E → ℤ} (hf : IsCellConstant n f)
    {u : E} (hu : ‖u‖ = 1) : f (cellPoint n (signPattern n u)) = f u := by
  have h : IsRealizable n (signPattern n u) := ⟨u, hu, rfl⟩
  exact hf _ _ (norm_cellPoint h) hu (signPattern_cellPoint h)

/-! ### Elementary facts about sign patterns -/

private theorem signPattern_smul {n : ι → E} {c : ℝ} (hc : 0 < c) (u : E) :
    signPattern n (c • u) = signPattern n u := by
  funext i
  simp only [signPattern, inner_smul_right, sign_mul, sign_pos hc, one_mul]

private theorem isRealizable_iff {n : ι → E} {σ : ι → SignType} :
    IsRealizable n σ ↔ ∃ u : E, u ≠ 0 ∧ signPattern n u = σ := by
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨u, ?_, h⟩
    rintro rfl
    simp at hu
  · rintro ⟨u, hu, h⟩
    refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    · rw [signPattern_smul (inv_pos.mpr (norm_pos_iff.mpr hu)), h]

private theorem mem_equalitySubspace_of_signPattern {n : ι → E} {σ : ι → SignType} {u : E}
    (h : signPattern n u = σ) : u ∈ equalitySubspace n σ := by
  intro i hi
  rw [← h] at hi
  exact sign_eq_zero_iff.mp hi

private theorem isRealizable_zero_iff {n : ι → E} :
    IsRealizable n 0 ↔ equalitySubspace n 0 ≠ ⊥ := by
  rw [isRealizable_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, mem_equalitySubspace_of_signPattern h, hu⟩
  · rintro ⟨w, hw, hw0⟩
    refine ⟨w, hw0, funext fun i => ?_⟩
    simp [signPattern, hw i rfl]

/-- The weight of a sign pattern, counted only when the pattern is realizable. -/
private noncomputable def effWeight (n : ι → E) (σ : ι → SignType) : ℤ :=
  if IsRealizable n σ then cellWeight n σ else 0

private theorem effWeight_zero (n : ι → E) : effWeight n 0 = cellWeight n 0 := by
  unfold effWeight
  split_ifs with h
  · rfl
  · rw [isRealizable_zero_iff, not_not] at h
    have hr : finrank ℝ (equalitySubspace n 0) = 0 := by
      rw [h]
      exact finrank_bot ℝ E
    simp [cellWeight, hr]

private theorem effWeight_of_not {n : ι → E} {σ : ι → SignType} (h : ¬ IsRealizable n σ) :
    effWeight n σ = 0 := by
  simp [effWeight, h]

private theorem cellSum_eq_sum_effWeight [Fintype ι] [DecidableEq ι] (n : ι → E) (f : E → ℤ) :
    cellSum n f = ∑ σ, effWeight n σ * f (cellPoint n σ) := by
  rw [cellSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [finsum_eq_if]
  unfold effWeight
  split_ifs <;> simp

private theorem effWeight_mul_eq {n : ι → E} {f : E → ℤ} (hf : IsCellConstant n f)
    {σ : ι → SignType} {u : E} (hu : ‖u‖ = 1) (h : signPattern n u = σ) :
    effWeight n σ * f (cellPoint n σ) = effWeight n σ * f u := by
  rw [← h, hf.apply_cellPoint hu]

private theorem isCellConstant_of_forall_exists {n : ι → E} {m : κ → E} {f : E → ℤ}
    (hf : IsCellConstant n f) (h : ∀ i, ∃ k, m k = n i) : IsCellConstant m f := by
  intro u v hu hv huv
  refine hf u v hu hv (funext fun i => ?_)
  obtain ⟨k, hk⟩ := h i
  have := congrFun huv k
  simpa [signPattern, hk] using this

/-! ### Reindexing -/

section Reindex

variable (n : ι → E) (e : κ ≃ ι)

private theorem isRealizable_comp_equiv (σ : ι → SignType) :
    IsRealizable (n ∘ e) (σ ∘ e) ↔ IsRealizable n σ := by
  refine exists_congr fun u => and_congr_right fun _ => ?_
  exact (Function.Surjective.injective_comp_right e.surjective).eq_iff
    (a := signPattern n u) (b := σ)

private theorem equalitySubspace_comp_equiv (σ : ι → SignType) :
    equalitySubspace (n ∘ e) (σ ∘ e) = equalitySubspace n σ := by
  ext w
  simp only [mem_equalitySubspace, Function.comp_apply]
  exact e.forall_congr (fun k => Iff.rfl)

private theorem cellWeight_comp_equiv (σ : ι → SignType) :
    cellWeight (n ∘ e) (σ ∘ e) = cellWeight n σ := by
  have h0 : σ ∘ e = 0 ↔ σ = 0 :=
    (Function.Surjective.injective_comp_right e.surjective).eq_iff (a := σ) (b := 0)
  unfold cellWeight
  rw [equalitySubspace_comp_equiv]
  simp only [h0]

private theorem cellSum_comp_equiv [Finite ι] {f : E → ℤ}
    (hf : IsCellConstant n f) : cellSum (n ∘ e) f = cellSum n f := by
  cases nonempty_fintype ι
  let _ : Fintype κ := Fintype.ofEquiv ι e.symm
  rw [cellSum_eq_sum_effWeight, cellSum_eq_sum_effWeight]
  have key : ∀ σ : ι → SignType, effWeight (n ∘ e) (σ ∘ e) * f (cellPoint (n ∘ e) (σ ∘ e)) =
      effWeight n σ * f (cellPoint n σ) := by
    intro σ
    by_cases hσ : IsRealizable n σ
    · have hσ' : IsRealizable (n ∘ e) (σ ∘ e) := (isRealizable_comp_equiv n e σ).mpr hσ
      have hw : effWeight (n ∘ e) (σ ∘ e) = effWeight n σ := by
        simp only [effWeight, hσ, hσ', cellWeight_comp_equiv, ↓reduceIte]
      rw [hw]
      have hp : signPattern n (cellPoint (n ∘ e) (σ ∘ e)) = σ := by
        have := signPattern_cellPoint hσ'
        exact (Function.Surjective.injective_comp_right e.surjective) this
      congr 1
      exact (hf _ _ (norm_cellPoint hσ') (norm_cellPoint hσ)
        (hp.trans (signPattern_cellPoint hσ).symm))
    · have hσ' : ¬ IsRealizable (n ∘ e) (σ ∘ e) := by
        rwa [isRealizable_comp_equiv]
      rw [effWeight_of_not hσ, effWeight_of_not hσ', zero_mul, zero_mul]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl SignType)) _ _ fun τ => ?_
  have hτ : τ = (e.arrowCongr (Equiv.refl SignType) τ) ∘ e := by
    funext k
    simp [Equiv.arrowCongr_apply]
  conv_lhs => rw [hτ]
  exact key _

end Reindex

/-! ### Adding one normal -/

section Extend

/-- The family `n` with one more normal `a`, indexed by `Option ι`. -/
private def extend (n : ι → E) (a : E) : Option ι → E := fun o => o.elim a n

/-- The sign pattern on `Option ι` extending `σ` by the sign `s` of the new normal. -/
private def extPat (σ : ι → SignType) (s : SignType) : Option ι → SignType :=
  fun o => o.elim s σ

private theorem signPattern_extend (n : ι → E) (a u : E) :
    signPattern (extend n a) u = extPat (signPattern n u) (SignType.sign ⟪a, u⟫) := by
  funext o
  cases o <;> rfl

private theorem extPat_inj {σ σ' : ι → SignType} {s s' : SignType} :
    extPat σ s = extPat σ' s' ↔ σ = σ' ∧ s = s' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (some i), congrFun h none⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem extPat_eq_zero {σ : ι → SignType} {s : SignType} :
    extPat σ s = 0 ↔ σ = 0 ∧ s = 0 := by
  have h : (0 : Option ι → SignType) = extPat 0 0 := by
    funext o
    cases o <;> rfl
  rw [h, extPat_inj]

private theorem isRealizable_extend_iff (n : ι → E) (a : E) {σ : ι → SignType} {s : SignType} :
    IsRealizable (extend n a) (extPat σ s) ↔
      ∃ u : E, u ≠ 0 ∧ signPattern n u = σ ∧ SignType.sign ⟪a, u⟫ = s := by
  rw [isRealizable_iff]
  simp only [signPattern_extend, extPat_inj]

private theorem isRealizable_of_extend (n : ι → E) (a : E) {σ : ι → SignType} {s : SignType}
    (h : IsRealizable (extend n a) (extPat σ s)) : IsRealizable n σ := by
  obtain ⟨u, hu, hσ, -⟩ := (isRealizable_extend_iff n a).mp h
  exact isRealizable_iff.mpr ⟨u, hu, hσ⟩

private theorem mem_equalitySubspace_extend (n : ι → E) (a : E) {σ : ι → SignType}
    {s : SignType} {w : E} :
    w ∈ equalitySubspace (extend n a) (extPat σ s) ↔
      w ∈ equalitySubspace n σ ∧ (s = 0 → ⟪a, w⟫ = 0) := by
  simp only [mem_equalitySubspace, Option.forall, extend, extPat, Option.elim]
  exact and_comm

private theorem equalitySubspace_extend_of_ne (n : ι → E) (a : E) {σ : ι → SignType}
    {s : SignType} (hs : s ≠ 0) :
    equalitySubspace (extend n a) (extPat σ s) = equalitySubspace n σ := by
  ext w
  rw [mem_equalitySubspace_extend]
  simp [hs]

private theorem equalitySubspace_extend_zero (n : ι → E) (a : E) (σ : ι → SignType) :
    equalitySubspace (extend n a) (extPat σ 0) =
      equalitySubspace n σ ⊓ LinearMap.ker (innerₛₗ ℝ a) := by
  ext w
  rw [mem_equalitySubspace_extend, Submodule.mem_inf, LinearMap.mem_ker, innerₛₗ_apply_apply]
  simp

/-- Cutting a subspace on which `⟪a, ·⟫` does not vanish lowers its dimension by one. -/
private theorem finrank_inf_ker_add_one [FiniteDimensional ℝ E] (W : Submodule ℝ E) {a w : E}
    (hw : w ∈ W) (ha : ⟪a, w⟫ ≠ 0) :
    finrank ℝ ↥(W ⊓ LinearMap.ker (innerₛₗ ℝ a)) + 1 = finrank ℝ W := by
  set φ : E →ₗ[ℝ] ℝ := innerₛₗ ℝ a with hφ
  have hφw : φ w ≠ 0 := ha
  have hsup : W ⊔ LinearMap.ker φ = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    have hx : x = (φ x / φ w) • w + (x - (φ x / φ w) • w) := by abel
    rw [hx]
    refine Submodule.add_mem_sup (W.smul_mem _ hw) ?_
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφw, sub_self]
  have hrange : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun y => ⟨(y / φ w) • w, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφw]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker φ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsup, finrank_top] at h1
  rw [hrange, finrank_top, Module.finrank_self] at h2
  omega

/-- A strict cell is relatively open in its equality subsphere: moving a point of the cell in a
direction of the equality subspace keeps its sign pattern for small positive steps. -/
private theorem exists_signPattern_add_smul [Finite ι] {n : ι → E} {u w : E}
    (hw : w ∈ equalitySubspace n (signPattern n u)) :
    ∃ ε : ℝ, 0 < ε ∧ signPattern n (u + ε • w) = signPattern n u := by
  have h : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ),
      SignType.sign ⟪n i, u + ε • w⟫ = SignType.sign ⟪n i, u⟫ := by
    intro i
    simp only [inner_add_right, inner_smul_right]
    have hc : Tendsto (fun ε : ℝ => ⟪n i, u⟫ + ε * ⟪n i, w⟫) (𝓝 0) (𝓝 ⟪n i, u⟫) := by
      have hcont : Continuous fun ε : ℝ => ⟪n i, u⟫ + ε * ⟪n i, w⟫ := by fun_prop
      simpa using hcont.tendsto 0
    rcases lt_trichotomy ⟪n i, u⟫ 0 with hneg | h0 | hpos
    · filter_upwards [hc.eventually (gt_mem_nhds hneg)] with ε hε
      rw [sign_neg hε, sign_neg hneg]
    · have hw0 : ⟪n i, w⟫ = 0 := hw i (by simp [signPattern, h0])
      exact Filter.Eventually.of_forall fun ε => by rw [hw0, mul_zero, add_zero]
    · filter_upwards [hc.eventually (lt_mem_nhds hpos)] with ε hε
      rw [sign_pos hε, sign_pos hpos]
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ i, SignType.sign ⟪n i, u + ε • w⟫ = SignType.sign ⟪n i, u⟫) ∧ ε ∈ Set.Ioi 0 :=
    ((Filter.eventually_all.mpr h).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, hε, hpos⟩ := hall.exists
  exact ⟨ε, hpos, funext hε⟩

private theorem sign_add_of_sign_eq {x y α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : SignType.sign x = SignType.sign y) :
    SignType.sign (α * x + β * y) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hy : y < 0 := sign_eq_neg_one_iff.mp (by rw [← h]; exact sign_neg hx)
    rw [sign_neg hx, sign_neg (by nlinarith)]
  · have hy : y = 0 := sign_eq_zero_iff.mp (by rw [← h, hx, sign_zero])
    subst hx hy
    simp
  · have hy : 0 < y := sign_eq_one_iff.mp (by rw [← h]; exact sign_pos hx)
    rw [sign_pos hx, sign_pos (by nlinarith)]

/-- A strict cell meeting both open sides of the new hyperplane also meets the hyperplane. -/
private theorem exists_zero_of_pos_of_neg {n : ι → E} {a : E} {σ : ι → SignType} (hσ : σ ≠ 0)
    {u v : E} (hu : signPattern n u = σ) (hv : signPattern n v = σ) (hau : 0 < ⟪a, u⟫)
    (hav : ⟪a, v⟫ < 0) :
    ∃ w : E, w ≠ 0 ∧ signPattern n w = σ ∧ SignType.sign ⟪a, w⟫ = 0 := by
  have hpat : signPattern n ((-⟪a, v⟫) • u + ⟪a, u⟫ • v) = σ := by
    funext i
    have hi : SignType.sign ⟪n i, u⟫ = SignType.sign ⟪n i, v⟫ :=
      (congrFun hu i).trans (congrFun hv i).symm
    simp only [signPattern, inner_add_right, inner_smul_right]
    rw [sign_add_of_sign_eq (neg_pos.mpr hav) hau hi]
    exact congrFun hu i
  refine ⟨_, ?_, hpat, ?_⟩
  · intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hσ
    rw [h0] at hpat
    have := congrFun hpat i
    simp only [signPattern, inner_zero_right, sign_zero] at this
    exact hi this.symm
  · rw [sign_eq_zero_iff, inner_add_right, inner_smul_right, inner_smul_right]
    ring

private theorem sum_signType (g : SignType → ℤ) : ∑ s, g s = g 0 + g (-1) + g 1 := by
  rw [SignType.univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

/-- The weights of the three pieces into which a new normal cuts a sign cell add up to the
weight of the cell. -/
private theorem sum_effWeight_extend [FiniteDimensional ℝ E] [Finite ι] (n : ι → E) (a : E)
    (σ : ι → SignType) :
    ∑ s, effWeight (extend n a) (extPat σ s) = effWeight n σ := by
  rw [sum_signType]
  by_cases hσ : IsRealizable n σ
  swap
  · have h : ∀ s, ¬ IsRealizable (extend n a) (extPat σ s) :=
      fun s h => hσ (isRealizable_of_extend n a h)
    simp only [effWeight_of_not hσ, effWeight_of_not (h _), add_zero]
  obtain ⟨u₀, hu₀, hσu₀⟩ := isRealizable_iff.mp hσ
  have hu₀W : u₀ ∈ equalitySubspace n σ := mem_equalitySubspace_of_signPattern hσu₀
  have hwt : ∀ s, s ≠ 0 → cellWeight (extend n a) (extPat σ s) =
      (-1) ^ (finrank ℝ (equalitySubspace n σ) - 1) := by
    intro s hs
    have hne : extPat σ s ≠ 0 := fun h => hs (extPat_eq_zero.mp h).2
    unfold cellWeight
    rw [equalitySubspace_extend_of_ne n a hs]
    simp [hne]
  have hσw : effWeight n σ = cellWeight n σ := by simp [effWeight, hσ]
  rw [hσw]
  by_cases hA : ∀ w ∈ equalitySubspace n σ, ⟪a, w⟫ = 0
  · have hW0 : equalitySubspace (extend n a) (extPat σ 0) = equalitySubspace n σ := by
      rw [equalitySubspace_extend_zero]
      exact inf_eq_left.mpr fun w hw => hA w hw
    have hnot : ∀ s, s ≠ 0 → ¬ IsRealizable (extend n a) (extPat σ s) := by
      intro s hs h
      obtain ⟨u, -, hu, hs'⟩ := (isRealizable_extend_iff n a).mp h
      rw [hA u (mem_equalitySubspace_of_signPattern hu), sign_zero] at hs'
      exact hs hs'.symm
    have hreal : IsRealizable (extend n a) (extPat σ 0) :=
      (isRealizable_extend_iff n a).mpr ⟨u₀, hu₀, hσu₀, by rw [hA u₀ hu₀W, sign_zero]⟩
    rw [effWeight_of_not (hnot (-1) (by decide)), effWeight_of_not (hnot 1 (by decide))]
    simp only [effWeight, hreal, ↓reduceIte, add_zero]
    unfold cellWeight
    rw [hW0]
    simp only [extPat_eq_zero, and_true]
  push Not at hA
  obtain ⟨w₁, hw₁, ha₁⟩ := hA
  have hrank := finrank_inf_ker_add_one (equalitySubspace n σ) hw₁ ha₁
  rw [← equalitySubspace_extend_zero] at hrank
  obtain ⟨w, hwW, hpos⟩ : ∃ w ∈ equalitySubspace n σ, 0 < ⟪a, w⟫ := by
    rcases lt_or_gt_of_ne ha₁ with h | h
    · exact ⟨-w₁, Submodule.neg_mem _ hw₁, by rw [inner_neg_right]; linarith⟩
    · exact ⟨w₁, hw₁, h⟩
  have hwne : w ≠ 0 := by
    rintro rfl
    simp at hpos
  rcases eq_or_ne σ 0 with rfl | hσ0
  · -- the all-zero sphere splits into two open hemispheres and the equator
    have hpat : ∀ v ∈ equalitySubspace n 0, signPattern n v = 0 :=
      fun v hv => funext fun i => by simp [signPattern, hv i rfl]
    have hP : IsRealizable (extend n a) (extPat 0 1) :=
      (isRealizable_extend_iff n a).mpr ⟨w, hwne, hpat w hwW, sign_pos hpos⟩
    have hN : IsRealizable (extend n a) (extPat 0 (-1)) :=
      (isRealizable_extend_iff n a).mpr ⟨-w, neg_ne_zero.mpr hwne,
        hpat _ (Submodule.neg_mem _ hwW), by rw [inner_neg_right]; exact sign_neg (by linarith)⟩
    have h00 : extPat (0 : ι → SignType) 0 = 0 := extPat_eq_zero.mpr ⟨rfl, rfl⟩
    have hz : effWeight (extend n a) (extPat 0 0) =
        1 - (-1) ^ finrank ℝ (equalitySubspace (extend n a) (extPat 0 0)) := by
      rw [h00, effWeight_zero]
      simp [cellWeight]
    have hP' : effWeight (extend n a) (extPat 0 1) = cellWeight (extend n a) (extPat 0 1) := by
      simp [effWeight, hP]
    have hN' : effWeight (extend n a) (extPat 0 (-1)) =
        cellWeight (extend n a) (extPat 0 (-1)) := by
      simp [effWeight, hN]
    rw [hz, hP', hN', hwt 1 (by decide), hwt (-1) (by decide), cellWeight]
    simp only [↓reduceIte]
    rw [← hrank, Nat.add_sub_cancel, pow_succ]
    ring
  · -- a strict cell is either not cut, or cut into two open pieces and a wall
    have hne0 : extPat σ 0 ≠ 0 := fun h => hσ0 (extPat_eq_zero.mp h).1
    have hcw : cellWeight n σ = (-1) ^ (finrank ℝ (equalitySubspace n σ) - 1) := by
      simp [cellWeight, hσ0]
    have hcw0 : cellWeight (extend n a) (extPat σ 0) =
        (-1) ^ (finrank ℝ (equalitySubspace (extend n a) (extPat σ 0)) - 1) := by
      simp [cellWeight, hne0]
    have hZPN : IsRealizable (extend n a) (extPat σ 0) →
        IsRealizable (extend n a) (extPat σ 1) ∧ IsRealizable (extend n a) (extPat σ (-1)) := by
      intro h
      obtain ⟨u, hu, hpu, hau⟩ := (isRealizable_extend_iff n a).mp h
      have hau0 : ⟪a, u⟫ = 0 := sign_eq_zero_iff.mp hau
      have hwu : w ∈ equalitySubspace n (signPattern n u) := hpu ▸ hwW
      have hwu' : -w ∈ equalitySubspace n (signPattern n u) := Submodule.neg_mem _ hwu
      obtain ⟨ε, hε, hε'⟩ := exists_signPattern_add_smul hwu
      obtain ⟨δ, hδ, hδ'⟩ := exists_signPattern_add_smul hwu'
      have h1 : 0 < ⟪a, u + ε • w⟫ := by
        rw [inner_add_right, inner_smul_right, hau0]
        positivity
      have h2 : ⟪a, u + δ • -w⟫ < 0 := by
        rw [inner_add_right, inner_smul_right, inner_neg_right, hau0]
        nlinarith
      refine ⟨(isRealizable_extend_iff n a).mpr ⟨_, ?_, hε'.trans hpu, sign_pos h1⟩,
        (isRealizable_extend_iff n a).mpr ⟨_, ?_, hδ'.trans hpu, sign_neg h2⟩⟩
      · rintro h0
        rw [h0, inner_zero_right] at h1
        exact lt_irrefl _ h1
      · rintro h0
        rw [h0, inner_zero_right] at h2
        exact lt_irrefl _ h2
    have hPNZ : IsRealizable (extend n a) (extPat σ 1) →
        IsRealizable (extend n a) (extPat σ (-1)) → IsRealizable (extend n a) (extPat σ 0) := by
      intro hP hN
      obtain ⟨u, -, hpu, hau⟩ := (isRealizable_extend_iff n a).mp hP
      obtain ⟨v, -, hpv, hav⟩ := (isRealizable_extend_iff n a).mp hN
      obtain ⟨z, hz, hpz, haz⟩ := exists_zero_of_pos_of_neg hσ0 hpu hpv
        (sign_eq_one_iff.mp hau) (sign_eq_neg_one_iff.mp hav)
      exact (isRealizable_extend_iff n a).mpr ⟨z, hz, hpz, haz⟩
    have hcover : IsRealizable (extend n a) (extPat σ 0) ∨
        IsRealizable (extend n a) (extPat σ 1) ∨ IsRealizable (extend n a) (extPat σ (-1)) := by
      rcases lt_trichotomy ⟪a, u₀⟫ 0 with h | h | h
      · exact Or.inr (Or.inr ((isRealizable_extend_iff n a).mpr ⟨u₀, hu₀, hσu₀, sign_neg h⟩))
      · exact Or.inl ((isRealizable_extend_iff n a).mpr ⟨u₀, hu₀, hσu₀, by rw [h, sign_zero]⟩)
      · exact Or.inr (Or.inl ((isRealizable_extend_iff n a).mpr ⟨u₀, hu₀, hσu₀, sign_pos h⟩))
    rw [hcw]
    by_cases hZ : IsRealizable (extend n a) (extPat σ 0)
    · obtain ⟨hP, hN⟩ := hZPN hZ
      have hpos0 : 1 ≤ finrank ℝ (equalitySubspace (extend n a) (extPat σ 0)) := by
        obtain ⟨u, hu1, hu⟩ := hZ
        refine Submodule.one_le_finrank_iff.mpr (Submodule.ne_bot_iff _ |>.mpr ?_)
        refine ⟨u, mem_equalitySubspace_of_signPattern hu, ?_⟩
        rintro rfl
        simp at hu1
      simp only [effWeight, hZ, hP, hN, ↓reduceIte]
      rw [hcw0, hwt 1 (by decide), hwt (-1) (by decide), ← hrank]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos0
      rw [hk, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
      ring
    · have hPN : ¬ (IsRealizable (extend n a) (extPat σ 1) ∧
          IsRealizable (extend n a) (extPat σ (-1))) := fun h => hZ (hPNZ h.1 h.2)
      rw [effWeight_of_not hZ, zero_add]
      by_cases hP : IsRealizable (extend n a) (extPat σ 1)
      · have hN : ¬ IsRealizable (extend n a) (extPat σ (-1)) := fun hN => hPN ⟨hP, hN⟩
        simp only [effWeight, hP, hN, ↓reduceIte, zero_add]
        exact hwt 1 (by decide)
      · have hN : IsRealizable (extend n a) (extPat σ (-1)) := by
          rcases hcover with h | h | h
          exacts [absurd h hZ, absurd h hP, h]
        simp only [effWeight, hP, hN, ↓reduceIte, add_zero]
        exact hwt (-1) (by decide)

private theorem cellSum_extend [FiniteDimensional ℝ E] [Finite ι] (n : ι → E) (a : E)
    {f : E → ℤ} (hf : IsCellConstant n f) : cellSum (extend n a) f = cellSum n f := by
  cases nonempty_fintype ι
  rw [cellSum_eq_sum_effWeight, cellSum_eq_sum_effWeight]
  rw [Fintype.sum_equiv Equiv.piOptionEquivProd _
    (fun p => effWeight (extend n a) (extPat p.2 p.1) *
      f (cellPoint (extend n a) (extPat p.2 p.1))) fun τ => ?_]
  swap
  · have : extPat (Equiv.piOptionEquivProd τ).2 (Equiv.piOptionEquivProd τ).1 = τ := by
      funext o
      cases o <;> rfl
    rw [this]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : IsRealizable n σ
  · have hterm : ∀ s, effWeight (extend n a) (extPat σ s) *
        f (cellPoint (extend n a) (extPat σ s)) =
          effWeight (extend n a) (extPat σ s) * f (cellPoint n σ) := by
      intro s
      by_cases hs : IsRealizable (extend n a) (extPat σ s)
      · congr 1
        have hp := signPattern_cellPoint hs
        rw [signPattern_extend, extPat_inj] at hp
        exact hf _ _ (norm_cellPoint hs) (norm_cellPoint hσ)
          (hp.1.trans (signPattern_cellPoint hσ).symm)
      · rw [effWeight_of_not hs, zero_mul, zero_mul]
    simp only [hterm]
    rw [← Finset.sum_mul, sum_effWeight_extend]
  · rw [effWeight_of_not hσ, zero_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [effWeight_of_not (fun h => hσ (isRealizable_of_extend n a h)), zero_mul]

end Extend

/-! ### Refinement invariance -/

/-- Reassociating an extra `Option` index. -/
private def optionSumEquiv (ι α : Type*) : Option (ι ⊕ α) ≃ ι ⊕ Option α where
  toFun
    | none => Sum.inr none
    | some (Sum.inl i) => Sum.inl i
    | some (Sum.inr x) => Sum.inr (some x)
  invFun
    | Sum.inl i => some (Sum.inl i)
    | Sum.inr none => none
    | Sum.inr (some x) => some (Sum.inr x)
  left_inv o := by rcases o with _ | i | x <;> rfl
  right_inv s := by rcases s with i | _ | x <;> rfl

private theorem cellSum_sumElim [FiniteDimensional ℝ E] [Finite ι] (n : ι → E) {f : E → ℤ}
    (hf : IsCellConstant n f) (κ : Type*) [Finite κ] (m : κ → E) :
    cellSum (Sum.elim n m) f = cellSum n f := by
  refine Finite.induction_empty_option
    (P := fun κ => Finite κ → ∀ m : κ → E, cellSum (Sum.elim n m) f = cellSum n f)
    ?_ ?_ ?_ κ ‹_› m
  · intro α β e hα _ m
    have hαf : Finite α := Finite.of_equiv β e.symm
    have hc : IsCellConstant (Sum.elim n m) f :=
      isCellConstant_of_forall_exists hf fun i => ⟨Sum.inl i, rfl⟩
    rw [← cellSum_comp_equiv (Sum.elim n m) (Equiv.sumCongr (Equiv.refl ι) e) hc]
    have : Sum.elim n m ∘ Equiv.sumCongr (Equiv.refl ι) e = Sum.elim n (m ∘ e) := by
      funext x
      cases x <;> rfl
    rw [this]
    exact hα hαf _
  · intro _ m
    have : Sum.elim n m = n ∘ Equiv.sumEmpty ι PEmpty := by
      funext x
      rcases x with i | ⟨⟨⟩⟩
      rfl
    rw [this]
    exact cellSum_comp_equiv n _ hf
  · intro α _ hα _ m
    have hc : IsCellConstant (Sum.elim n m) f :=
      isCellConstant_of_forall_exists hf fun i => ⟨Sum.inl i, rfl⟩
    rw [← cellSum_comp_equiv (Sum.elim n m) (optionSumEquiv ι α) hc]
    have : Sum.elim n m ∘ optionSumEquiv ι α = extend (Sum.elim n (m ∘ some)) (m none) := by
      funext o
      rcases o with _ | i | x <;> rfl
    rw [this, cellSum_extend _ _
      (isCellConstant_of_forall_exists hf fun i => ⟨Sum.inl i, rfl⟩)]
    exact hα inferInstance _

/-- The weighted sign-cell sum does not depend on the family of normals, among families on
whose cells the function is constant. -/
theorem cellSum_eq_of_isCellConstant [FiniteDimensional ℝ E] [Finite ι] [Finite κ]
    {n : ι → E} {m : κ → E} {f : E → ℤ} (hn : IsCellConstant n f) (hm : IsCellConstant m f) :
    cellSum n f = cellSum m f := by
  rw [← cellSum_sumElim n hn κ m, ← cellSum_sumElim m hm ι n]
  have hc : IsCellConstant (Sum.elim m n) f :=
    isCellConstant_of_forall_exists hm fun k => ⟨Sum.inl k, rfl⟩
  rw [← cellSum_comp_equiv (Sum.elim m n) (Equiv.sumComm ι κ) hc]
  congr 1
  funext x
  cases x <;> rfl

/-- The total weight of the sign cells of any finite family is the Euler characteristic
`1 - (-1) ^ finrank ℝ E` of the unit sphere. -/
theorem cellSum_one [FiniteDimensional ℝ E] [Finite ι] (n : ι → E) :
    cellSum n (fun _ => 1) = 1 - (-1) ^ finrank ℝ E := by
  rw [cellSum_eq_of_isCellConstant (m := (PEmpty.elim : PEmpty.{1} → E))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)]
  rw [cellSum_eq_sum_effWeight, Fintype.sum_subsingleton _ 0]
  have htop : equalitySubspace (PEmpty.elim : PEmpty.{1} → E) 0 = ⊤ := by
    ext w
    simp [mem_equalitySubspace]
  rw [effWeight_zero, mul_one, cellWeight]
  simp only [↓reduceIte]
  rw [htop, finrank_top]

/-- The intersection on the unit sphere of the open hemispheres specified by the normals in the
nonempty finset `A` from the family has weight `(-1) ^ (finrank ℝ E - 1)` if the intersection is
nonempty and `0` if it is empty. -/
theorem cellSum_openHemispheres [FiniteDimensional ℝ E] [Finite ι] (n : ι → E)
    (A : Finset E) (hA : A.Nonempty) (hAn : ∀ a ∈ A, ∃ i, n i = a) :
    cellSum n (fun u => if ∀ a ∈ A, 0 < ⟪a, u⟫ then 1 else 0) =
      if ∃ u : E, ∀ a ∈ A, 0 < ⟪a, u⟫ then (-1) ^ (finrank ℝ E - 1) else 0 := by
  set f : E → ℤ := fun u => if ∀ a ∈ A, 0 < ⟪a, u⟫ then 1 else 0 with hf
  let m : A → E := Subtype.val
  have hcongr : ∀ u v : E, (∀ a ∈ A, SignType.sign ⟪a, u⟫ = SignType.sign ⟪a, v⟫) →
      f u = f v := by
    intro u v h
    simp only [hf]
    congr 1
    refine propext (forall₂_congr fun a ha => ?_)
    rw [← sign_eq_one_iff, ← sign_eq_one_iff, h a ha]
  have hn : IsCellConstant n f := by
    intro u v _ _ huv
    refine hcongr u v fun a ha => ?_
    obtain ⟨i, rfl⟩ := hAn a ha
    exact congrFun huv i
  have hm : IsCellConstant m f := fun u v _ _ huv =>
    hcongr u v fun a ha => congrFun huv ⟨a, ha⟩
  rw [cellSum_eq_of_isCellConstant hn hm, cellSum_eq_sum_effWeight,
    Finset.sum_eq_single (1 : A → SignType)]
  · obtain ⟨a₀, ha₀⟩ := hA
    have hreal : IsRealizable m 1 ↔ ∃ u : E, ∀ a ∈ A, 0 < ⟪a, u⟫ := by
      rw [isRealizable_iff]
      constructor
      · rintro ⟨u, -, hu⟩
        exact ⟨u, fun a ha => sign_eq_one_iff.mp (congrFun hu ⟨a, ha⟩)⟩
      · rintro ⟨u, hu⟩
        refine ⟨u, ?_, funext fun a => sign_pos (hu a a.2)⟩
        rintro rfl
        simpa using hu a₀ ha₀
    have hne : (1 : A → SignType) ≠ 0 := Function.ne_iff.mpr ⟨⟨a₀, ha₀⟩, by simp⟩
    have htop : equalitySubspace m 1 = ⊤ := by
      ext w
      simp [mem_equalitySubspace]
    by_cases h : ∃ u : E, ∀ a ∈ A, 0 < ⟪a, u⟫
    · have hr : IsRealizable m 1 := hreal.mpr h
      have hval : f (cellPoint m 1) = 1 := by
        have hp := signPattern_cellPoint hr
        have hall : ∀ a ∈ A, 0 < ⟪a, cellPoint m 1⟫ :=
          fun a ha => sign_eq_one_iff.mp (congrFun hp ⟨a, ha⟩)
        simp only [hf]
        split_ifs
        rfl
      simp only [hval, mul_one, h, ↓reduceIte]
      simp only [effWeight, hr, cellWeight, hne, ↓reduceIte]
      rw [htop, finrank_top]
    · rw [effWeight_of_not (fun hr => h (hreal.mp hr)), zero_mul]
      simp only [h, ↓reduceIte]
  · intro τ _ hτ
    by_cases hr : IsRealizable m τ
    · have hp := signPattern_cellPoint hr
      have hval : f (cellPoint m τ) = 0 := by
        simp only [hf, ite_eq_right_iff, one_ne_zero, imp_false]
        intro hall
        apply hτ
        rw [← hp]
        funext a
        exact sign_pos (hall a a.2)
      rw [hval, mul_zero]
    · rw [effWeight_of_not hr, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The integer-valued indicator of the directions having positive inner product with every
normal in `A`. On the unit sphere this indicates the intersection of the corresponding open
hemispheres. -/
noncomputable def openHemispheresIndicator (A : Finset E) : E → ℤ :=
  fun u => if ∀ a ∈ A, 0 < ⟪a, u⟫ then 1 else 0

/-- The sign-cell sum of the indicator of the intersection of open hemispheres on the unit
sphere, for a nonempty finset `A` of normals from the family. The sum is
`(-1) ^ (finrank ℝ E - 1)` if the intersection is nonempty and `0` if it is empty. -/
theorem cellSum_openHemispheresIndicator [FiniteDimensional ℝ E] [Finite ι] (n : ι → E)
    (A : Finset E) (hA : A.Nonempty) (hAn : ∀ a ∈ A, ∃ i, n i = a) :
    cellSum n (openHemispheresIndicator A) =
      if ∃ u : E, ∀ a ∈ A, 0 < ⟪a, u⟫ then (-1) ^ (finrank ℝ E - 1) else 0 := by
  unfold openHemispheresIndicator
  exact cellSum_openHemispheres n A hA hAn

/-- The weighted sign-cell sum is additive in the function. -/
theorem cellSum_add [Finite ι] (n : ι → E) (f g : E → ℤ) :
    cellSum n (f + g) = cellSum n f + cellSum n g := by
  cases nonempty_fintype ι
  simp only [cellSum_eq_sum_effWeight, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The weighted sign-cell sum commutes with multiplication by a constant. -/
theorem cellSum_const_mul [Finite ι] (n : ι → E) (c : ℤ) (f : E → ℤ) :
    cellSum n (fun u => c * f u) = c * cellSum n f := by
  cases nonempty_fintype ι
  simp only [cellSum_eq_sum_effWeight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- The weighted sign-cell sum commutes with finite sums of functions. -/
theorem cellSum_sum [Finite ι] {α : Type*} (n : ι → E) (s : Finset α) (f : α → E → ℤ) :
    cellSum n (fun u => ∑ a ∈ s, f a u) = ∑ a ∈ s, cellSum n (f a) := by
  cases nonempty_fintype ι
  simp only [cellSum_eq_sum_effWeight, Finset.mul_sum]
  exact Finset.sum_comm

/-- Evaluation of the weighted sign-cell sum from an explicit list `P` of the realizable sign
patterns. -/
theorem cellSum_eq_finset_sum (n : ι → E) (f : E → ℤ) (P : Finset (ι → SignType))
    (hP : ∀ σ, σ ∈ P ↔ IsRealizable n σ) :
    cellSum n f = ∑ σ ∈ P, cellWeight n σ * f (cellPoint n σ) := by
  rw [cellSum, ← finsum_mem_coe_finset]
  refine finsum_congr fun σ => ?_
  rw [Finset.mem_coe, hP]

end TDA.Topology.SignCell
