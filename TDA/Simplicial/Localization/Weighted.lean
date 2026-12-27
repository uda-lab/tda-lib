import TDA.Simplicial.Localization.Basic
import TDA.Simplicial.Patch.Boundary
import TDA.Simplicial.Localization.Lift.Cofaces
import Mathlib.InformationTheory.Hamming

set_option autoImplicit false

open TDA.Simplicial TDA.Simplicial.Localization
open scoped BigOperators Matrix

namespace TDA.Simplicial.Localization

variable {r c : ℕ}

/-- The number of nonzero coordinates of a binary vector. -/
def wt (z : Fin r → F) : ℕ := hammingNorm z

/-- A binary assignment leaves at most `k` equations unsatisfied. -/
def residualLE (P : Patch.Ports r c) (b : Fin r → F) (k : ℕ) : Prop :=
  ∃ x : Fin c → F, wt (b + Patch.mat P *ᵥ x) ≤ k

/-- `residualLE` as the existence of an assignment. -/
theorem residualLE_iff (P : Patch.Ports r c) (b : Fin r → F) (k : ℕ) :
    residualLE P b k ↔ ∃ x : Fin c → F, wt (b + Patch.mat P *ᵥ x) ≤ k :=
  Iff.rfl

private theorem rowRing_eq_iff (P : Patch.Ports r c) {i j : Fin r} {s t : Fin 3} :
    Patch.rowRing P i s = Patch.rowRing P j t ↔ i = j ∧ s = t := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [Patch.rowRing, Patch.code_row] at hv
    have hi : i.val = j.val := by omega
    have hs : s.val = t.val := by omega
    exact ⟨Fin.ext hi, Fin.ext hs⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem rowRing_mem_rowEdge_iff (P : Patch.Ports r c) (i j : Fin r)
    (t s : Fin 3) :
    Patch.rowRing P i t ∈ Patch.rowEdge P j s ↔
      i = j ∧ (t = s ∨ t = Patch.cycNext s) := by
  rw [Patch.rowEdge_eq_pair]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [rowRing_eq_iff, rowRing_eq_iff]
  constructor
  · intro h
    rcases h with ⟨hij, hts⟩ | ⟨hij, htn⟩
    · exact ⟨hij, Or.inl hts⟩
    · exact ⟨hij, Or.inr htn⟩
  · rintro ⟨hij, hts | htn⟩
    · exact Or.inl ⟨hij, hts⟩
    · exact Or.inr ⟨hij, htn⟩

private theorem rowTag_sum (P : Patch.Ports r c) (a : Patch.Edge P → F)
    (hzero : ∀ e, (∀ i t, e ≠ Sum.inl (i, t)) → a e = 0)
    (i : Fin r) (t : Fin 3) :
    (∑ e : Patch.Edge P,
      if {Patch.rowRing P i t} ⊆ Patch.edge P e then a e else 0) =
      ∑ s : Fin 3,
        if t = s ∨ t = Patch.cycNext s then a (Sum.inl (i, s)) else 0 := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hmid : ∀ e : Σ j : Fin c, Patch.LocalEdge P j,
      (if {Patch.rowRing P i t} ⊆ Patch.edge P (Sum.inr (Sum.inl e))
        then a (Sum.inr (Sum.inl e)) else 0) = 0 := by
    intro e
    have hz : a (Sum.inr (Sum.inl e)) = 0 :=
      hzero _ (by intro j s heq; cases heq)
    by_cases h : {Patch.rowRing P i t} ⊆ Patch.edge P (Sum.inr (Sum.inl e))
    · simp [h, hz]
    · simp [h]
  have hpad : ∀ e : Fin 3,
      (if {Patch.rowRing P i t} ⊆ Patch.edge P (Sum.inr (Sum.inr e))
        then a (Sum.inr (Sum.inr e)) else 0) = 0 := by
    intro e
    have hz : a (Sum.inr (Sum.inr e)) = 0 :=
      hzero _ (by intro j s heq; cases heq)
    by_cases h : {Patch.rowRing P i t} ⊆ Patch.edge P (Sum.inr (Sum.inr e))
    · simp [h, hz]
    · simp [h]
  have hmidSum :
      (∑ e : Σ j : Fin c, Patch.LocalEdge P j,
        if {Patch.rowRing P i t} ⊆ Patch.edge P (Sum.inr (Sum.inl e))
          then a (Sum.inr (Sum.inl e)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    exact hmid e
  have hpadSum :
      (∑ e : Fin 3,
        if {Patch.rowRing P i t} ⊆ Patch.edge P (Sum.inr (Sum.inr e))
          then a (Sum.inr (Sum.inr e)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    exact hpad e
  rw [hmidSum, hpadSum, add_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [Patch.edge_row, Finset.singleton_subset_iff, rowRing_mem_rowEdge_iff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Ne.symm hji]
  · simp

private theorem noRowTag_sum (P : Patch.Ports r c) (a : Patch.Edge P → F)
    (hzero : ∀ e, (∀ i t, e ≠ Sum.inl (i, t)) → a e = 0)
    (v : Fin (Patch.size P))
    (hnot : ∀ i t, v ≠ Patch.rowRing P i t) :
    (∑ e : Patch.Edge P, if {v} ⊆ Patch.edge P e then a e else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro e he
  cases e with
  | inl row =>
    rcases row with ⟨i, t⟩
    by_cases hmem : {v} ⊆ Patch.edge P (Sum.inl (i, t))
    · have hv : v ∈ Patch.rowEdge P i t := by
        change v ∈ Patch.edge P (Sum.inl (i, t))
        exact Finset.mem_of_subset hmem (by simp)
      change v ∈ {Patch.rowRing P i t, Patch.rowRing P i (Patch.cycNext t)} at hv
      have hv' : v = Patch.rowRing P i t ∨
          v = Patch.rowRing P i (Patch.cycNext t) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
      rcases hv' with hv' | hv'
      · exact (hnot i t hv').elim
      · exact (hnot i (Patch.cycNext t) hv').elim
    · simp [hmem]
  | inr edge =>
    have hz := hzero (Sum.inr edge) (by intro i t heq; cases heq)
    simp [hz]

private def singletonVertex (P : Patch.Ports r c) (v : Fin (Patch.size P)) :
    Face (Patch.K P) 0 :=
  ⟨{v}, Patch.singleton_mem P v, by simp⟩

private theorem binary_add_self_eq_zero (a : F) : a + a = 0 := by
  have htwo : (2 : F) = 0 := by decide
  calc
    a + a = (2 : F) * a := by rw [← two_mul]
    _ = 0 := by rw [htwo]; simp

private theorem cycleBoundary_sum_zero (P : Patch.Ports r c)
    (z : Cycle1 (Patch.complex P)) (u : Face (Patch.K P) 0) :
    (∑ e : Patch.Edge P,
      if u.1 ⊆ Patch.edge P e then z.val (Patch.edgeEquiv P e) else 0) = 0 := by
  classical
  have hz := z.property
  change z.val ∈ coordinateCycles (Patch.K P) F (0 + 1) at hz
  rw [coordinateCycles_succ (Patch.K P) F 0] at hz
  have hker : Matrix.toLin' (boundaryMatrix (Patch.K P) F 0) z.val = 0 :=
    LinearMap.mem_ker.mp hz
  have hpoint :
      (coordinateBoundaryToCycles (Patch.K P) F 0 z.val : Face (Patch.K P) 0 → F) = 0 := by
    ext v
    change (Matrix.toLin' (boundaryMatrix (Patch.K P) F 0) z.val) v = 0
    exact congrFun hker v
  have hsum := congrFun hpoint u
  rw [boundary_apply_binary] at hsum
  rw [← (Patch.edgeEquiv P).sum_comp] at hsum
  exact hsum

private theorem patchBoundary_loop_zero (P : Patch.Ports r c) (b : Fin r → F)
    (u : Face (Patch.K P) 0) :
    (coordinateBoundaryToCycles (Patch.K P) F 0
      (Patch.loop P b ∘ (Patch.edgeEquiv P).symm) : Face (Patch.K P) 0 → F) u = 0 := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp u.2.2
  have hu : u = singletonVertex P v := by
    apply Subtype.ext
    simpa [singletonVertex] using hv
  rw [hu]
  obtain ⟨tag, rfl⟩ := (Patch.code P).surjective v
  have hzero : ∀ e : Patch.Edge P,
      (∀ i t, e ≠ Sum.inl (i, t)) → Patch.loop P b e = 0 := by
    intro e he
    cases e with
    | inl row => exact (he row.1 row.2 rfl).elim
    | inr edge => cases edge <;> rfl
  change (coordinateBoundaryToCycles (Patch.K P) F 0
      (Patch.loop P b ∘ (Patch.edgeEquiv P).symm) : Face (Patch.K P) 0 → F)
      ⟨{Patch.code P tag}, Patch.singleton_mem P (Patch.code P tag), by simp⟩ = 0
  rw [boundary_apply_binary, ← (Patch.edgeEquiv P).sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Patch.edgeEquiv_val]
  rcases tag with row | rest
  · rcases row with ⟨i, t⟩
    change (∑ e : Patch.Edge P,
      if {Patch.rowRing P i t} ⊆ Patch.edge P e then Patch.loop P b e else 0) = 0
    rw [rowTag_sum P (Patch.loop P b) hzero i t]
    have hnext0 : Patch.cycNext (0 : Fin 3) = 1 := by decide
    have hnext1 : Patch.cycNext (1 : Fin 3) = 2 := by decide
    have hnext2 : Patch.cycNext (2 : Fin 3) = 0 := by decide
    fin_cases t <;>
      simp [Patch.loop, Fin.sum_univ_three, hnext0, hnext1, hnext2,
        binary_add_self_eq_zero]
  · rcases rest with col | pad
    · apply noRowTag_sum P (Patch.loop P b) hzero _
      intro i t heq
      have hcode := (Patch.code_injective P) heq
      cases hcode
    · apply noRowTag_sum P (Patch.loop P b) hzero _
      intro i t heq
      have hcode := (Patch.code_injective P) heq
      cases hcode

private theorem rowLoop_mem_cycles (P : Patch.Ports r c) (b : Fin r → F) :
    (Patch.loop P b ∘ (Patch.edgeEquiv P).symm) ∈ Cycle1 (Patch.complex P) := by
  classical
  change (Patch.loop P b ∘ (Patch.edgeEquiv P).symm) ∈
    coordinateCycles (Patch.K P) F (0 + 1)
  rw [coordinateCycles_succ (Patch.K P) F 0]
  rw [LinearMap.mem_ker]
  ext u
  change (coordinateBoundaryToCycles (Patch.K P) F 0
    (Patch.loop P b ∘ (Patch.edgeEquiv P).symm) : Face (Patch.K P) 0 → F) u = 0
  exact patchBoundary_loop_zero P b u

private theorem binary_eq_of_add_eq_zero {a b : F} (h : a + b = 0) : a = b := by
  calc
    a = a + 0 := by simp
    _ = a + (a + b) := by rw [h]
    _ = (a + a) + b := by ac_rfl
    _ = 0 + b := by rw [binary_add_self_eq_zero]
    _ = b := by simp

private theorem rowSupportedCycle_eq_loop (P : Patch.Ports r c)
    (z : Cycle1 (Patch.complex P))
    (hzero : ∀ e : Patch.Edge P,
      (∀ i t, e ≠ Sum.inl (i, t)) → z.val (Patch.edgeEquiv P e) = 0) :
    ∃ b : Fin r → F, z.val = Patch.loop P b ∘ (Patch.edgeEquiv P).symm := by
  classical
  let a : Patch.Edge P → F := fun e => z.val (Patch.edgeEquiv P e)
  have hazero : ∀ e, (∀ i t, e ≠ Sum.inl (i, t)) → a e = 0 := hzero
  have hnext0 : Patch.cycNext (0 : Fin 3) = 1 := by decide
  have hnext1 : Patch.cycNext (1 : Fin 3) = 2 := by decide
  have hnext2 : Patch.cycNext (2 : Fin 3) = 0 := by decide
  have h01 (i : Fin r) : a (Sum.inl (i, 0)) = a (Sum.inl (i, 1)) := by
    have hsum0 := cycleBoundary_sum_zero P z (singletonVertex P (Patch.rowRing P i 1))
    have hsum : (∑ e : Patch.Edge P,
        if {Patch.rowRing P i 1} ⊆ Patch.edge P e then a e else 0) = 0 := by
      simpa [a, singletonVertex] using hsum0
    rw [rowTag_sum P a hazero i 1] at hsum
    have hcoeff : a (Sum.inl (i, 0)) + a (Sum.inl (i, 1)) = 0 := by
      simpa [Fin.sum_univ_three, hnext0, hnext1, hnext2, a, singletonVertex] using hsum
    exact binary_eq_of_add_eq_zero hcoeff
  have h12 (i : Fin r) : a (Sum.inl (i, 1)) = a (Sum.inl (i, 2)) := by
    have hsum0 := cycleBoundary_sum_zero P z (singletonVertex P (Patch.rowRing P i 2))
    have hsum : (∑ e : Patch.Edge P,
        if {Patch.rowRing P i 2} ⊆ Patch.edge P e then a e else 0) = 0 := by
      simpa [a, singletonVertex] using hsum0
    rw [rowTag_sum P a hazero i 2] at hsum
    have hcoeff : a (Sum.inl (i, 1)) + a (Sum.inl (i, 2)) = 0 := by
      simpa [Fin.sum_univ_three, hnext0, hnext1, hnext2, a, singletonVertex] using hsum
    exact binary_eq_of_add_eq_zero hcoeff
  let b : Fin r → F := fun i => a (Sum.inl (i, 0))
  have ha : a = Patch.loop P b := by
    funext e
    cases e with
    | inl row =>
      rcases row with ⟨i, t⟩
      fin_cases t
      · rfl
      · exact (h01 i).symm
      · exact (h01 i).trans (h12 i) |>.symm
    | inr edge =>
      have hz := hazero (Sum.inr edge) (by intro i t heq; cases heq)
      cases edge <;> simpa [Patch.loop] using hz
  refine ⟨b, ?_⟩
  funext e
  simpa [a] using congrFun ha ((Patch.edgeEquiv P).symm e)

/-- The sum of the row loops selected by the right-hand side vector. -/
noncomputable def reference (P : Patch.Ports r c) (b : Fin r → F) :
    Cycle1 (Patch.complex P) :=
  ⟨Patch.loop P b ∘ (Patch.edgeEquiv P).symm, rowLoop_mem_cycles P b⟩

/-- Give unit cost to row edges and `3*r+1` to every other edge, including the pad. -/
noncomputable def weights (P : Patch.Ports r c) : EdgeOf (Patch.complex P) → ℕ :=
  fun e =>
    match (Patch.edgeEquiv P).symm e with
    | Sum.inl _ => 1
    | Sum.inr _ => 3 * r + 1

/-- The value of `reference` at the edge labelled by `e`. -/
theorem reference_val (P : Patch.Ports r c) (b : Fin r → F) (e : Patch.Edge P) :
    (reference P b).val (Patch.edgeEquiv P e) = Patch.loop P b e := by
  simp [reference]

/-- Every edge weight is positive and at most `3*r+1`. -/
theorem weights_bounds (P : Patch.Ports r c) (e : EdgeOf (Patch.complex P)) :
    0 < weights P e ∧ weights P e ≤ 3 * r + 1 := by
  classical
  cases h : (Patch.edgeEquiv P).symm e with
  | inl row => simp [weights, h]
  | inr edge => simp [weights, h]

private theorem rowCost_sum (b : Fin r → F) :
    (∑ i : Fin r, if b i = 0 then 0 else 3) = 3 * wt b := by
  classical
  have hcount : (∑ i : Fin r, if b i ≠ 0 then 1 else 0) = wt b := by
    rw [wt, hammingNorm, ← Finset.card_filter (fun i : Fin r => b i ≠ 0) Finset.univ]
  calc
    (∑ i : Fin r, if b i = 0 then 0 else 3) =
        ∑ i : Fin r, 3 * (if b i ≠ 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : b i = 0 <;> simp [h]
    _ = 3 * (∑ i : Fin r, if b i ≠ 0 then 1 else 0) := by
      rw [Finset.mul_sum]
    _ = 3 * wt b := by rw [hcount]

/-- The reference cycle has cost three times the Hamming weight of `b`. -/
theorem reference_cost (P : Patch.Ports r c) (b : Fin r → F) :
    cost (Patch.complex P) (weights P) (reference P b).val = 3 * wt b := by
  classical
  calc
    cost (Patch.complex P) (weights P) (reference P b).val =
        ∑ i : Fin r, if b i = 0 then 0 else 3 := by
      unfold cost
      rw [← (Patch.edgeEquiv P).sum_comp]
      simp only [reference_val, weights, Equiv.symm_apply_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [Patch.loop, Fin.sum_univ_three]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : b i = 0 <;> simp [h]
    _ = 3 * wt b := rowCost_sum b

private theorem nonrow_cost_lower_bound (P : Patch.Ports r c)
    (z : Chain1 (Patch.complex P)) (e : Patch.Edge P)
    (hrow : ∀ i t, e ≠ Sum.inl (i, t)) (hne : z (Patch.edgeEquiv P e) ≠ 0) :
    3 * r + 1 ≤ cost (Patch.complex P) (weights P) z := by
  classical
  have hw : weights P (Patch.edgeEquiv P e) = 3 * r + 1 := by
    cases e with
    | inl row => exact (hrow row.1 row.2 rfl).elim
    | inr edge => simp [weights]
  unfold cost
  calc
    3 * r + 1 =
        (if z (Patch.edgeEquiv P e) = 0 then 0 else weights P (Patch.edgeEquiv P e)) := by
      simp [hne, hw]
    _ ≤ ∑ f : EdgeOf (Patch.complex P),
        if z f = 0 then 0 else weights P f :=
      Finset.single_le_sum (f := fun f => if z f = 0 then 0 else weights P f)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

/-- Minimum weighted support of the reference class equals three times the residual weight. -/
theorem weighted_iff (P : Patch.Ports r c) (b : Fin r → F) (k : ℕ) :
    attainable (Patch.complex P) (weights P) (reference P b) k ↔
      ∃ x : Fin c → F, 3 * wt (b + Patch.mat P *ᵥ x) ≤ k := by
  constructor
  · intro hatt
    by_cases hk : 3 * r + 1 ≤ k
    · have hwt : wt b ≤ r := by
        simpa [wt] using (hammingNorm_le_card_fintype (x := b))
      use 0
      simpa using (by omega : 3 * wt b ≤ k)
    · have hk' : k < 3 * r + 1 := Nat.lt_of_not_ge hk
      obtain ⟨y, hy, hcost⟩ := hatt
      have hzero : ∀ e : Patch.Edge P,
          (∀ i t, e ≠ Sum.inl (i, t)) → y.val (Patch.edgeEquiv P e) = 0 := by
        intro e he
        by_contra hne
        have hle := nonrow_cost_lower_bound P y.val e he hne
        omega
      obtain ⟨v, hv⟩ := rowSupportedCycle_eq_loop P y hzero
      have hyref : y = reference P v := by
        apply Subtype.ext
        simpa [reference] using hv
      have hcost' : 3 * wt v ≤ k := by
        rw [hyref, reference_cost] at hcost
        exact hcost
      obtain ⟨X, hX⟩ :=
        (mem_coordinateBoundaries_iff (Patch.K P) F 1 (y - reference P b)).mp hy
      let patchFill : Patch.Tri P → F := X ∘ Patch.triEquiv P
      have hcomp : patchFill ∘ (Patch.triEquiv P).symm = X := by
        funext t
        simp [patchFill]
      have hdelta : Patch.δ P patchFill = Patch.loop P (v - b) := by
        funext e
        calc
          Patch.δ P patchFill e =
              (boundaryMatrix (Patch.K P) F 1 *ᵥ
                (patchFill ∘ (Patch.triEquiv P).symm)) (Patch.edgeEquiv P e) :=
            (Patch.boundaryMatrix_mulVec_eq_delta P patchFill e).symm
          _ = (boundaryMatrix (Patch.K P) F 1 *ᵥ X) (Patch.edgeEquiv P e) := by
            rw [hcomp]
          _ = (y - reference P b).val (Patch.edgeEquiv P e) :=
            congrFun hX (Patch.edgeEquiv P e)
          _ = Patch.loop P (v - b) e := by
            change y.val (Patch.edgeEquiv P e) -
              (reference P b).val (Patch.edgeEquiv P e) = Patch.loop P (v - b) e
            rw [hv, reference_val]
            cases e with
            | inl row => simp [Patch.loop]
            | inr rest => cases rest <;> simp [Patch.loop]
      obtain ⟨x, hxfill, hmat⟩ := (Patch.supported_iff P patchFill (v - b)).mp hdelta
      have hresidual : b + Patch.mat P *ᵥ x = v := by
        funext i
        have hi := congrFun hmat i
        change b i + (Patch.mat P *ᵥ x) i = v i
        calc
          b i + (Patch.mat P *ᵥ x) i = b i + (v - b) i := by rw [hi]
          _ = (v - b) i + b i := by ac_rfl
          _ = v i := sub_add_cancel _ _
      exact ⟨x, by simpa [hresidual] using hcost'⟩
  · rintro ⟨x, hx⟩
    apply (attainable_iff_filling (Patch.complex P) (weights P) (reference P b) k).2
    refine ⟨Patch.fill P x ∘ (Patch.triEquiv P).symm, ?_⟩
    have hchain :
        (reference P b).val +
            boundaryMatrix (Patch.K P) F 1 *ᵥ
              (Patch.fill P x ∘ (Patch.triEquiv P).symm) =
          (reference P (b + Patch.mat P *ᵥ x)).val := by
      funext e
      obtain ⟨tag, rfl⟩ := (Patch.edgeEquiv P).surjective e
      calc
        (reference P b).val (Patch.edgeEquiv P tag) +
            (boundaryMatrix (Patch.K P) F 1 *ᵥ
              (Patch.fill P x ∘ (Patch.triEquiv P).symm)) (Patch.edgeEquiv P tag) =
          Patch.loop P b tag + Patch.δ P (Patch.fill P x) tag := by
            rw [reference_val, Patch.boundaryMatrix_mulVec_eq_delta]
        _ = Patch.loop P (b + Patch.mat P *ᵥ x) tag := by
          rw [Patch.boundary_fill]
          cases tag with
          | inl row => rcases row with ⟨i, t⟩; simp [Patch.loop]
          | inr rest => cases rest <;> simp [Patch.loop]
        _ = (reference P (b + Patch.mat P *ᵥ x)).val (Patch.edgeEquiv P tag) :=
          (reference_val P (b + Patch.mat P *ᵥ x) tag).symm
    rw [hchain, reference_cost]
    exact hx

end TDA.Simplicial.Localization
