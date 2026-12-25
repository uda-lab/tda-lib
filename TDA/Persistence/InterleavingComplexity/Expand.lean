import TDA.Persistence.InterleavingComplexity.Compress

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

variable {n s : ℕ}
variable {L N : Family n s}

private theorem fits_mul {α β γ : Type} [Fintype β] (δ ε : ℝ≥0)
    {source : α → Grade} {middle : β → Grade} {target : γ → Grade}
    {A : Matrix β α F} {B : Matrix γ β F}
    (hA : fits δ source middle A) (hB : fits ε middle target B) :
    fits (δ + ε) source target (B * A) := by
  classical
  intro i k hik
  have hsum : (∑ j : β, B i j * A j k) ≠ 0 := by
    simpa [Matrix.mul_apply] using hik
  obtain ⟨j, hj⟩ : ∃ j : β, B i j * A j k ≠ 0 := by
    by_contra hall
    have hall_zero : ∀ j : β, B i j * A j k = 0 := by
      intro j
      by_contra hj
      exact hall ⟨j, hj⟩
    exact hsum (Finset.sum_eq_zero fun j _ => hall_zero j)
  calc
    target i ≤ translation ε (middle j) := hB i j (left_ne_zero_of_mul hj)
    _ ≤ translation ε (translation δ (source k)) :=
      (translation ε).monotone (hA j k (right_ne_zero_of_mul hj))
    _ = translation (δ + ε) (source k) := by
      funext c
      simp only [CoordinateShift.translation_apply]
      push_cast
      ring

private theorem fits_add {α β : Type} (δ : ℝ≥0) {source : α → Grade}
    {target : β → Grade} {A B : Matrix β α F}
    (hA : fits δ source target A) (hB : fits δ source target B) :
    fits δ source target (A + B) := by
  classical
  intro i j hij
  have hne : A i j ≠ 0 ∨ B i j ≠ 0 := by
    by_cases hAij : A i j ≠ 0
    · exact Or.inl hAij
    · by_cases hBij : B i j ≠ 0
      · exact Or.inr hBij
      · have hA0 : A i j = 0 := by
          by_contra hA0
          exact hAij hA0
        have hB0 : B i j = 0 := by
          by_contra hB0
          exact hBij hB0
        exact (hij (by simp [Matrix.add_apply, hA0, hB0])).elim
  rcases hne with hne | hne
  · exact hA i j hne
  · exact hB i j hne

private theorem fits_one {α : Type} [Fintype α] [DecidableEq α]
    (δ : ℝ≥0) (grade : α → Grade) :
    fits δ grade grade (1 : Matrix α α F) := by
  intro i j hij
  by_cases h : i = j
  · subst j
    intro c
    simp only [CoordinateShift.translation_apply]
    exact le_add_of_nonneg_right (by positivity)
  · have hzero : (1 : Matrix α α F) i j = 0 := by simp [h]
    exact (hij hzero).elim

private theorem lift_generators (δ : ℝ≥0) (hs : 0 < s)
    (S T : Family n s) (m : Matrix (Fin n) (Fin n) F)
    (hm : allowed δ S T m) :
    ∃ M : Matrix (G (presentation T)) (G (presentation S)) F,
      fits δ (gen (presentation S)) (gen (presentation T)) M ∧
        sumSlots T * M = m * sumSlots S := by
  classical
  let pick (j i : Fin n) (t : Fin s) : Fin s :=
    if h : m j i ≠ 0 then Classical.choose (hm j i h t) else ⟨0, hs⟩
  let M : Matrix (G (presentation T)) (G (presentation S)) F := fun y x =>
    let q := (idxEquiv n s).symm y
    let p := (idxEquiv n s).symm x
    if q.2 = pick q.1 p.1 p.2 then m q.1 p.1 else 0
  have hM_apply (j i : Fin n) (u t : Fin s) :
      M (idx j u) (idx i t) = if u = pick j i t then m j i else 0 := by
    simp [M, idx]
  have hpick (j i : Fin n) (t : Fin s) (hji : m j i ≠ 0) :
      realBirth T j (pick j i t) ≤ translation δ (realBirth S i t) := by
    simpa [pick, hji] using Classical.choose_spec (hm j i hji t)
  refine ⟨M, ?_, ?_⟩
  · intro y x hyx
    let q := (idxEquiv n s).symm y
    let p := (idxEquiv n s).symm x
    have hy : idx q.1 q.2 = y := (idxEquiv n s).apply_symm_apply y
    have hx : idx p.1 p.2 = x := (idxEquiv n s).apply_symm_apply x
    rw [← hy, ← hx, hM_apply] at hyx
    by_cases hsel : q.2 = pick q.1 p.1 p.2
    · rw [← hy, ← hx]
      simp [hsel] at hyx
      simpa [gen_presentation_idx, hsel] using hpick q.1 p.1 p.2 hyx
    · simp [hsel] at hyx
  · have hentry (j i : Fin n) (t : Fin s) :
        (sumSlots T * M) j (idx i t) = m j i := by
      change (∑ y : Fin (n * s), sumSlots T j y * M y (idx i t)) = m j i
      rw [← Equiv.sum_comp (idxEquiv n s)
        (fun y => sumSlots T j y * M y (idx i t))]
      rw [Fintype.sum_prod_type]
      change (∑ k : Fin n, ∑ u : Fin s,
        sumSlots T j (idx k u) * M (idx k u) (idx i t)) = m j i
      rw [Finset.sum_eq_single_of_mem (a := j) (by simp)
        (fun k _ hkj => by
          have hjk : j ≠ k := fun h => hkj h.symm
          simp [sumSlots_apply, hjk])]
      simp [sumSlots_apply, hM_apply]
    ext j x
    let q := (idxEquiv n s).symm x
    have hx : idx q.1 q.2 = x := (idxEquiv n s).apply_symm_apply x
    calc
      (sumSlots T * M) j x = m j q.1 := by
        rw [← hx]
        exact hentry j q.1 q.2
      _ = (m * sumSlots S) j x := by
        rw [← hx]
        change m j q.1 = ∑ k : Fin n, m j k * sumSlots S k (idx q.1 q.2)
        simp [sumSlots_apply]

private theorem lift_kernel_witness (δ : ℝ≥0) (S T : Family n s)
    (M : Matrix (G (presentation T)) (G (presentation S)) F)
    (hM : fits δ (gen (presentation S)) (gen (presentation T)) M)
    (hzero : sumSlots T * M = 0) :
    ∃ W : Matrix (R (presentation T)) (G (presentation S)) F,
      fits δ (gen (presentation S)) (rel (presentation T)) W ∧
        M = D (presentation T) * W := by
  classical
  have hkernel (x : G (presentation S)) :
      ∃ w : R (presentation T) → F,
        live (rel (presentation T)) (translation δ (gen (presentation S) x)) w ∧
          D (presentation T) *ᵥ w = M *ᵥ Pi.single x 1 := by
    have hlive :
        live (gen (presentation T)) (translation δ (gen (presentation S) x))
          (M *ᵥ Pi.single x 1) :=
      live_mulVec_of_fits hM (live_single x)
    have hsum :
        sumSlots T *ᵥ (M *ᵥ Pi.single x 1) = 0 := by
      have h := congrArg (fun Q : Matrix (Fin n) (G (presentation S)) F =>
        Q *ᵥ Pi.single x 1) hzero
      simpa only [Matrix.mulVec_mulVec, Matrix.zero_mulVec] using h
    exact (live_kernel T _ _ hlive).mp hsum
  let witness (x : G (presentation S)) : R (presentation T) → F :=
    Classical.choose (hkernel x)
  have hwitness (x : G (presentation S)) :
      live (rel (presentation T)) (translation δ (gen (presentation S) x))
          (witness x) ∧ D (presentation T) *ᵥ witness x = M *ᵥ Pi.single x 1 :=
    Classical.choose_spec (hkernel x)
  let W : Matrix (R (presentation T)) (G (presentation S)) F := fun r x => witness x r
  refine ⟨W, ?_, ?_⟩
  · intro r x hrx
    have hentry : witness x r ≠ 0 := by simpa [W] using hrx
    exact hwitness x |>.1 r hentry
  · apply Matrix.ext_of_mulVec_single
    intro x
    have hcolumn : W *ᵥ Pi.single x 1 = witness x := by
      calc
        W *ᵥ Pi.single x 1 = W.col x := Matrix.mulVec_single_one W x
        _ = witness x := by funext r; rfl
    calc
      M *ᵥ Pi.single x 1 = D (presentation T) *ᵥ witness x := (hwitness x).2.symm
      _ = D (presentation T) *ᵥ (W *ᵥ Pi.single x 1) := by rw [hcolumn]
      _ = (D (presentation T) * W) *ᵥ Pi.single x 1 := by
        rw [Matrix.mulVec_mulVec]

private theorem lift_relation_map (δ : ℝ≥0) (S T : Family n s)
    (M : Matrix (G (presentation T)) (G (presentation S)) F)
    (hM : fits δ (gen (presentation S)) (gen (presentation T)) M)
    (hzero : sumSlots T * (M * D (presentation S)) = 0) :
    ∃ U : Matrix (R (presentation T)) (R (presentation S)) F,
      fits δ (rel (presentation S)) (rel (presentation T)) U ∧
        M * D (presentation S) = D (presentation T) * U := by
  classical
  have hkernel (r : R (presentation S)) :
      ∃ w : R (presentation T) → F,
        live (rel (presentation T)) (translation δ (rel (presentation S) r)) w ∧
          D (presentation T) *ᵥ w =
            M *ᵥ (D (presentation S) *ᵥ Pi.single r 1) := by
    have hsource : live (gen (presentation S)) (rel (presentation S) r)
        (D (presentation S) *ᵥ Pi.single r 1) :=
      live_mulVec _ (live_single r)
    have hlive : live (gen (presentation T))
        (translation δ (rel (presentation S) r))
        (M *ᵥ (D (presentation S) *ᵥ Pi.single r 1)) :=
      live_mulVec_of_fits hM hsource
    have hsum :
        sumSlots T *ᵥ (M *ᵥ (D (presentation S) *ᵥ Pi.single r 1)) = 0 := by
      have h := congrArg (fun Q : Matrix (Fin n) (R (presentation S)) F =>
        Q *ᵥ Pi.single r 1) hzero
      simpa only [Matrix.mulVec_mulVec, Matrix.zero_mulVec] using h
    exact (live_kernel T _ _ hlive).mp hsum
  let witness (r : R (presentation S)) : R (presentation T) → F :=
    Classical.choose (hkernel r)
  have hwitness (r : R (presentation S)) :
      live (rel (presentation T)) (translation δ (rel (presentation S) r))
          (witness r) ∧
        D (presentation T) *ᵥ witness r =
          M *ᵥ (D (presentation S) *ᵥ Pi.single r 1) :=
    Classical.choose_spec (hkernel r)
  let U : Matrix (R (presentation T)) (R (presentation S)) F := fun q r => witness r q
  refine ⟨U, ?_, ?_⟩
  · intro q r hqr
    have hentry : witness r q ≠ 0 := by simpa [U] using hqr
    exact hwitness r |>.1 q hentry
  · apply Matrix.ext_of_mulVec_single
    intro r
    have hcolumn : U *ᵥ Pi.single r 1 = witness r := by
      calc
        U *ᵥ Pi.single r 1 = U.col r := Matrix.mulVec_single_one U r
        _ = witness r := by funext q; rfl
    calc
      (M * D (presentation S)) *ᵥ Pi.single r 1 =
          M *ᵥ (D (presentation S) *ᵥ Pi.single r 1) := by
        rw [Matrix.mulVec_mulVec]
      _ = D (presentation T) *ᵥ witness r := (hwitness r).2.symm
      _ = D (presentation T) *ᵥ (U *ᵥ Pi.single r 1) := by rw [hcolumn]
      _ = (D (presentation T) * U) *ᵥ Pi.single r 1 := by
        rw [Matrix.mulVec_mulVec]

/-- Every masked inverse of staircase families lifts to a coordinate interleaving. -/
theorem expand (ε : ℝ≥0) (hs : 0 < s) (h : MatrixPair ε L N) :
    Nonempty (CoordinateInterleaving ε
      (presentation L).presentedModule (presentation N).presentedModule) := by
  classical
  obtain ⟨a, b, ha, hb, hba, hab⟩ := h
  let X := presentation L
  let Y := presentation N
  obtain ⟨A, hA, hAfactor⟩ := lift_generators ε hs L N a ha
  obtain ⟨B, hB, hBfactor⟩ := lift_generators ε hs N L b hb
  have hUzero : sumSlots N * (A * D X) = 0 := by
    calc
      sumSlots N * (A * D X) = (sumSlots N * A) * D X := by rw [← Matrix.mul_assoc]
      _ = (a * sumSlots L) * D X := by rw [hAfactor]
      _ = a * (sumSlots L * D X) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [sumSlots_mul_D, Matrix.mul_zero]
  obtain ⟨U, hU, hAD⟩ := lift_relation_map ε L N A hA hUzero
  have hVzero : sumSlots L * (B * D Y) = 0 := by
    calc
      sumSlots L * (B * D Y) = (sumSlots L * B) * D Y := by rw [← Matrix.mul_assoc]
      _ = (b * sumSlots N) * D Y := by rw [hBfactor]
      _ = b * (sumSlots N * D Y) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [sumSlots_mul_D, Matrix.mul_zero]
  obtain ⟨V, hV, hBD⟩ := lift_relation_map ε N L B hB hVzero
  have hBAfit : fits (ε + ε) (gen X) (gen X) (B * A + 1) :=
    fits_add (ε + ε) (fits_mul ε ε hA hB) (fits_one (ε + ε) (gen X))
  have hABfit : fits (ε + ε) (gen Y) (gen Y) (A * B + 1) :=
    fits_add (ε + ε) (fits_mul ε ε hB hA) (fits_one (ε + ε) (gen Y))
  have hBAzero : sumSlots L * (B * A + 1) = 0 := by
    calc
      sumSlots L * (B * A + 1) = (sumSlots L * B) * A + sumSlots L := by
        simp [Matrix.mul_add, Matrix.mul_assoc]
      _ = (b * sumSlots N) * A + sumSlots L := by rw [hBfactor]
      _ = b * (sumSlots N * A) + sumSlots L := by rw [← Matrix.mul_assoc]
      _ = b * (a * sumSlots L) + sumSlots L := by rw [hAfactor]
      _ = (b * a) * sumSlots L + sumSlots L := by rw [Matrix.mul_assoc]
      _ = 0 := by
        rw [hba, Matrix.one_mul]
        ext i g
        exact CharTwo.add_self_eq_zero _
  obtain ⟨H, hH, hBA⟩ := lift_kernel_witness (ε + ε) L L (B * A + 1) hBAfit hBAzero
  have hABzero : sumSlots N * (A * B + 1) = 0 := by
    calc
      sumSlots N * (A * B + 1) = (sumSlots N * A) * B + sumSlots N := by
        simp [Matrix.mul_add, Matrix.mul_assoc]
      _ = (a * sumSlots L) * B + sumSlots N := by rw [hAfactor]
      _ = a * (sumSlots L * B) + sumSlots N := by rw [← Matrix.mul_assoc]
      _ = a * (b * sumSlots N) + sumSlots N := by rw [hBfactor]
      _ = (a * b) * sumSlots N + sumSlots N := by rw [Matrix.mul_assoc]
      _ = 0 := by
        rw [hab, Matrix.one_mul]
        ext i g
        exact CharTwo.add_self_eq_zero _
  obtain ⟨K, hK, hAB⟩ := lift_kernel_witness (ε + ε) N N (A * B + 1) hABfit hABzero
  let w : Cert X Y := ⟨A, B, U, V, H, K⟩
  have hw : ValidAt ε X Y w :=
    ValidAt.intro hA hB hU hV hH hK hAD hBD hBA hAB
  exact (cert_iff ε X Y).mp ⟨w, hw⟩

/-- Coordinate interleaving of staircase presentations is equivalent to a masked inverse. -/
theorem family_iff (ε : ℝ≥0) (hs : 0 < s) :
    Nonempty (CoordinateInterleaving ε
      (presentation L).presentedModule (presentation N).presentedModule) ↔
        MatrixPair ε L N := by
  constructor
  · exact compress ε hs
  · exact expand ε hs

end TDA.Persistence.InterleavingComplexity
