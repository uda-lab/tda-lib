import TDA.Persistence.InterleavingComplexity.Staircase
import TDA.Persistence.InterleavingComplexity.Equivalence

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

variable {n s : ℕ}

/-- A nonzero compressed entry has a fitting target occurrence for every source slot. -/
def allowed (ε : ℝ≥0) (L N : Family n s)
    (a : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ j i, a j i ≠ 0 → ∀ t, ∃ u,
    realBirth N j u ≤ CoordinateShift.translation ε (realBirth L i t)

/-- A pair of mutually inverse matrices satisfying the two occurrence-support masks. -/
def MatrixPair (ε : ℝ≥0) (L N : Family n s) : Prop :=
  ∃ a b : Matrix (Fin n) (Fin n) F,
    allowed ε L N a ∧ allowed ε N L b ∧ b * a = 1 ∧ a * b = 1

private theorem mul_D_presentation_apply (L : Family n s)
    (M : Matrix (Fin n) (G (presentation L)) F) (j i : Fin n) (t u : Fin s) :
    (M * D (presentation L)) j (ridx i t u) =
      M j (idx i t) + M j (idx i u) := by
  classical
  let row : G (presentation L) → F := M j
  change (∑ g : Fin (n * s),
    row g * D (presentation L) g (ridx i t u)) = _
  rw [← Equiv.sum_comp (idxEquiv n s)
    (fun g => row g * D (presentation L) g (ridx i t u))]
  rw [Fintype.sum_prod_type]
  change (∑ k : Fin n, ∑ v : Fin s,
    row (idx k v) * D (presentation L) (idx k v) (ridx i t u)) = _
  simp only [D_presentation_apply]
  rw [Finset.sum_eq_single_of_mem (a := i) (by simp)
    (fun k _ hki => by
      have hik : i ≠ k := fun h => hki h.symm
      simp [hik])]
  simp [row, mul_add, Finset.sum_add_distrib]

private theorem sumSlots_mul_apply {n s : ℕ} (L N : Family n s)
    (A : Matrix (G (presentation N)) (G (presentation L)) F)
    (j : Fin n) (k : G (presentation L)) :
    (sumSlots N * A) j k = ∑ u : Fin s, A (idx j u) k := by
  classical
  let row : G (presentation N) → F := fun g => sumSlots N j g
  change (∑ g : Fin (n * s), row g * A g k) = _
  rw [← Equiv.sum_comp (idxEquiv n s)
    (fun g => row g * A g k)]
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin n, ∑ u : Fin s, row (idx i u) * A (idx i u) k) = _
  rw [Finset.sum_eq_single_of_mem (a := j) (by simp)
    (fun i _ hji => by
      have hij : j ≠ i := fun h => hji h.symm
      simp [row, sumSlots_apply, hij])]
  simp [row, sumSlots_apply]

private theorem compress_direction {n s : ℕ} (ε : ℝ≥0)
    (L N : Family n s) (hs : 0 < s)
    (A : Matrix (G (presentation N)) (G (presentation L)) F)
    (U : Matrix (R (presentation N)) (R (presentation L)) F)
    (hA : fits ε (gen (presentation L)) (gen (presentation N)) A)
    (hAD : A * D (presentation L) = D (presentation N) * U) :
    ∃ a : Matrix (Fin n) (Fin n) F,
      allowed ε L N a ∧ sumSlots N * A = a * sumSlots L := by
  classical
  let zeroSlot : Fin s := ⟨0, hs⟩
  let a : Matrix (Fin n) (Fin n) F :=
    fun j i => (sumSlots N * A) j (idx i zeroSlot)
  have hzero : (sumSlots N * A) * D (presentation L) = 0 := by
    calc
      (sumSlots N * A) * D (presentation L) =
          sumSlots N * (A * D (presentation L)) := by rw [Matrix.mul_assoc]
      _ = sumSlots N * (D (presentation N) * U) := by rw [hAD]
      _ = (sumSlots N * D (presentation N)) * U := by rw [← Matrix.mul_assoc]
      _ = 0 := by rw [sumSlots_mul_D, Matrix.zero_mul]
  have hcolumns (j i : Fin n) (t : Fin s) :
      (sumSlots N * A) j (idx i t) = a j i := by
    have h := congrFun (congrFun hzero j) (ridx i t zeroSlot)
    rw [mul_D_presentation_apply] at h
    have heq := (CharTwo.add_eq_zero).mp h
    simpa [a] using heq
  have hfactor : sumSlots N * A = a * sumSlots L := by
    ext j g
    let q := (idxEquiv n s).symm g
    have hg : idx q.1 q.2 = g := by
      change idxEquiv n s q = g
      exact (idxEquiv n s).apply_symm_apply g
    calc
      (sumSlots N * A) j g = (sumSlots N * A) j (idx q.1 q.2) := by rw [← hg]
      _ = a j q.1 := hcolumns j q.1 q.2
      _ = (a * sumSlots L) j (idx q.1 q.2) := by
        change a j q.1 = ∑ k : Fin n, a j k * sumSlots L k (idx q.1 q.2)
        calc
          a j q.1 = ∑ k : Fin n, a j k * (if k = q.1 then (1 : F) else 0) := by simp
          _ = ∑ k : Fin n, a j k * sumSlots L k (idx q.1 q.2) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [sumSlots_apply L k q.1 q.2]
      _ = (a * sumSlots L) j g := by rw [hg]
  refine ⟨a, ?_, hfactor⟩
  intro j i hai t
  have hsum : (sumSlots N * A) j (idx i t) =
      ∑ u : Fin s, A (idx j u) (idx i t) :=
    sumSlots_mul_apply L N A j (idx i t)
  have hcompressed : (sumSlots N * A) j (idx i t) = a j i := hcolumns j i t
  have hnonzero : (∑ u : Fin s, A (idx j u) (idx i t)) ≠ 0 := by
    rw [← hsum, hcompressed]
    exact hai
  obtain ⟨u, hu⟩ : ∃ u : Fin s, A (idx j u) (idx i t) ≠ 0 := by
    by_contra hnone
    have hzeroAll : ∀ u : Fin s, A (idx j u) (idx i t) = 0 := by
      intro u
      by_contra hu
      exact hnone ⟨u, hu⟩
    apply hnonzero
    exact Finset.sum_eq_zero fun u hu => hzeroAll u
  have hgrade := hA (idx j u) (idx i t) hu
  exact ⟨u, by simpa using hgrade⟩

variable {L N : Family n s}

/-- Every coordinate interleaving of staircase presentations yields a masked inverse. -/
theorem compress (ε : ℝ≥0) (hs : 0 < s)
    (h : Nonempty (CoordinateInterleaving ε
      (presentation L).presentedModule (presentation N).presentedModule)) :
    MatrixPair ε L N := by
  obtain ⟨w, hw⟩ := (cert_iff ε (presentation L) (presentation N)).mpr h
  obtain ⟨a, ha, hfactorA⟩ := compress_direction ε L N hs w.A w.U hw.fits_A hw.A_mul_D
  obtain ⟨b, hb, hfactorB⟩ := compress_direction ε N L hs w.B w.V hw.fits_B hw.B_mul_D
  have hzeroL : sumSlots L * (w.B * w.A + 1) = 0 := by
    calc
      sumSlots L * (w.B * w.A + 1) = sumSlots L * (D (presentation L) * w.H) :=
        by rw [hw.B_mul_A_add_one]
      _ = (sumSlots L * D (presentation L)) * w.H := by rw [← Matrix.mul_assoc]
      _ = 0 := by rw [sumSlots_mul_D, Matrix.zero_mul]
  have hba : b * a * sumSlots L + sumSlots L = 0 := by
    calc
      b * a * sumSlots L + sumSlots L = b * (a * sumSlots L) + sumSlots L := by
        rw [Matrix.mul_assoc]
      _ = b * (sumSlots N * w.A) + sumSlots L := by rw [← hfactorA]
      _ = (b * sumSlots N) * w.A + sumSlots L := by rw [← Matrix.mul_assoc]
      _ = (sumSlots L * w.B) * w.A + sumSlots L := by rw [← hfactorB]
      _ = sumSlots L * (w.B * w.A) + sumSlots L := by rw [Matrix.mul_assoc]
      _ = sumSlots L * (w.B * w.A + 1) := by
        calc
          sumSlots L * (w.B * w.A) + sumSlots L =
              sumSlots L * (w.B * w.A) + sumSlots L * 1 := by simp
          _ = sumSlots L * (w.B * w.A + 1) := (Matrix.mul_add _ _ _).symm
      _ = 0 := hzeroL
  have hab : a * b * sumSlots N + sumSlots N = 0 := by
    calc
      a * b * sumSlots N + sumSlots N = a * (b * sumSlots N) + sumSlots N := by
        rw [Matrix.mul_assoc]
      _ = a * (sumSlots L * w.B) + sumSlots N := by rw [← hfactorB]
      _ = (a * sumSlots L) * w.B + sumSlots N := by rw [← Matrix.mul_assoc]
      _ = (sumSlots N * w.A) * w.B + sumSlots N := by rw [← hfactorA]
      _ = sumSlots N * (w.A * w.B) + sumSlots N := by rw [Matrix.mul_assoc]
      _ = sumSlots N * (w.A * w.B + 1) := by
        calc
          sumSlots N * (w.A * w.B) + sumSlots N =
              sumSlots N * (w.A * w.B) + sumSlots N * 1 := by simp
          _ = sumSlots N * (w.A * w.B + 1) := (Matrix.mul_add _ _ _).symm
      _ = 0 := by
        calc
          sumSlots N * (w.A * w.B + 1) =
              sumSlots N * (D (presentation N) * w.K) := by rw [hw.A_mul_B_add_one]
          _ = (sumSlots N * D (presentation N)) * w.K := by rw [← Matrix.mul_assoc]
          _ = 0 := by rw [sumSlots_mul_D, Matrix.zero_mul]
  have hba_eq : b * a = 1 := by
    ext i j
    have h := congrFun (congrFun hba i) (idx j ⟨0, hs⟩)
    have hprod : ((b * a) * sumSlots L) i (idx j ⟨0, hs⟩) = (b * a) i j := by
      change (∑ k : Fin n, (b * a) i k * sumSlots L k (idx j ⟨0, hs⟩)) = (b * a) i j
      calc
        _ = ∑ k : Fin n, (b * a) i k * (if k = j then (1 : F) else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [sumSlots_apply L k j ⟨0, hs⟩]
        _ = _ := by simp
    change ((b * a) * sumSlots L) i (idx j ⟨0, hs⟩) +
      sumSlots L i (idx j ⟨0, hs⟩) = 0 at h
    have hsum : sumSlots L i (idx j ⟨0, hs⟩) = if i = j then (1 : F) else 0 :=
      sumSlots_apply L i j ⟨0, hs⟩
    rw [hprod, hsum] at h
    have heq := (CharTwo.add_eq_zero).mp h
    simpa [Matrix.one_apply] using heq
  have hab_eq : a * b = 1 := by
    ext i j
    have h := congrFun (congrFun hab i) (idx j ⟨0, hs⟩)
    have hprod : ((a * b) * sumSlots N) i (idx j ⟨0, hs⟩) = (a * b) i j := by
      change (∑ k : Fin n, (a * b) i k * sumSlots N k (idx j ⟨0, hs⟩)) = (a * b) i j
      calc
        _ = ∑ k : Fin n, (a * b) i k * (if k = j then (1 : F) else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [sumSlots_apply N k j ⟨0, hs⟩]
        _ = _ := by simp
    change ((a * b) * sumSlots N) i (idx j ⟨0, hs⟩) +
      sumSlots N i (idx j ⟨0, hs⟩) = 0 at h
    have hsum : sumSlots N i (idx j ⟨0, hs⟩) = if i = j then (1 : F) else 0 :=
      sumSlots_apply N i j ⟨0, hs⟩
    rw [hprod, hsum] at h
    have heq := (CharTwo.add_eq_zero).mp h
    simpa [Matrix.one_apply] using heq
  exact ⟨a, b, ha, hb, hba_eq, hab_eq⟩

end TDA.Persistence.InterleavingComplexity
