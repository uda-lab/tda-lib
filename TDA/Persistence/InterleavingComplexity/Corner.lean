import TDA.Persistence.InterleavingComplexity.OneTest
import TDA.Persistence.InterleavingComplexity.Completion
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- Two forbidden-entry masks for a pair of mutually inverse binary matrices. -/
structure Mask (n : ℕ) where
  /-- Entries of the first matrix that must vanish. -/
  banF : Fin n → Fin n → Bool
  /-- Entries of the second matrix that must vanish. -/
  banG : Fin n → Fin n → Bool

/-- A mask is feasible when both matrix products are the identity and all banned entries vanish. -/
def InverseOK {n : ℕ} (M : Mask n) : Prop :=
  ∃ A B : Matrix (Fin n) (Fin n) F, B * A = 1 ∧ A * B = 1 ∧
    (∀ j i, M.banF j i = true → A j i = 0) ∧
    (∀ i j, M.banG i j = true → B i j = 0)

/-- The square size for the two-sided zero-pattern encoding of a `OneTest`. -/
def dim (a d b : ℕ) : ℕ := (a + b) + 1 + d + (a + b) * (a + b)

/-- The encoded mask dimension is positive for every triple of natural test dimensions. -/
@[simp] theorem dim_pos (a d b : ℕ) : 0 < dim a d b := by
  unfold dim
  omega

private abbrev CoreSize (a d b : ℕ) := 1 + d + (a + b) * (a + b)
private abbrev CoreCoord (a d b : ℕ) :=
  Fin 1 ⊕ (Fin d ⊕ (Fin (a + b) × Fin (a + b)))
private abbrev CornerCoord (a d b : ℕ) := CoreCoord a d b ⊕ Fin (a + b)

private theorem size_eq (a d b : ℕ) :
    a + b + CoreSize a d b = dim a d b := by
  dsimp [CoreSize, dim]
  omega

private theorem coordinate_size_eq (a d b : ℕ) :
    CoreSize a d b + (a + b) = dim a d b := by
  dsimp [CoreSize, dim]
  omega

private theorem core_assoc_eq (d t : ℕ) : 1 + (d + t * t) = 1 + d + t * t := by
  omega

private def coreIndex (a d b : ℕ) : CoreCoord a d b ≃ Fin (CoreSize a d b) :=
  let e₁ : CoreCoord a d b ≃ Fin 1 ⊕ (Fin d ⊕ Fin ((a + b) * (a + b))) :=
    (Equiv.refl (Fin 1)).sumCongr ((Equiv.refl (Fin d)).sumCongr finProdFinEquiv)
  let e₂ : Fin 1 ⊕ (Fin d ⊕ Fin ((a + b) * (a + b))) ≃
      (Fin 1 ⊕ Fin d) ⊕ Fin ((a + b) * (a + b)) :=
    (Equiv.sumAssoc (Fin 1) (Fin d) (Fin ((a + b) * (a + b)))).symm
  let e₃ : (Fin 1 ⊕ Fin d) ⊕ Fin ((a + b) * (a + b)) ≃ Fin (CoreSize a d b) := by
    calc
      (Fin 1 ⊕ Fin d) ⊕ Fin ((a + b) * (a + b)) ≃
          Fin ((1 + d) + (a + b) * (a + b)) :=
        ((finSumFinEquiv : Fin 1 ⊕ Fin d ≃ Fin (1 + d)).sumCongr
          (Equiv.refl (Fin ((a + b) * (a + b))))).trans finSumFinEquiv
      _ ≃ Fin (CoreSize a d b) := finCongr (by rfl)
  e₁.trans (e₂.trans e₃)

private def coordinateIndex (a d b : ℕ) : CornerCoord a d b ≃ Fin (dim a d b) :=
  ((coreIndex a d b).sumCongr (Equiv.refl (Fin (a + b)))).trans
    (finSumFinEquiv.trans (finCongr (coordinate_size_eq a d b)))

private def prefixIndex {a d b : ℕ} (i : Fin (a + b)) : Fin (dim a d b) :=
  finCongr (size_eq a d b) (Fin.castAdd (CoreSize a d b) i)

private def prefixDecode {a d b : ℕ} (i : Fin (dim a d b)) : Option (Fin (a + b)) :=
  let j := (finCongr (size_eq a d b)).symm i
  if h : j.val < a + b then some ⟨j.val, h⟩ else none

private theorem prefixDecode_prefix {a d b : ℕ} (i : Fin (a + b)) :
    prefixDecode (a := a) (d := d) (b := b)
      (prefixIndex (a := a) (d := d) (b := b) i) = some i := by
  simp [prefixDecode, prefixIndex]

private def testedAt {a d b : ℕ} (T : OneTest a d b) (i j : Fin (a + b)) : Bool :=
  match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
  | .inl x, .inr y => T.must x y
  | _, _ => false

private def slackAllowed {a d b : ℕ} (T : OneTest a d b) (i j : Fin (a + b)) : Bool :=
  decide (i ≠ j) && !(testedAt T i j)

private def banFAt {a d b : ℕ} (T : OneTest a d b) :
    Option (Fin (a + b)) → CornerCoord a d b → Bool
  | none, _ => false
  | some _, .inl (.inl _) => false
  | some i, .inl (.inr (.inl k)) =>
      match finSumFinEquiv.symm i with
      | .inl x => !(T.allowA x k)
      | .inr _ => true
  | some i, .inl (.inr (.inr (p, q))) =>
      if p = i && slackAllowed T p q then false else true
  | some _, .inr _ => true

private def banGAt {a d b : ℕ} (T : OneTest a d b) :
    Option (Fin (a + b)) → CornerCoord a d b → Bool
  | none, _ => false
  | some _, .inl (.inl _) => false
  | some j, .inl (.inr (.inl k)) =>
      match finSumFinEquiv.symm j with
      | .inl _ => true
      | .inr y => !(T.allowB k y)
  | some j, .inl (.inr (.inr (p, q))) =>
      if q = j && slackAllowed T p q then false else true
  | some _, .inr _ => true

/-- The zero pattern embedding a partial dot-product test into two inverse matrices.

The row index of `banF` and the column index of `banG` decode to tested outer indices when
they are below `a + b`; otherwise those mask entries are unrestricted. The opposite index
in each mask decodes through `coordinateIndex` to an anchor, data, ordered-pair slack, or
padding coordinate. A true mask bit forbids the corresponding matrix entry. -/
def corner {a d b : ℕ} (T : OneTest a d b) : Mask (dim a d b) where
  banF i j := banFAt T (prefixDecode i) ((coordinateIndex a d b).symm j)
  banG i j := banGAt T (prefixDecode j) ((coordinateIndex a d b).symm i)

private def outerDecode {a b : ℕ} (i : Fin (a + b)) : Fin a ⊕ Fin b :=
  finSumFinEquiv.symm i

private def anchorCoord {a d b : ℕ} : CornerCoord a d b :=
  .inl (.inl 0)

private def dataCoord {a d b : ℕ} (k : Fin d) : CornerCoord a d b :=
  .inl (.inr (.inl k))

private def slackCoord {a d b : ℕ} (i j : Fin (a + b)) : CornerCoord a d b :=
  .inl (.inr (.inr (i, j)))

private def paddingCoord {a d b : ℕ} (k : Fin (a + b)) : CornerCoord a d b :=
  .inr k

private theorem sum_corner_coord {a d b : ℕ} (f : CornerCoord a d b → F) :
    (∑ z, f z) = f anchorCoord + (∑ k : Fin d, f (dataCoord k)) +
      (∑ ij : Fin (a + b) × Fin (a + b), f (slackCoord ij.1 ij.2)) +
      (∑ k : Fin (a + b), f (paddingCoord k)) := by
  simp [CornerCoord, CoreCoord, anchorCoord, dataCoord, slackCoord, paddingCoord,
    Fintype.sum_sum_type, add_assoc]

private theorem sum_reindex {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : β → F) : (∑ x : α, f (e x)) = ∑ y : β, f y := by
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem binary (x : F) : x = 0 ∨ x = 1 := by
  have h : ∀ y : F, y = 0 ∨ y = 1 := by decide
  exact h x

private theorem anchor_slack_cancel (x : F) : 1 + x + (1 + x) = 0 := by
  have htwo : (2 : F) = 0 := by decide
  calc
    1 + x + (1 + x) = (1 + 1) + (x + x) := by ac_rfl
    _ = (2 : F) * 1 + (2 : F) * x := by rw [← two_mul (1 : F), ← two_mul x]
    _ = 0 := by rw [htwo]; simp

private theorem eq_one_of_mul_eq_one {x y : F} (h : x * y = 1) : x = 1 ∧ y = 1 := by
  rcases binary x with hx | hx
  · simp [hx] at h
  · exact ⟨hx, by simpa [hx] using h⟩

private theorem sum_single {ι : Type} [Fintype ι] (f : ι → F) (x : ι)
    (h : ∀ z, z ≠ x → f z = 0) : ∑ z, f z = f x :=
  Finset.sum_eq_single x (fun z _ hz => h z hz) (by simp)

private def RectangularOK {a d b : ℕ} (T : OneTest a d b) : Prop :=
  ∃ (L : Matrix (Fin (a + b)) (CornerCoord a d b) F)
    (R : Matrix (CornerCoord a d b) (Fin (a + b)) F),
    L * R = 1 ∧
    (∀ i z, banFAt T (some i) z = true → L i z = 0) ∧
    (∀ z j, banGAt T (some j) z = true → R z j = 0)

private def dataLeft {a d b : ℕ} (T : OneTest a d b)
    (A : Matrix (Fin a) (Fin d) F) (i : Fin (a + b)) (z : CornerCoord a d b) : F :=
  match z with
  | .inl (.inl _) => 1
  | .inl (.inr (.inl k)) =>
      match outerDecode i with
      | .inl x => A x k
      | .inr _ => 0
  | .inl (.inr (.inr (p, q))) =>
      if p = i && slackAllowed T p q then 1 else 0
  | .inr _ => 0

private def dataRight {a d b : ℕ} (T : OneTest a d b)
    (A : Matrix (Fin a) (Fin d) F) (B : Matrix (Fin d) (Fin b) F)
    (z : CornerCoord a d b) (j : Fin (a + b)) : F :=
  match z with
  | .inl (.inl _) => 1
  | .inl (.inr (.inl k)) =>
      match outerDecode j with
      | .inl _ => 0
      | .inr y => B k y
  | .inl (.inr (.inr (p, q))) =>
      if q = j && slackAllowed T p q then 1 +
        match outerDecode p, outerDecode q with
        | .inl x, .inr y => (A * B) x y
        | _, _ => 0
      else 0
  | .inr _ => 0

private def dataProduct {a d b : ℕ} (A : Matrix (Fin a) (Fin d) F)
    (B : Matrix (Fin d) (Fin b) F) (i j : Fin (a + b)) : F :=
  match outerDecode i, outerDecode j with
  | .inl x, .inr y => (A * B) x y
  | _, _ => 0

private theorem data_sum {a d b : ℕ} (T : OneTest a d b)
    (A : Matrix (Fin a) (Fin d) F) (B : Matrix (Fin d) (Fin b) F)
    (i j : Fin (a + b)) :
    (∑ k : Fin d, dataLeft T A i (dataCoord k) * dataRight T A B (dataCoord k) j) =
      dataProduct A B i j := by
  rcases hi : outerDecode i with x | x <;> rcases hj : outerDecode j with y | y <;>
    simp [dataLeft, dataRight, dataProduct, dataCoord, hi, hj, Matrix.mul_apply]

private theorem slack_sum {a d b : ℕ} (T : OneTest a d b)
    (A : Matrix (Fin a) (Fin d) F) (B : Matrix (Fin d) (Fin b) F)
    (i j : Fin (a + b)) :
    (∑ pq : Fin (a + b) × Fin (a + b),
      dataLeft T A i (slackCoord pq.1 pq.2) * dataRight T A B (slackCoord pq.1 pq.2) j) =
        if slackAllowed T i j then 1 + dataProduct A B i j else 0 := by
  classical
  rw [Finset.sum_eq_single (i, j)]
  · by_cases hs : slackAllowed T i j <;>
      simp [dataLeft, dataRight, slackCoord, dataProduct, hs]
  · intro pq _ hpq
    rcases pq with ⟨p, q⟩
    by_cases hp : p = i
    · have hq : q ≠ j := by
        intro heq
        apply hpq
        exact Prod.ext hp heq
      simp [dataLeft, dataRight, slackCoord, hp, hq]
    · simp [dataLeft, slackCoord, hp]
  · simp

private theorem dataLeft_support {a d b : ℕ} {T : OneTest a d b}
    {A : Matrix (Fin a) (Fin d) F}
    (hA : ∀ i k, T.allowA i k = false → A i k = 0)
    (i : Fin (a + b)) (z : CornerCoord a d b)
    (hban : banFAt T (some i) z = true) : dataLeft T A i z = 0 := by
  rcases z with z | pad
  · rcases z with anchor | z
    · fin_cases anchor
      simp [banFAt] at hban
    · rcases z with k | pq
      · rcases hi : finSumFinEquiv.symm i with x | y
        · have hallow : T.allowA x k = false := by
            simpa [banFAt, dataCoord, hi] using hban
          simpa [dataLeft, dataCoord, outerDecode, hi] using hA x k hallow
        · simp [dataLeft, outerDecode, hi]
      · rcases pq with ⟨p, q⟩
        by_cases hp : p = i
        · by_cases hs : slackAllowed T p q
          · have hfalse : slackAllowed T i q = false := by
              simpa [banFAt, hp] using hban
            have htrue : slackAllowed T i q = true := by simpa [hp] using hs
            have hcontra : false = true := hfalse.symm.trans htrue
            cases hcontra
          · have hfalse : slackAllowed T p q = false := by
              cases h : slackAllowed T p q <;> simp_all
            have hfalse' : slackAllowed T i q = false := by simpa [hp] using hfalse
            simp [dataLeft, hp, hfalse']
        · simp [dataLeft, hp]
  · simp [dataLeft]

private theorem dataRight_support {a d b : ℕ} {T : OneTest a d b}
    {A : Matrix (Fin a) (Fin d) F} {B : Matrix (Fin d) (Fin b) F}
    (hB : ∀ k j, T.allowB k j = false → B k j = 0)
    (z : CornerCoord a d b) (j : Fin (a + b))
    (hban : banGAt T (some j) z = true) : dataRight T A B z j = 0 := by
  rcases z with z | pad
  · rcases z with anchor | z
    · fin_cases anchor
      simp [banGAt] at hban
    · rcases z with k | pq
      · rcases hj : finSumFinEquiv.symm j with x | y
        · simp [dataRight, outerDecode, hj]
        · have hallow : T.allowB k y = false := by
            simpa [banGAt, dataCoord, hj] using hban
          simpa [dataRight, dataCoord, outerDecode, hj] using hB k y hallow
      · rcases pq with ⟨p, q⟩
        by_cases hq : q = j
        · by_cases hs : slackAllowed T p q
          · have hfalse : slackAllowed T p j = false := by
              simpa [banGAt, hq] using hban
            have htrue : slackAllowed T p j = true := by simpa [hq] using hs
            have hcontra : false = true := hfalse.symm.trans htrue
            cases hcontra
          · have hfalse : slackAllowed T p j = false := by
              cases h : slackAllowed T p q <;> simp_all
            simp [dataRight, hq, hfalse]
        · simp [dataRight, hq]
  · simp [dataRight]

private theorem zero_product_of_rectangular_support {a d b : ℕ}
    {T : OneTest a d b} {L : Matrix (Fin (a + b)) (CornerCoord a d b) F}
    {R : Matrix (CornerCoord a d b) (Fin (a + b)) F}
    (hL : ∀ i z, banFAt T (some i) z = true → L i z = 0)
    (hR : ∀ z j, banGAt T (some j) z = true → R z j = 0)
    (i : Fin (a + b)) {z : CornerCoord a d b} (hz : z ≠ anchorCoord) :
    L i z * R z i = 0 := by
  rcases z with core | pad
  · rcases core with anchor | tail
    · fin_cases anchor
      cases hz rfl
    · rcases tail with k | pq
      · rcases hi : finSumFinEquiv.symm i with x | y
        · have hban : banGAt T (some i) (dataCoord k) = true := by
            simp [banGAt, dataCoord, hi]
          have hzero := hR (dataCoord k) i hban
          change L i (dataCoord k) * R (dataCoord k) i = 0
          rw [hzero]
          simp
        · have hban : banFAt T (some i) (dataCoord k) = true := by
            simp [banFAt, dataCoord, hi]
          have hzero := hL i (dataCoord k) hban
          change L i (dataCoord k) * R (dataCoord k) i = 0
          rw [hzero]
          simp
      · rcases pq with ⟨p, q⟩
        by_cases hp : p = i
        · by_cases hq : q = i
          · have hnot : slackAllowed T i i = false := by
              simp [slackAllowed]
            have hbanF : banFAt T (some i) (slackCoord p q) = true := by
              simp [banFAt, slackCoord, hp, hq, hnot]
            have hzero := hL i (slackCoord p q) hbanF
            change L i (slackCoord p q) * R (slackCoord p q) i = 0
            rw [hzero]
            simp
          · have hban : banGAt T (some i) (slackCoord p q) = true := by
              simp [banGAt, slackCoord, hp, hq]
            have hzero := hR (slackCoord p q) i hban
            change L i (slackCoord p q) * R (slackCoord p q) i = 0
            rw [hzero]
            simp
        · have hban : banFAt T (some i) (slackCoord p q) = true := by
            simp [banFAt, slackCoord, hp]
          have hzero := hL i (slackCoord p q) hban
          change L i (slackCoord p q) * R (slackCoord p q) i = 0
          rw [hzero]
          simp
  · have hban : banFAt T (some i) (paddingCoord pad) = true := by
      simp [banFAt, paddingCoord]
    have hzero := hL i (paddingCoord pad) hban
    change L i (paddingCoord pad) * R (paddingCoord pad) i = 0
    rw [hzero]
    simp

private theorem anchor_product {a d b : ℕ} {T : OneTest a d b}
    {L : Matrix (Fin (a + b)) (CornerCoord a d b) F}
    {R : Matrix (CornerCoord a d b) (Fin (a + b)) F}
    (hL : ∀ i z, banFAt T (some i) z = true → L i z = 0)
    (hR : ∀ z j, banGAt T (some j) z = true → R z j = 0)
    (hprod : L * R = 1) (i : Fin (a + b)) :
    L i anchorCoord = 1 ∧ R anchorCoord i = 1 := by
  have h := congrFun (congrFun hprod i) i
  rw [Matrix.mul_apply] at h
  rw [sum_single (fun z => L i z * R z i) anchorCoord
    (fun z hz => zero_product_of_rectangular_support hL hR i hz)] at h
  exact eq_one_of_mul_eq_one (by simpa using h)

private theorem rectangular_feasible {a d b : ℕ} {T : OneTest a d b}
    (h : RectangularOK T) : Feasible T := by
  obtain ⟨L, R, hprod, hL, hR⟩ := h
  let A : Matrix (Fin a) (Fin d) F := fun i k =>
    L (finSumFinEquiv (Sum.inl i)) (dataCoord k)
  let B : Matrix (Fin d) (Fin b) F := fun k j =>
    R (dataCoord k) (finSumFinEquiv (Sum.inr j))
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i k hallow
    apply hL
    simp [banFAt, dataCoord, hallow]
  · intro k j hallow
    apply hR
    simp [banGAt, dataCoord, hallow]
  · intro i j hmust
    let r : Fin (a + b) :=
      (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)) (Sum.inl i)
    let c : Fin (a + b) :=
      (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)) (Sum.inr j)
    have hanchorR := (anchor_product hL hR hprod r).1
    have hanchorC := (anchor_product hL hR hprod c).2
    have hne : r ≠ c := by
      intro he
      have h := congrArg
        (fun z : Fin (a + b) =>
          (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)).symm z) he
      simp [r, c] at h
    have hentry := congrFun (congrFun hprod r) c
    have hzero : (L * R) r c = 0 := by
      simpa [Matrix.one_apply, hne] using hentry
    rw [Matrix.mul_apply, sum_corner_coord] at hzero
    have h11 : (1 : F) + 1 = 0 := by decide
    have hslack : slackAllowed T r c = false := by
      simp [slackAllowed, testedAt, r, c, hmust]
    have hslackzero :
        (∑ pq : Fin (a + b) × Fin (a + b),
          L r (slackCoord pq.1 pq.2) * R (slackCoord pq.1 pq.2) c) = 0 := by
      apply Finset.sum_eq_zero
      intro pq _
      rcases pq with ⟨p, q⟩
      by_cases hp : p = r
      · by_cases hq : q = c
        · subst p
          subst q
          have hban : banFAt T (some r) (slackCoord r c) = true := by
            simp [banFAt, slackCoord, hslack]
          simp [hL r (slackCoord r c) hban]
        · have hban : banGAt T (some c) (slackCoord p q) = true := by
            simp [banGAt, slackCoord, hp, hq]
          simp [hR (slackCoord p q) c hban]
      · have hban : banFAt T (some r) (slackCoord p q) = true := by
          simp [banFAt, slackCoord, hp]
        simp [hL r (slackCoord p q) hban]
    have hpad : (∑ k : Fin (a + b),
        L r (paddingCoord k) * R (paddingCoord k) c) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hb := hL r (paddingCoord k) (by simp [banFAt, paddingCoord])
      simp [hb]
    have hdata : (∑ k : Fin d, L r (dataCoord k) * R (dataCoord k) c) =
        (A * B) i j := by
      rw [Matrix.mul_apply]
    rw [show L r anchorCoord * R anchorCoord c = 1 by rw [hanchorR, hanchorC]; simp,
      hdata, hslackzero, hpad] at hzero
    have hzero' : (1 : F) + (A * B) i j = 0 := by simpa using hzero
    exact add_left_cancel (hzero'.trans h11.symm)

private theorem feasible_rectangular {a d b : ℕ} {T : OneTest a d b}
    (h : Feasible T) : RectangularOK T := by
  obtain ⟨A, B, hA, hB, hmust⟩ := h
  let L : Matrix (Fin (a + b)) (CornerCoord a d b) F := fun i z => dataLeft T A i z
  let R : Matrix (CornerCoord a d b) (Fin (a + b)) F := fun z j => dataRight T A B z j
  refine ⟨L, R, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    simp only [L, R]
    rw [sum_corner_coord, data_sum, slack_sum]
    rw [show dataLeft T A i anchorCoord * dataRight T A B anchorCoord j = 1 by
      simp [dataLeft, dataRight, anchorCoord]]
    have hpad :
        (∑ k : Fin (a + b),
          dataLeft T A i (paddingCoord k) * dataRight T A B (paddingCoord k) j) = 0 := by
      simp [dataLeft, dataRight, paddingCoord]
    rw [hpad]
    have h11 : (1 : F) + 1 = 0 := by decide
    rcases hi : finSumFinEquiv.symm i with x | x <;>
      rcases hj : finSumFinEquiv.symm j with y | y
    · by_cases heq : i = j <;>
        simp [dataProduct, slackAllowed, testedAt, outerDecode, hi, hj, heq, Matrix.one_apply, h11]
    · have hne : i ≠ j := by
        intro heq
        have h := congrArg finSumFinEquiv.symm heq
        rw [hi, hj] at h
        cases h
      by_cases hm : T.must x y = true
      · have hp := hmust x y hm
        simp [dataProduct, slackAllowed, testedAt, outerDecode, hi, hj, hm, hp, hne, h11]
      · have hfalse : T.must x y = false := by
          cases hval : T.must x y <;> simp_all
        simp [dataProduct, slackAllowed, testedAt, outerDecode, hi, hj, hfalse, hne,
          anchor_slack_cancel]
    · have hne : i ≠ j := by
        intro heq
        have h := congrArg finSumFinEquiv.symm heq
        rw [hi, hj] at h
        cases h
      simp [dataProduct, slackAllowed, testedAt, outerDecode, hi, hj, hne, h11]
    · by_cases heq : i = j <;>
        simp [dataProduct, slackAllowed, testedAt, outerDecode, hi, hj, heq, Matrix.one_apply, h11]
  · intro i z hban
    exact dataLeft_support hA i z hban
  · intro z j hban
    exact dataRight_support hB z j hban

private theorem rectangular_iff_feasible {a d b : ℕ} (T : OneTest a d b) :
    RectangularOK T ↔ Feasible T :=
  ⟨rectangular_feasible, feasible_rectangular⟩

private theorem prefix_decode_some {a d b : ℕ} {x : Fin (a + b + CoreSize a d b)}
    {i : Fin (a + b)}
    (h : prefixDecode (finCongr (size_eq a d b) x) = some i) :
    x = Fin.castAdd (CoreSize a d b) i := by
  by_cases hx : x.val < a + b
  · have hi : (⟨x.val, hx⟩ : Fin (a + b)) = i := by
      simpa [prefixDecode, hx] using h
    apply Fin.ext
    change x.val = i.val
    exact congrArg Fin.val hi
  · simp [prefixDecode, hx] at h

private theorem inverse_rectangular {a d b : ℕ} (T : OneTest a d b)
    (h : InverseOK (corner T)) : RectangularOK T := by
  obtain ⟨A, B, _hBA, hAB, hAF, hBG⟩ := h
  let L : Matrix (Fin (a + b)) (CornerCoord a d b) F := fun i z =>
    A (prefixIndex i) (coordinateIndex a d b z)
  let R : Matrix (CornerCoord a d b) (Fin (a + b)) F := fun z j =>
    B (coordinateIndex a d b z) (prefixIndex j)
  refine ⟨L, R, ?_, ?_, ?_⟩
  · ext i j
    have hentry := congrFun (congrFun hAB (prefixIndex i)) (prefixIndex j)
    calc
      (L * R) i j = ∑ z : CornerCoord a d b,
          A (prefixIndex i) (coordinateIndex a d b z) *
            B (coordinateIndex a d b z) (prefixIndex j) := by
              rw [Matrix.mul_apply]
      _ = ∑ k : Fin (dim a d b), A (prefixIndex i) k * B k (prefixIndex j) :=
            sum_reindex (coordinateIndex a d b)
              (fun k => A (prefixIndex i) k * B k (prefixIndex j))
      _ = (A * B) (prefixIndex i) (prefixIndex j) := by rw [Matrix.mul_apply]
      _ = (1 : Matrix (Fin (dim a d b)) (Fin (dim a d b)) F)
          (prefixIndex i) (prefixIndex j) := hentry
      _ = (1 : Matrix (Fin (a + b)) (Fin (a + b)) F) i j := by
            simp [Matrix.one_apply, prefixIndex, Fin.castAdd]
  · intro i z hz
    apply hAF
    simpa [corner, prefixDecode_prefix] using hz
  · intro z j hz
    apply hBG
    simpa [corner, prefixDecode_prefix] using hz

private theorem rectangular_inverse {a d b : ℕ} (T : OneTest a d b)
    (h : RectangularOK T) : InverseOK (corner T) := by
  obtain ⟨L, R, hLR, hL, hR⟩ := h
  let e : Fin (a + b + CoreSize a d b) ≃ Fin (dim a d b) :=
    finCongr (size_eq a d b)
  let Ldim : Matrix (Fin (a + b)) (Fin (dim a d b)) F :=
    L.submatrix (Equiv.refl _) (coordinateIndex a d b).symm
  let Rdim : Matrix (Fin (dim a d b)) (Fin (a + b)) F :=
    R.submatrix (coordinateIndex a d b).symm (Equiv.refl _)
  have hdim : Ldim * Rdim = 1 := by
    ext i j
    calc
      (Ldim * Rdim) i j =
          ∑ z : CornerCoord a d b, L i z * R z j := by
            rw [Matrix.mul_apply]
            exact sum_reindex (coordinateIndex a d b).symm
              (fun z => L i z * R z j)
      _ = (L * R) i j := by rw [Matrix.mul_apply]
      _ = (1 : Matrix (Fin (a + b)) (Fin (a + b)) F) i j := congrFun (congrFun hLR i) j
  let Lbig : Matrix (Fin (a + b)) (Fin (a + b + CoreSize a d b)) F :=
    Ldim.submatrix (Equiv.refl _) e
  let Rbig : Matrix (Fin (a + b + CoreSize a d b)) (Fin (a + b)) F :=
    Rdim.submatrix e (Equiv.refl _)
  have hbig : Lbig * Rbig = 1 := by
    rw [Matrix.submatrix_mul_equiv Ldim Rdim (Equiv.refl _) e (Equiv.refl _), hdim]
    simp
  obtain ⟨A, B, hBA, hAB, hAc, hBc⟩ :=
    complete_corner Lbig Rbig hbig
  refine ⟨A.submatrix e.symm e.symm, B.submatrix e.symm e.symm, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv B A e.symm e.symm e.symm, hBA]
    simp
  · rw [Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm, hAB]
    simp
  · intro i j hban
    change banFAt T (prefixDecode i) ((coordinateIndex a d b).symm j) = true at hban
    cases hp : prefixDecode i with
    | none => exact False.elim (by simp [hp, banFAt] at hban)
    | some r =>
        have hrow : e.symm i = Fin.castAdd (CoreSize a d b) r := by
          apply prefix_decode_some
          simpa [e] using hp
        have hban' : banFAt T (some r) ((coordinateIndex a d b).symm j) = true := by
          simpa [hp] using hban
        calc
          (A.submatrix e.symm e.symm) i j = A (e.symm i) (e.symm j) := rfl
          _ = Lbig r (e.symm j) := by rw [hrow]; exact hAc r (e.symm j)
          _ = Ldim r j := by simp [Lbig]
          _ = L r ((coordinateIndex a d b).symm j) := rfl
          _ = 0 := hL r _ hban'
  · intro i j hban
    change banGAt T (prefixDecode j) ((coordinateIndex a d b).symm i) = true at hban
    cases hp : prefixDecode j with
    | none => exact False.elim (by simp [hp, banGAt] at hban)
    | some c =>
        have hcol : e.symm j = Fin.castAdd (CoreSize a d b) c := by
          apply prefix_decode_some
          simpa [e] using hp
        have hban' : banGAt T (some c) ((coordinateIndex a d b).symm i) = true := by
          simpa [hp] using hban
        calc
          (B.submatrix e.symm e.symm) i j = B (e.symm i) (e.symm j) := rfl
          _ = Rbig (e.symm i) c := by rw [hcol]; exact hBc (e.symm i) c
          _ = Rdim i c := by simp [Rbig]
          _ = R ((coordinateIndex a d b).symm i) c := rfl
          _ = 0 := hR _ c hban'

/-- A partial dot-product test is feasible exactly when its encoded matrices are mutual inverses. -/
theorem corner_iff {a d b : ℕ} (T : OneTest a d b) :
    InverseOK (corner T) ↔ Feasible T := by
  exact Iff.trans
    (Iff.intro (inverse_rectangular T) (rectangular_inverse T))
    (rectangular_iff_feasible T)

/-! ### Natural-number indices of the masks -/

/-- Whether `corner` permits the use of the slack coordinate of the ordered pair `(p, q)` of
outer indices. Every ordered pair, including a diagonal pair `(p, p)`, has a slack coordinate;
its use is permitted when `p ≠ q` and `(p, q)` is not a prescribed entry `must p (q - a)` with
`p < a ≤ q`. -/
def cornerSlackNat (a : ℕ) (must : ℕ → ℕ → Bool) (p q : ℕ) : Bool :=
  decide (p ≠ q) && !(decide (p < a) && decide (a ≤ q) && must p (q - a))

/-- `(corner T).banF` at natural row `i` and column `j`, for `T : OneTest a d b` with
natural-index masks `allowA` and `must`. With `t = a + b`, rows `i ≥ t` are unrestricted;
column `0` is the anchor, columns `1 + k` with `k < d` are data, columns `1 + d + (q + t p)`
are the slack of `(p, q)`, and the remaining columns are padding. -/
def cornerBanFNat (a d b : ℕ) (allowA must : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if a + b ≤ i then false
  else if j = 0 then false
  else if j ≤ d then (if i < a then !(allowA i (j - 1)) else true)
  else if j < 1 + d + (a + b) * (a + b) then
    !(decide ((j - (1 + d)) / (a + b) = i) &&
      cornerSlackNat a must ((j - (1 + d)) / (a + b)) ((j - (1 + d)) % (a + b)))
  else true

/-- `(corner T).banG` at natural row `i` and column `j`, for `T : OneTest a d b` with
natural-index masks `allowB` and `must`; the column is the outer index and the row is decoded
as in `cornerBanFNat`. -/
def cornerBanGNat (a d b : ℕ) (allowB must : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if a + b ≤ j then false
  else if i = 0 then false
  else if i ≤ d then (if j < a then true else !(allowB (i - 1) (j - a)))
  else if i < 1 + d + (a + b) * (a + b) then
    !(decide ((i - (1 + d)) % (a + b) = j) &&
      cornerSlackNat a must ((i - (1 + d)) / (a + b)) ((i - (1 + d)) % (a + b)))
  else true

private theorem coordinateIndex_anchor {a d b : ℕ} (o : Fin 1) :
    (coordinateIndex a d b (.inl (.inl o))).val = 0 := by
  fin_cases o
  rfl

private theorem coordinateIndex_data {a d b : ℕ} (k : Fin d) :
    (coordinateIndex a d b (.inl (.inr (.inl k)))).val = 1 + k.val := rfl

private theorem coordinateIndex_slack {a d b : ℕ} (p q : Fin (a + b)) :
    (coordinateIndex a d b (.inl (.inr (.inr (p, q))))).val =
      1 + d + (q.val + (a + b) * p.val) := rfl

private theorem coordinateIndex_padding {a d b : ℕ} (k : Fin (a + b)) :
    (coordinateIndex a d b (.inr k)).val = 1 + d + (a + b) * (a + b) + k.val := rfl

private theorem prefixDecode_eq {a d b : ℕ} (i : Fin (dim a d b)) :
    prefixDecode (a := a) (d := d) (b := b) i =
      if h : i.val < a + b then some ⟨i.val, h⟩ else none := by
  simp [prefixDecode]

private theorem outer_val_inl {a b : ℕ} {i : Fin (a + b)} {x : Fin a}
    (h : finSumFinEquiv.symm i = .inl x) : i.val = x.val := by
  rw [Equiv.symm_apply_eq] at h
  rw [h, finSumFinEquiv_apply_left, Fin.val_castAdd]

private theorem outer_val_inr {a b : ℕ} {i : Fin (a + b)} {y : Fin b}
    (h : finSumFinEquiv.symm i = .inr y) : i.val = a + y.val := by
  rw [Equiv.symm_apply_eq] at h
  rw [h, finSumFinEquiv_apply_right, Fin.val_natAdd]

private theorem slackAllowed_nat {a d b : ℕ} (T : OneTest a d b) (must : ℕ → ℕ → Bool)
    (hM : ∀ x y, T.must x y = must x.val y.val) (p q : Fin (a + b)) :
    slackAllowed T p q = cornerSlackNat a must p.val q.val := by
  have hne : decide (p ≠ q) = decide (p.val ≠ q.val) := by
    simp [Fin.ext_iff]
  unfold slackAllowed cornerSlackNat
  rw [hne]
  congr 1
  congr 1
  unfold testedAt
  rcases hp : finSumFinEquiv.symm p with x | x <;>
    rcases hq : finSumFinEquiv.symm q with y | y
  · have hx := outer_val_inl hp
    have hy := outer_val_inl hq
    have hyb := y.isLt
    simp only [hx, hy, x.isLt, decide_true, Bool.true_and]
    simp [show ¬ a ≤ y.val by omega]
  · have hx := outer_val_inl hp
    have hy := outer_val_inr hq
    simp [hx, hy, hM]
  · have hx := outer_val_inr hp
    simp [hx]
  · have hx := outer_val_inr hp
    simp [hx]

private theorem slack_div {t d : ℕ} {p q : ℕ} (hq : q < t) :
    (1 + d + (q + t * p) - (1 + d)) / t = p := by
  have ht : 0 < t := by omega
  rw [show 1 + d + (q + t * p) - (1 + d) = q + t * p by omega,
    Nat.add_mul_div_left q p ht, Nat.div_eq_of_lt hq, Nat.zero_add]

private theorem slack_mod {t d : ℕ} {p q : ℕ} (hq : q < t) :
    (1 + d + (q + t * p) - (1 + d)) % t = q := by
  rw [show 1 + d + (q + t * p) - (1 + d) = q + t * p by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

private theorem slack_lt {t d : ℕ} {p q : ℕ} (hp : p < t) (hq : q < t) :
    1 + d + (q + t * p) < 1 + d + t * t := by
  have : t * p + t ≤ t * t := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left t hp
  omega

private theorem banFAt_nat {a d b : ℕ} (T : OneTest a d b) (allowA must : ℕ → ℕ → Bool)
    (hA : ∀ x k, T.allowA x k = allowA x.val k.val)
    (hM : ∀ x y, T.must x y = must x.val y.val)
    (i : Fin (dim a d b)) (z : CornerCoord a d b) :
    banFAt T (prefixDecode i) z =
      cornerBanFNat a d b allowA must i.val (coordinateIndex a d b z).val := by
  rw [prefixDecode_eq]
  by_cases hi : i.val < a + b
  · rw [dite_eq_left hi]
    have hnot : ¬ a + b ≤ i.val := by omega
    rcases z with (o | (k | ⟨p, q⟩)) | k
    · rw [coordinateIndex_anchor]
      simp [banFAt, cornerBanFNat, hnot]
    · rw [coordinateIndex_data]
      have hk := k.isLt
      simp only [banFAt, cornerBanFNat, ite_eq_right hnot,
        ite_eq_right (by omega : 1 + k.val ≠ 0),
        ite_eq_left (by omega : 1 + k.val ≤ d),
        show 1 + k.val - 1 = k.val by omega]
      rcases hx : finSumFinEquiv.symm (⟨i.val, hi⟩ : Fin (a + b)) with x | y
      · have hv := outer_val_inl hx
        simp only at hv
        have hxa : i.val < a := hv ▸ x.isLt
        simp [hA, hxa, ← hv]
      · have hv := outer_val_inr hx
        simp only at hv
        simp [show ¬ i.val < a by omega]
    · rw [coordinateIndex_slack]
      have hp := p.isLt
      have hq := q.isLt
      have hlt := slack_lt (d := d) hp hq
      simp only [banFAt, cornerBanFNat, ite_eq_right hnot,
        ite_eq_right (by omega : ¬ 1 + d + (q.val + (a + b) * p.val) ≤ d), ite_eq_left hlt,
        slack_div hq, slack_mod hq, ← slackAllowed_nat T must hM]
      by_cases hpi : p = ⟨i.val, hi⟩
      · subst hpi
        cases slackAllowed T ⟨i.val, hi⟩ q <;> simp
      · have hpi' : p.val ≠ i.val := fun h => hpi (Fin.ext h)
        simp [hpi, hpi']
    · rw [coordinateIndex_padding]
      simp only [banFAt, cornerBanFNat, ite_eq_right hnot]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [dite_eq_right hi]
    simp [banFAt, cornerBanFNat, show a + b ≤ i.val by omega]

private theorem banGAt_nat {a d b : ℕ} (T : OneTest a d b) (allowB must : ℕ → ℕ → Bool)
    (hB : ∀ k y, T.allowB k y = allowB k.val y.val)
    (hM : ∀ x y, T.must x y = must x.val y.val)
    (j : Fin (dim a d b)) (z : CornerCoord a d b) :
    banGAt T (prefixDecode j) z =
      cornerBanGNat a d b allowB must (coordinateIndex a d b z).val j.val := by
  rw [prefixDecode_eq]
  by_cases hj : j.val < a + b
  · rw [dite_eq_left hj]
    have hnot : ¬ a + b ≤ j.val := by omega
    rcases z with (o | (k | ⟨p, q⟩)) | k
    · rw [coordinateIndex_anchor]
      simp [banGAt, cornerBanGNat, hnot]
    · rw [coordinateIndex_data]
      have hk := k.isLt
      simp only [banGAt, cornerBanGNat, ite_eq_right hnot,
        ite_eq_right (by omega : 1 + k.val ≠ 0),
        ite_eq_left (by omega : 1 + k.val ≤ d),
        show 1 + k.val - 1 = k.val by omega]
      rcases hx : finSumFinEquiv.symm (⟨j.val, hj⟩ : Fin (a + b)) with x | y
      · have hv := outer_val_inl hx
        simp only at hv
        have hxa : j.val < a := hv ▸ x.isLt
        simp [hxa]
      · have hv := outer_val_inr hx
        simp only at hv
        simp [hB, hv]
    · rw [coordinateIndex_slack]
      have hp := p.isLt
      have hq := q.isLt
      have hlt := slack_lt (d := d) hp hq
      simp only [banGAt, cornerBanGNat, ite_eq_right hnot,
        ite_eq_right (by omega : ¬ 1 + d + (q.val + (a + b) * p.val) ≤ d), ite_eq_left hlt,
        slack_div hq, slack_mod hq, ← slackAllowed_nat T must hM]
      by_cases hqj : q = ⟨j.val, hj⟩
      · subst hqj
        cases slackAllowed T p ⟨j.val, hj⟩ <;> simp
      · have hqj' : q.val ≠ j.val := fun h => hqj (Fin.ext h)
        simp [hqj, hqj']
    · rw [coordinateIndex_padding]
      simp only [banGAt, cornerBanGNat, ite_eq_right hnot]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [dite_eq_right hj]
    simp [banGAt, cornerBanGNat, show a + b ≤ j.val by omega]

/-- The forward mask of `corner T` is `cornerBanFNat` at the natural indices, for any natural
masks `allowA` and `must` that agree with `T` on its index ranges. -/
theorem corner_banF_eq {a d b : ℕ} (T : OneTest a d b) (allowA must : ℕ → ℕ → Bool)
    (hA : ∀ x k, T.allowA x k = allowA x.val k.val)
    (hM : ∀ x y, T.must x y = must x.val y.val) (i j : Fin (dim a d b)) :
    (corner T).banF i j = cornerBanFNat a d b allowA must i.val j.val := by
  have h := banFAt_nat T allowA must hA hM i ((coordinateIndex a d b).symm j)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- The reverse mask of `corner T` is `cornerBanGNat` at the natural indices, for any natural
masks `allowB` and `must` that agree with `T` on its index ranges. -/
theorem corner_banG_eq {a d b : ℕ} (T : OneTest a d b) (allowB must : ℕ → ℕ → Bool)
    (hB : ∀ k y, T.allowB k y = allowB k.val y.val)
    (hM : ∀ x y, T.must x y = must x.val y.val) (i j : Fin (dim a d b)) :
    (corner T).banG i j = cornerBanGNat a d b allowB must i.val j.val := by
  have h := banGAt_nat T allowB must hB hM j ((coordinateIndex a d b).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h

end TDA.Persistence.InterleavingComplexity
