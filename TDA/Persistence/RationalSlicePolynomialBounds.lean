import TDA.Persistence.RationalSlicePolynomial
import TDA.Persistence.Reduction.CountedReductionBounds
import TDA.Persistence.ThresholdMatching.TreeGrowth.Count
import TDA.Persistence.ThresholdMatching.EssentialBackend

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalBottleneck
open TDA.Persistence.Reduction.Counted.PresentationBarcode
open TDA.Persistence.ThresholdMatching

private theorem list_length_filterMap_le {α β : Type*} (f : α → Option β) :
    ∀ xs : List α, (xs.filterMap f).length ≤ xs.length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases h : f x <;> simp [List.filterMap, h] <;> omega

private theorem pivotDataFromPivots_lengths {m : ℕ}
    (pivots : Vector (Option (Fin m)) m) :
    (TDA.Persistence.Reduction.Counted.pivotDataFromPivots pivots).1.length ≤ m ∧
      (TDA.Persistence.Reduction.Counted.pivotDataFromPivots pivots).2.length ≤ m := by
  unfold TDA.Persistence.Reduction.Counted.pivotDataFromPivots
  constructor
  · calc
      _ ≤ (List.finRange m).length := list_length_filterMap_le _ _
      _ = m := by simp
  · exact le_trans (List.length_filter_le _ _) (by simp)

private theorem countedPivotData_lengths {m : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (d : TDA.Persistence.Reduction.Counted.Columns m k) :
    (TDA.Persistence.Reduction.Counted.countedPivotData d).1.1.length ≤ m ∧
      (TDA.Persistence.Reduction.Counted.countedPivotData d).1.2.length ≤ m := by
  unfold TDA.Persistence.Reduction.Counted.countedPivotData
  dsimp only
  exact pivotDataFromPivots_lengths _

private theorem countedBarcodeOutput_size {g r : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (A : RectColumns g r k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (countedBarcodeOutput A hg hr).1.1.length +
        (countedBarcodeOutput A hg hr).1.2.length ≤ 2 * (g + r) := by
  let eventResult := countedEventOrder hg hr
  let blockResult := countedBlockTable A eventResult.1
  let dataResult := TDA.Persistence.Reduction.Counted.countedPivotData blockResult.1
  change
    (dataResult.1.1.filterMap (fun q =>
      match eventResult.1.get q.1, eventResult.1.get q.2 with
      | .inl j, .inr i => if hg j < hr i then some (hg j, hr i) else none
      | _, _ => none)).length +
      (dataResult.1.2.filterMap (fun p =>
        match eventResult.1.get p with
        | .inl j => some (hg j)
        | .inr _ => none)).length ≤ 2 * (g + r)
  have hpiv := countedPivotData_lengths blockResult.1
  have hfinite :
      (dataResult.1.1.filterMap (fun q =>
        match eventResult.1.get q.1, eventResult.1.get q.2 with
        | .inl j, .inr i => if hg j < hr i then some (hg j, hr i) else none
        | _, _ => none)).length ≤ g + r := by
    exact (list_length_filterMap_le _ _).trans (hpiv.1)
  have hessential :
      (dataResult.1.2.filterMap (fun p =>
        match eventResult.1.get p with
        | .inl j => some (hg j)
        | .inr _ => none)).length ≤ g + r := by
    exact (list_length_filterMap_le _ _).trans hpiv.2
  omega

private theorem nat_cube_le_of_le {a b : ℕ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have hsq : a ^ 2 ≤ b ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul h h
  calc
    a ^ 3 = a ^ 2 * a := by simp [pow_succ]
    _ ≤ b ^ 2 * b := Nat.mul_le_mul hsq h
    _ = b ^ 3 := by simp [pow_succ]

private theorem thresholdBottleneckCounted_count_le_light
    (D E : RationalDiagram) :
    (thresholdBottleneckCounted D E).2 ≤ 8192 *
      (D.finiteBars.length + D.essentialBirths.length +
        E.finiteBars.length + E.essentialBirths.length + 1) ^ 3 := by
  let p := D.offDiagonalBars.length
  let q := E.offDiagonalBars.length
  let n := D.finiteBars.length + D.essentialBirths.length +
    E.finiteBars.length + E.essentialBirths.length + 1
  have hp : D.offDiagonalBars.length ≤ D.finiteBars.length := by
    unfold RationalDiagram.offDiagonalBars
    exact List.length_filter_le _ _
  have hq : E.offDiagonalBars.length ≤ E.finiteBars.length := by
    unfold RationalDiagram.offDiagonalBars
    exact List.length_filter_le _ _
  have hbase : p + q + 1 ≤ n := by dsimp [p, q, n]; omega
  have hessBase : D.essentialBirths.length + E.essentialBirths.length + 1 ≤ n := by
    dsimp [n]
    omega
  have hnpos : 1 ≤ n := by dsimp [n]; omega
  have htreePow : (p + q + 1) ^ 3 ≤ n ^ 3 := nat_cube_le_of_le hbase
  have hessSq : (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 ≤ n ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hessBase hessBase
  have hnSq : n ≤ n ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left n hnpos
  have hnSqCube : n ^ 2 ≤ n ^ 3 := by
    calc
      n ^ 2 = n ^ 2 * 1 := by simp
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) hnpos
      _ = n ^ 3 := by simp [pow_succ]
  have hessPow : (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 ≤ n ^ 3 :=
    hessSq.trans hnSqCube
  have hnCube : n ≤ n ^ 3 := hnSq.trans hnSqCube
  have hsmall : D.essentialBirths.length + E.essentialBirths.length + 3 ≤ 3 * n ^ 3 := by
    have hlinear : D.essentialBirths.length + E.essentialBirths.length + 3 ≤ 3 * n := by
      dsimp [n]
      omega
    exact hlinear.trans (Nat.mul_le_mul_left 3 hnCube)
  have htree := treeGrowthCounted_count_le (rationalFiniteCostTable D E) none
  have hessential := rationalEssentialBottleneckCounted_count_le D E
  change (treeGrowthCounted (rationalFiniteCostTable D E) none).2 +
      (rationalEssentialBottleneckCounted D E).2 +
        D.essentialBirths.length + E.essentialBirths.length + 3 ≤ 8192 * n ^ 3
  calc
    _ ≤ 64 * (p + q + 1) ^ 3 +
        20 * (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 +
        (D.essentialBirths.length + E.essentialBirths.length + 3) := by
      dsimp [p, q]
      omega
    _ ≤ 64 * n ^ 3 + 20 * n ^ 3 + 3 * n ^ 3 := by
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left 64 htreePow) (Nat.mul_le_mul_left 20 hessPow)) hsmall
    _ ≤ 8192 * n ^ 3 := by omega

theorem polynomialCandidateScoreCounted_count_le (I : Stored.Input) (z : Stored.Point) :
    (polynomialCandidateScoreCounted I z).2 ≤
      268435455 * (polynomialInputSize I + 1) ^ 3 := by
  let n := polynomialInputSize I
  let leftBars := countedBarcodeOutput (storeRectColumns I.1.coeff)
    (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
    (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
  let rightBars := countedBarcodeOutput (storeRectColumns I.2.coeff)
    (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
    (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
  let D : RationalDiagram := ⟨leftBars.1.1, leftBars.1.2⟩
  let E : RationalDiagram := ⟨rightBars.1.1, rightBars.1.2⟩
  let bottleneck := polynomialThresholdBottleneckCounted D E
  have hleftSize : leftBars.1.1.length + leftBars.1.2.length ≤
      2 * (I.1.g + I.1.r) := by
    exact countedBarcodeOutput_size _ _ _
  have hrightSize : rightBars.1.1.length + rightBars.1.2.length ≤
      2 * (I.2.g + I.2.r) := by
    exact countedBarcodeOutput_size _ _ _
  have hD : D.finiteBars.length + D.essentialBirths.length ≤ 2 * n := by
    change leftBars.1.1.length + leftBars.1.2.length ≤ 2 * n
    exact hleftSize.trans (Nat.mul_le_mul_left 2 (by dsimp [n, polynomialInputSize]; omega))
  have hE : E.finiteBars.length + E.essentialBirths.length ≤ 2 * n := by
    change rightBars.1.1.length + rightBars.1.2.length ≤ 2 * n
    exact hrightSize.trans (Nat.mul_le_mul_left 2 (by dsimp [n, polynomialInputSize]; omega))
  have hbarBase : D.finiteBars.length + D.essentialBirths.length +
      E.finiteBars.length + E.essentialBirths.length + 1 ≤ 2 * (n + 1) := by
    dsimp [D, E]
    have hboth := Nat.add_le_add hleftSize hrightSize
    dsimp [n, polynomialInputSize] at hboth ⊢
    omega
  have hbottleneckPow := nat_cube_le_of_le hbarBase
  have hbottleneck : bottleneck.2 ≤ 134217728 * (n + 1) ^ 3 := by
    have h := polynomialThresholdBottleneck_count_le D E
    change (polynomialThresholdBottleneckCounted D E).2 ≤
      134217728 * (n + 1) ^ 3
    calc
      _ ≤ 16777216 * (D.finiteBars.length + D.essentialBirths.length +
          E.finiteBars.length + E.essentialBirths.length + 1) ^ 3 := h
      _ ≤ 16777216 * (2 * (n + 1)) ^ 3 :=
        Nat.mul_le_mul_left 16777216 hbottleneckPow
      _ = 134217728 * (n + 1) ^ 3 := by ring_nf
  have hleftCount : leftBars.2 ≤ 256 * (n + 1) ^ 3 := by
    have h := countedBarcodeOutput_count_le (storeRectColumns I.1.coeff)
      (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
      (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
    dsimp [leftBars]
    have hbase : I.1.g + I.1.r + 1 ≤ n + 1 := by
      dsimp [n, polynomialInputSize]
      omega
    have hsize : (I.1.g + I.1.r + 1) ^ 3 ≤ (n + 1) ^ 3 :=
      nat_cube_le_of_le hbase
    exact h.trans (Nat.mul_le_mul_left 256 hsize)
  have hrightCount : rightBars.2 ≤ 256 * (n + 1) ^ 3 := by
    have h := countedBarcodeOutput_count_le (storeRectColumns I.2.coeff)
      (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
      (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
    dsimp [rightBars]
    have hbase : I.2.g + I.2.r + 1 ≤ n + 1 := by
      dsimp [n, polynomialInputSize]
      omega
    have hsize : (I.2.g + I.2.r + 1) ^ 3 ≤ (n + 1) ^ 3 :=
      nat_cube_le_of_le hbase
    exact h.trans (Nat.mul_le_mul_left 256 hsize)
  have hmat : 2 * (I.1.g * I.1.r + I.2.g * I.2.r) ≤ 4 * n ^ 2 := by
    have hg₁ : I.1.g ≤ n := by dsimp [n, polynomialInputSize]; omega
    have hr₁ : I.1.r ≤ n := by dsimp [n, polynomialInputSize]; omega
    have hg₂ : I.2.g ≤ n := by dsimp [n, polynomialInputSize]; omega
    have hr₂ : I.2.r ≤ n := by dsimp [n, polynomialInputSize]; omega
    have h₁ := Nat.mul_le_mul hg₁ hr₁
    have h₂ := Nat.mul_le_mul hg₂ hr₂
    have h₁' : I.1.g * I.1.r ≤ n ^ 2 := by simpa [pow_two] using h₁
    have h₂' : I.2.g * I.2.r ≤ n ^ 2 := by simpa [pow_two] using h₂
    nlinarith [h₁', h₂']
  have hmat' : 2 * I.1.g + 3 * (I.1.g * I.1.r) +
      (2 * I.2.g + 3 * (I.2.g * I.2.r)) ≤ 8 * (n + 1) ^ 3 := by
    have hg : I.1.g + I.2.g ≤ n := by dsimp [n, polynomialInputSize]; omega
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]
  have hheight : 35 * n ≤ 35 * (n + 1) ^ 3 := by
    have hn : n ≤ (n + 1) ^ 3 := by nlinarith [Nat.zero_le n]
    exact Nat.mul_le_mul_left 35 hn
  change 35 * n + (2 * I.1.g + 3 * (I.1.g * I.1.r)) +
      (2 * I.2.g + 3 * (I.2.g * I.2.r)) + leftBars.2 + rightBars.2 +
      bottleneck.2 + 3 ≤
    268435455 * (n + 1) ^ 3
  nlinarith [hheight, hmat', hleftCount, hrightCount, hbottleneck,
    Nat.zero_le ((n + 1) ^ 3)]

theorem polynomialCandidateCounted_count_le (I : Stored.Input) (z : Stored.Point)
    (best : Option PolynomialResult) :
    (polynomialCandidateCounted I z best).2 ≤
      268435456 * (polynomialInputSize I + 1) ^ 3 := by
  have hscore := polynomialCandidateScoreCounted_count_le I z
  change (polynomialCandidateScoreCounted I z).2 +
      (match best with | none => 0 | some _ => 1) ≤
    268435456 * (polynomialInputSize I + 1) ^ 3
  have hcompare : (match best with | none => 0 | some _ => 1) ≤ 1 := by
    cases best <;> simp
  have hpow : 1 ≤ (polynomialInputSize I + 1) ^ 3 :=
    Nat.one_le_pow 3 _ (by omega)
  nlinarith [hscore, hcompare, hpow]

theorem polynomialPairsCounted_pair_count_le (I : Stored.Input) :
    (polynomialPairsCounted I (polynomialFormsCounted I).1.1
      (polynomialFormsCounted I).1.2).2.1 ≤
      33554432 * (polynomialInputSize I + 1) ^ 8 := by
  let n := polynomialInputSize I
  let forms := (polynomialFormsCounted I).1.2
  let P := (n + 1) ^ 4
  have hforms : forms.length ≤ 1024 * P := by
    have hlen : forms.length = 64 * n ^ 4 + n + 6 := by
      change (polynomialFormsCounted I).1.2.length = _
      rw [polynomialFormsCounted_forms_eq, List.length_map]
      simpa [n] using polynomialRawForms_length I
    dsimp [P]
    rw [hlen]
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]
  have hformsSq : forms.length ^ 2 ≤ (1024 * P) ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hforms hforms
  have hPpos : 1 ≤ P := by
    dsimp [P]
    exact Nat.one_le_pow 4 (n + 1) (by omega)
  have hPle : P ≤ P ^ 2 := by
    have h := Nat.mul_le_mul_left P hPpos
    simpa [pow_two] using h
  have hcoeff : 18 * 1024 ^ 2 + 1024 ≤ 33554432 := by norm_num
  have hpoly : 18 * forms.length ^ 2 + forms.length ≤ 33554432 * P ^ 2 := by
    calc
      18 * forms.length ^ 2 + forms.length ≤
          18 * (1024 * P) ^ 2 + 1024 * P := by
        exact Nat.add_le_add (Nat.mul_le_mul_left 18 hformsSq) hforms
      _ = 18 * 1024 ^ 2 * P ^ 2 + 1024 * P := by ring_nf
      _ ≤ 18 * 1024 ^ 2 * P ^ 2 + 1024 * P ^ 2 := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 1024 hPle) _
      _ = (18 * 1024 ^ 2 + 1024) * P ^ 2 := by ring_nf
      _ ≤ 33554432 * P ^ 2 := Nat.mul_le_mul_right _ hcoeff
  have hcore := polynomialPairsCounted_pair_count_le_length I
    (polynomialFormsCounted I).1.1 forms
  have hclosed : P ^ 2 = (n + 1) ^ 8 := by
    dsimp [P]
    rw [← pow_mul]
  calc
    (polynomialPairsCounted I (polynomialFormsCounted I).1.1
      (polynomialFormsCounted I).1.2).2.1 ≤ 18 * forms.length ^ 2 + forms.length := by
        simpa [forms] using hcore
    _ ≤ 33554432 * P ^ 2 := hpoly
    _ = 33554432 * (n + 1) ^ 8 := by rw [hclosed]

theorem polynomialPairsCounted_candidate_count_le (I : Stored.Input) :
    (polynomialPairsCounted I (polynomialFormsCounted I).1.1
      (polynomialFormsCounted I).1.2).2.2 ≤
      281474976710656 * (polynomialInputSize I + 1) ^ 11 := by
  let n := polynomialInputSize I
  let forms := (polynomialFormsCounted I).1.2
  let K := 268435456 * (n + 1) ^ 3
  have hforms : forms.length ≤ 1024 * (n + 1) ^ 4 := by
    have hlen : forms.length = 64 * n ^ 4 + n + 6 := by
      change (polynomialFormsCounted I).1.2.length = _
      rw [polynomialFormsCounted_forms_eq, List.length_map]
      simpa [n] using polynomialRawForms_length I
    rw [hlen]
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3),
      Nat.zero_le (n ^ 4)]
  have hformsSq : forms.length ^ 2 ≤ (1024 * (n + 1) ^ 4) ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hforms hforms
  have hcount : ∀ z best, (polynomialCandidateCounted I z best).2 ≤ K := by
    intro z best
    exact polynomialCandidateCounted_count_le I z best
  have hcore := polynomialPairsCounted_candidate_count_le_of I
    (polynomialFormsCounted I).1.1 forms K hcount
  change (polynomialPairsCounted I (polynomialFormsCounted I).1.1 forms).2.2 ≤
    K * forms.length ^ 2 at hcore
  have hbound : K * forms.length ^ 2 ≤ 281474976710656 * (n + 1) ^ 11 := by
    dsimp [K]
    calc
      268435456 * (n + 1) ^ 3 * forms.length ^ 2 ≤
          268435456 * (n + 1) ^ 3 * (1024 * (n + 1) ^ 4) ^ 2 := by
            exact Nat.mul_le_mul_left _ hformsSq
      _ = 281474976710656 * (n + 1) ^ 11 := by ring
  simpa [forms] using hcore.trans hbound

private theorem polynomialNatPowLe {N a b : ℕ} (hN : 1 ≤ N) (hab : a ≤ b) :
    N ^ a ≤ N ^ b := by
  induction hab with
  | refl => rfl
  | @step b hab ih =>
      have hstep : N ^ b ≤ N ^ (b + 1) := by
        rw [pow_succ]
        have h := Nat.mul_le_mul_left (N ^ b) hN
        simpa using h
      exact ih.trans hstep

theorem polynomialRun_count_composition (I : Stored.Input) :
    (polynomialRunCounted I).2 =
      (polynomialFormsCounted I).2 +
        (polynomialPairsCounted I (polynomialFormsCounted I).1.1
          (polynomialFormsCounted I).1.2).2.1 +
        (polynomialPairsCounted I (polynomialFormsCounted I).1.1
          (polynomialFormsCounted I).1.2).2.2 := rfl

theorem polynomialRun_count_le (I : Stored.Input) :
    (polynomialRunCounted I).2 ≤
      562949953421312 * (polynomialInputSize I + 1) ^ 11 := by
  let n := polynomialInputSize I
  let N := n + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hforms := polynomialFormsCounted_count_le I
  have hpair := polynomialPairsCounted_pair_count_le I
  have hcandidates := polynomialPairsCounted_candidate_count_le I
  have h4 : N ^ 4 ≤ N ^ 11 := polynomialNatPowLe hN (by omega)
  have h8 : N ^ 8 ≤ N ^ 11 := polynomialNatPowLe hN (by omega)
  have hforms' : (polynomialFormsCounted I).2 ≤ 1024 * N ^ 11 := by
    dsimp [N, n] at hforms ⊢
    exact hforms.trans (Nat.mul_le_mul_left 1024 h4)
  have hpair' :
      (polynomialPairsCounted I (polynomialFormsCounted I).1.1
        (polynomialFormsCounted I).1.2).2.1 ≤ 33554432 * N ^ 11 := by
    dsimp [N, n] at hpair ⊢
    exact hpair.trans (Nat.mul_le_mul_left 33554432 h8)
  have hcandidates' :
      (polynomialPairsCounted I (polynomialFormsCounted I).1.1
        (polynomialFormsCounted I).1.2).2.2 ≤ 281474976710656 * N ^ 11 := by
    simpa [N, n] using hcandidates
  have hforms'' : (polynomialFormsCounted I).2 ≤
      1024 * (polynomialInputSize I + 1) ^ 11 := by
    simpa [N] using hforms'
  have hpair'' :
      (polynomialPairsCounted I (polynomialFormsCounted I).1.1
        (polynomialFormsCounted I).1.2).2.1 ≤
      33554432 * (polynomialInputSize I + 1) ^ 11 := by
    simpa [N] using hpair'
  have hcandidates'' :
      (polynomialPairsCounted I (polynomialFormsCounted I).1.1
        (polynomialFormsCounted I).1.2).2.2 ≤
      281474976710656 * (polynomialInputSize I + 1) ^ 11 := by
    simpa [N] using hcandidates'
  rw [polynomialRun_count_composition]
  nlinarith [hforms'', hpair'', hcandidates'']

end TDA.Persistence.RationalSliceMatching
