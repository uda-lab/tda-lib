import TDAFrontier.Persistence.InterleavingComplexity.Support
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private def wireBaseB (z : PairCode) : ℕ := z.2.1.length * z.1.1.length

private def wireBaseU (z : PairCode) : ℕ :=
  wireBaseB z + z.1.1.length * z.2.1.length

private def wireBaseV (z : PairCode) : ℕ :=
  wireBaseU z + z.2.2.1.length * z.1.2.1.length

private def wireBaseH (z : PairCode) : ℕ :=
  wireBaseV z + z.1.2.1.length * z.2.2.1.length

private def wireBaseK (z : PairCode) : ℕ :=
  wireBaseH z + z.1.2.1.length * z.1.1.length

private def wireBit (w : List Bool) (index : ℕ) : Bool := w.getD index false

private def coefficientBit (p : PresCode) (relation generator : ℕ) : Bool :=
  (p.2.2.getD relation []).getD generator false

private def matrixWireBit (w : List Bool) (base columns row column : ℕ) : Bool :=
  wireBit w (base + (column + columns * row))

private def maskEntry (source target : List PointCode) (w : List Bool)
    (base shift row column : ℕ) : Bool :=
  let sourcePoint := source.getD column ((false, 0, 1), (false, 0, 1))
  let targetPoint := target.getD row ((false, 0, 1), (false, 0, 1))
  if matrixWireBit w base source.length row column then
    shiftedRatCodeLE (targetPoint.1, (sourcePoint.1, shift)) &&
      shiftedRatCodeLE (targetPoint.2, (sourcePoint.2, shift))
  else true

private def maskScan (source target : List PointCode) (w : List Bool)
    (base shift : ℕ) : Bool :=
  (List.range target.length).all fun row =>
    (List.range source.length).all fun column => maskEntry source target w base shift row column

private def maskScans (z : PairCode) (w : List Bool) : Bool :=
  maskScan z.1.1 z.2.1 w 0 1 &&
    maskScan z.2.1 z.1.1 w (wireBaseB z) 1 &&
    maskScan z.1.2.1 z.2.2.1 w (wireBaseU z) 1 &&
    maskScan z.2.2.1 z.1.2.1 w (wireBaseV z) 1 &&
    maskScan z.1.1 z.1.2.1 w (wireBaseH z) 2 &&
    maskScan z.2.1 z.2.2.1 w (wireBaseK z) 2

private theorem maskEntry_poly {α : Type} {encIn : α ↪ List Bool}
    {source target : α → List PointCode} {word : α → List Bool}
    {base row column : α → ℕ} (shift : ℕ)
    (hsource : ComputableInPolyTime source encIn (encList encPointCode))
    (htarget : ComputableInPolyTime target encIn (encList encPointCode))
    (hword : ComputableInPolyTime word encIn encBits)
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hrow : ComputableInPolyTime row encIn encUnary)
    (hcolumn : ComputableInPolyTime column encIn encUnary) :
    ComputableInPolyTime
      (fun x => maskEntry (source x) (target x) (word x) (base x) shift
        (row x) (column x)) encIn encBool := by
  let defaultPoint : PointCode := ((false, 0, 1), (false, 0, 1))
  have hsourcePoint : ComputableInPolyTime
      (fun x => (source x).getD (column x) defaultPoint) encIn encPointCode :=
    ComputableInPolyTime.listGetDWithInput hsource hcolumn defaultPoint
  have htargetPoint : ComputableInPolyTime
      (fun x => (target x).getD (row x) defaultPoint) encIn encPointCode :=
    ComputableInPolyTime.listGetDWithInput htarget hrow defaultPoint
  have hsourceFirst := (ComputableInPolyTime.fst encRatCode encRatCode).comp hsourcePoint
  have hsourceSecond := (ComputableInPolyTime.snd encRatCode encRatCode).comp hsourcePoint
  have htargetFirst := (ComputableInPolyTime.fst encRatCode encRatCode).comp htargetPoint
  have htargetSecond := (ComputableInPolyTime.snd encRatCode encRatCode).comp htargetPoint
  have hsourceLength : ComputableInPolyTime (fun x => (source x).length) encIn encUnary :=
    ComputableInPolyTime.length_list' hsource
  have hindex : ComputableInPolyTime
      (fun x => base x + (column x + (source x).length * row x)) encIn encUnary := by
    apply ComputableInPolyTime.unary_add'
    apply hbase
    apply ComputableInPolyTime.unary_add'
    exact hcolumn
    exact ComputableInPolyTime.unary_mul' hsourceLength hrow
  have hbit : ComputableInPolyTime
      (fun x => (word x).getD (base x + (column x + (source x).length * row x)) false)
      encIn encBool := ComputableInPolyTime.bitsGetDWithInput hword hindex false
  have hshift : ComputableInPolyTime (fun _ : α => shift) encIn encNat :=
    ComputableInPolyTime.const shift
  have hfirst : ComputableInPolyTime
      (fun x => shiftedRatCodeLE
        (Prod.mk ((target x).getD (row x) defaultPoint).1
          (Prod.mk ((source x).getD (column x) defaultPoint).1 shift)))
      encIn encBool :=
    shiftedRatCodeLE_poly.comp (htargetFirst.prod (hsourceFirst.prod hshift))
  have hsecond : ComputableInPolyTime
      (fun x => shiftedRatCodeLE
        (Prod.mk ((target x).getD (row x) defaultPoint).2
          (Prod.mk ((source x).getD (column x) defaultPoint).2 shift)))
      encIn encBool :=
    shiftedRatCodeLE_poly.comp (htargetSecond.prod (hsourceSecond.prod hshift))
  have hfits := ComputableInPolyTime.bool_and.comp (hfirst.prod hsecond)
  have hresult := hbit.ite' hfits (ComputableInPolyTime.const true)
  simpa [maskEntry, matrixWireBit, wireBit, defaultPoint] using hresult

private theorem maskScan_poly {α : Type} {encIn : α ↪ List Bool}
    {source target : α → List PointCode} {word : α → List Bool} {base : α → ℕ}
    (shift : ℕ)
    (hsource : ComputableInPolyTime source encIn (encList encPointCode))
    (htarget : ComputableInPolyTime target encIn (encList encPointCode))
    (hword : ComputableInPolyTime word encIn encBits)
    (hbase : ComputableInPolyTime base encIn encUnary) :
    ComputableInPolyTime
      (fun x => maskScan (source x) (target x) (word x) (base x) shift)
      encIn encBool := by
  let encRow := encProd encIn encUnary
  let encCell := encProd encRow encUnary
  have htargetLength : ComputableInPolyTime (fun x => (target x).length) encIn encUnary :=
    ComputableInPolyTime.length_list' htarget
  have hrows : ComputableInPolyTime
      (fun x => List.range (target x).length) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp htargetLength
  have hrowSource : ComputableInPolyTime
      (fun p : α × ℕ => source p.1) encRow (encList encPointCode) :=
    hsource.comp (ComputableInPolyTime.fst encIn encUnary)
  have hrowTarget : ComputableInPolyTime
      (fun p : α × ℕ => target p.1) encRow (encList encPointCode) :=
    htarget.comp (ComputableInPolyTime.fst encIn encUnary)
  have hrowWord : ComputableInPolyTime
      (fun p : α × ℕ => word p.1) encRow encBits :=
    hword.comp (ComputableInPolyTime.fst encIn encUnary)
  have hrowBase : ComputableInPolyTime
      (fun p : α × ℕ => base p.1) encRow encUnary :=
    hbase.comp (ComputableInPolyTime.fst encIn encUnary)
  have hsourceLength : ComputableInPolyTime
      (fun p : α × ℕ => (source p.1).length) encRow encUnary :=
    ComputableInPolyTime.length_list' hrowSource
  have hcolumns : ComputableInPolyTime
      (fun p : α × ℕ => List.range (source p.1).length) encRow (encList encUnary) :=
    ComputableInPolyTime.range.comp hsourceLength
  have hcellSource : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => source p.1.1) encCell (encList encPointCode) :=
    hrowSource.comp (ComputableInPolyTime.fst encRow encUnary)
  have hcellTarget : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => target p.1.1) encCell (encList encPointCode) :=
    hrowTarget.comp (ComputableInPolyTime.fst encRow encUnary)
  have hcellWord : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => word p.1.1) encCell encBits :=
    hrowWord.comp (ComputableInPolyTime.fst encRow encUnary)
  have hcellBase : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => base p.1.1) encCell encUnary :=
    hrowBase.comp (ComputableInPolyTime.fst encRow encUnary)
  have hcellRow : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => p.1.2) encCell encUnary :=
    (ComputableInPolyTime.snd encIn encUnary).comp
      (ComputableInPolyTime.fst encRow encUnary)
  have hcellColumn : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => p.2) encCell encUnary :=
    ComputableInPolyTime.snd encRow encUnary
  have hcell : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ =>
        maskEntry (source p.1.1) (target p.1.1) (word p.1.1) (base p.1.1) shift
          p.1.2 p.2) encCell encBool :=
    maskEntry_poly shift hcellSource hcellTarget hcellWord hcellBase hcellRow hcellColumn
  have hrowScan : ComputableInPolyTime
      (fun p : α × ℕ =>
        (List.range (source p.1).length).all fun column =>
          maskEntry (source p.1) (target p.1) (word p.1) (base p.1) shift p.2 column)
      encRow encBool :=
    ComputableInPolyTime.allWithInput hcolumns hcell
  have hscan : ComputableInPolyTime
      (fun x => (List.range (target x).length).all fun row =>
        (List.range (source x).length).all fun column =>
          maskEntry (source x) (target x) (word x) (base x) shift row column)
      encIn encBool := ComputableInPolyTime.allWithInput hrows hrowScan
  simpa [maskScan] using hscan

private theorem maskScanA_poly :
    ComputableInPolyTime
      (fun x : PairCode × List Bool => maskScan x.1.1.1 x.1.2.1 x.2 0 1)
      (encProd encPair encBits) encBool := by
  refine maskScan_poly 1 (hsource := by polytime) (htarget := by polytime)
    (hword := ComputableInPolyTime.snd encPair encBits)
    (hbase := ComputableInPolyTime.const 0)

private theorem maskScanB_poly :
    ComputableInPolyTime
      (fun x : PairCode × List Bool =>
        maskScan x.1.2.1 x.1.1.1 x.2 (wireBaseB x.1) 1)
      (encProd encPair encBits) encBool := by
  refine maskScan_poly 1 (hsource := by polytime) (htarget := by polytime)
    (hword := ComputableInPolyTime.snd encPair encBits)
    (hbase := by polytime [wireBaseB])

private theorem maskScanU_poly :
    ComputableInPolyTime
      (fun x : PairCode × List Bool =>
        maskScan x.1.1.2.1 x.1.2.2.1 x.2 (wireBaseU x.1) 1)
      (encProd encPair encBits) encBool := by
  refine maskScan_poly 1 (hsource := by polytime) (htarget := by polytime)
    (hword := ComputableInPolyTime.snd encPair encBits)
    (hbase := by polytime [wireBaseU, wireBaseB])

private theorem maskScanV_poly :
    ComputableInPolyTime
      (fun x : PairCode × List Bool =>
        maskScan x.1.2.2.1 x.1.1.2.1 x.2 (wireBaseV x.1) 1)
      (encProd encPair encBits) encBool := by
  refine maskScan_poly 1 (hsource := by polytime) (htarget := by polytime)
    (hword := ComputableInPolyTime.snd encPair encBits)
    (hbase := by polytime [wireBaseV, wireBaseU, wireBaseB])

private theorem maskScanH_poly :
    ComputableInPolyTime
      (fun x : PairCode × List Bool =>
        maskScan x.1.1.1 x.1.1.2.1 x.2 (wireBaseH x.1) 2)
      (encProd encPair encBits) encBool := by
  refine maskScan_poly 2 (hsource := by polytime) (htarget := by polytime)
    (hword := ComputableInPolyTime.snd encPair encBits)
    (hbase := by polytime [wireBaseH, wireBaseV, wireBaseU, wireBaseB])

private theorem maskScanK_poly :
    ComputableInPolyTime
      (fun x : PairCode × List Bool =>
        maskScan x.1.2.1 x.1.2.2.1 x.2 (wireBaseK x.1) 2)
      (encProd encPair encBits) encBool := by
  refine maskScan_poly 2 (hsource := by polytime) (htarget := by polytime)
    (hword := ComputableInPolyTime.snd encPair encBits)
    (hbase := by polytime [wireBaseK, wireBaseH, wireBaseV, wireBaseU, wireBaseB])

private theorem maskScans_poly :
    ComputableInPolyTime (fun x : PairCode × List Bool => maskScans x.1 x.2)
      (encProd encPair encBits) encBool := by
  change ComputableInPolyTime
    (fun x => maskScan x.1.1.1 x.1.2.1 x.2 0 1 &&
      maskScan x.1.2.1 x.1.1.1 x.2 (wireBaseB x.1) 1 &&
      maskScan x.1.1.2.1 x.1.2.2.1 x.2 (wireBaseU x.1) 1 &&
      maskScan x.1.2.2.1 x.1.1.2.1 x.2 (wireBaseV x.1) 1 &&
      maskScan x.1.1.1 x.1.1.2.1 x.2 (wireBaseH x.1) 2 &&
      maskScan x.1.2.1 x.1.2.2.1 x.2 (wireBaseK x.1) 2)
    (encProd encPair encBits) encBool
  have hAB := ComputableInPolyTime.bool_and.comp (maskScanA_poly.prod maskScanB_poly)
  have hABU := ComputableInPolyTime.bool_and.comp (hAB.prod maskScanU_poly)
  have hABUV := ComputableInPolyTime.bool_and.comp (hABU.prod maskScanV_poly)
  have hABUVH := ComputableInPolyTime.bool_and.comp (hABUV.prod maskScanH_poly)
  exact ComputableInPolyTime.bool_and.comp (hABUVH.prod maskScanK_poly)

private def listDotRange (n : ℕ) (left right : ℕ → Bool) : Bool :=
  Cslib.BitString.listDot ((List.range n).map left) ((List.range n).map right)

private def bitToF (b : Bool) : F := if b then 1 else 0

private theorem bitToF_add (a b : Bool) : bitToF (a + b) = bitToF a + bitToF b := by
  cases a <;> cases b
  · rfl
  · simp [bitToF, Bool.add_eq_xor]
  · simp [bitToF, Bool.add_eq_xor]
  · calc
      (0 : F) = 2 := (ZMod.natCast_self 2).symm
      _ = (1 : F) + 1 := by norm_num

private theorem bitToF_mul (a b : Bool) : bitToF (a * b) = bitToF a * bitToF b := by
  cases a <;> cases b <;> simp [bitToF, Bool.mul_eq_and]

private theorem bitToF_listSum (xs : List Bool) :
    bitToF xs.sum = (xs.map bitToF).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.sum_cons, List.map_cons, List.sum_cons, bitToF_add, ih]

private theorem listRange_sum (n : ℕ) (f : ℕ → F) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem bitToF_listDotRange (n : ℕ) (left right : ℕ → Bool) :
    bitToF (listDotRange n left right) =
      ∑ k : Fin n, bitToF (left k.val) * bitToF (right k.val) := by
  unfold listDotRange
  rw [Cslib.BitString.listDot_map]
  rw [bitToF_listSum]
  simp only [List.map_map, Function.comp_def, bitToF_mul]
  rw [listRange_sum]
  rw [← Fin.sum_univ_eq_sum_range]

private theorem bitToF_injective : Function.Injective bitToF := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitToF]

private theorem bitToF_eq_boolEq (b : Bool) :
    bitToF b = if b = true then (1 : F) else 0 := by
  cases b <;> rfl

private theorem maskScan_eq_fits
    (source target : List PointCode) (w : List Bool) (base shift : ℕ)
    (matrix : Matrix (Fin target.length) (Fin source.length) F)
    (sourceGrade : Fin source.length → Fin 2 → ℚ)
    (targetGrade : Fin target.length → Fin 2 → ℚ)
    (hsourceGrade : ∀ (j : Fin source.length) (c : Fin 2),
      sourceGrade j c = pointCodeValue (source.getD j.val ((false, 0, 1), (false, 0, 1))) c)
    (htargetGrade : ∀ (i : Fin target.length) (c : Fin 2),
      targetGrade i c = pointCodeValue (target.getD i.val ((false, 0, 1), (false, 0, 1))) c)
    (hsourcePositive : ∀ (j : Fin source.length),
      0 < (source.getD j.val ((false, 0, 1), (false, 0, 1))).1.2.2 ∧
        0 < (source.getD j.val ((false, 0, 1), (false, 0, 1))).2.2.2)
    (htargetPositive : ∀ (i : Fin target.length),
      0 < (target.getD i.val ((false, 0, 1), (false, 0, 1))).1.2.2 ∧
        0 < (target.getD i.val ((false, 0, 1), (false, 0, 1))).2.2.2)
    (hread : ∀ i j, matrix i j = bitToF (matrixWireBit w base source.length i.val j.val)) :
    maskScan source target w base shift = true ↔
      fits (shift : NNReal) (fun j c => (sourceGrade j c : ℝ))
        (fun i c => (targetGrade i c : ℝ)) matrix := by
  simp only [maskScan, List.all_eq_true, List.mem_range]
  simp only [fits, Pi.le_def, CoordinateShift.translation_apply]
  constructor
  · intro h i j hne c
    have hentry := h i.val i.isLt j.val j.isLt
    have hbit : matrixWireBit w base source.length i.val j.val = true := by
      by_contra hnot
      have hfalse : matrixWireBit w base source.length i.val j.val = false :=
        Bool.eq_false_iff.mpr hnot
      have hzero : matrix i j = 0 := by
        rw [hread i j, hfalse]
        rfl
      exact hne hzero
    have hsourceGet : source.getD j.val ((false, 0, 1), (false, 0, 1)) = source[j.val] :=
      List.getD_eq_getElem _ _ j.isLt
    have htargetGet : target.getD i.val ((false, 0, 1), (false, 0, 1)) = target[i.val] :=
      List.getD_eq_getElem _ _ i.isLt
    have hcomparisons :
        shiftedRatCodeLE ((target.getD i.val ((false, 0, 1), (false, 0, 1))).1,
            ((source.getD j.val ((false, 0, 1), (false, 0, 1))).1, shift)) = true ∧
          shiftedRatCodeLE ((target.getD i.val ((false, 0, 1), (false, 0, 1))).2,
            ((source.getD j.val ((false, 0, 1), (false, 0, 1))).2, shift)) = true := by
      simpa [maskEntry, hbit] using hentry
    have hrat0 := (shiftedRatCodeLE_correct _ _ shift
      (htargetPositive i).1 (hsourcePositive j).1).mp hcomparisons.1
    have hrat1 := (shiftedRatCodeLE_correct _ _ shift
      (htargetPositive i).2 (hsourcePositive j).2).mp hcomparisons.2
    have hreal0 : (ratCodeValue (target[i.val]).1 : ℝ) ≤
        (ratCodeValue (source[j.val]).1 : ℝ) + shift := by
      have hrat0' : ratCodeValue (target[i.val]).1 ≤
          ratCodeValue (source[j.val]).1 + shift := by
        simpa [hsourceGet, htargetGet] using hrat0
      exact_mod_cast hrat0'
    have hreal1 : (ratCodeValue (target[i.val]).2 : ℝ) ≤
        (ratCodeValue (source[j.val]).2 : ℝ) + shift := by
      have hrat1' : ratCodeValue (target[i.val]).2 ≤
          ratCodeValue (source[j.val]).2 + shift := by
        simpa [hsourceGet, htargetGet] using hrat1
      exact_mod_cast hrat1'
    fin_cases c
    · simpa [pointCodeValue, htargetGrade, hsourceGrade] using hreal0
    · simpa [pointCodeValue, htargetGrade, hsourceGrade] using hreal1
  · intro h i hi j hj
    let ii : Fin target.length := ⟨i, hi⟩
    let jj : Fin source.length := ⟨j, hj⟩
    have hentry :
        maskEntry source target w base shift i j = true := by
      by_cases hb : matrixWireBit w base source.length i j = true
      · have hne : matrix ii jj ≠ 0 := by
          rw [hread ii jj]
          simp [ii, jj, bitToF, hb]
        have hreal0 := h ii jj hne 0
        have hreal1 := h ii jj hne 1
        have hreal0' :
            (pointCodeValue (target.getD i ((false, 0, 1), (false, 0, 1))) 0 : ℝ) ≤
              (pointCodeValue (source.getD j ((false, 0, 1), (false, 0, 1))) 0 : ℝ) +
                (shift : ℝ) := by
          simpa [htargetGrade, hsourceGrade, ii, jj] using hreal0
        have hreal1' :
            (pointCodeValue (target.getD i ((false, 0, 1), (false, 0, 1))) 1 : ℝ) ≤
              (pointCodeValue (source.getD j ((false, 0, 1), (false, 0, 1))) 1 : ℝ) +
                (shift : ℝ) := by
          simpa [htargetGrade, hsourceGrade, ii, jj] using hreal1
        have hrat0 :
            pointCodeValue (target.getD i ((false, 0, 1), (false, 0, 1))) 0 ≤
              pointCodeValue (source.getD j ((false, 0, 1), (false, 0, 1))) 0 + (shift : ℚ) := by
          exact_mod_cast hreal0'
        have hrat1 :
            pointCodeValue (target.getD i ((false, 0, 1), (false, 0, 1))) 1 ≤
              pointCodeValue (source.getD j ((false, 0, 1), (false, 0, 1))) 1 + (shift : ℚ) := by
          exact_mod_cast hreal1'
        have hrat0' :
            ratCodeValue (target.getD i ((false, 0, 1), (false, 0, 1))).1 ≤
              ratCodeValue (source.getD j ((false, 0, 1), (false, 0, 1))).1 + shift := by
          simpa [pointCodeValue] using hrat0
        have hrat1' :
            ratCodeValue (target.getD i ((false, 0, 1), (false, 0, 1))).2 ≤
              ratCodeValue (source.getD j ((false, 0, 1), (false, 0, 1))).2 + shift := by
          simpa [pointCodeValue] using hrat1
        have hcmp0 := (shiftedRatCodeLE_correct _ _ shift
          (htargetPositive ii).1 (hsourcePositive jj).1).mpr hrat0'
        have hcmp1 := (shiftedRatCodeLE_correct _ _ shift
          (htargetPositive ii).2 (hsourcePositive jj).2).mpr hrat1'
        have hcmp0' :
            shiftedRatCodeLE ((target.getD i ((false, 0, 1), (false, 0, 1))).1,
              ((source.getD j ((false, 0, 1), (false, 0, 1))).1, shift)) = true := by
          change shiftedRatCodeLE ((target.getD i ((false, 0, 1), (false, 0, 1))).1,
            ((source.getD j ((false, 0, 1), (false, 0, 1))).1, shift)) = true at hcmp0
          exact hcmp0
        have hcmp1' :
            shiftedRatCodeLE ((target.getD i ((false, 0, 1), (false, 0, 1))).2,
              ((source.getD j ((false, 0, 1), (false, 0, 1))).2, shift)) = true := by
          change shiftedRatCodeLE ((target.getD i ((false, 0, 1), (false, 0, 1))).2,
            ((source.getD j ((false, 0, 1), (false, 0, 1))).2, shift)) = true at hcmp1
          exact hcmp1
        simp only [maskEntry, hb, ite_true, Bool.and_eq_true]
        exact ⟨hcmp0', hcmp1'⟩
      · have hfalse : matrixWireBit w base source.length i j = false :=
          Bool.eq_false_iff.mpr hb
        simp [maskEntry, hfalse]
    exact hentry

private theorem finCast_cancel_left {m n : ℕ} (h : m = n) (i : Fin m) :
    Fin.cast h.symm (Fin.cast h i) = i := by
  apply Fin.ext
  rfl

private theorem finCast_cancel_right {m n : ℕ} (h : m = n) (i : Fin n) :
    Fin.cast h (Fin.cast h.symm i) = i := by
  apply Fin.ext
  rfl

private theorem maskScan_fits_of_counts
    (source target : List PointCode) (w : List Bool) (base shift : ℕ)
    (sourceCount targetCount : ℕ)
    (hsourceCount : sourceCount = source.length)
    (htargetCount : targetCount = target.length)
    (sourceGrade : Fin sourceCount → Fin 2 → ℚ)
    (targetGrade : Fin targetCount → Fin 2 → ℚ)
    (hsourceCode : ∀ j c,
      sourceGrade (Fin.cast hsourceCount.symm j) c =
        pointCodeValue (source.getD j.val ((false, 0, 1), (false, 0, 1))) c)
    (htargetCode : ∀ i c,
      targetGrade (Fin.cast htargetCount.symm i) c =
        pointCodeValue (target.getD i.val ((false, 0, 1), (false, 0, 1))) c)
    (hsourcePositive : ∀ j : Fin source.length,
      0 < (source.getD j.val ((false, 0, 1), (false, 0, 1))).1.2.2 ∧
        0 < (source.getD j.val ((false, 0, 1), (false, 0, 1))).2.2.2)
    (htargetPositive : ∀ i : Fin target.length,
      0 < (target.getD i.val ((false, 0, 1), (false, 0, 1))).1.2.2 ∧
        0 < (target.getD i.val ((false, 0, 1), (false, 0, 1))).2.2.2)
    (matrix : Matrix (Fin targetCount) (Fin sourceCount) F)
    (hread : ∀ i j, matrix i j = bitToF
      (matrixWireBit w base source.length (Fin.cast htargetCount i).val
        (Fin.cast hsourceCount j).val)) :
    maskScan source target w base shift = true ↔
      fits (shift : NNReal) (fun j c => (sourceGrade j c : ℝ))
        (fun i c => (targetGrade i c : ℝ)) matrix := by
  let codeMatrix : Matrix (Fin target.length) (Fin source.length) F :=
    Matrix.of fun i j => matrix (Fin.cast htargetCount.symm i) (Fin.cast hsourceCount.symm j)
  have hreadCode : ∀ i j, codeMatrix i j =
      bitToF (matrixWireBit w base source.length i.val j.val) := by
    intro i j
    simpa [codeMatrix] using
      hread (Fin.cast htargetCount.symm i) (Fin.cast hsourceCount.symm j)
  have hcode := maskScan_eq_fits source target w base shift codeMatrix
    (fun j c => sourceGrade (Fin.cast hsourceCount.symm j) c)
    (fun i c => targetGrade (Fin.cast htargetCount.symm i) c)
    (by intro j c; exact hsourceCode j c)
    (by intro i c; exact htargetCode i c)
    hsourcePositive htargetPositive hreadCode
  constructor
  · intro h i j hne
    let ii : Fin target.length := Fin.cast htargetCount i
    let jj : Fin source.length := Fin.cast hsourceCount j
    have hneCode : codeMatrix ii jj ≠ 0 := by
      intro hz
      apply hne
      simpa [codeMatrix, ii, jj, finCast_cancel_left] using hz
    have hfit := hcode.mp h ii jj hneCode
    simpa [codeMatrix, ii, jj, finCast_cancel_left] using hfit
  · intro h
    have hcodeFits :
        fits (shift : NNReal)
          (fun j c => (sourceGrade (Fin.cast hsourceCount.symm j) c : ℝ))
          (fun i c => (targetGrade (Fin.cast htargetCount.symm i) c : ℝ)) codeMatrix := by
      intro i j hne
      let ii : Fin targetCount := Fin.cast htargetCount.symm i
      let jj : Fin sourceCount := Fin.cast hsourceCount.symm j
      have hneRaw : matrix ii jj ≠ 0 := by
        intro hz
        apply hne
        simpa [codeMatrix, ii, jj] using hz
      have hfit := h ii jj hneRaw
      simpa [codeMatrix, ii, jj] using hfit
    exact hcode.mpr hcodeFits

private theorem parseGeneratorGrade_code {p : PresCode} {X : RawPresentation}
    (hp : parsePresentation p = some X) (hcount : X.generatorCount = p.1.length)
    (j : Fin p.1.length) (c : Fin 2) :
    X.generatorGrade (Fin.cast hcount.symm j) c =
      pointCodeValue (p.1.getD j.val ((false, 0, 1), (false, 0, 1))) c := by
  simpa using parsePresentation_generatorGrade_eq hp (Fin.cast hcount.symm j) c

private theorem parseRelationGrade_code {p : PresCode} {X : RawPresentation}
    (hp : parsePresentation p = some X) (hcount : X.relationCount = p.2.1.length)
    (i : Fin p.2.1.length) (c : Fin 2) :
    X.relationGrade (Fin.cast hcount.symm i) c =
      pointCodeValue (p.2.1.getD i.val ((false, 0, 1), (false, 0, 1))) c := by
  simpa using parsePresentation_relationGrade_eq hp (Fin.cast hcount.symm i) c

private theorem parseGeneratorDenominators_pos {p : PresCode} {X : RawPresentation}
    (hp : parsePresentation p = some X) (j : Fin p.1.length) :
    0 < (p.1.getD j.val ((false, 0, 1), (false, 0, 1))).1.2.2 ∧
      0 < (p.1.getD j.val ((false, 0, 1), (false, 0, 1))).2.2.2 := by
  have hparsed := (parsePresentation_isSome_iff p).mp (by simp [hp])
  have hmem : p.1.get j ∈ p.1 := List.get_mem p.1 j
  have hget : p.1.getD j.val ((false, 0, 1), (false, 0, 1)) = p.1.get j := by
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  rw [hget]
  exact hparsed.2.2.1 _ hmem

private theorem parseRelationDenominators_pos {p : PresCode} {X : RawPresentation}
    (hp : parsePresentation p = some X) (i : Fin p.2.1.length) :
    0 < (p.2.1.getD i.val ((false, 0, 1), (false, 0, 1))).1.2.2 ∧
      0 < (p.2.1.getD i.val ((false, 0, 1), (false, 0, 1))).2.2.2 := by
  have hparsed := (parsePresentation_isSome_iff p).mp (by simp [hp])
  have hmem : p.2.1.get i ∈ p.2.1 := List.get_mem p.2.1 i
  have hget : p.2.1.getD i.val ((false, 0, 1), (false, 0, 1)) = p.2.1.get i := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    rfl
  rw [hget]
  exact hparsed.2.2.2 _ hmem

private theorem decode_wire_matrix_reads (z : PairCode) (J : ValidatedInput)
    (w : List Bool) (hbits : w.length = bits J.left J.right)
    (hcounts : J.left.raw.generatorCount = z.1.1.length ∧
      J.right.raw.generatorCount = z.2.1.length ∧
      J.left.raw.relationCount = z.1.2.1.length ∧
      J.right.raw.relationCount = z.2.2.1.length) :
    (∀ i j, (decode J.left J.right w hbits).A i j =
      bitToF (matrixWireBit w 0 z.1.1.length
        (Fin.cast hcounts.2.1 i).val (Fin.cast hcounts.1 j).val)) ∧
    (∀ i j, (decode J.left J.right w hbits).B i j =
      bitToF (matrixWireBit w (wireBaseB z) z.2.1.length
        (Fin.cast hcounts.1 i).val (Fin.cast hcounts.2.1 j).val)) ∧
    (∀ i j, (decode J.left J.right w hbits).U i j =
      bitToF (matrixWireBit w (wireBaseU z) z.1.2.1.length
        (Fin.cast hcounts.2.2.2 i).val (Fin.cast hcounts.2.2.1 j).val)) ∧
    (∀ i j, (decode J.left J.right w hbits).V i j =
      bitToF (matrixWireBit w (wireBaseV z) z.2.2.1.length
        (Fin.cast hcounts.2.2.1 i).val (Fin.cast hcounts.2.2.2 j).val)) ∧
    (∀ i j, (decode J.left J.right w hbits).H i j =
      bitToF (matrixWireBit w (wireBaseH z) z.1.1.length
        (Fin.cast hcounts.2.2.1 i).val (Fin.cast hcounts.1 j).val)) ∧
    (∀ i j, (decode J.left J.right w hbits).K i j =
      bitToF (matrixWireBit w (wireBaseK z) z.2.1.length
        (Fin.cast hcounts.2.2.2 i).val (Fin.cast hcounts.2.1 j).val)) := by
  have hreads := decode_rowMajor_reads J.left J.right w hbits
  rcases hreads with ⟨hA, hB, hU, hV, hH, hK⟩
  constructor
  · intro i j
    simpa [matrixWireBit, wireBit, bitToF, hcounts.1] using hA i j
  constructor
  · intro i j
    simpa [matrixWireBit, wireBit, bitToF, wireBaseB, hcounts.1, hcounts.2.1] using hB i j
  constructor
  · intro i j
    simpa [matrixWireBit, wireBit, bitToF, wireBaseB, wireBaseU, Nat.add_assoc,
      hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2] using hU i j
  constructor
  · intro i j
    simpa [matrixWireBit, wireBit, bitToF, wireBaseB, wireBaseU, wireBaseV, Nat.add_assoc,
      hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2] using hV i j
  constructor
  · intro i j
    simpa [matrixWireBit, wireBit, bitToF, wireBaseB, wireBaseU, wireBaseV, wireBaseH,
      Nat.add_assoc,
      hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2] using hH i j
  · intro i j
    simpa [matrixWireBit, wireBit, bitToF, wireBaseB, wireBaseU, wireBaseV, wireBaseH,
      wireBaseK, Nat.add_assoc, hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2] using hK i j

private theorem parsePair_parts (z : PairCode) (I : RawInput) (hp : parse z = some I) :
    parsePresentation z.1 = some I.left ∧ parsePresentation z.2 = some I.right := by
  cases hpL : parsePresentation z.1 with
  | none => simp [parse, hpL] at hp
  | some left =>
    cases hpR : parsePresentation z.2 with
    | none => simp [parse, hpL, hpR] at hp
    | some right =>
      have hpair : RawInput.mk left right = I := by
        simpa [parse, hpL, hpR] using hp
      cases hpair
      exact ⟨by simpa using hpL, by simpa using hpR⟩

private theorem validateInput_raw_eq (I : RawInput) (J : ValidatedInput)
    (h : validateInput I = .ok J) : J.left.raw = I.left ∧ J.right.raw = I.right := by
  unfold validateInput at h
  cases hleftEq : validate I.left with
  | error e =>
    rw [hleftEq] at h
    change Except.error e = Except.ok J at h
    contradiction
  | ok left =>
    cases hrightEq : validate I.right with
    | error e =>
      rw [hleftEq, hrightEq] at h
      change Except.error e = Except.ok J at h
      contradiction
    | ok right =>
      rw [hleftEq, hrightEq] at h
      have hpair : ValidatedInput.mk left right = J := by
        change Except.ok (ValidatedInput.mk left right) = Except.ok J at h
        injection h with hpair
      cases hpair
      have hleftRaw : left.raw = I.left := by
        unfold validate at hleftEq
        split at hleftEq
        · injection hleftEq with he
          cases he
          rfl
        · contradiction
      have hrightRaw : right.raw = I.right := by
        unfold validate at hrightEq
        split at hrightEq
        · injection hrightEq with he
          cases he
          rfl
        · contradiction
      exact ⟨hleftRaw, hrightRaw⟩

private theorem parsedWireCounts (z : PairCode) (I : RawInput) (J : ValidatedInput)
    (hp : parse z = some I) (hv : validateInput I = .ok J) :
    J.left.raw.generatorCount = z.1.1.length ∧
      J.right.raw.generatorCount = z.2.1.length ∧
      J.left.raw.relationCount = z.1.2.1.length ∧
      J.right.raw.relationCount = z.2.2.1.length := by
  have hc := parse_counts hp
  have hr := validateInput_raw_eq I J hv
  exact ⟨by simpa [hr.1] using hc.1,
    by simpa [hr.2] using hc.2.2.1,
    by simpa [hr.1] using hc.2.1,
    by simpa [hr.2] using hc.2.2.2⟩

private theorem maskScans_eq_fits (z : PairCode) (I : RawInput) (J : ValidatedInput)
    (w : List Bool) (hp : parse z = some I) (hv : validateInput I = .ok J)
    (hbits : w.length = bits J.left J.right) :
    maskScans z w = true ↔
      fits 1 (gen J.left) (gen J.right) (decode J.left J.right w hbits).A ∧
      fits 1 (gen J.right) (gen J.left) (decode J.left J.right w hbits).B ∧
      fits 1 (rel J.left) (rel J.right) (decode J.left J.right w hbits).U ∧
      fits 1 (rel J.right) (rel J.left) (decode J.left J.right w hbits).V ∧
      fits (1 + 1) (gen J.left) (rel J.left) (decode J.left J.right w hbits).H ∧
      fits (1 + 1) (gen J.right) (rel J.right) (decode J.left J.right w hbits).K := by
  have hparts := parsePair_parts z I hp
  have hraw := validateInput_raw_eq I J hv
  have hcounts := parsedWireCounts z I J hp hv
  have hpLeft : parsePresentation z.1 = some J.left.raw := by
    rw [hraw.1]
    exact hparts.1
  have hpRight : parsePresentation z.2 = some J.right.raw := by
    rw [hraw.2]
    exact hparts.2
  have hreads := decode_wire_matrix_reads z J w hbits hcounts
  have hA : maskScan z.1.1 z.2.1 w 0 1 = true ↔
      fits 1 (gen J.left) (gen J.right) (decode J.left J.right w hbits).A := by
    simpa [gen, ValidatedPresentation.toMatrixPresentation] using
      (maskScan_fits_of_counts z.1.1 z.2.1 w 0 1
        J.left.raw.generatorCount J.right.raw.generatorCount hcounts.1 hcounts.2.1
        J.left.raw.generatorGrade J.right.raw.generatorGrade
        (fun j c => parseGeneratorGrade_code hpLeft hcounts.1 j c)
        (fun i c => parseGeneratorGrade_code hpRight hcounts.2.1 i c)
        (parseGeneratorDenominators_pos hpLeft)
        (parseGeneratorDenominators_pos hpRight)
        (decode J.left J.right w hbits).A hreads.1)
  have hB : maskScan z.2.1 z.1.1 w (wireBaseB z) 1 = true ↔
      fits 1 (gen J.right) (gen J.left) (decode J.left J.right w hbits).B := by
    simpa [gen, ValidatedPresentation.toMatrixPresentation] using
      (maskScan_fits_of_counts z.2.1 z.1.1 w (wireBaseB z) 1
        J.right.raw.generatorCount J.left.raw.generatorCount hcounts.2.1 hcounts.1
        J.right.raw.generatorGrade J.left.raw.generatorGrade
        (fun j c => parseGeneratorGrade_code hpRight hcounts.2.1 j c)
        (fun i c => parseGeneratorGrade_code hpLeft hcounts.1 i c)
        (parseGeneratorDenominators_pos hpRight)
        (parseGeneratorDenominators_pos hpLeft)
        (decode J.left J.right w hbits).B hreads.2.1)
  have hU : maskScan z.1.2.1 z.2.2.1 w (wireBaseU z) 1 = true ↔
      fits 1 (rel J.left) (rel J.right) (decode J.left J.right w hbits).U := by
    simpa [rel, ValidatedPresentation.toMatrixPresentation] using
      (maskScan_fits_of_counts z.1.2.1 z.2.2.1 w (wireBaseU z) 1
        J.left.raw.relationCount J.right.raw.relationCount hcounts.2.2.1 hcounts.2.2.2
        J.left.raw.relationGrade J.right.raw.relationGrade
        (fun j c => parseRelationGrade_code hpLeft hcounts.2.2.1 j c)
        (fun i c => parseRelationGrade_code hpRight hcounts.2.2.2 i c)
        (parseRelationDenominators_pos hpLeft)
        (parseRelationDenominators_pos hpRight)
        (decode J.left J.right w hbits).U hreads.2.2.1)
  have hV : maskScan z.2.2.1 z.1.2.1 w (wireBaseV z) 1 = true ↔
      fits 1 (rel J.right) (rel J.left) (decode J.left J.right w hbits).V := by
    simpa [rel, ValidatedPresentation.toMatrixPresentation] using
      (maskScan_fits_of_counts z.2.2.1 z.1.2.1 w (wireBaseV z) 1
        J.right.raw.relationCount J.left.raw.relationCount hcounts.2.2.2 hcounts.2.2.1
        J.right.raw.relationGrade J.left.raw.relationGrade
        (fun j c => parseRelationGrade_code hpRight hcounts.2.2.2 j c)
        (fun i c => parseRelationGrade_code hpLeft hcounts.2.2.1 i c)
        (parseRelationDenominators_pos hpRight)
        (parseRelationDenominators_pos hpLeft)
        (decode J.left J.right w hbits).V hreads.2.2.2.1)
  have hH : maskScan z.1.1 z.1.2.1 w (wireBaseH z) 2 = true ↔
      fits (1 + 1) (gen J.left) (rel J.left) (decode J.left J.right w hbits).H := by
    have hshift : (2 : NNReal) = 1 + 1 := by norm_num
    simpa [hshift, gen, rel, ValidatedPresentation.toMatrixPresentation] using
      (maskScan_fits_of_counts z.1.1 z.1.2.1 w (wireBaseH z) 2
        J.left.raw.generatorCount J.left.raw.relationCount hcounts.1 hcounts.2.2.1
        J.left.raw.generatorGrade J.left.raw.relationGrade
        (fun j c => parseGeneratorGrade_code hpLeft hcounts.1 j c)
        (fun i c => parseRelationGrade_code hpLeft hcounts.2.2.1 i c)
        (parseGeneratorDenominators_pos hpLeft)
        (parseRelationDenominators_pos hpLeft)
        (decode J.left J.right w hbits).H hreads.2.2.2.2.1)
  have hK : maskScan z.2.1 z.2.2.1 w (wireBaseK z) 2 = true ↔
      fits (1 + 1) (gen J.right) (rel J.right) (decode J.left J.right w hbits).K := by
    have hshift : (2 : NNReal) = 1 + 1 := by norm_num
    simpa [hshift, gen, rel, ValidatedPresentation.toMatrixPresentation] using
      (maskScan_fits_of_counts z.2.1 z.2.2.1 w (wireBaseK z) 2
        J.right.raw.generatorCount J.right.raw.relationCount hcounts.2.1 hcounts.2.2.2
        J.right.raw.generatorGrade J.right.raw.relationGrade
        (fun j c => parseGeneratorGrade_code hpRight hcounts.2.1 j c)
        (fun i c => parseRelationGrade_code hpRight hcounts.2.2.2 i c)
        (parseGeneratorDenominators_pos hpRight)
        (parseRelationDenominators_pos hpRight)
        (decode J.left J.right w hbits).K hreads.2.2.2.2.2)
  simp only [maskScans, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha, hb⟩, hu⟩, hv⟩, hh⟩, hk⟩
    exact ⟨hA.mp ha, hB.mp hb, hU.mp hu, hV.mp hv, hH.mp hh, hK.mp hk⟩
  · rintro ⟨ha, hb, hu, hv, hh, hk⟩
    exact ⟨⟨⟨⟨⟨hA.mpr ha, hB.mpr hb⟩, hU.mpr hu⟩, hV.mpr hv⟩,
      hH.mpr hh⟩, hK.mpr hk⟩

private theorem bitToF_and_decide_eq (flag : Bool) (i j : ℕ) :
    bitToF (flag && decide (i = j)) = if flag then (if i = j then 1 else 0) else 0 := by
  cases flag <;> simp [bitToF]

private def boolMatrix (rows columns : ℕ) (f : ℕ → ℕ → Bool) :
    Matrix (Fin rows) (Fin columns) F := Matrix.of fun i j => bitToF (f i.val j.val)

private def productEquationCell (leftInner rightInner : ℕ)
    (leftFirst leftSecond rightFirst rightSecond : ℕ → ℕ → Bool)
    (addIdentity : Bool) (row column : ℕ) : Bool :=
  let lhs := listDotRange leftInner (leftFirst row) (fun k => leftSecond k column)
  let rhs := listDotRange rightInner (rightFirst row) (fun k => rightSecond k column)
  decide (Bool.xor lhs (addIdentity && decide (row = column)) = rhs)

private def productEquationScan (rows columns leftInner rightInner : ℕ)
    (leftFirst leftSecond rightFirst rightSecond : ℕ → ℕ → Bool)
    (addIdentity : Bool) : Bool :=
  (List.range rows).all fun row =>
    (List.range columns).all (productEquationCell leftInner rightInner leftFirst leftSecond
      rightFirst rightSecond addIdentity row)

private theorem productEquationScan_eq_true_iff
    (rows columns leftInner rightInner : ℕ)
    (leftFirst leftSecond rightFirst rightSecond : ℕ → ℕ → Bool) (addIdentity : Bool) :
    productEquationScan rows columns leftInner rightInner leftFirst leftSecond
      rightFirst rightSecond addIdentity = true ↔
    boolMatrix rows leftInner leftFirst * boolMatrix leftInner columns leftSecond +
      boolMatrix rows columns (fun i j => addIdentity && decide (i = j)) =
        boolMatrix rows rightInner rightFirst * boolMatrix rightInner columns rightSecond := by
  simp only [productEquationScan, productEquationCell, List.all_eq_true,
    decide_eq_true_eq, List.mem_range]
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    have hcell := h i i.isLt j j.isLt
    have hsum := congrArg bitToF hcell
    rw [← Bool.add_eq_xor] at hsum
    simpa [boolMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
      bitToF_add, bitToF_listDotRange] using hsum
  · intro h row hrow column hcolumn
    have hcell := congrArg (fun M : Matrix (Fin rows) (Fin columns) F =>
      M ⟨row, hrow⟩ ⟨column, hcolumn⟩) h
    apply bitToF_injective
    rw [← Bool.add_eq_xor]
    simpa [boolMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
      bitToF_add, bitToF_listDotRange] using hcell

@[fun_prop] private theorem productEquationScan_poly {α : Type} {encIn : α ↪ List Bool}
    {rows columns leftInner rightInner : α → ℕ}
    {leftFirst leftSecond rightFirst rightSecond : α → ℕ → ℕ → Bool}
    {addIdentity : α → Bool}
    (hrows : ComputableInPolyTime rows encIn encUnary)
    (hcolumns : ComputableInPolyTime columns encIn encUnary)
    (hleftInner : ComputableInPolyTime leftInner encIn encUnary)
    (hrightInner : ComputableInPolyTime rightInner encIn encUnary)
    (hleftFirst : ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) => leftFirst p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encUnary encUnary)) encBool)
    (hleftSecond : ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) => leftSecond p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encUnary encUnary)) encBool)
    (hrightFirst : ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) => rightFirst p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encUnary encUnary)) encBool)
    (hrightSecond : ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) => rightSecond p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encUnary encUnary)) encBool)
    (hidentity : ComputableInPolyTime addIdentity encIn encBool) :
    ComputableInPolyTime
      (fun x => productEquationScan (rows x) (columns x) (leftInner x) (rightInner x)
        (leftFirst x) (leftSecond x) (rightFirst x) (rightSecond x) (addIdentity x))
      encIn encBool := by
  polytime [productEquationScan, productEquationCell, listDotRange]

private def matrixEqAD (z : PairCode) (w : List Bool) : Bool :=
  let m := z.1.1.length
  let n := z.2.1.length
  let p := z.1.2.1.length
  let q := z.2.2.1.length
  productEquationScan n p m q
    (fun i k => matrixWireBit w 0 m i k)
    (fun k j => coefficientBit z.1 j k)
    (fun i l => coefficientBit z.2 l i)
    (fun l j => matrixWireBit w (wireBaseU z) p l j) false

private def matrixEqBD (z : PairCode) (w : List Bool) : Bool :=
  let m := z.1.1.length
  let n := z.2.1.length
  let p := z.1.2.1.length
  let q := z.2.2.1.length
  productEquationScan m q n p
    (fun i k => matrixWireBit w (wireBaseB z) n i k)
    (fun k j => coefficientBit z.2 j k)
    (fun i l => coefficientBit z.1 l i)
    (fun l j => matrixWireBit w (wireBaseV z) q l j) false

private def matrixEqBA (z : PairCode) (w : List Bool) : Bool :=
  let m := z.1.1.length
  let n := z.2.1.length
  let p := z.1.2.1.length
  productEquationScan m m n p
    (fun i k => matrixWireBit w (wireBaseB z) n i k)
    (fun k j => matrixWireBit w 0 m k j)
    (fun i l => coefficientBit z.1 l i)
    (fun l j => matrixWireBit w (wireBaseH z) m l j) true

private def matrixEqAB (z : PairCode) (w : List Bool) : Bool :=
  let m := z.1.1.length
  let n := z.2.1.length
  let q := z.2.2.1.length
  productEquationScan n n m q
    (fun i k => matrixWireBit w 0 m i k)
    (fun k j => matrixWireBit w (wireBaseB z) n k j)
    (fun i l => coefficientBit z.2 l i)
    (fun l j => matrixWireBit w (wireBaseK z) n l j) true

private def matrixScans (z : PairCode) (w : List Bool) : Bool :=
  matrixEqAD z w && matrixEqBD z w && matrixEqBA z w && matrixEqAB z w

private theorem matrixEqAD_poly :
    ComputableInPolyTime (fun x : PairCode × List Bool => matrixEqAD x.1 x.2)
      (encProd encPair encBits) encBool := by
  change ComputableInPolyTime
    (fun x => productEquationScan x.1.2.1.length x.1.1.2.1.length
      x.1.1.1.length x.1.2.2.1.length
      (fun i k => matrixWireBit x.2 0 x.1.1.1.length i k)
      (fun k j => coefficientBit x.1.1 j k)
      (fun i l => coefficientBit x.1.2 l i)
      (fun l j => matrixWireBit x.2 (wireBaseU x.1) x.1.1.2.1.length l j) false)
    (encProd encPair encBits) encBool
  refine productEquationScan_poly
    (hrows := by polytime)
    (hcolumns := by polytime)
    (hleftInner := by polytime)
    (hrightInner := by polytime)
    (hleftFirst := by polytime [matrixWireBit, wireBit])
    (hleftSecond := by polytime [coefficientBit])
    (hrightFirst := by polytime [coefficientBit])
    (hrightSecond := by polytime [matrixWireBit, wireBit, wireBaseU, wireBaseB])
    (hidentity := ComputableInPolyTime.const false)

private theorem matrixEqBD_poly :
    ComputableInPolyTime (fun x : PairCode × List Bool => matrixEqBD x.1 x.2)
      (encProd encPair encBits) encBool := by
  change ComputableInPolyTime
    (fun x => productEquationScan x.1.1.1.length x.1.2.2.1.length
      x.1.2.1.length x.1.1.2.1.length
      (fun i k => matrixWireBit x.2 (wireBaseB x.1) x.1.2.1.length i k)
      (fun k j => coefficientBit x.1.2 j k)
      (fun i l => coefficientBit x.1.1 l i)
      (fun l j => matrixWireBit x.2 (wireBaseV x.1) x.1.2.2.1.length l j) false)
    (encProd encPair encBits) encBool
  refine productEquationScan_poly
    (hrows := by polytime)
    (hcolumns := by polytime)
    (hleftInner := by polytime)
    (hrightInner := by polytime)
    (hleftFirst := by polytime [matrixWireBit, wireBit, wireBaseB])
    (hleftSecond := by polytime [coefficientBit])
    (hrightFirst := by polytime [coefficientBit])
    (hrightSecond := by polytime
      [matrixWireBit, wireBit, wireBaseV, wireBaseU, wireBaseB])
    (hidentity := ComputableInPolyTime.const false)

private theorem matrixEqBA_poly :
    ComputableInPolyTime (fun x : PairCode × List Bool => matrixEqBA x.1 x.2)
      (encProd encPair encBits) encBool := by
  dsimp [matrixEqBA]
  refine productEquationScan_poly
    (hrows := by polytime)
    (hcolumns := by polytime)
    (hleftInner := by polytime)
    (hrightInner := by polytime)
    (hleftFirst := by polytime [matrixWireBit, wireBit, wireBaseB])
    (hleftSecond := by polytime [matrixWireBit, wireBit])
    (hrightFirst := by polytime [coefficientBit])
    (hrightSecond := by polytime
      [matrixWireBit, wireBit, wireBaseH, wireBaseV, wireBaseU, wireBaseB])
    (hidentity := ComputableInPolyTime.const true)

private theorem matrixEqAB_poly :
    ComputableInPolyTime (fun x : PairCode × List Bool => matrixEqAB x.1 x.2)
      (encProd encPair encBits) encBool := by
  dsimp [matrixEqAB]
  refine productEquationScan_poly
    (hrows := by polytime)
    (hcolumns := by polytime)
    (hleftInner := by polytime)
    (hrightInner := by polytime)
    (hleftFirst := by polytime [matrixWireBit, wireBit])
    (hleftSecond := by polytime [matrixWireBit, wireBit, wireBaseB])
    (hrightFirst := by polytime [coefficientBit])
    (hrightSecond := by polytime
      [matrixWireBit, wireBit, wireBaseK, wireBaseH, wireBaseV, wireBaseU, wireBaseB])
    (hidentity := ComputableInPolyTime.const true)

private theorem matrixScans_poly :
    ComputableInPolyTime (fun x : PairCode × List Bool => matrixScans x.1 x.2)
      (encProd encPair encBits) encBool := by
  change ComputableInPolyTime
    (fun x => matrixEqAD x.1 x.2 && matrixEqBD x.1 x.2 &&
      matrixEqBA x.1 x.2 && matrixEqAB x.1 x.2)
    (encProd encPair encBits) encBool
  have hfirst := ComputableInPolyTime.bool_and.comp (matrixEqAD_poly.prod matrixEqBD_poly)
  have hsecond := ComputableInPolyTime.bool_and.comp (hfirst.prod matrixEqBA_poly)
  exact ComputableInPolyTime.bool_and.comp (hsecond.prod matrixEqAB_poly)

private theorem matrixScans_eq_equations (z : PairCode) (I : RawInput)
    (J : ValidatedInput) (w : List Bool) (hp : parse z = some I)
    (hv : validateInput I = .ok J) (hbits : w.length = bits J.left J.right) :
    matrixScans z w = true ↔
      (decode J.left J.right w hbits).A * D J.left =
        D J.right * (decode J.left J.right w hbits).U ∧
      (decode J.left J.right w hbits).B * D J.right =
        D J.left * (decode J.left J.right w hbits).V ∧
      (decode J.left J.right w hbits).B * (decode J.left J.right w hbits).A + 1 =
        D J.left * (decode J.left J.right w hbits).H ∧
      (decode J.left J.right w hbits).A * (decode J.left J.right w hbits).B + 1 =
        D J.right * (decode J.left J.right w hbits).K := by
  have hparts := parsePair_parts z I hp
  have hraw := validateInput_raw_eq I J hv
  have hcounts := parsedWireCounts z I J hp hv
  have hpLeft : parsePresentation z.1 = some J.left.raw := by
    rw [hraw.1]
    exact hparts.1
  have hpRight : parsePresentation z.2 = some J.right.raw := by
    rw [hraw.2]
    exact hparts.2
  have hreads := decode_wire_matrix_reads z J w hbits hcounts
  have hAeq : boolMatrix J.right.raw.generatorCount J.left.raw.generatorCount
      (fun i j => matrixWireBit w 0 z.1.1.length i j) =
        (decode J.left J.right w hbits).A := by
    ext i j
    simpa [boolMatrix, Matrix.of_apply, Fin.cast] using (hreads.1 i j).symm
  have hBeq : boolMatrix J.left.raw.generatorCount J.right.raw.generatorCount
      (fun i j => matrixWireBit w (wireBaseB z) z.2.1.length i j) =
        (decode J.left J.right w hbits).B := by
    ext i j
    simpa [boolMatrix, Matrix.of_apply, Fin.cast] using (hreads.2.1 i j).symm
  have hUeq : boolMatrix J.right.raw.relationCount J.left.raw.relationCount
      (fun i j => matrixWireBit w (wireBaseU z) z.1.2.1.length i j) =
        (decode J.left J.right w hbits).U := by
    ext i j
    simpa [boolMatrix, Matrix.of_apply, Fin.cast] using (hreads.2.2.1 i j).symm
  have hVeq : boolMatrix J.left.raw.relationCount J.right.raw.relationCount
      (fun i j => matrixWireBit w (wireBaseV z) z.2.2.1.length i j) =
        (decode J.left J.right w hbits).V := by
    ext i j
    simpa [boolMatrix, Matrix.of_apply, Fin.cast] using (hreads.2.2.2.1 i j).symm
  have hHeq : boolMatrix J.left.raw.relationCount J.left.raw.generatorCount
      (fun i j => matrixWireBit w (wireBaseH z) z.1.1.length i j) =
        (decode J.left J.right w hbits).H := by
    ext i j
    simpa [boolMatrix, Matrix.of_apply, Fin.cast] using (hreads.2.2.2.2.1 i j).symm
  have hKeq : boolMatrix J.right.raw.relationCount J.right.raw.generatorCount
      (fun i j => matrixWireBit w (wireBaseK z) z.2.1.length i j) =
        (decode J.left J.right w hbits).K := by
    ext i j
    simpa [boolMatrix, Matrix.of_apply, Fin.cast] using (hreads.2.2.2.2.2 i j).symm
  have hAeqRaw : boolMatrix J.right.raw.generatorCount J.left.raw.generatorCount
      (fun i j => matrixWireBit w 0 J.left.raw.generatorCount i j) =
        (decode J.left J.right w hbits).A := by
    simpa [← hcounts.1] using hAeq
  have hBeqRaw : boolMatrix J.left.raw.generatorCount J.right.raw.generatorCount
      (fun i j => matrixWireBit w (wireBaseB z) J.right.raw.generatorCount i j) =
        (decode J.left J.right w hbits).B := by
    simpa [← hcounts.2.1] using hBeq
  have hUeqRaw : boolMatrix J.right.raw.relationCount J.left.raw.relationCount
      (fun i j => matrixWireBit w (wireBaseU z) J.left.raw.relationCount i j) =
        (decode J.left J.right w hbits).U := by
    simpa [← hcounts.2.2.1] using hUeq
  have hVeqRaw : boolMatrix J.left.raw.relationCount J.right.raw.relationCount
      (fun i j => matrixWireBit w (wireBaseV z) J.right.raw.relationCount i j) =
        (decode J.left J.right w hbits).V := by
    simpa [← hcounts.2.2.2] using hVeq
  have hHeqRaw : boolMatrix J.left.raw.relationCount J.left.raw.generatorCount
      (fun i j => matrixWireBit w (wireBaseH z) J.left.raw.generatorCount i j) =
        (decode J.left J.right w hbits).H := by
    simpa [← hcounts.1] using hHeq
  have hKeqRaw : boolMatrix J.right.raw.relationCount J.right.raw.generatorCount
      (fun i j => matrixWireBit w (wireBaseK z) J.right.raw.generatorCount i j) =
        (decode J.left J.right w hbits).K := by
    simpa [← hcounts.2.1] using hKeq
  have hDLeft : boolMatrix J.left.raw.generatorCount J.left.raw.relationCount
      (fun i j => coefficientBit z.1 j i) = D J.left := by
    ext i j
    have hcoeff := parsePresentation_coefficient_eq hpLeft j i
    simp only [boolMatrix, Matrix.of_apply, D, Matrix.transpose_apply]
    rw [hcoeff]
    exact bitToF_eq_boolEq (coefficientBit z.1 j.val i.val)
  have hDRight : boolMatrix J.right.raw.generatorCount J.right.raw.relationCount
      (fun i j => coefficientBit z.2 j i) = D J.right := by
    ext i j
    have hcoeff := parsePresentation_coefficient_eq hpRight j i
    simp only [boolMatrix, Matrix.of_apply, D, Matrix.transpose_apply]
    rw [hcoeff]
    exact bitToF_eq_boolEq (coefficientBit z.2 j.val i.val)
  have hzero (rows columns : ℕ) :
      boolMatrix rows columns (fun _ _ => false) = (0 : Matrix (Fin rows) (Fin columns) F) := by
    ext i j
    simp [boolMatrix, Matrix.of_apply, bitToF]
  have hone (n : ℕ) :
      boolMatrix n n (fun i j => decide (i = j)) =
        (1 : Matrix (Fin n) (Fin n) F) := by
    ext i j
    simp [boolMatrix, Matrix.of_apply, bitToF, Matrix.one_apply, Fin.ext_iff]
  have hADscan := productEquationScan_eq_true_iff J.right.raw.generatorCount
    J.left.raw.relationCount J.left.raw.generatorCount J.right.raw.relationCount
    (fun i k => matrixWireBit w 0 z.1.1.length i k)
    (fun k j => coefficientBit z.1 j k)
    (fun i l => coefficientBit z.2 l i)
    (fun l j => matrixWireBit w (wireBaseU z) z.1.2.1.length l j) false
  have hAD : matrixEqAD z w = true ↔
      (decode J.left J.right w hbits).A * D J.left =
        D J.right * (decode J.left J.right w hbits).U := by
    simpa [matrixEqAD, ← hcounts.1, ← hcounts.2.1, ← hcounts.2.2.1, ← hcounts.2.2.2,
      hAeqRaw, hDLeft, hDRight, hUeqRaw, hzero] using hADscan
  have hBDscan := productEquationScan_eq_true_iff J.left.raw.generatorCount
    J.right.raw.relationCount J.right.raw.generatorCount J.left.raw.relationCount
    (fun i k => matrixWireBit w (wireBaseB z) z.2.1.length i k)
    (fun k j => coefficientBit z.2 j k)
    (fun i l => coefficientBit z.1 l i)
    (fun l j => matrixWireBit w (wireBaseV z) z.2.2.1.length l j) false
  have hBD : matrixEqBD z w = true ↔
      (decode J.left J.right w hbits).B * D J.right =
        D J.left * (decode J.left J.right w hbits).V := by
    simpa [matrixEqBD, ← hcounts.1, ← hcounts.2.1, ← hcounts.2.2.1, ← hcounts.2.2.2,
      hBeqRaw, hDLeft, hDRight, hVeqRaw, hzero] using hBDscan
  have hBAscan := productEquationScan_eq_true_iff J.left.raw.generatorCount
    J.left.raw.generatorCount J.right.raw.generatorCount J.left.raw.relationCount
    (fun i k => matrixWireBit w (wireBaseB z) z.2.1.length i k)
    (fun k j => matrixWireBit w 0 z.1.1.length k j)
    (fun i l => coefficientBit z.1 l i)
    (fun l j => matrixWireBit w (wireBaseH z) z.1.1.length l j) true
  have hBA : matrixEqBA z w = true ↔
      (decode J.left J.right w hbits).B * (decode J.left J.right w hbits).A + 1 =
        D J.left * (decode J.left J.right w hbits).H := by
    simpa [matrixEqBA, ← hcounts.1, ← hcounts.2.1, ← hcounts.2.2.1, ← hcounts.2.2.2,
      hBeqRaw, hAeqRaw, hDLeft, hHeqRaw, hone] using hBAscan
  have hABscan := productEquationScan_eq_true_iff J.right.raw.generatorCount
    J.right.raw.generatorCount J.left.raw.generatorCount J.right.raw.relationCount
    (fun i k => matrixWireBit w 0 z.1.1.length i k)
    (fun k j => matrixWireBit w (wireBaseB z) z.2.1.length k j)
    (fun i l => coefficientBit z.2 l i)
    (fun l j => matrixWireBit w (wireBaseK z) z.2.1.length l j) true
  have hAB : matrixEqAB z w = true ↔
      (decode J.left J.right w hbits).A * (decode J.left J.right w hbits).B + 1 =
        D J.right * (decode J.left J.right w hbits).K := by
    simpa [matrixEqAB, ← hcounts.1, ← hcounts.2.1, ← hcounts.2.2.1, ← hcounts.2.2.2,
      hAeqRaw, hBeqRaw, hDRight, hKeqRaw, hone] using hABscan
  simp only [matrixScans, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨hAD.mp h1, hBD.mp h2, hBA.mp h3, hAB.mp h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨hAD.mpr h1, hBD.mpr h2⟩, hBA.mpr h3⟩, hAB.mpr h4⟩

/-- Check the six support masks and four matrix equations on an exact raw certificate prefix. -/
def wireCertificateCheck (x : PairCode × List Bool) : Bool :=
  if gradedSupportOK x.1 && decide (x.2.length = wireBits x.1) then
    maskScans x.1 x.2 && matrixScans x.1 x.2
  else false

/-- The exact-length checker accepts precisely the decoded certificates valid at unit shift. -/
theorem wireCertificateCheck_iff (z : PairCode) (I : RawInput) (J : ValidatedInput)
    (w : List Bool) (hp : parse z = some I)
    (hv : validateInput I = .ok J) (hw : w.length = wireBits z) :
    wireCertificateCheck (z, w) = true ↔
      ValidAt 1 J.left J.right
        (decode J.left J.right w (by
          rw [← wireBits_eq_bits z I J hp hv]
          exact hw)) := by
  have hbits : w.length = bits J.left J.right := by
    rw [← wireBits_eq_bits z I J hp hv]
    exact hw
  have hguard : gradedSupportOK z = true := by
    simp [gradedSupportOK, hp, hv]
  have hguardExact :
      (gradedSupportOK z && decide (w.length = wireBits z)) = true := by
    rw [Bool.and_eq_true_iff]
    exact ⟨hguard, decide_eq_true_eq.mpr hw⟩
  have hmask := maskScans_eq_fits z I J w hp hv hbits
  have hmatrix := matrixScans_eq_equations z I J w hp hv hbits
  constructor
  · intro hcheck
    have hscan : maskScans z w && matrixScans z w = true := by
      change (if gradedSupportOK z && decide (w.length = wireBits z) then
        maskScans z w && matrixScans z w else false) = true at hcheck
      rw [ite_eq_left hguardExact] at hcheck
      exact hcheck
    have hscans := Bool.and_eq_true_iff.mp hscan
    have hfits := hmask.mp hscans.1
    have hequations := hmatrix.mp hscans.2
    exact ValidAt.intro hfits.1 hfits.2.1 hfits.2.2.1 hfits.2.2.2.1
      hfits.2.2.2.2.1 hfits.2.2.2.2.2 hequations.1 hequations.2.1
      hequations.2.2.1 hequations.2.2.2
  · intro hvalid
    rcases hvalid with ⟨hA, hB, hU, hV, hH, hK, hAD, hBD, hBA, hAB⟩
    have hmaskTrue := hmask.mpr ⟨hA, hB, hU, hV, hH, hK⟩
    have hmatrixTrue := hmatrix.mpr ⟨hAD, hBD, hBA, hAB⟩
    simp [wireCertificateCheck, hguard, hw, hmaskTrue, hmatrixTrue]

private theorem wireBitsOnCertificate_poly :
    ComputableInPolyTime (fun x : PairCode × List Bool => wireBits x.1)
      (encProd encPair encBits) encUnary := by
  have hfirst := (ComputableInPolyTime.fst encUnary (encProd encBits encBits)).comp
    wireLayout_poly
  exact hfirst.of_enc_eq fun x => congrArg encUnary (by rfl)

/-- Checking a row-major certificate with exact length is polynomial time under its raw encoding. -/
theorem wireCertificateCheck_poly :
    ComputableInPolyTime wireCertificateCheck (encProd encPair encBits) encBool := by
  have hsupport : ComputableInPolyTime
      (fun x : PairCode × List Bool => gradedSupportOK x.1)
      (encProd encPair encBits) encBool :=
    gradedSupportOK_poly.comp (ComputableInPolyTime.fst encPair encBits)
  have hlength : ComputableInPolyTime
      (fun x : PairCode × List Bool => x.2.length)
      (encProd encPair encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encPair encBits)
  have hwireBits : ComputableInPolyTime
      (fun x : PairCode × List Bool => wireBits x.1)
      (encProd encPair encBits) encUnary :=
    wireBitsOnCertificate_poly.comp (ComputableInPolyTime.id')
  have hexact := ComputableInPolyTime.unary_decide_eq hlength hwireBits
  have hguard := ComputableInPolyTime.bool_and.comp (hsupport.prod hexact)
  have hscans := ComputableInPolyTime.bool_and.comp (maskScans_poly.prod matrixScans_poly)
  have hcheck := hguard.ite' hscans (ComputableInPolyTime.const false)
  exact hcheck.of_enc_eq fun x => congrArg encBool (by rfl)

end TDA.Persistence.InterleavingComplexity
