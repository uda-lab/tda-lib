import TDA.Simplicial.Localization.Wire
import TDAFrontier.Simplicial.Localization.ExactHardness
import TDAFrontier.Simplicial.Localization.Gap
import CslibFrontier.Computability.Complexity.Problems.XORSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Tactic.PolyTime

set_option autoImplicit false

namespace TDA.Simplicial.Localization

open Cslib.Complexity Turing.MultiTapeTM Cslib.Logic.PL
open scoped BigOperators Matrix
open scoped Cslib.Complexity.XORSAT.Dense

private def replicatedColumn (b : ℕ) (D : XORSAT.Dense.Input) (j : ℕ) : List ℕ :=
  D.rows.zipIdx.flatMap fun p =>
    if p.1.coeffs.getD j false then (List.range b).map fun q => b * p.2 + q else []

private def denseToEquationWire (a : ℕ) (D : XORSAT.Dense.Input) : EquationWire :=
  let b := 8 * a
  if D.rows.isEmpty then (1, [], [true], 0)
  else (b * D.rows.length,
    (List.range D.width).map (replicatedColumn b D),
    D.rows.flatMap fun row => List.replicate b row.rhs,
    D.rows.length)

/-- Repeat each compiled equation position `8 * a` times in a valid equation wire. -/
def parityWire (a : ℕ) (S : XORSAT.System) : EquationWire :=
  denseToEquationWire a (XORSAT.compile S)

private theorem block_div (b i q : ℕ) (hb : 0 < b) (hq : q < b) :
    (b * i + q) / b = i := by
  rw [Nat.add_comm, Nat.add_mul_div_left q i hb, Nat.div_eq_of_lt hq, Nat.zero_add]

private theorem replicatedColumn_mem (b : ℕ) (hb : 0 < b) (D : XORSAT.Dense.Input)
    (j : ℕ) (i : Fin D.rows.length) (q : Fin b) :
    (b * i.val + q.val) ∈ replicatedColumn b D j ↔
      (D.rows.get i).coeffs.getD j false = true := by
  constructor
  · intro hmem
    simp only [replicatedColumn, List.mem_flatMap] at hmem
    obtain ⟨p, hp, hpval⟩ := hmem
    obtain ⟨k, hk, hpair⟩ :=
      (List.exists_mem_zipIdx' (l := D.rows) (p := fun z => z = p)).mp
        ⟨p, hp, rfl⟩
    have hidx : p.2 = k := by simpa using congrArg Prod.snd hpair.symm
    have hrow : p.1 = D.rows[k] := by simpa using congrArg Prod.fst hpair.symm
    by_cases hc : p.1.coeffs.getD j false
    · simp only [hc, if_pos] at hpval
      obtain ⟨q', hq', hvalue⟩ := List.mem_map.mp hpval
      have hq'lt : q' < b := List.mem_range.mp hq'
      have hsame : k = i.val := by
        have hv : b * k + q' = b * i.val + q.val := by simpa [hidx] using hvalue
        have hdiv := congrArg (fun n : ℕ => n / b) hv
        rw [block_div b k q' hb hq'lt, block_div b i.val q.val hb q.isLt] at hdiv
        exact hdiv
      have hcoeff : (D.rows.get i).coeffs.getD j false = true := by
        have hcp' : (D.rows.get (⟨k, hk⟩ : Fin D.rows.length)).coeffs.getD j false = true := by
          have ht := hc
          rw [hrow] at ht
          simpa only [List.get_eq_getElem] using ht
        have hki : (⟨k, hk⟩ : Fin D.rows.length) = i := Fin.ext hsame
        rw [congrArg D.rows.get hki] at hcp'
        exact hcp'
      exact hcoeff
    · have hcp : p.1.coeffs[j]?.getD false ≠ true := by simpa using hc
      simp [hcp] at hpval
  · intro hc
    apply List.mem_flatMap.mpr
    refine ⟨(D.rows.get i, i.val), ?_, ?_⟩
    · obtain ⟨z, hz, hzeq⟩ :=
        (List.exists_mem_zipIdx' (l := D.rows)
          (p := fun z => z = (D.rows.get i, i.val))).mpr
          ⟨i.val, i.isLt, by simp⟩
      simpa [hzeq] using hz
    · have hci : (D.rows.get i).coeffs.getD j false = true := hc
      rw [if_pos hci]
      apply List.mem_map.mpr
      exact ⟨q.val, List.mem_range.mpr q.isLt, by simp⟩

private theorem replicatedColumn_nodup (b : ℕ) (hb : 0 < b)
    (D : XORSAT.Dense.Input) (j : ℕ) :
    (replicatedColumn b D j).Nodup := by
  rw [replicatedColumn, List.nodup_flatMap]
  constructor
  · intro p hp
    by_cases hc : p.1.coeffs.getD j false
    · have hcp : p.1.coeffs[j]?.getD false = true := by simpa using hc
      rw [if_pos hc]
      apply List.Nodup.map
      · intro q q' hEq
        change b * p.2 + q = b * p.2 + q' at hEq
        exact Nat.add_left_cancel hEq
      · exact List.nodup_range
    · have hcp : p.1.coeffs[j]?.getD false ≠ true := by simpa using hc
      simp [hcp]
  · have hindices : List.Pairwise (fun p q : XORSAT.Dense.Row × ℕ => p.2 ≠ q.2)
        D.rows.zipIdx := by
      have h := List.nodup_zipIdx_map_snd D.rows
      change List.Pairwise (fun x y : ℕ => x ≠ y) (D.rows.zipIdx.map Prod.snd) at h
      simpa only [List.pairwise_map] using h
    apply hindices.imp
    intro p q hne z hz₁ hz₂
    by_cases hcp : p.1.coeffs.getD j false
    · by_cases hcq : q.1.coeffs.getD j false
      · simp only [if_pos hcp] at hz₁
        simp only [if_pos hcq] at hz₂
        obtain ⟨u, hu, huval⟩ := List.mem_map.mp hz₁
        obtain ⟨v, hv, hvval⟩ := List.mem_map.mp hz₂
        have huv : p.2 = q.2 := by
          calc
            p.2 = (b * p.2 + u) / b := (block_div b p.2 u hb (List.mem_range.mp hu)).symm
            _ = (b * q.2 + v) / b := by rw [huval, hvval]
            _ = q.2 := block_div b q.2 v hb (List.mem_range.mp hv)
        exact hne huv
      · have hnotq : q.1.coeffs[j]?.getD false ≠ true := by simpa using hcq
        simp [hnotq] at hz₂
    · have hnotp : p.1.coeffs[j]?.getD false ≠ true := by simpa using hcp
      simp [hnotp] at hz₁

private theorem replicatedColumn_lt (b : ℕ) (D : XORSAT.Dense.Input) (j r : ℕ)
    (hr : r ∈ replicatedColumn b D j) : r < b * D.rows.length := by
  simp only [replicatedColumn, List.mem_flatMap] at hr
  obtain ⟨p, hp, hpval⟩ := hr
  obtain ⟨k, hk, hpair⟩ :=
    (List.exists_mem_zipIdx' (l := D.rows) (p := fun z => z = p)).mp ⟨p, hp, rfl⟩
  have hidx : p.2 = k := by simpa using congrArg Prod.snd hpair.symm
  by_cases hc : p.1.coeffs.getD j false
  · simp only [if_pos hc] at hpval
    obtain ⟨q, hq, hvalue⟩ := List.mem_map.mp hpval
    have hq' : q < b := List.mem_range.mp hq
    have hstep : b * k + q < b * (k + 1) := by
      rw [Nat.mul_succ]
      omega
    have hend : b * (k + 1) ≤ b * D.rows.length :=
      Nat.mul_le_mul_left b (Nat.succ_le_of_lt hk)
    rw [← hvalue, hidx]
    exact lt_of_lt_of_le hstep hend
  · have hcp : p.1.coeffs[j]?.getD false ≠ true := by simpa using hc
    simp [hcp] at hpval

private theorem replicatedTarget_length (b : ℕ) (rows : List XORSAT.Dense.Row) :
    (rows.flatMap fun row => List.replicate b row.rhs).length = b * rows.length := by
  simpa [List.length_flatMap, List.length_replicate] using Nat.mul_comm rows.length b

private theorem replicatedTarget_getD (b : ℕ) (rows : List XORSAT.Dense.Row)
    (i q : ℕ) (hi : i < rows.length) (hq : q < b) :
    (rows.flatMap fun row => List.replicate b row.rhs).getD (b * i + q) false =
      (rows[i]'hi).rhs := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
      have hq' : q < (List.replicate b row.rhs).length := by simpa using hq
      rw [List.getD_append _ _ _ _ hq']
      simpa using (List.getD_replicate (x := row.rhs) (y := false) (i := q) (n := b) hq)
    | succ i =>
      have hi' : i < rows.length := by simpa using hi
      have hlen : (List.replicate b row.rhs).length ≤ b * (i + 1) + q := by
        simp only [List.length_replicate, Nat.mul_succ]
        omega
      simp only [List.flatMap_cons]
      rw [List.getD_append_right _ _ _ _ hlen]
      simp only [List.length_replicate]
      have hidx : b * (i + 1) + q - b = b * i + q := by
        rw [Nat.mul_succ]
        omega
      rw [hidx]
      simpa using ih i hi'

private def bitToF : Bool →+ F where
  toFun b := if b then 1 else 0
  map_zero' := rfl
  map_add' a b := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · change (0 : F) = 1 + 1
      have htwo : (2 : F) = 0 := by decide
      rw [← two_mul, htwo]
      simp

private theorem bitToF_mul (a b : Bool) :
    bitToF (a * b) = bitToF a * bitToF b := by
  cases a <;> cases b <;> simp [bitToF, Bool.mul_eq_and]

private theorem withEqBound_mem_iff_of_valid (s : EquationWire) (hs : equationValid s)
    (t : ℕ) :
    withEqBound s t ∈ equationYes ↔
      residualLE (decodePorts s hs) (decodeTarget s hs) t := by
  rw [mem_equationYes_iff]
  change (∃ h : equationValid s,
      residualLE (decodePorts s h) (decodeTarget s h) t) ↔ _
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩

private theorem emptyOverride_weight (t : ℕ) (hs : equationValid (1, [], [true], t))
    (x : Fin 0 → F) :
    wt (decodeTarget (1, [], [true], t) hs +
      Patch.mat (decodePorts (1, [], [true], t) hs) *ᵥ x) = 1 := by
  have hmat : Patch.mat (decodePorts (1, [], [true], t) hs) *ᵥ x = 0 :=
    Matrix.mulVec_empty _ _
  have htarget : decodeTarget (1, [], [true], t) hs = fun _ => (1 : F) := by
    funext i
    fin_cases i
    rfl
  rw [hmat, htarget, add_zero]
  norm_num [wt, hammingNorm]

/-- The empty source is sent to one inconsistent equation, independently of the multiplier. -/
theorem parityWire_empty (a : ℕ) :
    parityWire a [] = (1, [], [true], 0) := by
  simp [parityWire, denseToEquationWire, XORSAT.compile]

/-- At every replacement threshold, the inconsistent empty override is feasible exactly from one. -/
theorem parityWire_empty_iff (a t : ℕ) :
    withEqBound (parityWire a []) t ∈ equationYes ↔ 1 ≤ t := by
  rw [parityWire_empty]
  have hs : equationValid (1, [], [true], 0) := by decide
  rw [withEqBound_mem_iff_of_valid (1, [], [true], 0) hs t]
  constructor
  · rintro ⟨x, hx⟩
    rw [emptyOverride_weight 0 hs x] at hx
    exact hx
  · intro ht
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    rw [emptyOverride_weight 0 hs]
    exact ht

/-- Every parity wire has one target bit per row and in-range column entries. -/
theorem parityWire_valid (a : ℕ) (S : XORSAT.System) :
    equationValid (parityWire a S) := by
  rw [equationValid_iff]
  unfold parityWire denseToEquationWire
  by_cases hrows : (XORSAT.compile S).rows.isEmpty
  · simp [hrows]
  · have hm : (XORSAT.compile S).rows.length = S.length := by
      simp [XORSAT.compile]
    constructor
    · simp only [if_neg hrows]
      rw [replicatedTarget_length]
    · intro col hcol r hr
      simp only [if_neg hrows, List.mem_map] at hcol
      obtain ⟨j, hj, rfl⟩ := hcol
      have hlt := replicatedColumn_lt (8 * a) (XORSAT.compile S) j r hr
      simpa only [if_neg hrows] using hlt

/-- The threshold stored in a parity wire is the number of source equation occurrences. -/
theorem parityWire_bound (a : ℕ) (S : XORSAT.System) :
    (parityWire a S).2.2.2 = S.length := by
  unfold parityWire denseToEquationWire
  by_cases hrows : (XORSAT.compile S).rows.isEmpty
  · have hS : S = [] := by
      cases S with
      | nil => rfl
      | cons e es => simp [XORSAT.compile] at hrows
    subst S
    simp [XORSAT.compile]
  · simp only [if_neg hrows]
    simp [XORSAT.compile]

private def fToBit (z : F) : Bool := decide (z.val = 1)

private theorem bitToF_fToBit (z : F) : bitToF (fToBit z) = z := by
  have hz := ZMod.val_lt z
  have hvalOne : (1 : F).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
  have hvalZero : (0 : F).val = 0 := ZMod.val_zero
  by_cases h : z.val = 1
  · have hz' : z = 1 := (ZMod.val_injective 2) (by rw [hvalOne]; exact h)
    rw [hz', fToBit, hvalOne]
    rfl
  · have hzero : z.val = 0 := by omega
    have hz' : z = 0 := (ZMod.val_injective 2) (by rw [hvalZero]; exact hzero)
    rw [hz', fToBit, hvalZero]
    rfl

private theorem exists_bool_assignment {l : List ℕ} (hl : l.Nodup) {a : List Bool}
    (ha : a.length = l.length) :
    ∃ f : ℕ → Bool, l.map f = a ∧ ∀ v ∉ l, f v = false := by
  induction l generalizing a with
  | nil => exact ⟨fun _ => false, (List.eq_nil_of_length_eq_zero ha).symm, by simp⟩
  | cons v l ih =>
    cases a with
    | nil => simp at ha
    | cons b a =>
      obtain ⟨hv, hl⟩ := List.nodup_cons.mp hl
      obtain ⟨f, hf, hdefault⟩ := ih hl (Nat.add_right_cancel ha)
      refine ⟨Function.update f v b, ?_, ?_⟩
      · rw [List.map_cons, Function.update_self, List.cons.injEq]
        refine ⟨rfl, ?_⟩
        rw [← hf]
        apply List.map_congr_left
        intro w hw
        exact Function.update_of_ne (fun e : w = v => hv (e ▸ hw)) _ _
      · intro w hw
        by_cases hwv : w = v
        · subst w
          exact (hw (by simp)).elim
        · rw [Function.update_of_ne hwv]
          apply hdefault
          intro hmem
          exact hw (by simp [hmem])

private theorem unsatisfiedCount_eq (S : XORSAT.System) (σ : ℕ → Bool) :
    (∑ i : Fin S.length, if (S.get i).Holds σ then 0 else 1) =
      S.countP (fun e => decide (¬ e.Holds σ)) := by
  induction S with
  | nil => simp
  | cons e es ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero,
      List.get_cons_succ']
    rw [ih]
    simp [List.countP_cons, add_comm]
    rfl

/-- Replicated row positions preserve the exact number of unsatisfied source equations. -/
theorem parityWire_iff {a : ℕ} (ha : 0 < a) (S : XORSAT.System)
    (hs : 0 < S.length) (t : ℕ) :
    withEqBound (parityWire a S) t ∈ equationYes ↔
      ∃ σ : ℕ → Bool, 8 * a * (S.length - S.countSat σ) ≤ t := by
  classical
  let b := 8 * a
  let m := S.length
  let L := XORSAT.labels S
  let D := XORSAT.compile S
  have hb : 0 < b := by dsimp [b]; omega
  have hrows : D.rows.length = m := by simp [D, m, XORSAT.compile]
  have hwidth : D.width = L.length := rfl
  have hDpos : 0 < D.rows.length := by rw [hrows]; exact hs
  have hDne : ¬ D.rows.isEmpty := by
    intro h
    have hnil : D.rows = [] := by simpa using h
    simp [hnil] at hDpos
  let rowFin (i : Fin m) : Fin D.rows.length :=
    ⟨i.val, by rw [hrows]; exact i.isLt⟩
  let W : EquationWire := parityWire a S
  have hwire : W =
      (b * m, (List.range D.width).map (replicatedColumn b D),
        D.rows.flatMap fun row => List.replicate b row.rhs, m) := by
    change denseToEquationWire a D = _
    simp [denseToEquationWire, b, hDne, hrows]
  have hwvalid : equationValid W := by
    simpa [W] using parityWire_valid a S
  let P := decodePorts W hwvalid
  have hrowsize : W.1 = b * m := by rw [hwire]
  have hcols : W.2.1.length = D.width := by rw [hwire]; simp
  let J : Fin D.width ≃ Fin W.2.1.length := finCongr hcols.symm
  let K : Fin L.length ≃ Fin D.width := finCongr hwidth.symm
  let Q : Fin L.length ≃ Fin W.2.1.length := K.trans J
  have hKsymm (j : Fin D.width) :
      K.symm j = Fin.cast hwidth j := by
    apply Fin.ext
    simp [K]
  have hcol_get (j : Fin D.width) : W.2.1.get (J j) = replicatedColumn b D j.val := by
    simp [J, hwire, List.get_eq_getElem]
  let E : Fin m × Fin b ≃ Fin (b * m) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm m b))
  let Ewire : Fin m × Fin b ≃ Fin W.1 := E.trans (finCongr hrowsize.symm)
  have hE_val (i : Fin m) (q : Fin b) : (Ewire (i, q)).val = b * i.val + q.val := by
    simp [Ewire, E, finProdFinEquiv, Nat.add_comm]
  have hrow (i : Fin m) :
      D.rows.get (rowFin i) =
        ⟨L.map (XORSAT.coefficient (S.get i).vars), (S.get i).rhs⟩ := by
    simp [rowFin, D, m, L, XORSAT.compile, List.get_eq_getElem]
  have hvalues (j : Fin D.width) : (P.rows (J j)).map Fin.val = W.2.1.get (J j) :=
    decodePorts_row_values W hwvalid (J j)
  have hcolumn_nodup (j : Fin D.width) : (P.rows (J j)).Nodup := by
    apply List.Nodup.of_map Fin.val
    rw [hvalues, hcol_get]
    exact replicatedColumn_nodup b hb D j.val
  have hcolumn_mem (i : Fin m) (q : Fin b) (j : Fin D.width) :
      Ewire (i, q) ∈ P.rows (J j) ↔
        (D.rows.get (rowFin i)).coeffs.getD j.val false = true := by
    have hmem_map : Ewire (i, q) ∈ P.rows (J j) ↔
        (Ewire (i, q)).val ∈ (P.rows (J j)).map Fin.val := by
      constructor
      · intro h
        exact List.mem_map.mpr ⟨Ewire (i, q), h, rfl⟩
      · intro h
        obtain ⟨k, hk, hkv⟩ := List.mem_map.mp h
        have heq : k = Ewire (i, q) := Fin.ext hkv
        simpa [heq] using hk
    rw [hmem_map, hvalues, hcol_get, hE_val]
    exact replicatedColumn_mem b hb D j.val (rowFin i) q
  have hcoeffAt (i : Fin m) (j : Fin D.width) :
      (D.rows.get (rowFin i)).coeffs.getD j.val false =
        XORSAT.coefficient (S.get i).vars (L.get (K.symm j)) := by
    rw [hrow i]
    have hjlt : j.val < (L.map (XORSAT.coefficient (S.get i).vars)).length := by
      rw [List.length_map, ← hwidth]
      exact j.isLt
    rw [List.getD_eq_getElem _ false hjlt, List.getElem_map]
    rw [hKsymm j]
    simp [List.get_eq_getElem]
  have hmatrix (i : Fin m) (q : Fin b) (j : Fin D.width) :
      Patch.mat P (Ewire (i, q)) (J j) =
        bitToF (XORSAT.coefficient (S.get i).vars (L.get (K.symm j))) := by
    rw [Patch.mat_apply_eq_ite_of_nodup P (Ewire (i, q)) (J j) (hcolumn_nodup j)]
    by_cases hc : (D.rows.get (rowFin i)).coeffs.getD j.val false = true
    · have hm := (hcolumn_mem i q j).2 hc
      rw [if_pos hm]
      rw [hcoeffAt i j] at hc
      simpa [bitToF, List.get_eq_getElem] using hc
    · have hm : Ewire (i, q) ∉ P.rows (J j) := fun hm => hc ((hcolumn_mem i q j).1 hm)
      rw [if_neg hm]
      rw [hcoeffAt i j] at hc
      simpa [bitToF, List.get_eq_getElem] using hc
  have htargetList : W.2.2.1 = D.rows.flatMap fun row => List.replicate b row.rhs :=
    congrArg (fun s : EquationWire => s.2.2.1) hwire
  have htarget (i : Fin m) (q : Fin b) :
      decodeTarget W hwvalid (Ewire (i, q)) = bitToF (S.get i).rhs := by
    rw [decodeTarget_apply, hE_val]
    rw [htargetList]
    have hlookup := replicatedTarget_getD b D.rows (rowFin i).val q.val
      (rowFin i).isLt q.isLt
    change (D.rows.flatMap fun row => List.replicate b row.rhs).getD
      (b * i.val + q.val) false = _ at hlookup
    rw [hlookup]
    have hrhs : D.rows[(rowFin i).val].rhs = (S.get i).rhs := by
      simpa only [List.get_eq_getElem] using congrArg (fun row : XORSAT.Dense.Row => row.rhs) (hrow i)
    rw [hrhs]
    cases (S.get i).rhs <;> simp [bitToF]
  have hfeasible_iff :
      withEqBound (parityWire a S) t ∈ equationYes ↔
        residualLE P (decodeTarget W hwvalid) t := by
    simpa [W] using
      (withEqBound_mem_iff_of_valid (parityWire a S) (parityWire_valid a S) t)
  have hrow_residual (σ : ℕ → Bool) (x : Fin W.2.1.length → F)
      (hxbit : ∀ j : Fin L.length, x (Q j) = bitToF (σ (L.get j)))
      (i : Fin m) (q : Fin b) :
      (decodeTarget W hwvalid + Patch.mat P *ᵥ x) (Ewire (i, q)) =
        if (S.get i).Holds σ then 0 else 1 := by
    rw [Pi.add_apply, htarget, Matrix.mulVec_apply_eq_sum]
    calc
      bitToF (S.get i).rhs +
          ∑ k : Fin W.2.1.length, Patch.mat P (Ewire (i, q)) k * x k =
        bitToF (S.get i).rhs +
          ∑ j : Fin L.length, Patch.mat P (Ewire (i, q)) (Q j) * x (Q j) := by
            congr 1
            exact Fintype.sum_equiv Q.symm _ _ (by intro k; simp [Q])
      _ = bitToF (S.get i).rhs +
          ∑ j : Fin L.length,
            bitToF (XORSAT.coefficient (S.get i).vars (L.get j)) *
              bitToF (σ (L.get j)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            change Patch.mat P (Ewire (i, q)) (J (K j)) * x (Q j) = _
            rw [hmatrix, hxbit]
            simp
      _ = bitToF (S.get i).rhs + bitToF ((S.get i).vars.map σ).sum := by
            congr 1
            let C : Fin L.length → Bool := fun j =>
              XORSAT.coefficient (S.get i).vars (L.get j)
            let U : Fin L.length → Bool := fun j => σ (L.get j)
            have hC : List.ofFn C = L.map (XORSAT.coefficient (S.get i).vars) := by
              simpa [C, List.get_eq_getElem] using
                (List.ofFn_getElem_eq_map L (XORSAT.coefficient (S.get i).vars))
            have hU : List.ofFn U = L.map σ := by
              simpa [U, List.get_eq_getElem] using (List.ofFn_getElem_eq_map L σ)
            have hd := Cslib.BitString.listDot_ofFn C U
            rw [hC, hU, XORSAT.dot_compile_row S (S.get i) (List.get_mem S i) σ] at hd
            have hdot : (∑ j : Fin L.length, C j * U j) =
                ((S.get i).vars.map σ).sum := by
              simpa [dotProduct] using hd.symm
            calc
              (∑ j : Fin L.length, bitToF (C j) * bitToF (U j)) =
                  ∑ j : Fin L.length, bitToF (C j * U j) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    exact (bitToF_mul (C j) (U j)).symm
              _ = bitToF (∑ j : Fin L.length, C j * U j) := by rw [← map_sum]
              _ = bitToF ((S.get i).vars.map σ).sum := congrArg bitToF hdot
      _ = if (S.get i).Holds σ then 0 else 1 := by
            change bitToF (S.get i).rhs +
              bitToF ((S.get i).vars.map σ).sum =
                (if ((S.get i).vars.map σ).sum = (S.get i).rhs then 0 else 1)
            have h11 : (1 : F) + 1 = 0 := by decide
            cases heval : ((S.get i).vars.map σ).sum <;>
              cases hrhs : (S.get i).rhs <;>
                norm_num [bitToF, heval, hrhs, h11]
  have hweight (σ : ℕ → Bool) (x : Fin W.2.1.length → F)
      (hxbit : ∀ j : Fin L.length, x (Q j) = bitToF (σ (L.get j))) :
      wt (decodeTarget W hwvalid + Patch.mat P *ᵥ x) = b * (m - S.countSat σ) := by
    unfold wt hammingNorm
    simp only [Finset.card_filter]
    calc
      (∑ r : Fin W.1,
          if (decodeTarget W hwvalid + Patch.mat P *ᵥ x) r ≠ 0 then 1 else 0) =
        ∑ p : Fin m × Fin b,
          if (decodeTarget W hwvalid + Patch.mat P *ᵥ x) (Ewire p) ≠ 0 then 1 else 0 :=
            Fintype.sum_equiv Ewire.symm _ _ (by intro r; simp)
      _ = ∑ i : Fin m, ∑ q : Fin b,
          if (decodeTarget W hwvalid + Patch.mat P *ᵥ x) (Ewire (i, q)) ≠ 0 then 1 else 0 := by
            exact Fintype.sum_prod_type _
      _ = ∑ i : Fin m, ∑ q : Fin b,
          if (S.get i).Holds σ then 0 else 1 := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro q hq
            rw [hrow_residual σ x hxbit i q]
            by_cases h : (S.get i).Holds σ <;> simp [h]
      _ = ∑ i : Fin m, b * (if (S.get i).Holds σ then 0 else 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h : (S.get i).Holds σ <;>
              simp [h, b, Fintype.card_fin]
      _ = b * ∑ i : Fin m, if (S.get i).Holds σ then 0 else 1 := by
            symm
            exact Finset.mul_sum _ _ _
      _ = b * (m - S.countSat σ) := by
            rw [unsatisfiedCount_eq S σ]
            have hcount := List.length_eq_countP_add_countP
              (fun e => decide (e.Holds σ)) (l := S)
            have hcomp : (fun e : Cslib.Logic.PL.AffineEquation ℕ =>
                decide (¬ decide (e.Holds σ) = true)) = fun e => decide (¬ e.Holds σ) := by
              funext e
              by_cases he : e.Holds σ <;> simp [he]
            rw [hcomp] at hcount
            have hcount' : S.length = S.countSat σ +
                S.countP (fun e => decide (¬ e.Holds σ)) := by
              simpa [Cslib.Logic.PL.AffineSystem.countSat] using hcount
            have hsub : S.countP (fun e => decide (¬ e.Holds σ)) =
                m - S.countSat σ := by
              dsimp [m]
              omega
            rw [hsub]
  constructor
  · intro hyes
    obtain ⟨x, hx⟩ := hfeasible_iff.mp hyes
    let A : List Bool := List.ofFn fun j : Fin L.length => fToBit (x (Q j))
    have hAlength : A.length = L.length := by simp [A]
    obtain ⟨σ, hσmap, _⟩ := exists_bool_assignment (XORSAT.nodup_labels S) hAlength
    have hσ_labels (j : Fin L.length) : σ (L.get j) = fToBit (x (Q j)) := by
      have h := congrArg (fun xs : List Bool => xs.getD j.val false) hσmap
      have hleft : (L.map σ).getD j.val false = σ (L.get j) := by
        have hjMap : j.val < (L.map σ).length := by simp
        rw [List.getD_eq_getElem (L.map σ) false hjMap]
        simp [List.getElem_map, List.get_eq_getElem]
      have hjA : j.val < A.length := by rw [hAlength]; exact j.isLt
      have hright : A.getD j.val false = fToBit (x (Q j)) := by
        rw [List.getD_eq_getElem A false hjA]
        simp [A]
      rw [hleft, hright] at h
      exact h
    have hxbit (j : Fin L.length) : x (Q j) = bitToF (σ (L.get j)) := by
      rw [hσ_labels j]
      exact (bitToF_fToBit _).symm
    refine ⟨σ, ?_⟩
    rw [hweight σ x hxbit] at hx
    simpa [b, m] using hx
  · rintro ⟨σ, hbound⟩
    let x : Fin W.2.1.length → F := fun k => bitToF (σ (L.get (Q.symm k)))
    have hxbit (j : Fin L.length) : x (Q j) = bitToF (σ (L.get j)) := by
      simp [x]
    apply hfeasible_iff.mpr
    refine ⟨x, ?_⟩
    rw [hweight σ x hxbit]
    simpa [b, m] using hbound

/-- The row-local default in `replicatedColumn` is used even on ragged dense inputs. -/
private theorem replicatedColumn_ragged_fixture :
    replicatedColumn 1 (⟨0, [⟨[true], false⟩]⟩ : XORSAT.Dense.Input) 0 = [0] := by
  simp [replicatedColumn]

/-- A captured column scan with total coefficient lookup is polynomial-time. -/
private theorem replicatedColumn_poly (b : ℕ) :
    ComputableInPolyTime
      (fun p : XORSAT.Dense.Input × ℕ => replicatedColumn b p.1 p.2)
      (encProd XORSAT.Dense.encInput encUnary) (encList encUnary) := by
  let encD := XORSAT.Dense.encInput
  let encRow := XORSAT.Dense.encRow
  let encBase := encProd encD encUnary
  let encEntry := encProd encRow encUnary
  let encCallback := encProd encBase encEntry
  have hRows :
      ComputableInPolyTime
        (fun p : XORSAT.Dense.Input × ℕ => p.1.rows.zipIdx)
        encBase (encList encEntry) := by
    exact (ComputableInPolyTime.zipIdx encRow).comp
      ((XORSAT.Dense.encInput_rows_polyTime ComputableInPolyTime.id').comp
        (ComputableInPolyTime.fst encD encUnary))
  have hCallback :
      ComputableInPolyTime
        (fun p : (XORSAT.Dense.Input × ℕ) × (XORSAT.Dense.Row × ℕ) =>
          if p.2.1.coeffs.getD p.1.2 false then
            (List.range b).map fun q => b * p.2.2 + q
          else [])
        encCallback (encList encUnary) := by
    have hBase := ComputableInPolyTime.fst encBase encEntry
    have hEntry := ComputableInPolyTime.snd encBase encEntry
    have hColumn := (ComputableInPolyTime.snd encD encUnary).comp hBase
    have hRow := (ComputableInPolyTime.fst encRow encUnary).comp hEntry
    have hRowIndex := (ComputableInPolyTime.snd encRow encUnary).comp hEntry
    have hCoeffs :=
      (XORSAT.Dense.encRow_coeffs_polyTime ComputableInPolyTime.id').comp hRow
    have hBit := ComputableInPolyTime.bitsGetDWithInput hCoeffs hColumn false
    have hRange : ComputableInPolyTime
        (fun _ : (XORSAT.Dense.Input × ℕ) × (XORSAT.Dense.Row × ℕ) => List.range b)
        encCallback (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.const b)
    have hMapBody : ComputableInPolyTime
        (fun p : ((XORSAT.Dense.Input × ℕ) × (XORSAT.Dense.Row × ℕ)) × ℕ =>
          b * p.1.2.2 + p.2)
        (encProd encCallback encUnary) encUnary := by
      have hMapBase := ComputableInPolyTime.fst encCallback encUnary
      have hMapIndex := ComputableInPolyTime.snd encCallback encUnary
      have hIndex := hRowIndex.comp hMapBase
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const b) hIndex)
        hMapIndex
    have hMap : ComputableInPolyTime
        (fun p : (XORSAT.Dense.Input × ℕ) × (XORSAT.Dense.Row × ℕ) =>
          (List.range b).map fun q => b * p.2.2 + q)
        encCallback (encList encUnary) :=
      ComputableInPolyTime.mapWithInput hRange hMapBody
    exact ComputableInPolyTime.ite hBit hMap (ComputableInPolyTime.const [])
  simpa only [replicatedColumn] using
    (ComputableInPolyTime.flatMapWithInput hRows hCallback)

/-- The exact dense-to-wire layout is polynomial-time on every typed dense input. -/
private theorem denseToEquationWire_poly (a : ℕ) :
    ComputableInPolyTime (denseToEquationWire a) XORSAT.Dense.encInput encEq := by
  let b := 8 * a
  let encD := XORSAT.Dense.encInput
  let encRow := XORSAT.Dense.encRow
  have hRows : ComputableInPolyTime
      (fun D : XORSAT.Dense.Input => D.rows) encD (encList encRow) :=
    XORSAT.Dense.encInput_rows_polyTime ComputableInPolyTime.id'
  have hWidth : ComputableInPolyTime
      (fun D : XORSAT.Dense.Input => D.width) encD encUnary :=
    XORSAT.Dense.encInput_width_polyTime ComputableInPolyTime.id'
  have hEmpty : ComputableInPolyTime
      (fun D : XORSAT.Dense.Input => D.rows.isEmpty) encD encBool :=
    (ComputableInPolyTime.listIsEmpty' encRow).comp hRows
  have hRowsLength : ComputableInPolyTime
      (fun D : XORSAT.Dense.Input => D.rows.length) encD encUnary :=
    ComputableInPolyTime.length_list' hRows
  have hRowCount : ComputableInPolyTime
      (fun D : XORSAT.Dense.Input => b * D.rows.length) encD encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const b) hRowsLength
  have hColumns : ComputableInPolyTime
      (fun D : XORSAT.Dense.Input =>
        (List.range D.width).map (replicatedColumn b D))
      encD (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp hWidth) (replicatedColumn_poly b)
  have hRowRhs : ComputableInPolyTime
      (fun row : XORSAT.Dense.Row => row.rhs) encRow encBool :=
    XORSAT.Dense.encRow_rhs_polyTime ComputableInPolyTime.id'
  have hReplicatedRhs : ComputableInPolyTime
      (fun p : XORSAT.Dense.Input × XORSAT.Dense.Row => List.replicate b p.2.rhs)
      (encProd encD encRow) (encList encBool) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.const b)
      (hRowRhs.comp (ComputableInPolyTime.snd encD encRow))
  have hTargets : ComputableInPolyTime
      (fun D : XORSAT.Dense.Input =>
        D.rows.flatMap fun row => List.replicate b row.rhs)
      encD (encList encBool) :=
    ComputableInPolyTime.flatMapWithInput hRows hReplicatedRhs
  have hThreshold : ComputableInPolyTime
      (fun D : XORSAT.Dense.Input => D.rows.length) encD encNat :=
    ComputableInPolyTime.unary_to_binary.comp hRowsLength
  have hNonempty : ComputableInPolyTime
      (fun D : XORSAT.Dense.Input =>
        (b * D.rows.length,
          ((List.range D.width).map (replicatedColumn b D),
            (D.rows.flatMap fun row => List.replicate b row.rhs, D.rows.length))))
      encD encEq :=
    hRowCount.prod (hColumns.prod (hTargets.prod hThreshold))
  have hEmptyWire : ComputableInPolyTime
      (fun _ : XORSAT.Dense.Input => (1, [], [true], 0)) encD encEq :=
    ComputableInPolyTime.const (1, [], [true], 0)
  change ComputableInPolyTime
    (fun D : XORSAT.Dense.Input =>
      if D.rows.isEmpty then (1, [], [true], 0)
      else
        (b * D.rows.length,
          ((List.range D.width).map (replicatedColumn b D),
            (D.rows.flatMap fun row => List.replicate b row.rhs, D.rows.length))))
    encD encEq
  exact ComputableInPolyTime.ite hEmpty hEmptyWire hNonempty

/-- The exact parity wire is polynomial-time from the native typed XORSAT encoding. -/
theorem parityWire_poly (a : ℕ) :
    ComputableInPolyTime (parityWire a) XORSAT.encoding encEq := by
  change ComputableInPolyTime
    (fun S => denseToEquationWire a (XORSAT.compile S)) XORSAT.encoding encEq
  exact (denseToEquationWire_poly a).comp XORSAT.computableInPolyTime_compile

end TDA.Simplicial.Localization
