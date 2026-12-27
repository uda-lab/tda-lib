import TDAFrontier.Reeb.Complexity.CellEncoding

/-! # Outward rounding of raw cells

`roundCellCode` thickens a source cell by a raw radius and rounds it outward onto a target grid.
Both rounded positions are counts of target heights, so no binary endpoint is expanded. -/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

/-- The greatest target position whose height is at most the source lower endpoint minus the
radius. Position zero is the lower sentinel. -/
private def lowerCode (target source : List FractionCode) (rc : FractionCode) (i : ℕ) : ℕ :=
  if decide (i = 0) then 0
  else target.countP fun h =>
    fractionLE (h, shiftFraction (source.getD (i - 1) (false, 0, 1), (rc, true)))

/-- The least target position whose height is at least the source upper endpoint plus the radius.
Position `target.length + 1` is the upper sentinel. -/
private def upperCode (target source : List FractionCode) (rc : FractionCode) (j : ℕ) : ℕ :=
  if decide (j = source.length + 1) then target.length + 1
  else (target.countP fun h =>
    fractionLT (h, shiftFraction (source.getD (j - 1) (false, 0, 1), (rc, false)))) + 1

private def roundPairCode (target source : List FractionCode) (rc : FractionCode)
    (p : ℕ × ℕ) : CellCode :=
  if (validGrid target && validGrid source && validRadius rc) &&
      (decide (p.1 < p.2) && decide (p.2 ≤ source.length + 1)) &&
      decide (lowerCode target source rc p.1 < upperCode target source rc p.2) then
    some (lowerCode target source rc p.1, upperCode target source rc p.2)
  else none

/-- Thicken a raw source cell by the radius and round its endpoints outward on the target grid.
Bottom stays bottom. Invalid grids, radii and cell positions give bottom. -/
def roundCellCode (target source : List FractionCode) (rc : FractionCode) (c : CellCode) :
    CellCode :=
  c.elim none (roundPairCode target source rc)

/-! ## Agreement with the semantic rounding -/

private theorem card_eq_sup {n : ℕ} (S : Finset (Fin (n + 1)))
    (hS : ∀ i ∈ S, ∀ j ≤ i, j ∈ S) :
    letI : SemilatticeSup (Fin (n + 3)) := Fin.instLattice.toSemilatticeSup
    letI : OrderBot (Fin (n + 3)) := Fin.instBoundedOrder.toOrderBot
    (S.sup fun i => i.castSucc.succ).val = S.card := by
  have hcard : S.card ≤ n + 1 := by simpa using S.card_le_univ
  apply le_antisymm
  · have h : (S.sup fun i => i.castSucc.succ) ≤ (⟨S.card, by omega⟩ : Fin (n + 3)) := by
      apply Finset.sup_le
      intro i hi
      have hsub : Finset.Iic i ⊆ S := fun j hj => hS i hi j (Finset.mem_Iic.mp hj)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      exact this
    exact h
  · have hsub : S.map Fin.valEmbedding ⊆
        Finset.range (S.sup fun i => i.castSucc.succ).val := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      have h : i.castSucc.succ ≤ S.sup fun i => i.castSucc.succ :=
        Finset.le_sup (f := fun i : Fin (n + 1) => i.castSucc.succ) hi
      have h' : i.val + 1 ≤ (S.sup fun i => i.castSucc.succ).val := h
      exact Finset.mem_range.mpr h'
    simpa using Finset.card_le_card hsub

private theorem card_compl_eq_inf {n : ℕ} (T : Finset (Fin (n + 1)))
    (hT : ∀ i ∈ T, ∀ j ≤ i, j ∈ T) :
    (Tᶜ.inf fun i => i.castSucc.succ : Fin (n + 3)).val = T.card + 1 := by
  have hcard : T.card ≤ n + 1 := by simpa using T.card_le_univ
  apply le_antisymm
  · by_cases hlt : T.card < n + 1
    · have hj : (⟨T.card, hlt⟩ : Fin (n + 1)) ∈ Tᶜ := by
        rw [Finset.mem_compl]
        intro hmem
        have hsub : Finset.Iic (⟨T.card, hlt⟩ : Fin (n + 1)) ⊆ T :=
          fun j hj => hT _ hmem j (Finset.mem_Iic.mp hj)
        have := Finset.card_le_card hsub
        rw [Fin.card_Iic] at this
        simp at this
      have h : (Tᶜ.inf fun i => i.castSucc.succ : Fin (n + 3)) ≤ _ :=
        Finset.inf_le (f := fun i : Fin (n + 1) => (i.castSucc.succ : Fin (n + 3))) hj
      exact h
    · have := (Tᶜ.inf fun i => i.castSucc.succ : Fin (n + 3)).isLt
      omega
  · have h : (⟨T.card + 1, by omega⟩ : Fin (n + 3)) ≤ Tᶜ.inf fun i => i.castSucc.succ := by
      apply Finset.le_inf
      intro i hi
      have hsub : T ⊆ Finset.Iio i := by
        intro j hj
        rw [Finset.mem_Iio]
        by_contra hij
        exact Finset.mem_compl.mp hi (hT j hj i (not_lt.mp hij))
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      exact Nat.succ_le_succ this
    exact h

private theorem GridRead.valid {n : ℕ} {hs : List FractionCode} {g : Grid n}
    (hg : GridRead hs g) : validGrid hs = true := (validGrid_spec hs).2 ⟨n, g, hg⟩

private theorem GridRead.fractionValid_at {n : ℕ} {hs : List FractionCode} {g : Grid n}
    (hg : GridRead hs g) (i : Fin (n + 1)) :
    fractionValid (hs.getD i.val (false, 0, 1)) = true := by
  have hall : hs.all fractionValid = true := by
    have h := hg.valid
    unfold validGrid at h
    cases h' : hs.all fractionValid <;> simp_all
  have hi : i.val < hs.length := by have := hg.1; omega
  rw [List.getD_eq_getElem _ _ hi]
  exact List.all_eq_true.mp hall _ (List.getElem_mem hi)

private theorem fractionValid_of_readRadius {rc : FractionCode} {r : Radius}
    (hr : WireFraction.readRadius rc = some r) : fractionValid rc = true := by
  have hradius : validRadius rc = true := (validRadius_spec rc).2 ⟨r, hr⟩
  simp only [fractionValid, validRadius] at hradius ⊢
  simp_all

/-- Count the raw heights satisfying a test by the levels of the read grid. -/
private theorem GridRead.countP_eq {n : ℕ} {hs : List FractionCode} {g : Grid n}
    (hg : GridRead hs g) (test : FractionCode → Bool) (P : ℚ → Prop) [DecidablePred P]
    (h : ∀ i : Fin (n + 1), test (hs.getD i.val (false, 0, 1)) = decide (P (g.q i))) :
    hs.countP test = (Finset.univ.filter fun i => P (g.q i)).card := by
  have hlist : hs = (List.finRange (n + 1)).map fun i => hs.getD i.val (false, 0, 1) := by
    apply List.ext_getElem
    · simp [hg.1]
    · intro i hi _
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      exact (List.getD_eq_getElem _ _ hi).symm
  have hcount := (List.nodup_finRange (n + 1)).card_eq_countP (P := fun i => P (g.q i))
  rw [List.toFinset_finRange] at hcount
  rw [hcount]
  conv_lhs => rw [hlist]
  rw [List.countP_map]
  exact List.countP_congr fun i _ => by simp only [Function.comp_apply, h i]

private def heightAt {m : ℕ} (t : Grid m) : Fin (m + 3) → Option ℚ :=
  Fin.cases none (Fin.lastCases none (some ∘ t.q))

private def lowerPosition {n : ℕ} (g : Grid n) : Option ℚ → Fin (n + 3)
  | none => 0
  | some a =>
    letI : SemilatticeSup (Fin (n + 3)) := Fin.instLattice.toSemilatticeSup
    letI : OrderBot (Fin (n + 3)) := Fin.instBoundedOrder.toOrderBot
    (Finset.univ.filter fun i => g.q i ≤ a).sup fun i => i.castSucc.succ

private def upperPosition {n : ℕ} (g : Grid n) : Option ℚ → Fin (n + 3)
  | none => Fin.last (n + 2)
  | some b => (Finset.univ.filter fun i => b ≤ g.q i).inf fun i => i.castSucc.succ

/-- The endpoint positions computed by `roundCell`, whose own helpers are private. -/
private theorem roundCell_some {n m : ℕ} (g : Grid n) (t : Grid m) (r : Radius)
    (p : {p : Fin (m + 3) × Fin (m + 3) // p.1 < p.2}) :
    roundCell g t r (some p) =
      if h : lowerPosition g ((heightAt t p.1.1).map fun a => a - r.val) <
          upperPosition g ((heightAt t p.1.2).map fun b => b + r.val) then
        some ⟨(_, _), h⟩ else none := rfl

section Agreement

variable {n m : ℕ} {target source : List FractionCode} {g : Grid n} {t : Grid m}
  {rc : FractionCode} {r : Radius}

private theorem lowerCode_eq (ht : GridRead target g) (hs : GridRead source t)
    (hr : WireFraction.readRadius rc = some r) (i : Fin (m + 3)) (hi : i ≠ Fin.last (m + 2)) :
    lowerCode target source rc i.val =
      (lowerPosition g ((heightAt t i).map fun a => a - r.val)).val := by
  cases i using Fin.cases with
  | zero => simp [lowerCode, heightAt, lowerPosition]
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i =>
      have hrc := fractionValid_of_readRadius hr
      have hh : heightAt t i.castSucc.succ = some (t.q i) := by simp [heightAt]
      rw [hh]
      have hcount := ht.countP_eq
        (fun h => fractionLE (h, shiftFraction (source.getD i.val (false, 0, 1), (rc, true))))
        (fun q => q ≤ t.q i - r.val) (fun k => by
          rw [fractionLE_spec (ht.fractionValid_at k)
            (shiftFraction_valid true (hs.fractionValid_at i) hrc),
            shiftFraction_value true (hs.fractionValid_at i) hrc, ht.value_at, hs.value_at,
            readRadius_value hr]
          simp)
      have hsup := card_eq_sup (Finset.univ.filter fun k => g.q k ≤ t.q i - r.val)
        (fun a ha b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact (g.increasing.monotone hb).trans ha)
      simp only [lowerCode, Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, decide_false, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      rw [hcount]
      exact hsup.symm

private theorem upperCode_eq (ht : GridRead target g) (hs : GridRead source t)
    (hr : WireFraction.readRadius rc = some r) (j : Fin (m + 3)) (hj : j ≠ 0) :
    upperCode target source rc j.val =
      (upperPosition g ((heightAt t j).map fun b => b + r.val)).val := by
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      have hh : heightAt t (Fin.last (m + 1)).succ = none := by
        simp only [heightAt, Fin.cases_succ, Fin.lastCases_last]
      rw [hh]
      simp [upperCode, upperPosition, ht.1, hs.1]
    | cast j =>
      have hrc := fractionValid_of_readRadius hr
      have hh : heightAt t j.castSucc.succ = some (t.q j) := by simp [heightAt]
      rw [hh]
      have hcount := ht.countP_eq
        (fun h => fractionLT (h, shiftFraction (source.getD j.val (false, 0, 1), (rc, false))))
        (fun q => q < t.q j + r.val) (fun k => by
          rw [fractionLT_spec (ht.fractionValid_at k)
            (shiftFraction_valid false (hs.fractionValid_at j) hrc),
            shiftFraction_value false (hs.fractionValid_at j) hrc, ht.value_at, hs.value_at,
            readRadius_value hr]
          simp)
      have hinf := card_compl_eq_inf (Finset.univ.filter fun k => g.q k < t.q j + r.val)
        (fun a ha b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact (g.increasing.monotone hb).trans_lt ha)
      have hcompl : (Finset.univ.filter fun k => g.q k < t.q j + r.val)ᶜ =
          Finset.univ.filter fun k => t.q j + r.val ≤ g.q k := by
        ext k
        simp
      have hne : ¬ j.val + 1 = source.length + 1 := by
        have := hs.1
        have := j.isLt
        omega
      rw [hcompl] at hinf
      simp only [upperCode, Fin.val_succ, Fin.val_castSucc, hne, decide_false,
        Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      rw [hcount]
      exact hinf.symm

/-- On successfully read grids and radius, raw rounding returns the exact endpoint positions of
the semantic rounding. -/
theorem roundCellCode_gridRead (c : Cell m) (ht : GridRead target g) (hs : GridRead source t)
    (hr : WireFraction.readRadius rc = some r) :
    roundCellCode target source rc (cellToCode c) = cellToCode (roundCell g t r c) := by
  cases c with
  | none => rfl
  | some p =>
    have hp : p.val.1.val < p.val.2.val := p.2
    have hbound : p.val.2.val ≤ source.length + 1 := by
      have := p.val.2.isLt
      have := hs.1
      omega
    have hlo := lowerCode_eq ht hs hr p.val.1 (fun h => by
      have := p.val.2.isLt
      rw [h, Fin.val_last] at hp
      omega)
    have hhi := upperCode_eq ht hs hr p.val.2 (fun h => by simp [h] at hp)
    have hradius : validRadius rc = true := (validRadius_spec rc).2 ⟨r, hr⟩
    change roundPairCode target source rc (p.val.1.val, p.val.2.val) = _
    rw [roundCell_some]
    simp only [roundPairCode, ht.valid, hs.valid, hradius, hp, hbound, hlo, hhi,
      decide_true, Bool.and_true, Bool.true_and, Fin.val_fin_lt, decide_eq_true_eq]
    split_ifs <;> rfl

end Agreement

/-! ## Output length -/

private theorem encCellCode_some_length (p : ℕ × ℕ) :
    (encCellCode (some p)).length = 2 * p.1.size + p.2.size + 2 := by
  rw [encCellCode_some, List.length_cons, length_encProd]
  simp only [encNat_apply, Nat.size_eq_bits_len]
  omega

/-- A rounded cell has encoded length logarithmic in the number of target heights. -/
theorem roundCellCode_encCellCode_length_le (target source : List FractionCode)
    (rc : FractionCode) (c : CellCode) :
    (encCellCode (roundCellCode target source rc c)).length ≤
      2 + 3 * (target.length + 1).size := by
  cases c with
  | none =>
    simp only [roundCellCode, Option.elim_none, encCellCode_none, List.length_singleton]
    omega
  | some p =>
    have hlo : lowerCode target source rc p.1 ≤ target.length + 1 := by
      unfold lowerCode
      split
      · omega
      · exact List.countP_le_length.trans (Nat.le_succ _)
    have hhi : upperCode target source rc p.2 ≤ target.length + 1 := by
      unfold upperCode
      split
      · exact le_rfl
      · exact Nat.succ_le_succ List.countP_le_length
    have hlo' := Nat.size_le_size hlo
    have hhi' := Nat.size_le_size hhi
    simp only [roundCellCode, Option.elim_some, roundPairCode]
    split
    · rw [encCellCode_some_length]
      dsimp only
      omega
    · rw [encCellCode_none, List.length_singleton]
      omega

/-! ## Polynomial-time certificate -/

private abbrev RoundContext :=
  List FractionCode × (List FractionCode × (FractionCode × CellCode))

private abbrev encRoundContext : RoundContext ↪ List Bool :=
  encProd (encList encFraction) (encProd (encList encFraction) (encProd encFraction encCellCode))

private abbrev encRoundPair : RoundContext × (ℕ × ℕ) ↪ List Bool :=
  encProd encRoundContext (encProd encNat encNat)

private theorem lowerCode_poly : ComputableInPolyTime
    (fun x : RoundContext × (ℕ × ℕ) => lowerCode x.1.1 x.1.2.1 x.1.2.2.1 x.2.1)
    encRoundPair encNat := by
  have hsource : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.1.2.1)
      encRoundPair (encList encFraction) := by fun_prop
  have htarget : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.1.1)
      encRoundPair (encList encFraction) := by fun_prop
  have hrc : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.1.2.2.1)
      encRoundPair encFraction := by fun_prop
  have hi : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.2.1)
      encRoundPair encNat := by fun_prop
  have hheight := ComputableInPolyTime.listGetD_binary (encA := encFraction) (false, 0, 1) hsource
    (ComputableInPolyTime.binary_sub' hi (ComputableInPolyTime.const 1))
  have hbound := shiftFraction_poly.comp
    (hheight.prod (hrc.prod (ComputableInPolyTime.const (encOut := encBool) true)))
  have htest := fractionLE_poly.comp
    ((ComputableInPolyTime.snd encRoundPair encFraction).prod
      (hbound.comp (ComputableInPolyTime.fst encRoundPair encFraction)))
  have hcount := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.countPWithInput
      (test := fun (x : RoundContext × (ℕ × ℕ)) h => fractionLE
        (h, shiftFraction (x.1.2.1.getD (x.2.1 - 1) (false, 0, 1), (x.1.2.2.1, true))))
      htarget htest)
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.decide_eq' hi (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 0) hcount

private theorem upperCode_poly : ComputableInPolyTime
    (fun x : RoundContext × (ℕ × ℕ) => upperCode x.1.1 x.1.2.1 x.1.2.2.1 x.2.2)
    encRoundPair encNat := by
  have hsource : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.1.2.1)
      encRoundPair (encList encFraction) := by fun_prop
  have htarget : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.1.1)
      encRoundPair (encList encFraction) := by fun_prop
  have hrc : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.1.2.2.1)
      encRoundPair encFraction := by fun_prop
  have hj : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.2.2)
      encRoundPair encNat := by fun_prop
  have hheight := ComputableInPolyTime.listGetD_binary (encA := encFraction) (false, 0, 1) hsource
    (ComputableInPolyTime.binary_sub' hj (ComputableInPolyTime.const 1))
  have hbound := shiftFraction_poly.comp
    (hheight.prod (hrc.prod (ComputableInPolyTime.const (encOut := encBool) false)))
  have htest := fractionLT_poly.comp
    ((ComputableInPolyTime.snd encRoundPair encFraction).prod
      (hbound.comp (ComputableInPolyTime.fst encRoundPair encFraction)))
  have hcount := ComputableInPolyTime.countPWithInput
    (test := fun (x : RoundContext × (ℕ × ℕ)) h => fractionLT
      (h, shiftFraction (x.1.2.1.getD (x.2.2 - 1) (false, 0, 1), (x.1.2.2.1, false))))
    htarget htest
  have hone : ComputableInPolyTime (fun _ : RoundContext × (ℕ × ℕ) => 1)
      encRoundPair encUnary := ComputableInPolyTime.const 1
  have hlast := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_list' hsource) hone)
  have htop := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_list' htarget) hone)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' hj hlast) htop
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hcount hone))

private theorem roundPairCode_poly : ComputableInPolyTime
    (fun x : RoundContext × (ℕ × ℕ) => roundPairCode x.1.1 x.1.2.1 x.1.2.2.1 x.2)
    encRoundPair encCellCode := by
  have hsource : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.1.2.1)
      encRoundPair (encList encFraction) := by fun_prop
  have htarget : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.1.1)
      encRoundPair (encList encFraction) := by fun_prop
  have hrc : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.1.2.2.1)
      encRoundPair encFraction := by fun_prop
  have hi : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.2.1)
      encRoundPair encNat := by fun_prop
  have hj : ComputableInPolyTime (fun x : RoundContext × (ℕ × ℕ) => x.2.2)
      encRoundPair encNat := by fun_prop
  have hlast := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_list' hsource)
      (ComputableInPolyTime.const 1))
  have hinput := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (validGrid_poly.comp htarget) (validGrid_poly.comp hsource))
    (validRadius_poly.comp hrc)
  have hcell := ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' hi hj)
    (ComputableInPolyTime.binary_le' hj hlast)
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hinput hcell)
      (ComputableInPolyTime.binary_lt' lowerCode_poly upperCode_poly))
    (cellCode_some_poly.comp (lowerCode_poly.prod upperCode_poly))
    (ComputableInPolyTime.const none)

private def cellTag (c : CellCode) : Unit ⊕ (ℕ × ℕ) := c.elim (Sum.inl ()) Sum.inr

private theorem cellTag_poly :
    ComputableInPolyTime cellTag encCellCode (encSum encUnit (encProd encNat encNat)) :=
  ComputableInPolyTime.of_eq fun c => by cases c <;> simp [cellTag]

/-- Outward rounding of a raw cell is polynomial-time computable in the encoded grids, radius
and cell. -/
theorem roundCellCode_poly :
    ComputableInPolyTime
      (fun p : List FractionCode × (List FractionCode × (FractionCode × CellCode)) =>
        roundCellCode p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encList encFraction)
        (encProd (encList encFraction) (encProd encFraction encCellCode))) encCellCode := by
  have hcell : ComputableInPolyTime (fun p : RoundContext => p.2.2.2)
      encRoundContext encCellCode := by fun_prop
  have h := ComputableInPolyTime.sumElimWithInput
    (left := fun (_ : RoundContext) (_ : Unit) => (none : CellCode))
    (right := fun (p : RoundContext) q => roundPairCode p.1 p.2.1 p.2.2.1 q)
    (cellTag_poly.comp hcell) (ComputableInPolyTime.const none) roundPairCode_poly
  exact h.of_enc_eq fun p => by
    rcases p with ⟨target, source, rc, _ | q⟩ <;> rfl

end TDA.Reeb.Complexity
