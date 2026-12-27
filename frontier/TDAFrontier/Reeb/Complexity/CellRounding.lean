import TDAFrontier.Reeb.Complexity.Encoding

set_option autoImplicit false

open Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

private abbrev RoundContext := List FractionCode × (List FractionCode × FractionCode)

private def encRoundContext : RoundContext ↪ List Bool :=
  encProd (encList encFraction) (encProd (encList encFraction) encFraction)

private abbrev RoundScanInput := RoundContext × ℕ

private def encRoundScanInput : RoundScanInput ↪ List Bool :=
  encProd encRoundContext encNat

private abbrev RoundPairInput := RoundContext × (ℕ × ℕ)

private def encRoundPairInput : RoundPairInput ↪ List Bool :=
  encProd encRoundContext (encProd encNat encNat)

/-- The outward lower target position for one source endpoint. -/
private def lowerEndpointScan (target source : List FractionCode) (rc : FractionCode)
    (i : ℕ) : ℕ :=
  if i ≤ 0 then 0
  else
    (target.countP fun q =>
      fractionLE (q, shiftFraction (source.getD (i - 1) (false, 0, 1), (rc, true))))

/-- The outward upper target position for one source endpoint. -/
private def upperEndpointScan (target source : List FractionCode) (rc : FractionCode)
    (j : ℕ) : ℕ :=
  if decide (j ≤ source.length + 1) && decide (source.length + 1 ≤ j) then
    target.length + 1
  else
    1 + (target.countP fun q =>
      fractionLT (q, shiftFraction (source.getD (j - 1) (false, 0, 1), (rc, false))))

private theorem lowerEndpointScan_poly :
    ComputableInPolyTime
      (fun p : RoundScanInput => lowerEndpointScan p.1.1 p.1.2.1 p.1.2.2 p.2)
      encRoundScanInput encUnary := by
  have htarget : ComputableInPolyTime (fun p : RoundScanInput => p.1.1)
      encRoundScanInput (encList encFraction) := by
    fun_prop
  have hindex : ComputableInPolyTime (fun p : RoundScanInput => p.2)
      encRoundScanInput encNat := ComputableInPolyTime.snd _ _
  have htestInput :
      ComputableInPolyTime (fun p : RoundScanInput × FractionCode => p.1.2)
        (encProd encRoundScanInput encFraction) encNat := by
    fun_prop
  have htestIndexSub :
      ComputableInPolyTime (fun p : RoundScanInput × FractionCode => p.1.2 - 1)
        (encProd encRoundScanInput encFraction) encNat :=
    ComputableInPolyTime.binary_sub' htestInput (ComputableInPolyTime.const 1)
  have htestSource :
      ComputableInPolyTime (fun p : RoundScanInput × FractionCode => p.1.1.2.1)
        (encProd encRoundScanInput encFraction) (encList encFraction) := by
    fun_prop
  have htestRadius :
      ComputableInPolyTime (fun p : RoundScanInput × FractionCode => p.1.1.2.2)
        (encProd encRoundScanInput encFraction) encFraction := by
    fun_prop
  have htestSourceAt : ComputableInPolyTime
      (fun p : RoundScanInput × FractionCode =>
        p.1.1.2.1.getD (p.1.2 - 1) (false, 0, 1))
      (encProd encRoundScanInput encFraction) encFraction :=
    ComputableInPolyTime.listGetD_binary (false, 0, 1) htestSource htestIndexSub
  have hshiftArg : ComputableInPolyTime
      (fun p : RoundScanInput × FractionCode =>
        (p.1.1.2.1.getD (p.1.2 - 1) (false, 0, 1), (p.1.1.2.2, true)))
      (encProd encRoundScanInput encFraction)
        (encProd encFraction (encProd encFraction encBool)) := by
    have hflag' : ComputableInPolyTime
        (fun _ : RoundScanInput × FractionCode => true)
        (encProd encRoundScanInput encFraction) encBool := ComputableInPolyTime.const true
    exact htestSourceAt.prod (htestRadius.prod hflag')
  have hshift := shiftFraction_poly.comp hshiftArg
  have htestArg : ComputableInPolyTime
      (fun p : RoundScanInput × FractionCode =>
        (p.2, shiftFraction
          (p.1.1.2.1.getD (p.1.2 - 1) (false, 0, 1), (p.1.1.2.2, true))))
      (encProd encRoundScanInput encFraction) (encProd encFraction encFraction) := by
    exact (ComputableInPolyTime.snd encRoundScanInput encFraction).prod hshift
  have htest := ComputableInPolyTime.trans (g := fractionLE) htestArg fractionLE_poly
  have hcount := ComputableInPolyTime.countPWithInput
    (test := fun (x : RoundScanInput) (q : FractionCode) => fractionLE (q, shiftFraction
      (x.1.2.1.getD (x.2 - 1) (false, 0, 1), (x.1.2.2, true)))) htarget htest
  have hzero : ComputableInPolyTime (fun p : RoundScanInput => decide (p.2 ≤ 0))
      encRoundScanInput encBool :=
    ComputableInPolyTime.binary_le' hindex (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.ite hzero (ComputableInPolyTime.const 0) hcount

private theorem upperEndpointScan_poly :
    ComputableInPolyTime
      (fun p : RoundScanInput => upperEndpointScan p.1.1 p.1.2.1 p.1.2.2 p.2)
      encRoundScanInput encUnary := by
  have htarget : ComputableInPolyTime (fun p : RoundScanInput => p.1.1)
      encRoundScanInput (encList encFraction) := by
    fun_prop
  have hsource : ComputableInPolyTime (fun p : RoundScanInput => p.1.2.1)
      encRoundScanInput (encList encFraction) := by
    fun_prop
  have hindex : ComputableInPolyTime (fun p : RoundScanInput => p.2)
      encRoundScanInput encNat := ComputableInPolyTime.snd _ _
  have hsourceLength :=
    (ComputableInPolyTime.length_list encFraction).comp hsource
  have hsourceWidth := ComputableInPolyTime.unary_add' hsourceLength
    (ComputableInPolyTime.const 1)
  have hsourceWidthBin := ComputableInPolyTime.unary_to_binary.comp hsourceWidth
  have hindexLeWidth := ComputableInPolyTime.binary_le' hindex hsourceWidthBin
  have hwidthLeIndex := ComputableInPolyTime.binary_le' hsourceWidthBin hindex
  have hsentinel := ComputableInPolyTime.bool_and' hindexLeWidth hwidthLeIndex
  have htestInput :
      ComputableInPolyTime (fun p : RoundScanInput × FractionCode => p.1.2)
        (encProd encRoundScanInput encFraction) encNat := by
    fun_prop
  have htestIndexSub :
      ComputableInPolyTime (fun p : RoundScanInput × FractionCode => p.1.2 - 1)
        (encProd encRoundScanInput encFraction) encNat :=
    ComputableInPolyTime.binary_sub' htestInput (ComputableInPolyTime.const 1)
  have htestSource :
      ComputableInPolyTime (fun p : RoundScanInput × FractionCode => p.1.1.2.1)
        (encProd encRoundScanInput encFraction) (encList encFraction) := by
    fun_prop
  have htestRadius :
      ComputableInPolyTime (fun p : RoundScanInput × FractionCode => p.1.1.2.2)
        (encProd encRoundScanInput encFraction) encFraction := by
    fun_prop
  have htestSourceAt : ComputableInPolyTime
      (fun p : RoundScanInput × FractionCode =>
        p.1.1.2.1.getD (p.1.2 - 1) (false, 0, 1))
      (encProd encRoundScanInput encFraction) encFraction :=
    ComputableInPolyTime.listGetD_binary (false, 0, 1) htestSource htestIndexSub
  have hshiftArg : ComputableInPolyTime
      (fun p : RoundScanInput × FractionCode =>
        (p.1.1.2.1.getD (p.1.2 - 1) (false, 0, 1), (p.1.1.2.2, false)))
      (encProd encRoundScanInput encFraction)
        (encProd encFraction (encProd encFraction encBool)) := by
    have hflag' : ComputableInPolyTime
        (fun _ : RoundScanInput × FractionCode => false)
        (encProd encRoundScanInput encFraction) encBool := ComputableInPolyTime.const false
    exact htestSourceAt.prod (htestRadius.prod hflag')
  have hshift := shiftFraction_poly.comp hshiftArg
  have htestArg : ComputableInPolyTime
      (fun p : RoundScanInput × FractionCode =>
        (p.2, shiftFraction
          (p.1.1.2.1.getD (p.1.2 - 1) (false, 0, 1), (p.1.1.2.2, false))))
      (encProd encRoundScanInput encFraction) (encProd encFraction encFraction) := by
    exact (ComputableInPolyTime.snd encRoundScanInput encFraction).prod hshift
  have htest := ComputableInPolyTime.trans (g := fractionLT) htestArg fractionLT_poly
  have hcount := ComputableInPolyTime.countPWithInput
    (test := fun (x : RoundScanInput) (q : FractionCode) => fractionLT (q, shiftFraction
      (x.1.2.1.getD (x.2 - 1) (false, 0, 1), (x.1.2.2, false)))) htarget htest
  have hcountSucc := ComputableInPolyTime.unary_add' hcount (ComputableInPolyTime.const 1)
  have htargetLength :=
    (ComputableInPolyTime.length_list encFraction).comp htarget
  have htargetTop := ComputableInPolyTime.unary_add' htargetLength
    (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.ite hsentinel htargetTop hcountSucc

private def roundCellPair (target source : List FractionCode) (rc : FractionCode)
    (p : ℕ × ℕ) : CellCode :=
  if decide (p.1 < p.2) && decide (p.2 < source.length + 2) then
    let lower := lowerEndpointScan target source rc p.1
    let upper := upperEndpointScan target source rc p.2
    if decide (lower < upper) then some (lower, upper) else none
  else none

private theorem roundCellPair_poly :
    ComputableInPolyTime
      (fun p : RoundPairInput => roundCellPair p.1.1 p.1.2.1 p.1.2.2 p.2)
      encRoundPairInput encCellCode := by
  have hleft : ComputableInPolyTime (fun p : RoundPairInput => p.2.1)
      encRoundPairInput encNat := by
    fun_prop
  have hright : ComputableInPolyTime (fun p : RoundPairInput => p.2.2)
      encRoundPairInput encNat := by
    fun_prop
  have hsource : ComputableInPolyTime (fun p : RoundPairInput => p.1.2.1)
      encRoundPairInput (encList encFraction) := by
    fun_prop
  have hsourceLength :=
    (ComputableInPolyTime.length_list encFraction).comp hsource
  have hsourceWidth := ComputableInPolyTime.unary_add' hsourceLength
    (ComputableInPolyTime.const 2)
  have hsourceWidthBin := ComputableInPolyTime.unary_to_binary.comp hsourceWidth
  have hordered := ComputableInPolyTime.binary_lt' hleft hright
  have hbounded := ComputableInPolyTime.binary_lt' hright hsourceWidthBin
  have hvalid := ComputableInPolyTime.bool_and' hordered hbounded
  have hlowerInput : ComputableInPolyTime (fun p : RoundPairInput => (p.1, p.2.1))
      encRoundPairInput encRoundScanInput := by
    fun_prop
  have hupperInput : ComputableInPolyTime (fun p : RoundPairInput => (p.1, p.2.2))
      encRoundPairInput encRoundScanInput := by
    fun_prop
  have hlower := lowerEndpointScan_poly.comp hlowerInput
  have hupper := upperEndpointScan_poly.comp hupperInput
  have hlowerBin := ComputableInPolyTime.unary_to_binary.comp hlower
  have hupperBin := ComputableInPolyTime.unary_to_binary.comp hupper
  have hlt := ComputableInPolyTime.binary_lt' hlowerBin hupperBin
  have hpair : ComputableInPolyTime (fun p : RoundPairInput =>
      (lowerEndpointScan p.1.1 p.1.2.1 p.1.2.2 p.2.1,
        upperEndpointScan p.1.1 p.1.2.1 p.1.2.2 p.2.2))
      encRoundPairInput (encProd encNat encNat) := hlowerBin.prod hupperBin
  have hsome := cellCode_some_poly.comp hpair
  have hnone : ComputableInPolyTime (fun _ : RoundPairInput => (none : CellCode))
      encRoundPairInput encCellCode := ComputableInPolyTime.const none
  have houtput := ComputableInPolyTime.ite hlt hsome hnone
  have hrun := ComputableInPolyTime.ite hvalid houtput hnone
  simpa only [roundCellPair, Function.comp_def] using hrun

private def cellCodeTag (c : CellCode) : Unit ⊕ (ℕ × ℕ) :=
  c.elim (Sum.inl ()) Sum.inr

private theorem encCellCode_eq_tag (c : CellCode) :
    encCellCode c = encSum encUnit (encProd encNat encNat) (cellCodeTag c) := by
  cases c <;> simp [cellCodeTag, encCellCode]

private def roundCellCodeBody (ctx : RoundContext) (c : CellCode) : CellCode :=
  (cellCodeTag c).elim (fun _ => none) (roundCellPair ctx.1 ctx.2.1 ctx.2.2)

private theorem roundCellCodeBody_poly :
    ComputableInPolyTime
      (fun p : RoundContext × CellCode => roundCellCodeBody p.1 p.2)
      (encProd encRoundContext encCellCode) encCellCode := by
  have htag : ComputableInPolyTime cellCodeTag encCellCode
      (encSum encUnit (encProd encNat encNat)) :=
    (ComputableInPolyTime.id' : ComputableInPolyTime (fun c : CellCode => c)
      encCellCode encCellCode).of_enc_eq
      (fun c => (encCellCode_eq_tag c).symm)
  have hvalue : ComputableInPolyTime (fun p : RoundContext × CellCode => cellCodeTag p.2)
      (encProd encRoundContext encCellCode)
        (encSum encUnit (encProd encNat encNat)) :=
    htag.comp (ComputableInPolyTime.snd _ _)
  have hleft : ComputableInPolyTime
      (fun _ : (RoundContext × CellCode) × Unit => (none : CellCode))
      (encProd (encProd encRoundContext encCellCode) encUnit) encCellCode :=
    ComputableInPolyTime.const none
  have hright : ComputableInPolyTime
      (fun p : (RoundContext × CellCode) × (ℕ × ℕ) =>
        roundCellPair p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2)
      (encProd (encProd encRoundContext encCellCode) (encProd encNat encNat)) encCellCode := by
    have hinput : ComputableInPolyTime
        (fun p : (RoundContext × CellCode) × (ℕ × ℕ) => (p.1.1, p.2))
        (encProd (encProd encRoundContext encCellCode) (encProd encNat encNat))
        encRoundPairInput := by
      fun_prop
    exact roundCellPair_poly.comp hinput
  exact ComputableInPolyTime.sumElimWithInput hvalue hleft hright

/-- Round a tagged cell from a source wire grid to a target wire grid. Invalid grids, radius,
or source cell positions return bottom. The binary endpoint positions are checked against the
parsed source width before any source lookup. -/
def roundCellCode (target source : List FractionCode) (rc : FractionCode) (c : CellCode) :
    CellCode :=
  if validGrid target && validGrid source && validRadius rc then
    roundCellCodeBody (target, (source, rc)) c
  else none

/-- `roundCellCode` is polynomial in the exact tagged cell and raw grid encodings. -/
theorem roundCellCode_poly :
    ComputableInPolyTime
      (fun p : List FractionCode ×
        (List FractionCode × (FractionCode × CellCode)) =>
          roundCellCode p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encList encFraction)
        (encProd (encList encFraction) (encProd encFraction encCellCode)))
      encCellCode := by
  let encIn := encProd (encList encFraction)
    (encProd (encList encFraction) (encProd encFraction encCellCode))
  have htarget : ComputableInPolyTime
      (fun p : List FractionCode × (List FractionCode × (FractionCode × CellCode)) => p.1)
      encIn (encList encFraction) := ComputableInPolyTime.fst _ _
  have hsource : ComputableInPolyTime
      (fun p : List FractionCode × (List FractionCode × (FractionCode × CellCode)) => p.2.1)
      encIn (encList encFraction) := by
    fun_prop
  have hradius : ComputableInPolyTime
      (fun p : List FractionCode × (List FractionCode × (FractionCode × CellCode)) =>
        p.2.2.1) encIn encFraction := by
    fun_prop
  have hgridTarget := validGrid_poly.comp htarget
  have hgridSource := validGrid_poly.comp hsource
  have hradiusValid := validRadius_poly.comp hradius
  have hgrids := ComputableInPolyTime.bool_and' hgridTarget hgridSource
  have hvalid := ComputableInPolyTime.bool_and' hgrids hradiusValid
  have hctxCell : ComputableInPolyTime
      (fun p : List FractionCode × (List FractionCode × (FractionCode × CellCode)) =>
        ((p.1, (p.2.1, p.2.2.1)), p.2.2.2))
      encIn (encProd encRoundContext encCellCode) := by
    fun_prop
  have hbody := roundCellCodeBody_poly.comp hctxCell
  have hnone : ComputableInPolyTime
      (fun _ : List FractionCode × (List FractionCode × (FractionCode × CellCode)) =>
        (none : CellCode)) encIn encCellCode := ComputableInPolyTime.const none
  simpa only [roundCellCode, Function.comp_def] using
    ComputableInPolyTime.ite hvalid hbody hnone

private theorem lowerEndpointScan_le (target source : List FractionCode) (rc : FractionCode)
    (i : ℕ) : lowerEndpointScan target source rc i ≤ target.length := by
  by_cases hi : i ≤ 0
  · simp [lowerEndpointScan, hi]
  · simp only [lowerEndpointScan, hi, ↓reduceIte]
    exact List.countP_le_length

private theorem upperEndpointScan_le (target source : List FractionCode) (rc : FractionCode)
    (j : ℕ) : upperEndpointScan target source rc j ≤ target.length + 1 := by
  have hcount := List.countP_le_length
    (l := target) (p := fun q => fractionLT
      (q, shiftFraction (source.getD (j - 1) (false, 0, 1), (rc, false))))
  unfold upperEndpointScan
  split
  · exact Nat.le_refl _
  · rw [Nat.add_comm 1]
    exact Nat.add_le_add_right hcount 1

private theorem roundCellPair_some_bounds {target source : List FractionCode}
    {rc : FractionCode} {pair result : ℕ × ℕ}
    (h : roundCellPair target source rc pair = some result) :
    result.1 ≤ target.length ∧ result.2 ≤ target.length + 1 := by
  unfold roundCellPair at h
  split at h
  · dsimp only at h
    split at h
    · injection h with hresult
      subst result
      exact ⟨lowerEndpointScan_le _ _ _ _, upperEndpointScan_le _ _ _ _⟩
    · simp at h
  · simp at h

private theorem roundCellCode_some_bounds {target source : List FractionCode}
    {rc : FractionCode} {c : CellCode} {result : ℕ × ℕ}
    (h : roundCellCode target source rc c = some result) :
    result.1 ≤ target.length ∧ result.2 ≤ target.length + 1 := by
  unfold roundCellCode at h
  split at h
  · cases c with
    | none => simp [roundCellCodeBody, cellCodeTag] at h
    | some pair =>
      have hpair : roundCellPair target source rc pair = some result := by
        simpa [roundCellCodeBody, cellCodeTag] using h
      exact roundCellPair_some_bounds hpair
  · simp at h

/-- The tagged encoding of one rounded cell has logarithmic length in the target grid width. -/
theorem roundCellCode_encCellCode_length_le
    (target source : List FractionCode) (rc : FractionCode) (c : CellCode) :
    (encCellCode (roundCellCode target source rc c)).length ≤
      2 + 3 * (target.length + 1).size := by
  cases hresult : roundCellCode target source rc c with
  | none => simp [encCellCode_none]; omega
  | some result =>
    have hbound := roundCellCode_some_bounds hresult
    have hleftle : result.1 ≤ target.length + 1 := by omega
    have hsizeLeft := Nat.size_le_size hleftle
    have hsizeRight := Nat.size_le_size hbound.2
    calc
      (encCellCode (some result)).length =
          2 + 2 * result.1.size + result.2.size := by
            simp [encCellCode_some, Cslib.Encoding.encNat, Nat.size_eq_bits_len]
            omega
      _ ≤ 2 + 3 * (target.length + 1).size := by omega

end TDA.Reeb.Complexity
