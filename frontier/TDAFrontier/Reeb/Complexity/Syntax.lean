import TDAFrontier.Reeb.Complexity.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

set_option autoImplicit false

open Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (fallback : α)
    (i : ℕ) (hi : i < xs.length) : xs.getD i fallback = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < tail.length := by simpa using hi
      simpa using ih i hi'

private abbrev rawArcBlock (d : DiagramCode) (n : ℕ) (he : d.2.length = n)
    (e : Fin n) : List (ℕ × ℕ) := d.2[e.val]'(he.symm ▸ e.isLt)

private abbrev rawVertexBlock (d : DiagramCode) (n : ℕ) (hv : d.1.length = n + 1)
    (i : Fin (n + 1)) : List Bool := d.1[i.val]'(hv.symm ▸ i.isLt)

private theorem rawArcBlock_eq_getD (d : DiagramCode) (n : ℕ)
    (he : d.2.length = n) (e : Fin n) :
    rawArcBlock d n he e = d.2.getD e.val [] := by
  simpa [rawArcBlock] using
    (list_getD_eq_getElem d.2 [] e.val (by omega)).symm

private theorem rawVertexBlock_eq_getD (d : DiagramCode) (n : ℕ)
    (hv : d.1.length = n + 1) (i : Fin (n + 1)) :
    rawVertexBlock d n hv i = d.1.getD i.val [] := by
  simpa [rawVertexBlock] using
    (list_getD_eq_getElem d.1 [] i.val (by omega)).symm

/-- Check every raw endpoint against its two adjacent vertex blocks. -/
private abbrev rawInBounds (d : DiagramCode) (n : ℕ)
    (hv : d.1.length = n + 1) (he : d.2.length = n) : Prop :=
  ∀ (e : Fin n) (a : Fin (rawArcBlock d n he e).length),
    (rawArcBlock d n he e)[a.val].1 < (rawVertexBlock d n hv e.castSucc).length ∧
      (rawArcBlock d n he e)[a.val].2 < (rawVertexBlock d n hv e.succ).length

/-- Scan each arc occurrence by its list position and compare both binary endpoints. -/
private def boundsScan (d : DiagramCode) : Bool :=
  (List.range d.2.length).all (fun e =>
    let arcs := d.2.getD e []
    (List.range arcs.length).all (fun a =>
      let arc := arcs.getD a (0, 0)
      decide (arc.1 < (d.1.getD e []).length) &&
        decide (arc.2 < (d.1.getD (e + 1) []).length)))

/-- Check one diagram's exact block counts, false vertex markers and bounded endpoints. -/
private def validLayers (d : DiagramCode) (n : ℕ) : Bool :=
  decide (d.1.length = n + 1) && decide (d.2.length = n) &&
    d.1.all (·.all (! ·)) && boundsScan d

private abbrev encLayerIndex : (DiagramCode × ℕ) ↪ List Bool :=
  encProd encDiagram encUnary

private abbrev encVertexBlocks : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

private abbrev encArcBlocks : List (List (ℕ × ℕ)) ↪ List Bool :=
  encList (encList (encProd encNat encNat))

private abbrev encArcIndex : ((DiagramCode × ℕ) × ℕ) ↪ List Bool :=
  encProd encLayerIndex encUnary

private def boundsAtArc (gap : DiagramCode × ℕ) (a : ℕ) : Bool :=
  let d := gap.1
  let e := gap.2
  let arc := (d.2.getD e []).getD a (0, 0)
  decide (arc.1 < (d.1.getD e []).length) &&
    decide (arc.2 < (d.1.getD (e + 1) []).length)

private def boundsAtGap (d : DiagramCode) (e : ℕ) : Bool :=
  (List.range (d.2.getD e []).length).all (fun a => boundsAtArc (d, e) a)

private theorem boundsAtArc_poly :
    ComputableInPolyTime (fun p : (DiagramCode × ℕ) × ℕ => boundsAtArc p.1 p.2)
      (encProd encLayerIndex encUnary) encBool := by
  have hLayer := ComputableInPolyTime.fst encLayerIndex encUnary
  have hArcIndex := ComputableInPolyTime.snd encLayerIndex encUnary
  have hdiagram := (ComputableInPolyTime.fst encDiagram encUnary).comp hLayer
  have hdiagramRaw :
      ComputableInPolyTime (fun p : (DiagramCode × ℕ) × ℕ => p.1.1) encArcIndex
        (encProd encVertexBlocks encArcBlocks) := by
    change ComputableInPolyTime (fun p : (DiagramCode × ℕ) × ℕ => p.1.1)
      (encProd encLayerIndex encUnary) (encProd encVertexBlocks encArcBlocks)
    exact hdiagram
  have hvertices :=
    (ComputableInPolyTime.fst encVertexBlocks encArcBlocks).comp hdiagramRaw
  have harcs := (ComputableInPolyTime.snd encVertexBlocks encArcBlocks).comp hdiagramRaw
  have hgapIndex :=
    (ComputableInPolyTime.snd encDiagram encUnary).comp hLayer
  have harcBlock := ComputableInPolyTime.listGetDWithInput harcs hgapIndex []
  have harc := ComputableInPolyTime.listGetDWithInput harcBlock hArcIndex (0, 0)
  have hleftEndpoint := (ComputableInPolyTime.fst encNat encNat).comp harc
  have hrightEndpoint := (ComputableInPolyTime.snd encNat encNat).comp harc
  have hleftBlock := ComputableInPolyTime.listGetDWithInput hvertices hgapIndex []
  have hleftWidth := (ComputableInPolyTime.length_list encBool).comp hleftBlock
  have hnextIndex := ComputableInPolyTime.unary_add' hgapIndex
    (ComputableInPolyTime.const (encIn := encArcIndex) (encOut := encUnary) 1)
  have hrightBlock := ComputableInPolyTime.listGetDWithInput hvertices hnextIndex []
  have hrightWidth := (ComputableInPolyTime.length_list encBool).comp hrightBlock
  have hleftBound := ComputableInPolyTime.binary_lt' hleftEndpoint
    (ComputableInPolyTime.unary_to_binary.comp hleftWidth)
  have hrightBound := ComputableInPolyTime.binary_lt' hrightEndpoint
    (ComputableInPolyTime.unary_to_binary.comp hrightWidth)
  change ComputableInPolyTime
    (fun p : (DiagramCode × ℕ) × ℕ => (decide (((p.1.1.2.getD p.1.2 []).getD p.2 (0, 0)).1 <
        (p.1.1.1.getD p.1.2 []).length) &&
      decide (((p.1.1.2.getD p.1.2 []).getD p.2 (0, 0)).2 <
        (p.1.1.1.getD (p.1.2 + 1) []).length)))
      (encProd encLayerIndex encUnary) encBool
  exact ComputableInPolyTime.bool_and' hleftBound hrightBound

private theorem boundsAtGap_poly :
    ComputableInPolyTime (fun p : DiagramCode × ℕ => boundsAtGap p.1 p.2)
      (encProd encDiagram encUnary) encBool := by
  have hdiagram := ComputableInPolyTime.fst encDiagram encUnary
  have hgapIndex := ComputableInPolyTime.snd encDiagram encUnary
  have hdiagramRaw :
      ComputableInPolyTime (fun p : DiagramCode × ℕ => p.1) encLayerIndex
        (encProd encVertexBlocks encArcBlocks) := by
    change ComputableInPolyTime (fun p : DiagramCode × ℕ => p.1)
      (encProd encDiagram encUnary) (encProd encVertexBlocks encArcBlocks)
    exact hdiagram
  have harcs :=
    (ComputableInPolyTime.snd encVertexBlocks encArcBlocks).comp hdiagramRaw
  have harcBlock := ComputableInPolyTime.listGetDWithInput harcs hgapIndex []
  have harcCount :=
    (ComputableInPolyTime.length_list (encProd encNat encNat)).comp harcBlock
  have hindices := ComputableInPolyTime.range.comp harcCount
  have hgaps := ComputableInPolyTime.allWithInput hindices boundsAtArc_poly
  change ComputableInPolyTime
    (fun p : DiagramCode × ℕ => (List.range (p.1.2.getD p.2 []).length).all
      (fun a => boundsAtArc (p.1, p.2) a)) encLayerIndex encBool
  exact hgaps

@[fun_prop]
private theorem boundsScan_poly :
    ComputableInPolyTime boundsScan encDiagram encBool := by
  have harcs := ComputableInPolyTime.snd encVertexBlocks encArcBlocks
  have harcCount :=
    (ComputableInPolyTime.length_list (encList (encProd encNat encNat))).comp harcs
  have hindices := ComputableInPolyTime.range.comp harcCount
  have hgaps := ComputableInPolyTime.allWithInput hindices boundsAtGap_poly
  change ComputableInPolyTime
    (fun d : DiagramCode => (List.range d.2.length).all (fun e => boundsAtGap d e))
      encDiagram encBool
  exact hgaps

private theorem validLayers_poly :
    ComputableInPolyTime (fun p : DiagramCode × ℕ => validLayers p.1 p.2)
      (encProd encDiagram encUnary) encBool := by
  polytime [validLayers]

private def gapLeftIndices (p : DiagramCode × ℕ) : List ℕ :=
  (p.1.2.getD p.2 []).map Prod.fst

private def gapVertexCount (p : DiagramCode × ℕ) : ℕ :=
  (p.1.1.getD p.2 []).length

/-- Compare one gap's left indices with the binary enumeration of its vertices. -/
private def validMergeGap (d : DiagramCode) (e : ℕ) : Bool :=
  gapLeftIndices (d, e) == List.range (gapVertexCount (d, e))

private theorem validMergeGap_poly :
    ComputableInPolyTime (fun p : DiagramCode × ℕ => validMergeGap p.1 p.2)
      (encProd encDiagram encUnary) encBool := by
  have hdiagram := ComputableInPolyTime.fst encDiagram encUnary
  have hindex := ComputableInPolyTime.snd encDiagram encUnary
  have hdiagramRaw :
      ComputableInPolyTime (fun p : DiagramCode × ℕ => p.1) encLayerIndex
        (encProd encVertexBlocks encArcBlocks) := by
    change ComputableInPolyTime (fun p : DiagramCode × ℕ => p.1)
      (encProd encDiagram encUnary) (encProd encVertexBlocks encArcBlocks)
    exact hdiagram
  have hvertices :=
    (ComputableInPolyTime.fst encVertexBlocks encArcBlocks).comp hdiagramRaw
  have harcs := (ComputableInPolyTime.snd encVertexBlocks encArcBlocks).comp hdiagramRaw
  have hvertexBlock :=
    ComputableInPolyTime.listGetDWithInput hvertices hindex []
  have harcBlock :=
    ComputableInPolyTime.listGetDWithInput harcs hindex []
  have hwidth := (ComputableInPolyTime.length_list encBool).comp hvertexBlock
  have hleftIndices :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)).comp harcBlock
  have hrange := ComputableInPolyTime.range_binary' hwidth
  change ComputableInPolyTime
    (fun p : DiagramCode × ℕ => gapLeftIndices (p.1, p.2) ==
      List.range (gapVertexCount (p.1, p.2))) encLayerIndex encBool
  exact ComputableInPolyTime.beq hleftIndices hrange

/-- Check the merge-only terminal and ascending left-index syntax of one diagram. -/
private def validMergeLayers (d : DiagramCode) (n : ℕ) : Bool :=
  validLayers d n && decide ((d.1.getD n []).length = 1) &&
    (List.range n).all (fun e => validMergeGap d e)

private theorem validMergeLayers_poly :
    ComputableInPolyTime (fun p : DiagramCode × ℕ => validMergeLayers p.1 p.2)
      encLayerIndex encBool := by
  have hdiagram := ComputableInPolyTime.fst encDiagram encUnary
  have hindex := ComputableInPolyTime.snd encDiagram encUnary
  have hdiagramRaw :
      ComputableInPolyTime (fun p : DiagramCode × ℕ => p.1) encLayerIndex
        (encProd encVertexBlocks encArcBlocks) := by
    change ComputableInPolyTime (fun p : DiagramCode × ℕ => p.1)
      (encProd encDiagram encUnary) (encProd encVertexBlocks encArcBlocks)
    exact hdiagram
  have hvertices :=
    (ComputableInPolyTime.fst encVertexBlocks encArcBlocks).comp hdiagramRaw
  have hvertexBlock :=
    ComputableInPolyTime.listGetDWithInput hvertices hindex []
  have hterminalWidth := (ComputableInPolyTime.length_list encBool).comp hvertexBlock
  have hterminal := ComputableInPolyTime.unary_decide_eq hterminalWidth
    (ComputableInPolyTime.const (encIn := encLayerIndex) (encOut := encUnary) 1)
  have houterLayer :=
    ComputableInPolyTime.fst (encProd encDiagram encUnary) encUnary
  have houterIndex :=
    ComputableInPolyTime.snd (encProd encDiagram encUnary) encUnary
  have hgapInput :
      ComputableInPolyTime
        (fun p : (DiagramCode × ℕ) × ℕ => (p.1.1, p.2))
        (encProd (encProd encDiagram encUnary) encUnary) (encProd encDiagram encUnary) := by
    have hdiagram := (ComputableInPolyTime.fst encDiagram encUnary).comp houterLayer
    exact hdiagram.prod houterIndex
  have hgapTest := validMergeGap_poly.comp hgapInput
  have hgapRange := ComputableInPolyTime.range.comp hindex
  have hgapTest' :
      ComputableInPolyTime (fun p : (DiagramCode × ℕ) × ℕ => validMergeGap p.1.1 p.2)
        (encProd (encProd encDiagram encUnary) encUnary) encBool := by
    simpa only [Function.comp_def] using hgapTest
  have hgaps := ComputableInPolyTime.allWithInput
    (test := fun q : DiagramCode × ℕ => fun e => validMergeGap q.1 e)
    hgapRange hgapTest'
  change ComputableInPolyTime
    (fun p : DiagramCode × ℕ => validLayers p.1 p.2 &&
      decide ((p.1.1.getD p.2 []).length = 1) &&
      (List.range p.2).all (fun e => validMergeGap p.1 e)) encLayerIndex encBool
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' validLayers_poly hterminal)
    hgaps

/-- Scan a raw isomorphism code without constructing a decoded pair. -/
def validPair (x : IsoCode) : Bool :=
  validGrid x.1 && validLayers x.2.1 (x.1.length - 1) &&
    validLayers x.2.2 (x.1.length - 1)

/-- Scan the raw radius and common-grid pair without calling its reader. -/
def validReeb (x : DecisionCode) : Bool := validRadius x.1 && validPair x.2

/-- Raw diagram syntax agrees with successful layer decoding. -/
private theorem validLayers_eq_read (d : DiagramCode) (n : ℕ) :
    validLayers d n = (WireDiagram.read (n := n) d).isSome := by
  have hbounds (hv : d.1.length = n + 1) (he : d.2.length = n) :
      boundsScan d = true ↔ rawInBounds d n hv he := by
    unfold boundsScan rawInBounds
    rw [he]
    constructor
    · intro hall e a
      have heRange : e.val ∈ List.range n := List.mem_range.mpr e.isLt
      have hgap := (List.all_eq_true.mp hall) e.val heRange
      have hArcBlock := rawArcBlock_eq_getD d n he e
      have hArcLen := congrArg List.length hArcBlock
      have haLt : a.val < (d.2.getD e.val []).length := by
        rw [← hArcLen]
        exact a.isLt
      have haRange : a.val ∈ List.range (d.2.getD e.val []).length :=
        List.mem_range.mpr haLt
      have harc := (List.all_eq_true.mp hgap) a.val haRange
      have hparts :
          ((d.2.getD e.val []).getD a.val (0, 0)).1 < (d.1.getD e.val []).length ∧
            ((d.2.getD e.val []).getD a.val (0, 0)).2 <
              (d.1.getD (e.val + 1) []).length := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using harc
      have hArcValue :
          (d.2.getD e.val []).getD a.val (0, 0) =
            (rawArcBlock d n he e)[a.val]'(a.isLt) := by
        have h := list_getD_eq_getElem (d.2.getD e.val []) (0, 0) a.val haLt
        simpa only [hArcBlock] using h
      have hLeftBlock :
          rawVertexBlock d n hv e.castSucc = d.1.getD e.val [] := by
        simpa using rawVertexBlock_eq_getD d n hv e.castSucc
      have hRightBlock :
          rawVertexBlock d n hv e.succ = d.1.getD (e.val + 1) [] := by
        simpa using rawVertexBlock_eq_getD d n hv e.succ
      rw [hArcValue, ← hLeftBlock, ← hRightBlock] at hparts
      exact hparts
    · intro hall
      apply List.all_eq_true.mpr
      intro e heRange
      let eFin : Fin n := ⟨e, List.mem_range.mp heRange⟩
      apply List.all_eq_true.mpr
      intro a haRange
      have hArcBlock := rawArcBlock_eq_getD d n he eFin
      have hArcLen := congrArg List.length hArcBlock
      have haLt : a < (d.2.getD e []).length := List.mem_range.mp haRange
      have haLtRaw : a < (rawArcBlock d n he eFin).length := by
        rw [hArcLen]
        exact List.mem_range.mp haRange
      let aFin : Fin (rawArcBlock d n he eFin).length := ⟨a, haLtRaw⟩
      have hparts := hall eFin aFin
      have hArcValue :
          (rawArcBlock d n he eFin)[a]'(aFin.isLt) =
            (d.2.getD e []).getD a (0, 0) := by
        have h := (list_getD_eq_getElem (d.2.getD e []) (0, 0) a haLt).symm
        simpa only [hArcBlock] using h
      have hLeftBlock : rawVertexBlock d n hv eFin.castSucc = d.1.getD e [] := by
        simpa using rawVertexBlock_eq_getD d n hv eFin.castSucc
      have hRightBlock : rawVertexBlock d n hv eFin.succ = d.1.getD (e + 1) [] := by
        simpa using rawVertexBlock_eq_getD d n hv eFin.succ
      have hparts' :
          ((d.2.getD e []).getD a (0, 0)).1 < (d.1.getD e []).length ∧
            ((d.2.getD e []).getD a (0, 0)).2 < (d.1.getD (e + 1) []).length := by
        have hparts'' := hparts
        rw [hArcValue, hLeftBlock, hRightBlock] at hparts''
        simpa [eFin, aFin] using hparts''
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hparts'
  unfold validLayers
  by_cases hv : d.1.length = n + 1
  · by_cases he : d.2.length = n
    · cases hscan : boundsScan d with
      | false =>
        have hnot : ¬ rawInBounds d n hv he := by
          intro hraw
          have htrue := (hbounds hv he).mpr hraw
          simp [hscan] at htrue
        simp
        unfold WireDiagram.read
        rw [dite_eq_left hv, dite_eq_left he]
        split
        · rename_i hchecked
          have hwire := hchecked.1
          change rawInBounds d n hv he at hwire
          exact False.elim (hnot hwire)
        · rfl
      | true =>
        have hraw := (hbounds hv he).mp hscan
        unfold WireDiagram.read
        rw [dite_eq_left hv, dite_eq_left he]
        split
        · rename_i hchecked
          simp [hv, he, hchecked.2]
        · rename_i hnotchecked
          by_cases hmarker : d.1.all (·.all (! ·)) = true
          · exact False.elim (hnotchecked ⟨hraw, hmarker⟩)
          · simp [hv, he, hmarker]
    · unfold WireDiagram.read
      simp [hv, he]
  · unfold WireDiagram.read
    simp [hv]

private theorem validGrid_eq_readGrid (hs : List FractionCode) (n : ℕ)
    (hlen : hs.length = n + 1) :
    validGrid hs =
      (WireFraction.readGrid
        (fun i : Fin (n + 1) => hs.getD i.val (false, 0, 1))).isSome := by
  cases hr : WireFraction.readGrid
      (fun i : Fin (n + 1) => hs.getD i.val (false, 0, 1)) with
  | none =>
    have hnot : validGrid hs ≠ true := by
      intro hvalid
      obtain ⟨m, g, hread⟩ := (validGrid_spec hs).mp hvalid
      rcases hread with ⟨hcount, hread⟩
      have hm : m = n := by omega
      subst m
      have hcontra := hr.symm.trans hread
      cases hcontra
    cases hvalid : validGrid hs <;> simp_all
  | some g =>
    have hvalid : validGrid hs = true :=
      (validGrid_spec hs).2 ⟨n, g, ⟨hlen, hr⟩⟩
    simp [hvalid]

/-- The raw pair scan agrees with the common-grid reader on every code. -/
theorem validPair_eq_readPair_isSome (x : IsoCode) :
    validPair x = (readPair x).isSome := by
  rcases x with ⟨hs, dL, dR⟩
  cases hs with
  | nil => simp [validPair, validGrid, readPair]
  | cons first rest =>
    let n := rest.length
    have hlen : (first :: rest).length = n + 1 := by simp [n]
    have hgrid := validGrid_eq_readGrid (first :: rest) n hlen
    simp [validPair, readPair_isSome_eq, validLayers_eq_read, hlen, hgrid]
    rfl

/-- The raw radius and pair scans agree with the Reeb reader on every code. -/
theorem validReeb_eq_readR_isSome (x : DecisionCode) :
    validReeb x = (readR x).isSome := by
  have hradius : validRadius x.1 =
      (WireFraction.readRadius x.1).isSome := by
    cases hr : WireFraction.readRadius x.1 with
    | none =>
      have hnot : validRadius x.1 ≠ true := by
        intro hvalid
        obtain ⟨r, hradius⟩ := (validRadius_spec x.1).mp hvalid
        rw [hr] at hradius
        contradiction
      cases hvalid : validRadius x.1 <;> simp_all
    | some r =>
      have hvalid : validRadius x.1 = true :=
        (validRadius_spec x.1).2 ⟨r, hr⟩
      simp [hvalid]
  unfold validReeb readR
  rw [validPair_eq_readPair_isSome x.2, hradius]
  cases hr : WireFraction.readRadius x.1 with
  | none => simp
  | some r =>
    cases readPair x.2 <;> simp

/-- The raw pair scan has polynomial time under the shared isomorphism encoding. -/
@[fun_prop]
theorem validPair_poly : ComputableInPolyTime validPair encIso encBool := by
  have hheights :=
    ComputableInPolyTime.fst (encList encFraction) (encProd encDiagram encDiagram)
  have hdiagramPair :=
    ComputableInPolyTime.snd (encList encFraction) (encProd encDiagram encDiagram)
  have hcount := (ComputableInPolyTime.length_list encFraction).comp hheights
  have hgapCount := ComputableInPolyTime.unary_sub' hcount
    (ComputableInPolyTime.const (encIn := encIso) (encOut := encUnary) 1)
  have hleftDiagram :=
    (ComputableInPolyTime.fst encDiagram encDiagram).comp hdiagramPair
  have hrightDiagram :=
    (ComputableInPolyTime.snd encDiagram encDiagram).comp hdiagramPair
  have hleftInput := hleftDiagram.prod hgapCount
  have hrightInput := hrightDiagram.prod hgapCount
  have hgrid := validGrid_poly.comp hheights
  have hleftLayers := validLayers_poly.comp hleftInput
  have hrightLayers := validLayers_poly.comp hrightInput
  change ComputableInPolyTime
    (fun x => validGrid x.1 && validLayers x.2.1 (x.1.length - 1) &&
      validLayers x.2.2 (x.1.length - 1)) encIso encBool
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hgrid hleftLayers)
    hrightLayers

/-- The raw Reeb scan has polynomial time under the shared decision encoding. -/
@[fun_prop]
theorem validReeb_poly : ComputableInPolyTime validReeb encDecision encBool := by
  polytime [validReeb]

/-- Scan merge syntax directly in the raw radius, grid and diagram blocks. -/
private def validMergeScan (x : DecisionCode) : Bool :=
  validReeb x &&
    validMergeLayers x.2.2.1 (x.2.1.length - 1) &&
    validMergeLayers x.2.2.2 (x.2.1.length - 1)

/-- A raw merge-layer scan agrees with reading the diagram and checking `asMerge`. -/
private theorem validMergeLayers_eq_asMerge (d : DiagramCode) (n : ℕ) :
    validMergeLayers d n =
      ((WireDiagram.read (n := n) d).bind WireDiagram.asMerge).isSome := by
  simp [validMergeLayers, validMergeGap, gapLeftIndices, gapVertexCount,
    validLayers_eq_read, WireDiagram.read_asMerge_isSome_eq, Bool.and_assoc]

/-- The raw merge scan is exactly the existing merge validator on every decision code. -/
private theorem validMergeScan_eq_validMerge (x : DecisionCode) :
    validMergeScan x = validMerge x := by
  cases hread : readR x with
  | none =>
    simp [validMergeScan, validReeb_eq_readR_isSome, hread, validMerge, readM]
  | some result =>
    obtain ⟨n, g, L, N, r⟩ := result
    have hcounts := readR_counts hread
    have hreads := readR_layer_reads hread
    have hn : x.2.1.length - 1 = n := by omega
    rw [validMerge_eq_isSome]
    simp only [validMergeScan, validReeb_eq_readR_isSome, hread]
    rw [hn, validMergeLayers_eq_asMerge, validMergeLayers_eq_asMerge]
    rw [hreads.1, hreads.2]
    cases hleft : WireDiagram.asMerge L <;>
      cases hright : WireDiagram.asMerge N <;> simp [readM, hread, hleft, hright]

/-- The existing merge validator has polynomial time under the shared decision encoding. -/
@[fun_prop]
theorem validMerge_poly : ComputableInPolyTime validMerge encDecision encBool := by
  have hdecision := ComputableInPolyTime.snd encFraction encIso
  have hheights :=
    (ComputableInPolyTime.fst (encList encFraction)
      (encProd encDiagram encDiagram)).comp hdecision
  have hheightCount :=
    (ComputableInPolyTime.length_list encFraction).comp hheights
  have hgapCount := ComputableInPolyTime.unary_sub' hheightCount
    (ComputableInPolyTime.const (encIn := encDecision) (encOut := encUnary) 1)
  have hdiagrams :=
    (ComputableInPolyTime.snd (encList encFraction)
      (encProd encDiagram encDiagram)).comp hdecision
  have hleftDiagram :=
    (ComputableInPolyTime.fst encDiagram encDiagram).comp hdiagrams
  have hrightDiagram :=
    (ComputableInPolyTime.snd encDiagram encDiagram).comp hdiagrams
  have hleftInput := hleftDiagram.prod hgapCount
  have hrightInput := hrightDiagram.prod hgapCount
  have hleftLayers := validMergeLayers_poly.comp hleftInput
  have hrightLayers := validMergeLayers_poly.comp hrightInput
  have hscan :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' validReeb_poly hleftLayers)
      hrightLayers
  have hfun : validMerge = validMergeScan := by
    funext x
    exact (validMergeScan_eq_validMerge x).symm
  rw [hfun]
  exact hscan

private def zeroRadius : FractionCode := (false, 0, 1)
private def negativeHeight : FractionCode := (true, 1, 1)
private def levelEmpty : DiagramCode := ([[]], [])
private def twoHeights : List FractionCode := [zeroRadius, (false, 1, 1)]
private def noHeights : IsoCode := ([], ([], []), ([], []))
private def ordinaryGap : DiagramCode := ([[false], [false]], [[(0, 0)]])
private def parallelGap : DiagramCode := ([[false], [false]], [[(0, 0), (0, 0)]])
private def badRight : DiagramCode := ([[false], [false]], [[(0, 1)]])
private def badLeft : DiagramCode := ([[false], [false]], [[(1, 0)]])
private def largeIndex : DiagramCode := ([[false], [false]], [[(0, 2 ^ 64)]])

example : validPair noHeights = false := by decide
example : validReeb (zeroRadius, noHeights) = false := by decide
example : validMerge (zeroRadius, noHeights) = false := by
  rw [← validMergeScan_eq_validMerge]
  decide

example : validReeb (zeroRadius, ([negativeHeight], levelEmpty, levelEmpty)) = true := by
  decide
example : validMerge (zeroRadius, ([negativeHeight], levelEmpty, levelEmpty)) = false := by
  rw [← validMergeScan_eq_validMerge]
  decide

example : validReeb (zeroRadius, (twoHeights, parallelGap, parallelGap)) = true := by decide
example : validMerge (zeroRadius, (twoHeights, parallelGap, parallelGap)) = false := by
  rw [← validMergeScan_eq_validMerge]
  decide

example : validPair (twoHeights, largeIndex, ordinaryGap) = false := by decide
example : validPair (twoHeights, badLeft, ordinaryGap) = false := by decide
example : validPair (twoHeights, ordinaryGap, badRight) = false := by decide
example : validPair (twoHeights, ([[true], [false]], [[(0, 0)]]), ordinaryGap) = false := by
  decide
example : validPair ([zeroRadius], ([[false], [false]], []), ordinaryGap) = false := by decide
example : validPair (twoHeights, ([[false], [false]], []), ordinaryGap) = false := by decide
example : validReeb ((true, 1, 2), (twoHeights, ordinaryGap, ordinaryGap)) = false := by
  decide

end TDA.Reeb.Complexity
