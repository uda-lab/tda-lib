import TDA.Reeb.Complexity.Wire
import TDA.Reeb.Complexity.Cells
import TDA.Reeb.Complexity.CellShifts
import TDA.Reeb.Complexity.CellEnumeration
import TDAFrontier.Reeb.Complexity.EncodingBase
import Cslib.Computability.Encoding.Basic
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup

set_option autoImplicit false

open Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

/-- Bottom or a pair of endpoint positions in the sentinel-extended height list. -/
abbrev CellCode := Option (ℕ × ℕ)

/-- Encode a cell with an explicit option tag. -/
def encCellCode : CellCode ↪ List Bool :=
  Cslib.Encoding.encOption (encProd encNat encNat)

@[simp] theorem encCellCode_none : encCellCode none = [false] :=
  Cslib.Encoding.encOption_none _

@[simp] theorem encCellCode_some (p : ℕ × ℕ) :
    encCellCode (some p) = true :: encProd encNat encNat p :=
  Cslib.Encoding.encOption_some _ _

/-- Forget the finite bounds from a semantic cell's endpoint positions. -/
def cellToCode {n : ℕ} (c : Cell n) : CellCode :=
  c.map (fun p => (p.val.1.val, p.val.2.val))

private def cellCodeTag (c : CellCode) : Unit ⊕ (ℕ × ℕ) :=
  c.elim (Sum.inl ()) Sum.inr

private theorem encCellCode_eq_tag (c : CellCode) :
    encCellCode c = encSum encUnit (encProd encNat encNat) (cellCodeTag c) := by
  cases c with
  | none => simp [cellCodeTag, encCellCode]
  | some p => simp [cellCodeTag, encCellCode]

/-- The absent cell is the left tagged constructor under the explicit cell encoding. -/
theorem cellCode_none_poly :
    ComputableInPolyTime (fun _ : Unit => (none : CellCode)) encUnit encCellCode := by
  refine (ComputableInPolyTime.sumInl encUnit (encProd encNat encNat)).of_enc_eq ?_
  intro u
  cases u
  rfl

/-- A non-bottom cell is the right tagged constructor under the explicit cell encoding. -/
theorem cellCode_some_poly :
    ComputableInPolyTime (some : ℕ × ℕ → CellCode)
      (encProd encNat encNat) encCellCode := by
  exact (ComputableInPolyTime.sumInr encUnit (encProd encNat encNat)).of_enc_eq
    (fun _ => rfl)

/-- Eliminate the explicit cell tag, charging the selected branch through `sumElim`. -/
theorem cellCodeElim_poly {γ : Type} {encγ : γ ↪ List Bool}
    {left : Unit → γ} {right : (ℕ × ℕ) → γ}
    (hl : ComputableInPolyTime left encUnit encγ)
    (hr : ComputableInPolyTime right (encProd encNat encNat) encγ) :
    ComputableInPolyTime (fun c : CellCode => c.elim (left ()) right)
      encCellCode encγ := by
  have hs := ComputableInPolyTime.sumElim hl hr
  have hc : ComputableInPolyTime (fun c : CellCode =>
      (cellCodeTag c).elim left right) encCellCode encγ := by
    obtain ⟨T, S, hT, hS, hm⟩ := hs.exists_computableInO
    obtain ⟨ct, dt, htime⟩ := hT.exists_le
    obtain ⟨cs, ds, hspace⟩ := hS.exists_le
    have hT' : PolyBounded (fun c : CellCode => (encCellCode c).length)
        (fun c => T (cellCodeTag c)) :=
      PolyBounded.of_forall_le ct dt (fun c => by
        rw [encCellCode_eq_tag]
        exact htime (cellCodeTag c))
    have hS' : PolyBounded (fun c : CellCode => (encCellCode c).length)
        (fun c => S (cellCodeTag c)) :=
      PolyBounded.of_forall_le cs ds (fun c => by
        rw [encCellCode_eq_tag]
        exact hspace (cellCodeTag c))
    exact (hm.of_encIn_eq cellCodeTag (fun c => (encCellCode_eq_tag c).symm)).computableInPolyTime
      hT' hS'
  have heq : (fun c : CellCode => c.elim (left ()) right) =
      (fun c => (cellCodeTag c).elim left right) := by
    funext c
    cases c <;> rfl
  rw [heq]
  exact hc

/-- Eliminate a computed cell code by branches that also read the input. -/
theorem cellCodeElimWithInput_poly {γ δ : Type} {encIn : γ ↪ List Bool} {encOut : δ ↪ List Bool}
    {value : γ → CellCode} {left : γ → δ} {right : γ → ℕ × ℕ → δ}
    (hv : ComputableInPolyTime value encIn encCellCode)
    (hl : ComputableInPolyTime left encIn encOut)
    (hr : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => right p.1 p.2)
      (encProd encIn (encProd encNat encNat)) encOut) :
    ComputableInPolyTime (fun x => (value x).elim (left x) (right x)) encIn encOut := by
  have htag : ComputableInPolyTime cellCodeTag encCellCode
      (encSum encUnit (encProd encNat encNat)) :=
    ComputableInPolyTime.of_eq fun c => (encCellCode_eq_tag c).symm
  have h := ComputableInPolyTime.sumElimWithInput (left := fun x (_ : Unit) => left x)
    (htag.comp hv) (hl.comp (ComputableInPolyTime.fst encIn encUnit)) hr
  exact h.of_enc_eq fun x => by
    cases hx : value x <;> simp [cellCodeTag, hx]

/-- Every height of an accepted grid is a valid fraction. -/
theorem fractionValid_of_validGrid {hs : List FractionCode} (h : validGrid hs = true)
    {a : FractionCode} (ha : a ∈ hs) : fractionValid a = true := by
  have hall : hs.all fractionValid = true := by
    unfold validGrid at h
    cases h' : hs.all fractionValid <;> simp_all
  exact List.all_eq_true.mp hall a ha

/-- An accepted radius is a valid fraction. -/
theorem fractionValid_of_validRadius {rc : FractionCode} (h : validRadius rc = true) :
    fractionValid rc = true := by
  simp only [fractionValid, validRadius] at h ⊢
  simp_all

private def aroundCandidates (hs : List FractionCode) (rc : FractionCode) :
    List FractionCode :=
  hs ++ hs.map (fun h => shiftFraction (h, (rc, true))) ++
    hs.map (fun h => shiftFraction (h, (rc, false)))

private def cellPairsAt (m : ℕ) : List CellCode :=
  (List.range m).flatMap fun i =>
    ((List.range m).filter (fun j => decide (i < j))).map (fun j => some (i, j))

/-- A read grid level is the rational value of its raw height. -/
theorem GridRead.value_at {n : ℕ} {hs : List FractionCode} {g : Grid n}
    (hg : GridRead hs g) (i : Fin (n + 1)) :
    fractionValue (hs.getD i.val (false, 0, 1)) = g.q i := by
  have hread := hg.2
  unfold WireFraction.readGrid at hread
  split at hread
  · injection hread with hgrid
    have hi := congrArg (fun g : Grid n => g.q i) hgrid
    change fractionValue (hs.getD i.val (false, 0, 1)) = g.q i
    exact hi
  · simp at hread

/-- A read radius is the rational value of its raw code. -/
theorem readRadius_value {rc : FractionCode} {r : Radius}
    (hr : WireFraction.readRadius rc = some r) : fractionValue rc = r.val := by
  unfold WireFraction.readRadius at hr
  split at hr
  · injection hr with hradius
    have hv := congrArg Subtype.val hradius
    change fractionValue rc = r.val
    exact hv
  · simp at hr

private theorem GridRead.map_values {n : ℕ} {hs : List FractionCode} {g : Grid n}
    (hg : GridRead hs g) :
    hs.map fractionValue = (List.finRange (n + 1)).map g.q := by
  apply List.ext_getElem
  · simp [hg.1]
  · intro i hi₁ hi₂
    have hi : i < n + 1 := by simpa using hi₂
    have hiHs : i < hs.length := by simpa only [List.length_map] using hi₁
    have hiFR : i < (List.finRange (n + 1)).length := by simpa using hi₂
    have hvalue := GridRead.value_at hg ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ hiHs] at hvalue
    have hfin : (List.finRange (n + 1))[i]'hiFR = ⟨i, hi⟩ := by
      apply Fin.ext
      simp [List.getElem_finRange]
    simp only [List.getElem_map]
    rw [hfin]
    exact hvalue

private theorem aroundCandidates_valid {hs : List FractionCode} {rc : FractionCode}
    {n : ℕ} {g : Grid n} {r : Radius} (hg : GridRead hs g)
    (hr : WireFraction.readRadius rc = some r) :
    ∀ c ∈ aroundCandidates hs rc, fractionValid c = true := by
  have hgrid : validGrid hs = true := (validGrid_spec hs).2 ⟨n, g, hg⟩
  have hvalid : ∀ a ∈ hs, fractionValid a = true := fun _ => fractionValid_of_validGrid hgrid
  have hrcvalid : fractionValid rc = true :=
    fractionValid_of_validRadius ((validRadius_spec rc).2 ⟨r, hr⟩)
  intro c hc
  simp only [aroundCandidates, List.mem_append, List.mem_map] at hc
  rcases hc with hleft | hplus
  · rcases hleft with hbase | hminus
    · exact hvalid c hbase
    · obtain ⟨a, ha, rfl⟩ := hminus
      exact shiftFraction_valid true (hvalid a ha) hrcvalid
  · obtain ⟨a, ha, rfl⟩ := hplus
    exact shiftFraction_valid false (hvalid a ha) hrcvalid

private def aroundGridValues {n : ℕ} (g : Grid n) (r : Radius) : List ℚ :=
  let qs := (List.finRange (n + 1)).map g.q
  qs ++ qs.map (fun q => q - r.val) ++ qs.map (fun q => q + r.val)

private theorem aroundCandidates_values {hs : List FractionCode} {rc : FractionCode}
    {n : ℕ} {g : Grid n} {r : Radius} (hg : GridRead hs g)
    (hr : WireFraction.readRadius rc = some r) :
    (aroundCandidates hs rc).map fractionValue = aroundGridValues g r := by
  have hgrid : validGrid hs = true := (validGrid_spec hs).2 ⟨n, g, hg⟩
  have hvalid : ∀ a ∈ hs, fractionValid a = true := fun _ => fractionValid_of_validGrid hgrid
  have hrc : fractionValid rc = true :=
    fractionValid_of_validRadius ((validRadius_spec rc).2 ⟨r, hr⟩)
  have hminus : hs.map (fun h => fractionValue (shiftFraction (h, (rc, true)))) =
      (hs.map fractionValue).map (fun q => q - r.val) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro h hh
    rw [shiftFraction_value true (hvalid h hh) hrc]
    simp [readRadius_value hr]
  have hplus : hs.map (fun h => fractionValue (shiftFraction (h, (rc, false)))) =
      (hs.map fractionValue).map (fun q => q + r.val) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro h hh
    rw [shiftFraction_value false (hvalid h hh) hrc]
    simp [readRadius_value hr]
  have hminus' : hs.map (fractionValue ∘ fun h => shiftFraction (h, (rc, true))) =
      (hs.map fractionValue).map (fun q => q - r.val) := by
    exact hminus
  have hplus' : hs.map (fractionValue ∘ fun h => shiftFraction (h, (rc, false))) =
      (hs.map fractionValue).map (fun q => q + r.val) := by
    exact hplus
  simp only [aroundCandidates, List.map_append, List.map_map]
  rw [hminus', hplus', GridRead.map_values hg]
  rfl

private theorem aroundGridValues_mem {n : ℕ} (g : Grid n) (r : Radius) (q : ℚ) :
    q ∈ aroundGridValues g r ↔
      (q : ℝ) ∈ Set.range (around g r).2.real.value := by
  have hvalues : q ∈ aroundGridValues g r ↔
      ∃ i : Fin (n + 1), q = g.q i ∨ q = g.q i - r.val ∨ q = g.q i + r.val := by
    simp [aroundGridValues, List.mem_append, List.mem_map, eq_comm, ← exists_or]
  have hreal : (q : ℝ) ∈ Set.range (around g r).2.real.value ↔
      ∃ i : Fin (n + 1), q = g.q i ∨ q = g.q i - r.val ∨ q = g.q i + r.val := by
    rw [around_range, Set.mem_union, g.real.mem_range_shifted_iff]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi | hi⟩)
      · refine ⟨i, Or.inl ?_⟩
        have hi' : (g.q i : ℝ) = (q : ℝ) := by
          simpa only [Grid.real_value] using hi
        exact_mod_cast hi'.symm
      · refine ⟨i, Or.inr (Or.inl ?_)⟩
        have hi' : (q : ℝ) = (g.q i : ℝ) - (r.val : ℝ) := by
          simpa only [Grid.real_value, coe_eps] using hi
        exact_mod_cast hi'
      · refine ⟨i, Or.inr (Or.inr ?_)⟩
        have hi' : (q : ℝ) = (g.q i : ℝ) + (r.val : ℝ) := by
          simpa only [Grid.real_value, coe_eps] using hi
        exact_mod_cast hi'
    · rintro ⟨i, h | h | h⟩
      · refine Or.inl ⟨i, ?_⟩
        have hh : (g.q i : ℝ) = (q : ℝ) := by exact_mod_cast h.symm
        simpa only [Grid.real_value] using hh
      · refine Or.inr ⟨i, Or.inl ?_⟩
        have hh : (q : ℝ) = (g.q i : ℝ) - (r.val : ℝ) := by exact_mod_cast h
        simpa only [Grid.real_value, coe_eps] using hh
      · refine Or.inr ⟨i, Or.inr ?_⟩
        have hh : (q : ℝ) = (g.q i : ℝ) + (r.val : ℝ) := by exact_mod_cast h
        simpa only [Grid.real_value, coe_eps] using hh
  exact hvalues.trans hreal.symm

private theorem aroundCode_values_sorted {hs : List FractionCode} {rc : FractionCode}
    (hc : ∀ a ∈ aroundCandidates hs rc, fractionValid a = true) :
    ((((aroundCandidates hs rc).insertionSort
      (fun a b => fractionLE (a, b) = true)).eraseDupsBy
      (fun a b => fractionEq (a, b))).map fractionValue).SortedLT := by
  let candidates := aroundCandidates hs rc
  let sorted := candidates.insertionSort (fun a b => fractionLE (a, b) = true)
  let output := sorted.eraseDupsBy (fun a b => fractionEq (a, b))
  have hmap : sorted.map fractionValue =
      (candidates.map fractionValue).insertionSort (fun a b => a ≤ b) := by
    dsimp [sorted, candidates]
    apply List.map_insertionSort
    intro a ha b hb
    rw [fractionLE_spec (hc a ha) (hc b hb)]
    simp
  have hsorted : (sorted.map fractionValue).SortedLE := by
    rw [hmap]
    exact List.sortedLE_insertionSort
  have hsortedValid : ∀ a ∈ sorted, fractionValid a = true := by
    intro a ha
    exact hc a ((List.mem_insertionSort _).1 ha)
  have hpairEq := List.pairwise_eraseDupsBy (r := fun a b => fractionEq (a, b)) sorted
  have hpairNe : output.Pairwise (fun a b => fractionValue a ≠ fractionValue b) := by
    apply hpairEq.imp_of_mem
    intro a b ha hb hrel
    have hva := hsortedValid a (List.eraseDupsBy_sublist.subset ha)
    have hvb := hsortedValid b (List.eraseDupsBy_sublist.subset hb)
    rw [fractionEq_spec hvb hva] at hrel
    have hne : fractionValue b ≠ fractionValue a := of_decide_eq_false hrel
    exact fun hab => hne hab.symm
  have hvalueNodup : (output.map fractionValue).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    rw [List.pairwise_map]
    exact hpairNe
  have hsub : List.Sublist (output.map fractionValue) (sorted.map fractionValue) := by
    apply List.Sublist.map fractionValue
    exact List.eraseDupsBy_sublist
  have hvalueLE : (output.map fractionValue).SortedLE :=
    List.sortedLE_iff_pairwise.mpr (List.Pairwise.sublist hsub hsorted.pairwise)
  exact hvalueLE.sortedLT_of_nodup hvalueNodup

private theorem eraseDupsBy_fractionValue_mem (l : List FractionCode)
    (hv : ∀ a ∈ l, fractionValid a = true) (q : ℚ) :
    q ∈ (l.eraseDupsBy (fun a b => fractionEq (a, b))).map fractionValue ↔
      q ∈ l.map fractionValue := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, hq⟩
    exact ⟨a, List.eraseDupsBy_sublist.subset ha, hq⟩
  · rintro ⟨a, ha, hq⟩
    obtain ⟨b, hb, hab | hrel⟩ :=
      List.exists_mem_eraseDupsBy (r := fun a b => fractionEq (a, b)) ha
    · rw [hab] at hq
      exact ⟨b, hb, hq⟩
    · have hvalidb := hv b (List.eraseDupsBy_sublist.subset hb)
      rw [fractionEq_spec (hv a ha) hvalidb] at hrel
      exact ⟨b, hb, (of_decide_eq_true hrel).symm.trans hq⟩

private theorem aroundCode_values_mem {hs : List FractionCode} {rc : FractionCode}
    (hc : ∀ a ∈ aroundCandidates hs rc, fractionValid a = true) (q : ℚ) :
    q ∈ (((aroundCandidates hs rc).insertionSort
      (fun a b => fractionLE (a, b) = true)).eraseDupsBy
      (fun a b => fractionEq (a, b))).map fractionValue ↔
      q ∈ (aroundCandidates hs rc).map fractionValue := by
  let candidates := aroundCandidates hs rc
  let sorted := candidates.insertionSort (fun a b => fractionLE (a, b) = true)
  have hvalidSorted : ∀ a ∈ sorted, fractionValid a = true := by
    intro a ha
    exact hc a ((List.mem_insertionSort _).mp ha)
  have hdedup := eraseDupsBy_fractionValue_mem sorted hvalidSorted q
  have hperm : sorted.Perm candidates := List.perm_insertionSort _ _
  have hmapPerm : q ∈ sorted.map fractionValue ↔ q ∈ candidates.map fractionValue := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨a, ha, hq⟩
      exact ⟨a, hperm.mem_iff.mp ha, hq⟩
    · rintro ⟨a, ha, hq⟩
      exact ⟨a, hperm.mem_iff.mpr ha, hq⟩
  exact hdedup.trans hmapPerm

/-- Expand each valid height by the radius in both directions, then sort and quotient equal
rational values. Invalid grids and radii have no expansion. -/
def aroundCode (hs : List FractionCode) (rc : FractionCode) : List FractionCode :=
  if validGrid hs && validRadius rc then
    ((aroundCandidates hs rc).insertionSort (fun a b => fractionLE (a, b) = true)).eraseDupsBy
      (fun a b => fractionEq (a, b))
  else []

/-- A valid wire grid and radius expand to the same ordered grid as `around`. -/
theorem aroundCode_gridRead {n : ℕ} {hs : List FractionCode} {g : Grid n}
    {rc : FractionCode} {r : Radius} (hg : GridRead hs g)
    (hr : WireFraction.readRadius rc = some r) :
    GridRead (aroundCode hs rc) (around g r).2 := by
  have hgrid : validGrid hs = true := (validGrid_spec hs).2 ⟨n, g, hg⟩
  have hradius : validRadius rc = true := (validRadius_spec rc).2 ⟨r, hr⟩
  have hcandidates : ∀ a ∈ aroundCandidates hs rc, fractionValid a = true :=
    aroundCandidates_valid hg hr
  let target := (around g r).2
  let m := (around g r).1
  let targetValues := (List.finRange (m + 1)).map target.q
  let sorted := (aroundCandidates hs rc).insertionSort
    (fun a b => fractionLE (a, b) = true)
  let output := sorted.eraseDupsBy (fun a b => fractionEq (a, b))
  have htargetMem (q : ℚ) :
      q ∈ targetValues ↔ (q : ℝ) ∈ Set.range target.real.value := by
    simp [targetValues, target, Grid.real_value, eq_comm]
  have hsupport (q : ℚ) : q ∈ output.map fractionValue ↔ q ∈ targetValues := by
    calc
      q ∈ output.map fractionValue ↔ q ∈ (aroundCandidates hs rc).map fractionValue := by
        simpa [output, sorted] using aroundCode_values_mem hcandidates q
      _ ↔ q ∈ aroundGridValues g r := by rw [aroundCandidates_values hg hr]
      _ ↔ (q : ℝ) ∈ Set.range target.real.value := by
        simpa [target] using aroundGridValues_mem g r q
      _ ↔ q ∈ targetValues := (htargetMem q).symm
  have houtputSorted : (output.map fractionValue).SortedLT := by
    simpa [output, sorted] using aroundCode_values_sorted hcandidates
  have htargetSorted : targetValues.SortedLT := by
    apply List.sortedLT_iff_pairwise.mpr
    exact (List.sortedLT_finRange (m + 1)).pairwise.map target.q
      (fun i j hij => target.increasing hij)
  have hvalues : output.map fractionValue = targetValues :=
    houtputSorted.eq_of_mem_iff htargetSorted hsupport
  have hlength : output.length = m + 1 := by
    have h := congrArg List.length hvalues
    simpa [targetValues] using h
  have hpoint (i : Fin (m + 1)) :
      fractionValue (output.getD i.val (false, 0, 1)) = target.q i := by
    have hiOut : i.val < output.length := by omega
    have hiOutValues : i.val < (output.map fractionValue).length := by
      simpa only [List.length_map] using hiOut
    have hiTarget : i.val < targetValues.length := by
      simp only [targetValues, List.length_map, List.length_finRange]
      omega
    have h := congrArg (fun xs : List ℚ => xs.getD i.val 0) hvalues
    rw [List.getD_eq_getElem _ _ hiOutValues,
      List.getD_eq_getElem _ _ hiTarget, List.getElem_map, List.getElem_map] at h
    have hiFin : i.val < (List.finRange (m + 1)).length := by
      simpa only [List.length_finRange] using i.isLt
    have hfin : (List.finRange (m + 1))[i.val]'hiFin = i := by
      apply Fin.ext
      simp [List.getElem_finRange]
    rw [hfin] at h
    rw [List.getD_eq_getElem _ _ hiOut]
    exact h
  have hvalidOutput : ∀ a ∈ output, fractionValid a = true := by
    intro a ha
    exact hcandidates a ((List.mem_insertionSort _).mp
      (List.eraseDupsBy_sublist.subset ha))
  have hvalidAt (i : Fin (m + 1)) :
      fractionValid (output.getD i.val (false, 0, 1)) = true := by
    have hi : i.val < output.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact hvalidOutput _ (List.getElem_mem hi)
  have hadjacent : ∀ i ∈ List.range (output.length - 1),
      fractionLT (output.getD i (false, 0, 1), output.getD (i + 1) (false, 0, 1)) = true := by
    intro i hi
    have hi' : i < m := by
      have hmem := List.mem_range.mp hi
      rw [hlength] at hmem
      omega
    let e : Fin m := ⟨i, hi'⟩
    have hleft := hpoint e.castSucc
    have hright := hpoint e.succ
    have hargs : (output.getD i (false, 0, 1), output.getD (i + 1) (false, 0, 1)) =
        (output.getD e.castSucc.val (false, 0, 1),
          output.getD e.succ.val (false, 0, 1)) := by
      simp [e]
    rw [hargs, fractionLT_spec (hvalidAt e.castSucc) (hvalidAt e.succ), hleft, hright]
    exact decide_eq_true (target.increasing (Fin.castSucc_lt_succ (i := e)))
  have hall : output.all fractionValid = true := List.all_eq_true.mpr hvalidOutput
  have hscan : (List.range (output.length - 1)).all
      (fun i => fractionLT (output.getD i (false, 0, 1),
        output.getD (i + 1) (false, 0, 1))) = true :=
    List.all_eq_true.mpr hadjacent
  have hnotempty : output.isEmpty = false := by
    cases h : output.isEmpty <;> simp_all
  have hvalidOutputGrid : validGrid output = true := by
    unfold validGrid
    rw [hnotempty, hall, hscan]
    rfl
  obtain ⟨m', decoded, hdecoded⟩ := (validGrid_spec output).mp hvalidOutputGrid
  have hm : m' = m := by
    have hdecodedLength := hdecoded.1
    rw [hlength] at hdecodedLength
    omega
  subst m'
  have hdecodedEq : decoded = target := by
    cases decoded with
    | mk decodedQ decodedIncreasing =>
      have hq : decodedQ = target.q := by
        funext i
        exact (GridRead.value_at hdecoded i).symm.trans (hpoint i)
      subst decodedQ
      have hp : decodedIncreasing = target.increasing := Subsingleton.elim _ _
      subst decodedIncreasing
      rfl
  have hdecodedTarget : GridRead output target := by simpa [hdecodedEq] using hdecoded
  have houtput : aroundCode hs rc = output := by
    unfold aroundCode
    rw [hgrid, hradius]
    rfl
  rw [houtput]
  exact hdecodedTarget

private theorem aroundCode_mem_candidates {hs : List FractionCode} {rc c : FractionCode}
    (hc : c ∈ aroundCode hs rc) : c ∈ aroundCandidates hs rc := by
  by_cases hvalid : validGrid hs = true ∧ validRadius rc = true
  · have hc' : c ∈
        ((aroundCandidates hs rc).insertionSort
          (fun a b => fractionLE (a, b) = true)).eraseDupsBy
          (fun a b => fractionEq (a, b)) := by
      simpa [aroundCode, hvalid] using hc
    exact (List.mem_insertionSort _).1 (List.eraseDupsBy_sublist.subset hc')
  · have hempty : aroundCode hs rc = [] := by simp [aroundCode, hvalid]
    rw [hempty] at hc
    simp at hc

private theorem aroundCandidates_source {hs : List FractionCode} {rc c : FractionCode}
    (hc : c ∈ aroundCandidates hs rc) :
    ∃ a ∈ hs, c = a ∨ c = shiftFraction (a, (rc, true)) ∨
      c = shiftFraction (a, (rc, false)) := by
  simp only [aroundCandidates, List.mem_append, List.mem_map] at hc
  rcases hc with hleft | hplus
  · rcases hleft with hbase | hminus
    · exact ⟨c, hbase, Or.inl rfl⟩
    · obtain ⟨a, ha, rfl⟩ := hminus
      exact ⟨a, ha, Or.inr (Or.inl rfl)⟩
  · obtain ⟨a, ha, rfl⟩ := hplus
    exact ⟨a, ha, Or.inr (Or.inr rfl)⟩

private theorem aroundCode_output_fraction_length {hs : List FractionCode}
    {rc c : FractionCode} (hc : c ∈ aroundCode hs rc) :
    ∃ a ∈ hs, (encFraction c).length ≤
      3 * ((encFraction a).length + (encFraction rc).length) := by
  obtain ⟨a, ha, hcase⟩ := aroundCandidates_source (aroundCode_mem_candidates hc)
  rcases hcase with hbase | hminus | hplus
  · subst c
    exact ⟨a, ha, by omega⟩
  · subst c
    exact ⟨a, ha, shiftFraction_encFraction_length_le a rc true⟩
  · subst c
    exact ⟨a, ha, shiftFraction_encFraction_length_le a rc false⟩

private theorem aroundCode_denominator_form {hs : List FractionCode}
    {rc c : FractionCode} (hgrid : validGrid hs = true)
    (hradius : validRadius rc = true) (hc : c ∈ aroundCode hs rc) :
    ∃ a ∈ hs, ∃ k ≤ 1, c.2.2 = a.2.2 * rc.2.2 ^ k := by
  obtain ⟨a, ha, hcase⟩ := aroundCandidates_source (aroundCode_mem_candidates hc)
  have haValid : fractionValid a = true := fractionValid_of_validGrid hgrid ha
  have hrValid : fractionValid rc = true := fractionValid_of_validRadius hradius
  rcases hcase with hbase | hminus | hplus
  · subst c
    exact ⟨a, ha, 0, by omega, by simp⟩
  · subst c
    refine ⟨a, ha, 1, by omega, ?_⟩
    simp [shiftFraction, haValid, hrValid]
  · subst c
    refine ⟨a, ha, 1, by omega, ?_⟩
    simp [shiftFraction, haValid, hrValid]

private theorem aroundCode_valid {hs : List FractionCode} {rc : FractionCode}
    (hgrid : validGrid hs = true) (hradius : validRadius rc = true) :
    validGrid (aroundCode hs rc) = true := by
  obtain ⟨n, g, hg⟩ := (validGrid_spec hs).mp hgrid
  obtain ⟨r, hr⟩ := (validRadius_spec rc).mp hradius
  exact (validGrid_spec (aroundCode hs rc)).2
    ⟨(around g r).1, (around g r).2, aroundCode_gridRead hg hr⟩

/-- Each height of two nested expansions has encoded length linear in one input height and the
radius. -/
theorem aroundCode_twice_output_fraction_length {hs : List FractionCode}
    {rc c : FractionCode} (hc : c ∈ aroundCode (aroundCode hs rc) rc) :
    ∃ a ∈ hs, (encFraction c).length ≤
      9 * (encFraction a).length + 12 * (encFraction rc).length := by
  obtain ⟨b, hb, hcb⟩ := aroundCode_output_fraction_length hc
  obtain ⟨a, ha, hba⟩ := aroundCode_output_fraction_length hb
  exact ⟨a, ha, by omega⟩

/-- Each denominator of two nested expansions is one input denominator times at most two factors
of the radius denominator. -/
theorem aroundCode_twice_denominator_form {hs : List FractionCode}
    {rc c : FractionCode} (hgrid : validGrid hs = true)
    (hradius : validRadius rc = true) (hc : c ∈ aroundCode (aroundCode hs rc) rc) :
    ∃ a ∈ hs, ∃ k ≤ 2, c.2.2 = a.2.2 * rc.2.2 ^ k := by
  have hfirst : validGrid (aroundCode hs rc) = true := aroundCode_valid hgrid hradius
  obtain ⟨b, hb, k₂, hk₂, hcb⟩ :=
    aroundCode_denominator_form hfirst hradius hc
  obtain ⟨a, ha, k₁, hk₁, hba⟩ :=
    aroundCode_denominator_form hgrid hradius hb
  refine ⟨a, ha, k₁ + k₂, by omega, ?_⟩
  rw [hcb, hba, Nat.mul_assoc, ← Nat.pow_add]

/-- List every tagged cell in bottom-first lexicographic endpoint order on a valid grid. -/
def cellCodes (hs : List FractionCode) : List CellCode :=
  if validGrid hs then none :: cellPairsAt (hs.length - 1 + 3) else []

private theorem aroundCandidates_length (hs : List FractionCode) (rc : FractionCode) :
    (aroundCandidates hs rc).length = 3 * hs.length := by
  simp [aroundCandidates]
  omega

/-- One expansion returns at most three heights for each input height. -/
theorem aroundCode_length_le (hs : List FractionCode) (rc : FractionCode) :
    (aroundCode hs rc).length ≤ 3 * hs.length := by
  unfold aroundCode
  split
  · exact List.eraseDupsBy_sublist.length_le.trans
      ((List.length_insertionSort _ _).trans (aroundCandidates_length hs rc)).le
  · simp

private theorem aroundCandidates_poly :
    ComputableInPolyTime
      (fun p : List FractionCode × FractionCode => aroundCandidates p.1 p.2)
      (encProd (encList encFraction) encFraction) (encList encFraction) := by
  let encIn := encProd (encList encFraction) encFraction
  have hhs : ComputableInPolyTime (fun p : List FractionCode × FractionCode => p.1)
      encIn (encList encFraction) := ComputableInPolyTime.fst _ _
  have hminusArg : ComputableInPolyTime
      (fun p : (List FractionCode × FractionCode) × FractionCode =>
        (p.2, (p.1.2, true)))
      (encProd encIn encFraction) (encProd encFraction (encProd encFraction encBool)) := by
    fun_prop
  have hplusArg : ComputableInPolyTime
      (fun p : (List FractionCode × FractionCode) × FractionCode =>
        (p.2, (p.1.2, false)))
      (encProd encIn encFraction) (encProd encFraction (encProd encFraction encBool)) := by
    fun_prop
  have hminusStep : ComputableInPolyTime
      (fun p : (List FractionCode × FractionCode) × FractionCode =>
        shiftFraction (p.2, (p.1.2, true)))
      (encProd encIn encFraction) encFraction := shiftFraction_poly.comp hminusArg
  have hplusStep : ComputableInPolyTime
      (fun p : (List FractionCode × FractionCode) × FractionCode =>
        shiftFraction (p.2, (p.1.2, false)))
      (encProd encIn encFraction) encFraction := shiftFraction_poly.comp hplusArg
  have hminus := ComputableInPolyTime.mapWithInput
    (f := fun p h => shiftFraction (h, (p.2, true))) hhs hminusStep
  have hplus := ComputableInPolyTime.mapWithInput
    (f := fun p h => shiftFraction (h, (p.2, false))) hhs hplusStep
  have happend := (ComputableInPolyTime.listAppend encFraction).comp (hhs.prod hminus)
  have hresult := (ComputableInPolyTime.listAppend encFraction).comp (happend.prod hplus)
  exact hresult.of_enc_eq fun p => by
    simp [aroundCandidates, List.append_assoc]

private theorem cellPairsAt_poly :
    ComputableInPolyTime cellPairsAt encUnary (encList encCellCode) := by
  have houter : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.range p.1).filter (fun j => decide (p.2 < j))).map (fun j => some (p.2, j)))
      (encProd encUnary encUnary) (encList encCellCode) := by
    let encIn := encProd encUnary encUnary
    have hfirst : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
        (encProd encUnary encUnary) encUnary := ComputableInPolyTime.fst _ _
    have hrange := ComputableInPolyTime.range.comp hfirst
    have hleft : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
        (encProd encIn encUnary) encUnary := by
      fun_prop
    have hright : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
        (encProd encIn encUnary) encUnary := by
      fun_prop
    have htest : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => decide (p.1.2 < p.2))
        (encProd encIn encUnary) encBool := by
      simpa [Function.comp_def] using ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hleft)
        (ComputableInPolyTime.unary_to_binary.comp hright)
    have hfiltered := ComputableInPolyTime.filterWithInput
      (test := fun p j => decide (p.2 < j)) hrange htest
    have hpair : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.2, p.2))
        (encProd encIn encUnary) (encProd encNat encNat) := by
      fun_prop
    have hsome := cellCode_some_poly.comp hpair
    exact ComputableInPolyTime.mapWithInput hfiltered hsome
  change ComputableInPolyTime
    (fun m => (List.range m).flatMap fun i =>
      ((List.range m).filter (fun j => decide (i < j))).map (fun j => some (i, j)))
    encUnary (encList encCellCode)
  exact ComputableInPolyTime.flatMapWithInput houter hinner

private theorem cellPairsAt_cells (n : ℕ) :
    none :: cellPairsAt (n + 3) = (cells n).map cellToCode := by
  change none :: cellPairsAt (n + 3) =
    (cells n).map (fun c => c.map (fun p => (p.val.1.val, p.val.2.val)))
  simpa [cellPairsAt] using (cells_map_code n).symm

/-- The full tagged-cell enumeration has the stated output encoding. -/
@[fun_prop] theorem cellCodes_poly :
    ComputableInPolyTime cellCodes (encList encFraction) (encList encCellCode) := by
  let encIn := encList encFraction
  have hvalid : ComputableInPolyTime validGrid encIn encBool := validGrid_poly
  have hcount : ComputableInPolyTime (fun hs : List FractionCode => hs.length - 1 + 3)
      encIn encUnary := by
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.length_list encFraction)
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 3)
  have hpairs := cellPairsAt_poly.comp hcount
  have hunit : ComputableInPolyTime (fun _ : List FractionCode => ()) encIn encUnit :=
    ComputableInPolyTime.const ()
  have hnone := cellCode_none_poly.comp hunit
  have hcons := (ComputableInPolyTime.cons encCellCode).comp (hnone.prod hpairs)
  have hempty : ComputableInPolyTime (fun _ : List FractionCode => []) encIn
      (encList encCellCode) := ComputableInPolyTime.const []
  exact ComputableInPolyTime.ite hvalid hcons hempty

/-- The ordered radius expansion computes the corresponding semantic grid. -/
theorem aroundCode_poly :
    ComputableInPolyTime
      (fun p : List FractionCode × FractionCode => aroundCode p.1 p.2)
      (encProd (encList encFraction) encFraction) (encList encFraction) := by
  let encIn := encProd (encList encFraction) encFraction
  have hgrid : ComputableInPolyTime
      (fun p : List FractionCode × FractionCode => validGrid p.1) encIn encBool :=
    validGrid_poly.comp (ComputableInPolyTime.fst _ _)
  have hradius : ComputableInPolyTime
      (fun p : List FractionCode × FractionCode => validRadius p.2) encIn encBool :=
    validRadius_poly.comp (ComputableInPolyTime.snd _ _)
  have hguard := ComputableInPolyTime.bool_and' hgrid hradius
  have hcapturedLE : ComputableInPolyTime
      (fun p : ((List FractionCode × FractionCode) × FractionCode) × FractionCode =>
        decide (fractionLE (p.1.2, p.2) = true))
      (encProd (encProd encIn encFraction) encFraction) encBool := by
    have hpair : ComputableInPolyTime
        (fun p : ((List FractionCode × FractionCode) × FractionCode) × FractionCode =>
          (p.1.2, p.2))
        (encProd (encProd encIn encFraction) encFraction)
        (encProd encFraction encFraction) := by
      fun_prop
    exact (fractionLE_poly.comp hpair).of_enc_eq fun p => by
      cases h : fractionLE (p.1.2, p.2) <;> simp [h]
  let rel : (List FractionCode × FractionCode) → FractionCode → FractionCode → Prop :=
    fun _ a b => fractionLE (a, b) = true
  have hsort := ComputableInPolyTime.insertionSortWithInput
    (list := fun p : List FractionCode × FractionCode => aroundCandidates p.1 p.2)
    (r := rel) aroundCandidates_poly (by simpa [rel] using hcapturedLE)
  have hcapturedEq : ComputableInPolyTime
      (fun p : ((List FractionCode × FractionCode) × FractionCode) × FractionCode =>
        fractionEq (p.1.2, p.2))
      (encProd (encProd encIn encFraction) encFraction) encBool := by
    have hpair : ComputableInPolyTime
        (fun p : ((List FractionCode × FractionCode) × FractionCode) × FractionCode =>
          (p.1.2, p.2))
        (encProd (encProd encIn encFraction) encFraction)
        (encProd encFraction encFraction) := by
      fun_prop
    exact fractionEq_poly.comp hpair
  let eqRel : (List FractionCode × FractionCode) → FractionCode → FractionCode → Bool :=
    fun _ a b => fractionEq (a, b)
  have hdedup := ComputableInPolyTime.eraseDupsByWithInput (r := eqRel) hsort
    (by simpa [eqRel] using hcapturedEq)
  have hempty : ComputableInPolyTime (fun _ : List FractionCode × FractionCode => [])
      encIn (encList encFraction) := ComputableInPolyTime.const []
  have hrun := ComputableInPolyTime.ite hguard hdedup hempty
  simpa only [aroundCode] using hrun

/-- On a successfully read grid, cell-code enumeration agrees with the semantic cells. -/
theorem cellCodes_gridRead {n : ℕ} {hs : List FractionCode} {g : Grid n}
    (hg : GridRead hs g) :
    cellCodes hs = (cells n).map cellToCode := by
  have hvalid : validGrid hs = true :=
    (validGrid_spec hs).2 ⟨n, g, hg⟩
  have hlen : hs.length - 1 = n := by
    have h := hg.1
    omega
  simp [cellCodes, hvalid, hlen, cellPairsAt_cells]

/-- The output cell-code count is bounded quadratically by the height-list length. -/
theorem cellCodes_length_le {n : ℕ} {hs : List FractionCode} {g : Grid n}
    (hg : GridRead hs g) :
    (cellCodes hs).length ≤ 1 + (hs.length + 2)^2 := by
  rw [cellCodes_gridRead hg, List.length_map]
  calc
    (cells n).length ≤ 1 + (n + 3)^2 := cells_length_le n
    _ = 1 + (hs.length + 2)^2 := by rw [hg.1]

end TDA.Reeb.Complexity
