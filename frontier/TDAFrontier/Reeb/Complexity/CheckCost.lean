import TDA.Reeb.Complexity.Verifier
import TDAFrontier.Reeb.Complexity.TokenEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! # Machine cost of the Reeb verifier

`warshall` closes a square Boolean matrix under the pivots `0, …, t - 1` of the core
reachability table. The size of every intermediate matrix is bounded by the input, so the whole
iteration has a polynomial-time machine certificate. `reachInit` writes the initial matrices of
both diagrams of a raw code on one cell, and `payload` is the number of table bits that the verifier
expects. `verifyExact` runs the table verifier `checkReeb` on the raw code and witness, through
`rowTest`, `pairTest` and `compositeTest`. -/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

/-- A Boolean matrix as a list of rows. -/
abbrev BoolSquare := List (List Bool)

/-- Boolean matrices as framed lists of framed rows. -/
def encSquare : BoolSquare ↪ List Bool := encList (encList encBool)

/-- One pivot update: entry `(i, j)` becomes true if it was true or if `(i, p)` and `(p, j)` were
true. The output has as many columns as the input has rows. -/
def warshallPivot (M : BoolSquare) (p : ℕ) : BoolSquare := reachStep M p

/-- The matrix after the pivots `0, …, min k M.length - 1`. -/
def warshallPrefix (M : BoolSquare) (k : ℕ) : BoolSquare :=
  (List.range (min k M.length)).foldl warshallPivot M

/-- The matrix after all pivots, or `[]` if some row length differs from the number of rows. -/
def warshall (M : BoolSquare) : BoolSquare :=
  if M.all fun row => decide (row.length = M.length) then warshallPrefix M M.length else []

private def IsSquare (t : ℕ) (M : BoolSquare) : Prop :=
  M.length = t ∧ ∀ row ∈ M, row.length = t

private theorem warshallPivot_square (M : BoolSquare) (p : ℕ) :
    IsSquare M.length (warshallPivot M p) := by
  constructor
  · simp [warshallPivot, reachStep]
  · intro row hrow
    simp only [warshallPivot, reachStep, List.mem_map] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    simp

private theorem encSquare_length {t : ℕ} {M : BoolSquare} (h : IsSquare t M) :
    (encSquare M).length = t * (6 * t + 1) := by
  rw [encSquare, length_encList_of_forall (k := 3 * t), h.1]
  · ring
  · intro row hrow
    rw [length_encList_encBool, h.2 row hrow]

/-- Every prefix of the iteration keeps a square matrix square, with encoded size at most
`t * (6 * t + 1)` for side `t`. -/
theorem warshallPrefix_size (t k : ℕ) (M : BoolSquare) (hM : M.length = t)
    (hrows : ∀ row ∈ M, row.length = t) :
    (warshallPrefix M k).length = t ∧ (∀ row ∈ warshallPrefix M k, row.length = t) ∧
      (encSquare (warshallPrefix M k)).length ≤ t * (6 * t + 1) := by
  have h : IsSquare t (warshallPrefix M k) := by
    unfold warshallPrefix
    generalize List.range (min k M.length) = pivots
    have hsquare : IsSquare t M := ⟨hM, hrows⟩
    clear hM hrows
    induction pivots generalizing M with
    | nil => exact hsquare
    | cons p pivots ih => exact ih _ (hsquare.1 ▸ warshallPivot_square M p)
  exact ⟨h.1, h.2, (encSquare_length h).le⟩

section Reachability

variable {n : ℕ}

/-- On the seed of a cell, the iteration computes the core reachability table for every number of
pivots. -/
theorem warshallPrefix_eq_reachTable (g : Grid n) (L : Layers n) (c : Cell n) (k : ℕ) :
    warshallPrefix (reachSeed g L c) k = reachTable g L c k := by
  have h : (reachSeed g L c).length = (tokens L).length := by simp [reachSeed]
  rw [warshallPrefix, h]
  rfl

/-- On the seed of a cell, the full iteration computes the final core reachability table. -/
theorem warshall_reachTable (g : Grid n) (L : Layers n) (c : Cell n) :
    warshall (reachSeed g L c) = reachTable g L c (tokens L).length := by
  have hsquare : (reachSeed g L c).all
      (fun row => decide (row.length = (reachSeed g L c).length)) = true := by
    simp [reachSeed]
  have h : (reachSeed g L c).length = (tokens L).length := by simp [reachSeed]
  rw [warshall, ite_eq_left hsquare, warshallPrefix_eq_reachTable, h]

end Reachability

private theorem rowCount_poly : ComputableInPolyTime List.length encSquare encUnary :=
  ComputableInPolyTime.length_list (encList encBool)

private theorem reachEntry_poly {γ : Type} {enc : γ ↪ List Bool} {M : γ → BoolSquare}
    {i j : γ → ℕ} (hM : ComputableInPolyTime M enc encSquare)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => reachEntry (M x) (i x) (j x)) enc encBool :=
  ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (encA := encList encBool) hM hi []) hj false

/-- One pivot update is polynomial-time, uniformly in the matrix and the unary pivot. -/
theorem warshallPivot_poly :
    ComputableInPolyTime (fun p : BoolSquare × ℕ => warshallPivot p.1 p.2)
      (encProd encSquare encUnary) encSquare := by
  have hrange := ComputableInPolyTime.range.comp
    (rowCount_poly.comp (ComputableInPolyTime.fst encSquare encUnary))
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encBool)
    (f := fun (q : BoolSquare × ℕ) i => (List.range q.1.length).map fun j =>
      reachEntry q.1 i j || (reachEntry q.1 i q.2 && reachEntry q.1 q.2 j)) hrange ?_
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBool)
    (f := fun (q : (BoolSquare × ℕ) × ℕ) j =>
      reachEntry q.1.1 q.2 j || (reachEntry q.1.1 q.2 q.1.2 && reachEntry q.1.1 q.1.2 j))
    (hrange.comp (ComputableInPolyTime.fst _ encUnary)) ?_
  have houter := ComputableInPolyTime.fst (encProd (encProd encSquare encUnary) encUnary) encUnary
  have hinput := (ComputableInPolyTime.fst (encProd encSquare encUnary) encUnary).comp houter
  have hM := (ComputableInPolyTime.fst encSquare encUnary).comp hinput
  have hp := (ComputableInPolyTime.snd encSquare encUnary).comp hinput
  have hi := (ComputableInPolyTime.snd (encProd encSquare encUnary) encUnary).comp houter
  have hj := ComputableInPolyTime.snd (encProd (encProd encSquare encUnary) encUnary) encUnary
  exact ComputableInPolyTime.bool_or' (reachEntry_poly hM hi hj)
    (ComputableInPolyTime.bool_and' (reachEntry_poly hM hi hp) (reachEntry_poly hM hp hj))

/-- The iteration is polynomial-time, uniformly in the matrix and the unary number of pivots. -/
theorem warshallPrefix_poly :
    ComputableInPolyTime (fun p : BoolSquare × ℕ => warshallPrefix p.1 p.2)
      (encProd encSquare encUnary) encSquare := by
  have hM := ComputableInPolyTime.fst encSquare encUnary
  have hcount := rowCount_poly.comp hM
  have hrows : PolyBounded (fun p : BoolSquare × ℕ => (encProd encSquare encUnary p).length)
      fun p => p.1.length := by
    simpa using hcount.polyBounded_length
  refine (ComputableInPolyTime.foldl_spec (encL := encList encUnary) (step := warshallPivot)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_min' (ComputableInPolyTime.snd encSquare encUnary) hcount))
    hM warshallPivot_poly
    (fun p _ state => state = p.1 ∨ IsSquare p.1.length state)
    (fun _ => Or.inl rfl) ?_
    (size := fun p => (encSquare p.1).length + p.1.length * (6 * p.1.length + 1))
    (hM.polyBounded_length.add (hrows.mul (((PolyBounded.const 6).mul hrows).add
      (PolyBounded.const 1)))) ?_).1
  · rintro p _ state pivot _ (rfl | h)
    · exact Or.inr (warshallPivot_square _ pivot)
    · exact Or.inr (h.1 ▸ warshallPivot_square state pivot)
  · rintro p _ state _ (rfl | h)
    · exact Nat.le_add_right _ _
    · exact (encSquare_length h).le.trans (Nat.le_add_left _ _)

/-- Closing a matrix under all pivots is polynomial-time on every input, square or not. -/
theorem warshall_poly : ComputableInPolyTime warshall encSquare encSquare := by
  have hsquare : ComputableInPolyTime
      (fun M : BoolSquare => M.all fun row => decide (row.length = M.length))
      encSquare encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encList encBool)
      (test := fun (M : BoolSquare) row => decide (row.length = M.length))
      ComputableInPolyTime.id' ?_
    exact ((ComputableInPolyTime.length_list encBool).comp
      (ComputableInPolyTime.snd encSquare (encList encBool))).decide_eq'
        (rowCount_poly.comp (ComputableInPolyTime.fst encSquare (encList encBool)))
  exact ComputableInPolyTime.ite hsquare
    (warshallPrefix_poly.comp (ComputableInPolyTime.id'.prod rowCount_poly))
    (ComputableInPolyTime.const [])

/-! ## Initial reachability matrices of a raw code -/

private def activeCode (c : CellCode) (t : TokenCode) : Bool :=
  c.elim false fun p =>
    if t.1 then decide (p.1 < t.2.1 + 2) && decide (t.2.1 + 1 < p.2)
    else decide (p.1 < t.2.1 + 1) && decide (t.2.1 + 1 < p.2)

private def validCell (levels : ℕ) (c : CellCode) : Bool :=
  c.elim true fun p => decide (p.1 < p.2) && decide (p.2 < levels + 2)

private def seedCode (d : DiagramCode) (c : CellCode) : BoolSquare :=
  (tokenCodes d).map fun s =>
    (tokenCodes d).map fun t =>
      (activeCode c s && activeCode c t) && (decide (s = t) || incidentCode s t)

/-- The initial reachability matrices of the two diagrams on one cell of the decoded grid, or
`([], [])` if the code or the cell is invalid. -/
private def reachInit (p : DecisionCode × CellCode) : BoolSquare × BoolSquare :=
  if validReeb p.1 && validCell p.1.2.1.length p.2 then
    (seedCode p.1.2.2.1 p.2, seedCode p.1.2.2.2 p.2)
  else ([], [])

section Agreement

variable {n : ℕ}

private theorem activeCode_eq (g : Grid n) (L : Layers n) (c : Cell n) (t : Token L) :
    activeCode (cellToCode c) (tokenToCode L t) = activeBit g L c t := by
  rcases c with _ | c
  · rcases t with t | t <;> rfl
  · rcases t with t | t <;> exact (Bool.decide_and _ _).symm

private theorem validCell_cellToCode (c : Cell n) :
    validCell (n + 1) (cellToCode c) = true := by
  rcases c with _ | ⟨⟨i, j⟩, h⟩
  · rfl
  · have hij : i.val < j.val := h
    have hj := j.isLt
    simp only [validCell, cellToCode, Option.map_some, Option.elim_some, Bool.and_eq_true,
      decide_eq_true_eq]
    omega

private theorem seedCode_eq (g : Grid n) {d : DiagramCode} {L : Layers n}
    (h : WireDiagram.read d = some L) (c : Cell n) :
    seedCode d (cellToCode c) = reachSeed g L c := by
  rw [← WireDiagram.write_of_read h]
  simp only [seedCode, reachSeed, tokenCodes_write, List.map_map, Function.comp_def,
    activeCode_eq g, incidentCode_tokenToCode, (tokenToCode_injective L).eq_iff]

private theorem validReeb_of_read {x : DecisionCode} {g : Grid n} {L N : Layers n}
    {r : Radius} (h : readR x = some ⟨n, g, L, N, r⟩) : validReeb x = true := by
  simp [validReeb_eq_readR_isSome, h]

private theorem reachInit_eq {x : DecisionCode} {g : Grid n} {L N : Layers n} {r : Radius}
    (h : readR x = some ⟨n, g, L, N, r⟩) (c : Cell n) :
    reachInit (x, cellToCode c) = (reachSeed g L c, reachSeed g N c) := by
  obtain ⟨hL, hN⟩ := readR_layer_reads h
  simp [reachInit, validReeb_of_read h, ← (readR_counts h).1, validCell_cellToCode,
    seedCode_eq g hL, seedCode_eq g hN]

end Agreement

private theorem activeCode_poly :
    ComputableInPolyTime (fun p : CellCode × TokenCode => activeCode p.1 p.2)
      (encProd encCellCode encTokenCode) encBool := by
  refine cellCodeElimWithInput_poly (left := fun _ => false)
    (right := fun (q : CellCode × TokenCode) p =>
      if q.2.1 then decide (p.1 < q.2.2.1 + 2) && decide (q.2.2.1 + 1 < p.2)
      else decide (p.1 < q.2.2.1 + 1) && decide (q.2.2.1 + 1 < p.2))
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const false) ?_
  have ht := (ComputableInPolyTime.snd encCellCode encTokenCode).comp
    (ComputableInPolyTime.fst (encProd encCellCode encTokenCode) (encProd encNat encNat))
  have hp := ComputableInPolyTime.snd (encProd encCellCode encTokenCode) (encProd encNat encNat)
  have hlo := (ComputableInPolyTime.fst encNat encNat).comp hp
  have hhi := (ComputableInPolyTime.snd encNat encNat).comp hp
  have hlevel (k : ℕ) := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' (tokenCode_level_poly.comp ht) (ComputableInPolyTime.const k))
  have hupper := ComputableInPolyTime.binary_lt' (hlevel 1) hhi
  exact ComputableInPolyTime.ite ((ComputableInPolyTime.fst encBool _).comp ht)
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' hlo (hlevel 2)) hupper)
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' hlo (hlevel 1)) hupper)

private theorem validCell_poly :
    ComputableInPolyTime (fun p : ℕ × CellCode => validCell p.1 p.2)
      (encProd encUnary encCellCode) encBool := by
  refine cellCodeElimWithInput_poly (left := fun _ => true)
    (right := fun (q : ℕ × CellCode) p => decide (p.1 < p.2) && decide (p.2 < q.1 + 2))
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const true) ?_
  have hp := ComputableInPolyTime.snd (encProd encUnary encCellCode) (encProd encNat encNat)
  have hhi := (ComputableInPolyTime.snd encNat encNat).comp hp
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_lt' ((ComputableInPolyTime.fst encNat encNat).comp hp) hhi)
    (ComputableInPolyTime.binary_lt' hhi (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.fst encUnary encCellCode).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.const 2))))

private theorem seedCode_poly :
    ComputableInPolyTime (fun p : DiagramCode × CellCode => seedCode p.1 p.2)
      (encProd encDiagram encCellCode) encSquare := by
  have htokens := tokenCodes_poly.comp (ComputableInPolyTime.fst encDiagram encCellCode)
  refine ComputableInPolyTime.mapWithInput (encA := encTokenCode) (encB := encList encBool)
    (f := fun (q : DiagramCode × CellCode) s => (tokenCodes q.1).map fun t =>
      (activeCode q.2 s && activeCode q.2 t) && (decide (s = t) || incidentCode s t)) htokens ?_
  refine ComputableInPolyTime.mapWithInput (encA := encTokenCode) (encB := encBool)
    (f := fun (q : (DiagramCode × CellCode) × TokenCode) t =>
      (activeCode q.1.2 q.2 && activeCode q.1.2 t) && (decide (q.2 = t) || incidentCode q.2 t))
    (htokens.comp (ComputableInPolyTime.fst _ encTokenCode)) ?_
  have houter := ComputableInPolyTime.fst
    (encProd (encProd encDiagram encCellCode) encTokenCode) encTokenCode
  have hc := (ComputableInPolyTime.snd encDiagram encCellCode).comp
    ((ComputableInPolyTime.fst (encProd encDiagram encCellCode) encTokenCode).comp houter)
  have hs := (ComputableInPolyTime.snd (encProd encDiagram encCellCode) encTokenCode).comp houter
  have ht := ComputableInPolyTime.snd
    (encProd (encProd encDiagram encCellCode) encTokenCode) encTokenCode
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (activeCode_poly.comp (hc.prod hs))
      (activeCode_poly.comp (hc.prod ht)))
    (ComputableInPolyTime.bool_or' (hs.decide_eq' ht) (incidentCode_poly.comp (hs.prod ht)))

private theorem heights_poly :
    ComputableInPolyTime (fun x : DecisionCode => x.2.1) encDecision (encList encFraction) :=
  (ComputableInPolyTime.fst _ (encProd encDiagram encDiagram)).comp
    (ComputableInPolyTime.snd encFraction encIso)

private theorem diagrams_poly :
    ComputableInPolyTime (fun x : DecisionCode => x.2.2) encDecision
      (encProd encDiagram encDiagram) :=
  (ComputableInPolyTime.snd (encList encFraction) _).comp
    (ComputableInPolyTime.snd encFraction encIso)

private theorem reachInit_poly :
    ComputableInPolyTime reachInit (encProd encDecision encCellCode)
      (encProd encSquare encSquare) := by
  have hx := ComputableInPolyTime.fst encDecision encCellCode
  have hc := ComputableInPolyTime.snd encDecision encCellCode
  have hd := diagrams_poly.comp hx
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.bool_and' (validReeb_poly.comp hx)
      (validCell_poly.comp ((ComputableInPolyTime.length_list' (heights_poly.comp hx)).prod hc)))
    ((seedCode_poly.comp (((ComputableInPolyTime.fst encDiagram encDiagram).comp hd).prod hc)).prod
      (seedCode_poly.comp (((ComputableInPolyTime.snd encDiagram encDiagram).comp hd).prod hc)))
    (ComputableInPolyTime.const ([], []))

/-! ## Witness length -/

/-- The number of table bits that the verifier expects: `proofBits` of the decoded input, and
zero on an invalid code. -/
def payload (x : DecisionCode) : ℕ :=
  match readR x with
  | none => 0
  | some ⟨_, g, L, N, r⟩ => proofBits g L N r

private def gridCode (x : DecisionCode) : List FractionCode := aroundCode x.2.1 x.1

private def payloadCode (x : DecisionCode) : ℕ :=
  if validReeb x then
    2 * (cellCodes (gridCode x)).length * (tokenCodes x.2.2.1).length *
      (tokenCodes x.2.2.2).length
  else 0

private theorem tokenCodes_length_of_read {n : ℕ} {d : DiagramCode} {L : Layers n}
    (h : WireDiagram.read d = some L) : (tokenCodes d).length = (tokens L).length := by
  rw [← WireDiagram.write_of_read h, tokenCodes_write, List.length_map]

private theorem gridRead_of_readPair {n : ℕ} {x : IsoCode} {g : Grid n} {L N : Layers n}
    (h : readPair x = some ⟨n, g, L, N⟩) : GridRead x.1 g := by
  obtain ⟨hl, hg⟩ := readPair_grid_read h
  refine ⟨hl, ?_⟩
  rw [← hg]
  congr 1
  funext i
  exact List.getD_eq_getElem _ _ _

private theorem payload_eq_payloadCode (x : DecisionCode) : payload x = payloadCode x := by
  unfold payload payloadCode
  rw [validReeb_eq_readR_isSome]
  cases h : readR x with
  | none => simp
  | some s =>
    obtain ⟨n, g, L, N, r⟩ := s
    obtain ⟨hr, hp⟩ := readR_pair_read h
    have hg := gridRead_of_readPair hp
    obtain ⟨hL, hN⟩ := readR_layer_reads h
    simp [proofBits, gridCode, cellCodes_gridRead (aroundCode_gridRead hg hr),
      tokenCodes_length_of_read hL, tokenCodes_length_of_read hN]

private theorem gridCode_poly :
    ComputableInPolyTime gridCode encDecision (encList encFraction) :=
  aroundCode_poly.comp (heights_poly.prod (ComputableInPolyTime.fst encFraction encIso))

/-- The expected witness length is computable in unary in polynomial time. -/
theorem payload_poly : ComputableInPolyTime payload encDecision encUnary := by
  have hcells := ComputableInPolyTime.length_list' (cellCodes_poly.comp gridCode_poly)
  have hleft := ComputableInPolyTime.length_list' (tokenCodes_poly.comp
    ((ComputableInPolyTime.fst encDiagram encDiagram).comp diagrams_poly))
  have hright := ComputableInPolyTime.length_list' (tokenCodes_poly.comp
    ((ComputableInPolyTime.snd encDiagram encDiagram).comp diagrams_poly))
  have h : ComputableInPolyTime payloadCode encDecision encUnary :=
    ComputableInPolyTime.ite validReeb_poly
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hcells) hleft) hright)
      (ComputableInPolyTime.const 0)
  exact (funext payload_eq_payloadCode : payload = payloadCode) ▸ h

/-- The expected witness length is at most a fixed quartic polynomial in the input length. -/
theorem payload_le (x : DecisionCode) : payload x ≤ 20 * ((encDecision x).length + 1) ^ 4 := by
  rw [payload]
  split
  · exact Nat.zero_le _
  next n g L N r h =>
    obtain ⟨hL, hN⟩ := readR_layer_reads h
    have hcount := decisionOccurrenceCount_le_encDecision_length x
    rw [isoOccurrenceCount, ← tokenCodes_length, ← tokenCodes_length,
      tokenCodes_length_of_read hL, tokenCodes_length_of_read hN, ← (readR_counts h).1] at hcount
    have hcells := cells_length_le (around g r).1
    have haround := around_count_le g r
    rw [proofBits]
    generalize (encDecision x).length = l at *
    have hc : (cells (around g r).1).length ≤ 1 + (3 * l + 2) ^ 2 :=
      hcells.trans (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) 1)
    calc 2 * (cells (around g r).1).length * (tokens L).length * (tokens N).length
        ≤ 2 * (1 + (3 * l + 2) ^ 2) * l * l :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) (by omega)) (by omega)
      _ ≤ 20 * (l + 1) ^ 4 := by
          ring_nf
          nlinarith [Nat.zero_le l, Nat.zero_le (l ^ 2), Nat.zero_le (l ^ 3), Nat.zero_le (l ^ 4)]

/-! ## Checks on table rows

The two blocks of a witness are read in the two directions between the diagrams. Tokens are given
by their positions, so activity is an entry of a matrix of `reachInit`, and linkage is an entry of
its closure under `warshall`. -/

/-- An input of the verifier with a direction: `false` maps the first diagram to the second. -/
private abbrev DirCode := (DecisionCode × List Bool) × Bool

private abbrev encDir : DirCode ↪ List Bool := encProd (encProd encDecision encBits) encBool

private def zeroCode : FractionCode := (false, 0, 1)

/-- The initial matrix of the source diagram, or of the target diagram if `far`. -/
private def seedAt (v : DirCode) (far : Bool) (c : CellCode) : BoolSquare :=
  if v.2 ^^ far then (reachInit (v.1.1, c)).2 else (reachInit (v.1.1, c)).1

private def countAt (v : DirCode) (far : Bool) : ℕ :=
  (tokenCodes (if v.2 ^^ far then v.1.1.2.2.2 else v.1.1.2.2.1)).length

private def activeAt (v : DirCode) (far : Bool) (c : CellCode) (i : ℕ) : Bool :=
  reachEntry (seedAt v far c) i i

private def linkedAt (v : DirCode) (far : Bool) (c : CellCode) (i j : ℕ) : Bool :=
  reachEntry (warshall (seedAt v far c)) i j

private def cellPosition (cs : List CellCode) (c : CellCode) : ℕ :=
  letI : BEq CellCode := instBEqOfDecidableEq
  cs.idxOf c

private def blockStart (v : DirCode) : ℕ :=
  if v.2 then (cellCodes (gridCode v.1.1)).length * countAt v true * countAt v false else 0

/-- The target positions selected for the source position `i` on the cell `c`. -/
private def rowCode (v : DirCode) (c : CellCode) (i : ℕ) : List ℕ :=
  (List.range (countAt v true)).filter fun j =>
    v.1.2.getD (blockStart v + (cellPosition (cellCodes (gridCode v.1.1)) c * countAt v false + i) *
      countAt v true + j) false

private def selectedAt (v : DirCode) (far : Bool) (c : CellCode) (s t : List ℕ) : Bool :=
  (decide (0 < s.length) && decide (0 < t.length)) && linkedAt v far c (s.getD 0 0) (t.getD 0 0)

private def shiftCell (v : DirCode) (rc : FractionCode) (c : CellCode) : CellCode :=
  roundCellCode v.1.1.2.1 (gridCode v.1.1) rc c

private def containedCode (c d : CellCode) : Bool :=
  c.elim true fun p => d.elim false fun q => decide (q.1 ≤ p.1) && decide (p.2 ≤ q.2)

private def rowsAt (v : DirCode) : Bool :=
  (cellCodes (gridCode v.1.1)).all fun c =>
    (List.range (countAt v false)).all fun i =>
      if activeAt v false (shiftCell v zeroCode c) i then
        decide ((rowCode v c i).length = 1) &&
          activeAt v true (shiftCell v v.1.1.1 c) ((rowCode v c i).getD 0 0)
      else decide ((rowCode v c i).length = 0)

private def withinAt (v : DirCode) : Bool :=
  (cellCodes (gridCode v.1.1)).all fun c =>
    (List.range (countAt v false)).all fun i =>
      (List.range (countAt v false)).all fun j =>
        if linkedAt v false (shiftCell v zeroCode c) i j then
          selectedAt v true (shiftCell v v.1.1.1 c) (rowCode v c i) (rowCode v c j)
        else true

private def naturalOn (v : DirCode) (c d : CellCode) : Bool :=
  if containedCode c d then
    (List.range (countAt v false)).all fun i =>
      if activeAt v false (shiftCell v zeroCode c) i then
        selectedAt v true (shiftCell v v.1.1.1 d) (rowCode v c i) (rowCode v d i)
      else true
  else true

private def naturalFrom (v : DirCode) (c : CellCode) : Bool :=
  (cellCodes (gridCode v.1.1)).all (naturalOn v c)

private def naturalAt (v : DirCode) : Bool :=
  (cellCodes (gridCode v.1.1)).all (naturalFrom v)

/-- Every row of both blocks selects one active target for an active source and none for an
inactive one. It is `false` on an invalid code. -/
private def rowTest (p : DecisionCode × List Bool) : Bool :=
  validReeb p.1 && (rowsAt (p, false) && rowsAt (p, true))

/-- Both blocks respect linkage within each cell and along containment of cells. It is `false` on
an invalid code. -/
private def pairTest (p : DecisionCode × List Bool) : Bool :=
  validReeb p.1 &&
    ((withinAt (p, false) && withinAt (p, true)) && (naturalAt (p, false) && naturalAt (p, true)))

section Agreement

variable {n : ℕ} {v : DirCode} {g : Grid n} {A B : Layers n} {r : Radius}

/-- `A` and `B` are the decoded source and target diagrams of a directed input. -/
private def DirRead (v : DirCode) (g : Grid n) (A B : Layers n) (r : Radius) : Prop :=
  readR v.1.1 = some (if v.2 then ⟨n, g, B, A, r⟩ else ⟨n, g, A, B, r⟩)

private theorem DirRead.radius (h : DirRead v g A B r) :
    WireFraction.readRadius v.1.1.1 = some r := by
  obtain ⟨p, side⟩ := v
  cases side <;> exact (readR_pair_read h).1

private theorem DirRead.heights (h : DirRead v g A B r) : GridRead v.1.1.2.1 g := by
  obtain ⟨p, side⟩ := v
  cases side <;> exact gridRead_of_readPair (readR_pair_read h).2

private theorem DirRead.grid (h : DirRead v g A B r) :
    GridRead (gridCode v.1.1) (around g r).2 :=
  aroundCode_gridRead h.heights h.radius

private theorem DirRead.seed (h : DirRead v g A B r) (c : Cell n) :
    seedAt v false (cellToCode c) = reachSeed g A c ∧
      seedAt v true (cellToCode c) = reachSeed g B c := by
  obtain ⟨p, side⟩ := v
  cases side <;> simp [seedAt, reachInit_eq h c]

private theorem DirRead.count (h : DirRead v g A B r) :
    countAt v false = (tokens A).length ∧ countAt v true = (tokens B).length := by
  obtain ⟨p, side⟩ := v
  cases side <;> obtain ⟨h₁, h₂⟩ := readR_layer_reads h <;>
    exact ⟨tokenCodes_length_of_read (by assumption), tokenCodes_length_of_read (by assumption)⟩

private theorem zeroCode_read : WireFraction.readRadius zeroCode = some ⟨0, le_rfl⟩ := by
  decide +kernel

private theorem DirRead.shift (h : DirRead v g A B r) {rc : FractionCode} {s : Radius}
    (hs : WireFraction.readRadius rc = some s) (c : Cell (around g r).1) :
    shiftCell v rc (cellToCode c) = cellToCode (roundCell g (around g r).2 s c) :=
  roundCellCode_gridRead c h.heights h.grid hs

private theorem activeAt_eq {far : Bool} {L : Layers n} {c : Cell n}
    (h : seedAt v far (cellToCode c) = reachSeed g L c) (t : Token L) :
    activeAt v far (cellToCode c) ((tokens L).idxOf t) = activeBit g L c t := by
  rw [activeAt, h, ← reachTable_zero, reachTable_seed_entry]
  simp

private theorem linkedAt_eq {far : Bool} {L : Layers n} {c : Cell n}
    (h : seedAt v far (cellToCode c) = reachSeed g L c) (s t : Token L) :
    linkedAt v far (cellToCode c) ((tokens L).idxOf s) ((tokens L).idxOf t) =
      linkedBit g L c s t := by
  rw [linkedAt, h, warshall_reachTable, linkedBit]

private theorem selectedAt_eq {far : Bool} {L : Layers n} {c : Cell n}
    (h : seedAt v far (cellToCode c) = reachSeed g L c) (s t : List (Token L)) :
    selectedAt v far (cellToCode c) (s.map (tokens L).idxOf) (t.map (tokens L).idxOf) =
      selectedLinked g L c s.head? t.head? := by
  cases s <;> cases t <;> simp [selectedAt, selectedLinked, linkedAt_eq h]

private theorem all_cellCodes {m : ℕ} {hs : List FractionCode} {t : Grid m} (h : GridRead hs t)
    (f : CellCode → Bool) : (cellCodes hs).all f = (cells m).all fun c => f (cellToCode c) := by
  rw [cellCodes_gridRead h, List.all_map]
  rfl

private theorem all_positions (L : Layers n) (f : ℕ → Bool) :
    (List.range (tokens L).length).all f = (tokens L).all fun t => f ((tokens L).idxOf t) := by
  rw [← tokens_map_idxOf, List.all_map]
  rfl

private theorem cellToCode_injective {m : ℕ} : Function.Injective (cellToCode (n := m)) :=
  Option.map_injective fun _ _ h => Subtype.ext (Prod.ext
    (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))

private theorem cellPosition_cellToCode {m : ℕ} (l : List (Cell m)) (c : Cell m) :
    cellPosition (l.map cellToCode) (cellToCode c) = l.idxOf c := by
  let : BEq CellCode := instBEqOfDecidableEq
  change (l.map cellToCode).idxOf (cellToCode c) = l.idxOf c
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : d = c
    · simp [hd]
    · rw [List.map_cons, List.idxOf_cons_ne _ (cellToCode_injective.ne hd),
        List.idxOf_cons_ne _ hd, ih]

/-- The row block that a directed input reads. -/
private abbrev dirRows (v : DirCode) (g : Grid n) (A B : Layers n) (r : Radius) :
    Rows (around g r).1 A B :=
  readRows A B v.1.2 (blockStart v)

private theorem DirRead.row (h : DirRead v g A B r) (c : Cell (around g r).1) (t : Token A) :
    rowCode v (cellToCode c) ((tokens A).idxOf t) =
      (dirRows v g A B r c t).map (tokens B).idxOf := by
  rw [readRows_map_idxOf, rowCode, h.count.1, h.count.2, cellCodes_gridRead h.grid,
    cellPosition_cellToCode]

private theorem containedCode_eq {m : ℕ} (c d : Cell m) :
    containedCode (cellToCode c) (cellToCode d) = cellContained c d := by
  rcases c with _ | c <;> rcases d with _ | d
  · rfl
  · rfl
  · rfl
  · exact (Bool.decide_and _ _).symm

private theorem rowsAt_eq (h : DirRead v g A B r) :
    rowsAt v = rowsValid g (around g r).2 r A B (dirRows v g A B r) := by
  rw [rowsAt, all_cellCodes h.grid, h.count.1]
  refine congrArg (List.all _) (funext fun c => ?_)
  rw [all_positions]
  refine congrArg (List.all _) (funext fun t => ?_)
  rw [h.shift zeroCode_read, h.shift h.radius, activeAt_eq (h.seed _).1, h.row, rowValid]
  rcases dirRows v g A B r c t with _ | ⟨y, _ | ⟨w, l⟩⟩ <;> simp [activeAt_eq (h.seed _).2]

private theorem withinAt_eq (h : DirRead v g A B r) :
    withinAt v = withinValid g (around g r).2 r A B (dirRows v g A B r) := by
  rw [withinAt, all_cellCodes h.grid, h.count.1]
  refine congrArg (List.all _) (funext fun c => ?_)
  rw [all_positions]
  refine congrArg (List.all _) (funext fun s => ?_)
  rw [all_positions]
  refine congrArg (List.all _) (funext fun t => ?_)
  rw [h.shift zeroCode_read, h.shift h.radius, linkedAt_eq (h.seed _).1, h.row, h.row,
    selectedAt_eq (h.seed _).2]

private theorem naturalAt_eq (h : DirRead v g A B r) :
    naturalAt v = naturalValid g (around g r).2 r A B (dirRows v g A B r) := by
  rw [naturalAt, all_cellCodes h.grid]
  refine congrArg (List.all _) (funext fun c => ?_)
  rw [naturalFrom, all_cellCodes h.grid]
  refine congrArg (List.all _) (funext fun d => ?_)
  rw [naturalOn, containedCode_eq, h.count.1, all_positions]
  refine congrArg (fun b => if cellContained c d then b else true)
    (congrArg (List.all _) (funext fun t => ?_))
  rw [h.shift zeroCode_read, h.shift h.radius, activeAt_eq (h.seed _).1, h.row, h.row,
    selectedAt_eq (h.seed _).2]

private theorem dirRead_forward {x : DecisionCode} {z : List Bool} {L N : Layers n}
    (h : readR x = some ⟨n, g, L, N, r⟩) : DirRead ((x, z), false) g L N r := h

private theorem dirRead_backward {x : DecisionCode} {z : List Bool} {L N : Layers n}
    (h : readR x = some ⟨n, g, L, N, r⟩) : DirRead ((x, z), true) g N L r := h

private theorem blockStart_backward {x : DecisionCode} {z : List Bool} {L N : Layers n}
    (h : readR x = some ⟨n, g, L, N, r⟩) :
    blockStart ((x, z), true) =
      (cells (around g r).1).length * (tokens L).length * (tokens N).length := by
  have hd := dirRead_backward (z := z) h
  rw [blockStart, hd.count.1, hd.count.2, cellCodes_gridRead hd.grid, List.length_map]
  rfl

private theorem rowTest_eq {x : DecisionCode} (z : List Bool) {L N : Layers n}
    (h : readR x = some ⟨n, g, L, N, r⟩) :
    rowTest (x, z) =
      (rowsValid g (around g r).2 r L N (readRows L N z 0) &&
        rowsValid g (around g r).2 r N L (readRows N L z
          ((cells (around g r).1).length * (tokens L).length * (tokens N).length))) := by
  rw [rowTest, validReeb_of_read h, rowsAt_eq (dirRead_forward h), rowsAt_eq (dirRead_backward h),
    dirRows, dirRows, blockStart_backward h]
  rfl

private theorem pairTest_eq {x : DecisionCode} (z : List Bool) {L N : Layers n}
    (h : readR x = some ⟨n, g, L, N, r⟩) :
    pairTest (x, z) =
      ((withinValid g (around g r).2 r L N (readRows L N z 0) &&
          withinValid g (around g r).2 r N L (readRows N L z
            ((cells (around g r).1).length * (tokens L).length * (tokens N).length))) &&
        (naturalValid g (around g r).2 r L N (readRows L N z 0) &&
          naturalValid g (around g r).2 r N L (readRows N L z
            ((cells (around g r).1).length * (tokens L).length * (tokens N).length)))) := by
  rw [pairTest, validReeb_of_read h, withinAt_eq (dirRead_forward h),
    withinAt_eq (dirRead_backward h), naturalAt_eq (dirRead_forward h),
    naturalAt_eq (dirRead_backward h), dirRows, dirRows, blockStart_backward h]
  rfl

end Agreement

section Certificates

variable {γ : Type} {enc : γ ↪ List Bool} {v : γ → DirCode} {c d : γ → CellCode} {i j : γ → ℕ}

private theorem dirCode_poly (hv : ComputableInPolyTime v enc encDir) :
    ComputableInPolyTime (fun x => (v x).1.1) enc encDecision :=
  (ComputableInPolyTime.fst encDecision encBits).comp
    ((ComputableInPolyTime.fst (encProd encDecision encBits) encBool).comp hv)

private theorem dirCells_poly (hv : ComputableInPolyTime v enc encDir) :
    ComputableInPolyTime (fun x => cellCodes (gridCode (v x).1.1)) enc (encList encCellCode) :=
  cellCodes_poly.comp (gridCode_poly.comp (dirCode_poly hv))

private theorem dirSide_poly (far : Bool) (hv : ComputableInPolyTime v enc encDir) :
    ComputableInPolyTime (fun x => (v x).2 ^^ far) enc encBool :=
  ComputableInPolyTime.bool_xor.comp
    (((ComputableInPolyTime.snd (encProd encDecision encBits) encBool).comp hv).prod
      (ComputableInPolyTime.const far))

private theorem seedAt_poly (far : Bool) (hv : ComputableInPolyTime v enc encDir)
    (hc : ComputableInPolyTime c enc encCellCode) :
    ComputableInPolyTime (fun x => seedAt (v x) far (c x)) enc encSquare := by
  have h := reachInit_poly.comp ((dirCode_poly hv).prod hc)
  exact ComputableInPolyTime.ite (dirSide_poly far hv)
    ((ComputableInPolyTime.snd encSquare encSquare).comp h)
    ((ComputableInPolyTime.fst encSquare encSquare).comp h)

private theorem countAt_poly (far : Bool) (hv : ComputableInPolyTime v enc encDir) :
    ComputableInPolyTime (fun x => countAt (v x) far) enc encUnary := by
  have h := diagrams_poly.comp (dirCode_poly hv)
  exact ComputableInPolyTime.length_list' (tokenCodes_poly.comp
    (ComputableInPolyTime.ite (dirSide_poly far hv)
      ((ComputableInPolyTime.snd encDiagram encDiagram).comp h)
      ((ComputableInPolyTime.fst encDiagram encDiagram).comp h)))

private theorem activeAt_poly (far : Bool) (hv : ComputableInPolyTime v enc encDir)
    (hc : ComputableInPolyTime c enc encCellCode) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => activeAt (v x) far (c x) (i x)) enc encBool :=
  reachEntry_poly (seedAt_poly far hv hc) hi hi

private theorem linkedAt_poly (far : Bool) (hv : ComputableInPolyTime v enc encDir)
    (hc : ComputableInPolyTime c enc encCellCode) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => linkedAt (v x) far (c x) (i x) (j x)) enc encBool :=
  reachEntry_poly (warshall_poly.comp (seedAt_poly far hv hc)) hi hj

private theorem blockStart_poly (hv : ComputableInPolyTime v enc encDir) :
    ComputableInPolyTime (fun x => blockStart (v x)) enc encUnary :=
  ComputableInPolyTime.ite
    ((ComputableInPolyTime.snd (encProd encDecision encBits) encBool).comp hv)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.length_list' (dirCells_poly hv)) (countAt_poly true hv))
      (countAt_poly false hv))
    (ComputableInPolyTime.const 0)

private theorem rowCode_poly (hv : ComputableInPolyTime v enc encDir)
    (hc : ComputableInPolyTime c enc encCellCode) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => rowCode (v x) (c x) (i x)) enc (encList encUnary) := by
  have hx := ComputableInPolyTime.fst enc encUnary
  have hbits := (ComputableInPolyTime.snd encDecision encBits).comp
    ((ComputableInPolyTime.fst (encProd encDecision encBits) encBool).comp hv)
  have hcell : ComputableInPolyTime
      (fun x => cellPosition (cellCodes (gridCode (v x).1.1)) (c x)) enc encUnary :=
    ComputableInPolyTime.idxOfWithInput (dirCells_poly hv) hc
  have hposition := ComputableInPolyTime.unary_add' (blockStart_poly hv)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hcell (countAt_poly false hv)) hi) (countAt_poly true hv))
  exact ComputableInPolyTime.filterWithInput (encA := encUnary)
    (test := fun x k => (v x).1.2.getD (blockStart (v x) +
      (cellPosition (cellCodes (gridCode (v x).1.1)) (c x) * countAt (v x) false + i x) *
        countAt (v x) true + k) false)
    (ComputableInPolyTime.range.comp (countAt_poly true hv))
    (ComputableInPolyTime.bitsGetDWithInput (hbits.comp hx)
      (ComputableInPolyTime.unary_add' (hposition.comp hx)
        (ComputableInPolyTime.snd enc encUnary)) false)

private theorem firstPosition_poly {s : γ → List ℕ}
    (hs : ComputableInPolyTime s enc (encList encUnary)) :
    ComputableInPolyTime (fun x => (s x).getD 0 0) enc encUnary :=
  ComputableInPolyTime.listGetDWithInput hs (ComputableInPolyTime.const 0) 0

private theorem selectedAt_poly (far : Bool) {s t : γ → List ℕ}
    (hv : ComputableInPolyTime v enc encDir) (hc : ComputableInPolyTime c enc encCellCode)
    (hs : ComputableInPolyTime s enc (encList encUnary))
    (ht : ComputableInPolyTime t enc (encList encUnary)) :
    ComputableInPolyTime (fun x => selectedAt (v x) far (c x) (s x) (t x)) enc encBool :=
  ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.length_list' hs))
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.length_list' ht)))
    (linkedAt_poly far hv hc (firstPosition_poly hs) (firstPosition_poly ht))

private theorem shiftCell_poly {rc : γ → FractionCode} (hv : ComputableInPolyTime v enc encDir)
    (hr : ComputableInPolyTime rc enc encFraction) (hc : ComputableInPolyTime c enc encCellCode) :
    ComputableInPolyTime (fun x => shiftCell (v x) (rc x) (c x)) enc encCellCode :=
  roundCellCode_poly.comp ((heights_poly.comp (dirCode_poly hv)).prod
    ((gridCode_poly.comp (dirCode_poly hv)).prod (hr.prod hc)))

private theorem containedCode_poly (hc : ComputableInPolyTime c enc encCellCode)
    (hd : ComputableInPolyTime d enc encCellCode) :
    ComputableInPolyTime (fun x => containedCode (c x) (d x)) enc encBool := by
  refine cellCodeElimWithInput_poly (left := fun _ => true)
    (right := fun x p => (d x).elim false fun q => decide (q.1 ≤ p.1) && decide (p.2 ≤ q.2))
    hc (ComputableInPolyTime.const true) ?_
  refine cellCodeElimWithInput_poly (value := fun y : γ × (ℕ × ℕ) => d y.1)
    (left := fun _ => false)
    (right := fun y q => decide (q.1 ≤ y.2.1) && decide (y.2.2 ≤ q.2))
    (hd.comp (ComputableInPolyTime.fst enc _)) (ComputableInPolyTime.const false) ?_
  have hp := (ComputableInPolyTime.snd enc (encProd encNat encNat)).comp
    (ComputableInPolyTime.fst (encProd enc (encProd encNat encNat)) (encProd encNat encNat))
  have hq := ComputableInPolyTime.snd (encProd enc (encProd encNat encNat)) (encProd encNat encNat)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_le' ((ComputableInPolyTime.fst _ _).comp hq)
      ((ComputableInPolyTime.fst _ _).comp hp))
    (ComputableInPolyTime.binary_le' ((ComputableInPolyTime.snd _ _).comp hp)
      ((ComputableInPolyTime.snd _ _).comp hq))

private theorem dirRadius_poly (hv : ComputableInPolyTime v enc encDir) :
    ComputableInPolyTime (fun x => (v x).1.1.1) enc encFraction :=
  (ComputableInPolyTime.fst encFraction encIso).comp (dirCode_poly hv)

private theorem rowsAt_poly : ComputableInPolyTime rowsAt encDir encBool := by
  refine ComputableInPolyTime.allWithInput (encA := encCellCode)
    (test := fun v c => (List.range (countAt v false)).all fun i =>
      if activeAt v false (shiftCell v zeroCode c) i then
        decide ((rowCode v c i).length = 1) &&
          activeAt v true (shiftCell v v.1.1.1 c) ((rowCode v c i).getD 0 0)
      else decide ((rowCode v c i).length = 0))
    (dirCells_poly ComputableInPolyTime.id') ?_
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (test := fun (y : DirCode × CellCode) i =>
      if activeAt y.1 false (shiftCell y.1 zeroCode y.2) i then
        decide ((rowCode y.1 y.2 i).length = 1) &&
          activeAt y.1 true (shiftCell y.1 y.1.1.1.1 y.2) ((rowCode y.1 y.2 i).getD 0 0)
      else decide ((rowCode y.1 y.2 i).length = 0))
    (ComputableInPolyTime.range.comp
      (countAt_poly false (ComputableInPolyTime.fst encDir encCellCode))) ?_
  have hy := ComputableInPolyTime.fst (encProd encDir encCellCode) encUnary
  have hv := (ComputableInPolyTime.fst encDir encCellCode).comp hy
  have hc := (ComputableInPolyTime.snd encDir encCellCode).comp hy
  have hi := ComputableInPolyTime.snd (encProd encDir encCellCode) encUnary
  have hrow := rowCode_poly hv hc hi
  have hlength := ComputableInPolyTime.length_list' hrow
  exact ComputableInPolyTime.ite
    (activeAt_poly false hv (shiftCell_poly hv (ComputableInPolyTime.const zeroCode) hc) hi)
    (ComputableInPolyTime.bool_and' (hlength.decide_eq' (ComputableInPolyTime.const 1))
      (activeAt_poly true hv (shiftCell_poly hv (dirRadius_poly hv) hc) (firstPosition_poly hrow)))
    (hlength.decide_eq' (ComputableInPolyTime.const 0))

private theorem withinAt_poly : ComputableInPolyTime withinAt encDir encBool := by
  refine ComputableInPolyTime.allWithInput (encA := encCellCode)
    (test := fun v c => (List.range (countAt v false)).all fun i =>
      (List.range (countAt v false)).all fun j =>
        if linkedAt v false (shiftCell v zeroCode c) i j then
          selectedAt v true (shiftCell v v.1.1.1 c) (rowCode v c i) (rowCode v c j)
        else true)
    (dirCells_poly ComputableInPolyTime.id') ?_
  have hrange := ComputableInPolyTime.range.comp
    (countAt_poly false (ComputableInPolyTime.fst encDir encCellCode))
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (test := fun (y : DirCode × CellCode) i => (List.range (countAt y.1 false)).all fun j =>
      if linkedAt y.1 false (shiftCell y.1 zeroCode y.2) i j then
        selectedAt y.1 true (shiftCell y.1 y.1.1.1.1 y.2) (rowCode y.1 y.2 i) (rowCode y.1 y.2 j)
      else true) hrange ?_
  have hy := ComputableInPolyTime.fst (encProd encDir encCellCode) encUnary
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (test := fun (w : (DirCode × CellCode) × ℕ) j =>
      if linkedAt w.1.1 false (shiftCell w.1.1 zeroCode w.1.2) w.2 j then
        selectedAt w.1.1 true (shiftCell w.1.1 w.1.1.1.1.1 w.1.2) (rowCode w.1.1 w.1.2 w.2)
          (rowCode w.1.1 w.1.2 j)
      else true) (hrange.comp hy) ?_
  have hw := ComputableInPolyTime.fst (encProd (encProd encDir encCellCode) encUnary) encUnary
  have hv := ((ComputableInPolyTime.fst encDir encCellCode).comp hy).comp hw
  have hc := ((ComputableInPolyTime.snd encDir encCellCode).comp hy).comp hw
  have hi := (ComputableInPolyTime.snd (encProd encDir encCellCode) encUnary).comp hw
  have hj := ComputableInPolyTime.snd (encProd (encProd encDir encCellCode) encUnary) encUnary
  exact ComputableInPolyTime.ite
    (linkedAt_poly false hv (shiftCell_poly hv (ComputableInPolyTime.const zeroCode) hc) hi hj)
    (selectedAt_poly true hv (shiftCell_poly hv (dirRadius_poly hv) hc) (rowCode_poly hv hc hi)
      (rowCode_poly hv hc hj))
    (ComputableInPolyTime.const true)

private theorem naturalOn_poly (hv : ComputableInPolyTime v enc encDir)
    (hc : ComputableInPolyTime c enc encCellCode) (hd : ComputableInPolyTime d enc encCellCode) :
    ComputableInPolyTime (fun x => naturalOn (v x) (c x) (d x)) enc encBool := by
  refine ComputableInPolyTime.ite (containedCode_poly hc hd) ?_ (ComputableInPolyTime.const true)
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (test := fun x i => if activeAt (v x) false (shiftCell (v x) zeroCode (c x)) i then
      selectedAt (v x) true (shiftCell (v x) (v x).1.1.1 (d x)) (rowCode (v x) (c x) i)
        (rowCode (v x) (d x) i) else true)
    (ComputableInPolyTime.range.comp (countAt_poly false hv)) ?_
  have hx := ComputableInPolyTime.fst enc encUnary
  have hi := ComputableInPolyTime.snd enc encUnary
  have hv' := hv.comp hx
  exact ComputableInPolyTime.ite
    (activeAt_poly false hv' (shiftCell_poly hv' (ComputableInPolyTime.const zeroCode)
      (hc.comp hx)) hi)
    (selectedAt_poly true hv' (shiftCell_poly hv' (dirRadius_poly hv') (hd.comp hx))
      (rowCode_poly hv' (hc.comp hx) hi) (rowCode_poly hv' (hd.comp hx) hi))
    (ComputableInPolyTime.const true)

private theorem naturalFrom_poly :
    ComputableInPolyTime (fun y : DirCode × CellCode => naturalFrom y.1 y.2)
      (encProd encDir encCellCode) encBool := by
  have hv := ComputableInPolyTime.fst encDir encCellCode
  have hy := ComputableInPolyTime.fst (encProd encDir encCellCode) encCellCode
  exact ComputableInPolyTime.allWithInput (encA := encCellCode)
    (test := fun (y : DirCode × CellCode) d => naturalOn y.1 y.2 d) (dirCells_poly hv)
    (naturalOn_poly (hv.comp hy) ((ComputableInPolyTime.snd encDir encCellCode).comp hy)
      (ComputableInPolyTime.snd (encProd encDir encCellCode) encCellCode))

private theorem naturalAt_poly : ComputableInPolyTime naturalAt encDir encBool :=
  ComputableInPolyTime.allWithInput (test := naturalFrom) (dirCells_poly ComputableInPolyTime.id')
    naturalFrom_poly

private theorem valid_and_poly {f : DecisionCode × List Bool → Bool}
    (hf : ComputableInPolyTime f (encProd encDecision encBits) encBool) :
    ComputableInPolyTime (fun p => validReeb p.1 && f p) (encProd encDecision encBits) encBool :=
  ComputableInPolyTime.bool_and'
    (validReeb_poly.comp (ComputableInPolyTime.fst encDecision encBits)) hf

private theorem bothSides_poly {f : DirCode → Bool} (hf : ComputableInPolyTime f encDir encBool) :
    ComputableInPolyTime (fun p => f (p, false) && f (p, true)) (encProd encDecision encBits)
      encBool :=
  ComputableInPolyTime.bool_and'
    (hf.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const false)))
    (hf.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const true)))

private theorem rowTest_poly :
    ComputableInPolyTime rowTest (encProd encDecision encBits) encBool :=
  valid_and_poly (bothSides_poly rowsAt_poly)

private theorem pairTest_poly :
    ComputableInPolyTime pairTest (encProd encDecision encBits) encBool :=
  valid_and_poly (ComputableInPolyTime.bool_and' (bothSides_poly withinAt_poly)
    (bothSides_poly naturalAt_poly))

end Certificates

/-! ## Round trips and the whole verifier -/

private def secondGridCode (x : DecisionCode) : List FractionCode := aroundCode (gridCode x) x.1

private def doubleCode (rc : FractionCode) : FractionCode := (rc.1, rc.2.1 + rc.2.1, rc.2.2)

/-- The targets of the source position `i` on the cell `c` of the second grid. -/
private def firstRow (v : DirCode) (c : CellCode) (i : ℕ) : List ℕ :=
  rowCode v (roundCellCode (gridCode v.1.1) (secondGridCode v.1.1) zeroCode c) i

/-- Follow the source position `i` through both blocks on the cell `c` of the second grid and
compare the result with `i` at twice the radius. -/
private def returnOn (v : DirCode) (c : CellCode) (i : ℕ) : Bool :=
  if activeAt v false (roundCellCode v.1.1.2.1 (secondGridCode v.1.1) zeroCode c) i then
    decide (0 < (firstRow v c i).length) &&
      selectedAt v false
        (roundCellCode v.1.1.2.1 (secondGridCode v.1.1) (doubleCode v.1.1.1) c)
        (rowCode (v.1, !v.2) (roundCellCode (gridCode v.1.1) (secondGridCode v.1.1) v.1.1.1 c)
          ((firstRow v c i).getD 0 0)) [i]
  else true

private def returnsAt (v : DirCode) : Bool :=
  (cellCodes (secondGridCode v.1.1)).all fun c =>
    (List.range (countAt v false)).all fun i => returnOn v c i

/-- Following both blocks in either order returns every active source to a token linked to it. It
is `false` on an invalid code. -/
private def compositeTest (p : DecisionCode × List Bool) : Bool :=
  validReeb p.1 && (returnsAt (p, false) && returnsAt (p, true))

/-- The verifier on a raw code and a raw witness: the witness has length `payload`, and its two
blocks pass the row, linkage, naturality and round-trip checks. An invalid code is rejected with
every witness. -/
def verifyExact (p : DecisionCode × List Bool) : Bool :=
  decide (p.2.length = payload p.1) && (rowTest p && (pairTest p && compositeTest p))

section Agreement

variable {n : ℕ} {v : DirCode} {g : Grid n} {A B : Layers n} {r : Radius}

private theorem doubleCode_read {rc : FractionCode} (h : WireFraction.readRadius rc = some r) :
    WireFraction.readRadius (doubleCode rc) = some (doubleRadius r) := by
  have hvalue := readRadius_value h
  unfold WireFraction.readRadius at h ⊢
  split at h
  next hc =>
    rw [dite_eq_left (show (doubleCode rc).1 = false ∧ (doubleCode rc).2.2 ≠ 0 from hc)]
    refine congrArg some (Subtype.ext ?_)
    change fractionValue (doubleCode rc) = r.val + r.val
    obtain ⟨s, a, b⟩ := rc
    obtain rfl : s = false := hc.1
    rw [← hvalue, doubleCode, fractionValue_positive, fractionValue_positive, Nat.cast_add, add_div]
  · contradiction

private theorem DirRead.flip (h : DirRead v g A B r) : DirRead (v.1, !v.2) g B A r := by
  obtain ⟨p, side⟩ := v
  cases side <;> exact h

private theorem DirRead.secondGrid (h : DirRead v g A B r) :
    GridRead (secondGridCode v.1.1) (around (around g r).2 r).2 :=
  aroundCode_gridRead h.grid h.radius

private theorem returnsAt_eq (h : DirRead v g A B r) :
    returnsAt v = roundTripValid g (around g r).2 (around (around g r).2 r).2 r A B
      (dirRows v g A B r) (dirRows (v.1, !v.2) g B A r) := by
  rw [returnsAt, all_cellCodes h.secondGrid, h.count.1]
  refine congrArg (List.all _) (funext fun c => ?_)
  rw [all_positions]
  refine congrArg (List.all _) (funext fun t => ?_)
  rw [returnOn, firstRow, roundCellCode_gridRead c h.heights h.secondGrid zeroCode_read,
    roundCellCode_gridRead c h.grid h.secondGrid zeroCode_read,
    roundCellCode_gridRead c h.grid h.secondGrid h.radius,
    roundCellCode_gridRead c h.heights h.secondGrid (doubleCode_read h.radius),
    activeAt_eq (h.seed _).1, h.row]
  refine congrArg (fun b => if activeBit g A _ t then b else true) ?_
  dsimp only
  cases dirRows v g A B r
    (roundCell (around g r).2 (around (around g r).2 r).2 ⟨0, le_rfl⟩ c) t with
  | nil => rfl
  | cons y l =>
    have hy : ((y :: l).map (tokens B).idxOf).getD 0 0 = (tokens B).idxOf y := rfl
    rw [hy, h.flip.row, show [(tokens A).idxOf t] = [t].map (tokens A).idxOf from rfl,
      selectedAt_eq (h.seed _).1]
    simp

private theorem compositeTest_eq {x : DecisionCode} (z : List Bool) {L N : Layers n}
    (h : readR x = some ⟨n, g, L, N, r⟩) :
    compositeTest (x, z) =
      (roundTripValid g (around g r).2 (around (around g r).2 r).2 r L N (readRows L N z 0)
          (readRows N L z
            ((cells (around g r).1).length * (tokens L).length * (tokens N).length)) &&
        roundTripValid g (around g r).2 (around (around g r).2 r).2 r N L
          (readRows N L z ((cells (around g r).1).length * (tokens L).length * (tokens N).length))
          (readRows L N z 0)) := by
  rw [compositeTest, validReeb_of_read h, returnsAt_eq (dirRead_forward h),
    returnsAt_eq (dirRead_backward h)]
  simp only [dirRows, Bool.not_false, Bool.not_true, blockStart_backward h]
  rfl

/-- On a decoded input the raw verifier is the table verifier `checkReeb`, and it rejects every
witness for an invalid code. -/
theorem verifyExact_eq (x : DecisionCode) (z : List Bool) :
    verifyExact (x, z) =
      match readR x with
      | none => false
      | some ⟨_, g, L, N, r⟩ => checkReeb g L N r z := by
  cases h : readR x with
  | none => simp [verifyExact, rowTest, validReeb_eq_readR_isSome, h]
  | some s =>
    obtain ⟨n, g, L, N, r⟩ := s
    have hp : payload x = proofBits g L N r := by simp [payload, h]
    simp only [verifyExact, hp, rowTest_eq z h, pairTest_eq z h, compositeTest_eq z h, checkReeb,
      checkRows]
    by_cases hz : z.length = proofBits g L N r <;> simp [hz, Bool.and_assoc]

/-- An accepted witness has the expected length. -/
theorem verifyExact_length (x : DecisionCode) (z : List Bool) :
    verifyExact (x, z) = true → z.length = payload x := by
  intro h
  simp only [verifyExact, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- A code has an accepted witness exactly when it is in the Reeb interleaving language. -/
theorem verifyExact_iff (x : DecisionCode) :
    (∃ z, verifyExact (x, z) = true) ↔ x ∈ reebProblem := by
  rw [mem_reebProblem_iff]
  simp only [verifyExact_eq]
  cases readR x with
  | none => simp
  | some s =>
    obtain ⟨n, g, L, N, r⟩ := s
    exact checkReeb_iff g L N r

end Agreement

section Certificates

variable {γ : Type} {enc : γ ↪ List Bool} {v : γ → DirCode} {c : γ → CellCode} {i : γ → ℕ}

private theorem secondGridCode_poly :
    ComputableInPolyTime secondGridCode encDecision (encList encFraction) :=
  aroundCode_poly.comp (gridCode_poly.prod (ComputableInPolyTime.fst encFraction encIso))

private theorem doubleCode_poly : ComputableInPolyTime doubleCode encFraction encFraction := by
  have hrest := ComputableInPolyTime.snd encBool (encProd encNat encNat)
  have hnum := (ComputableInPolyTime.fst encNat encNat).comp hrest
  exact (ComputableInPolyTime.fst encBool (encProd encNat encNat)).prod
    ((ComputableInPolyTime.binary_add' hnum hnum).prod
      ((ComputableInPolyTime.snd encNat encNat).comp hrest))

private theorem returnOn_poly (hv : ComputableInPolyTime v enc encDir)
    (hc : ComputableInPolyTime c enc encCellCode) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => returnOn (v x) (c x) (i x)) enc encBool := by
  have hx := dirCode_poly hv
  have hheights := heights_poly.comp hx
  have hfirst := gridCode_poly.comp hx
  have hsecond := secondGridCode_poly.comp hx
  have hr := dirRadius_poly hv
  have hzero : ComputableInPolyTime (fun _ : γ => zeroCode) enc encFraction :=
    ComputableInPolyTime.const zeroCode
  have hflip : ComputableInPolyTime (fun x => ((v x).1, !(v x).2)) enc encDir :=
    ((ComputableInPolyTime.fst _ _).comp hv).prod
      (ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.snd _ _).comp hv))
  have hrow : ComputableInPolyTime (fun x => firstRow (v x) (c x) (i x)) enc (encList encUnary) :=
    rowCode_poly hv
      (roundCellCode_poly.comp (hfirst.prod (hsecond.prod (hzero.prod hc)))) hi
  exact ComputableInPolyTime.ite
    (activeAt_poly false hv
      (roundCellCode_poly.comp (hheights.prod (hsecond.prod (hzero.prod hc)))) hi)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.length_list' hrow))
      (selectedAt_poly false hv
        (roundCellCode_poly.comp
          (hheights.prod (hsecond.prod ((doubleCode_poly.comp hr).prod hc))))
        (rowCode_poly hflip (roundCellCode_poly.comp (hfirst.prod (hsecond.prod (hr.prod hc))))
          (firstPosition_poly hrow))
        (ComputableInPolyTime.cons' hi (ComputableInPolyTime.const []))))
    (ComputableInPolyTime.const true)

private theorem returnsAt_poly : ComputableInPolyTime returnsAt encDir encBool := by
  refine ComputableInPolyTime.allWithInput (encA := encCellCode)
    (test := fun v c => (List.range (countAt v false)).all fun i => returnOn v c i)
    (cellCodes_poly.comp (secondGridCode_poly.comp (dirCode_poly ComputableInPolyTime.id'))) ?_
  have hv := ComputableInPolyTime.fst encDir encCellCode
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (test := fun (y : DirCode × CellCode) i => returnOn y.1 y.2 i)
    (ComputableInPolyTime.range.comp (countAt_poly false hv)) ?_
  have hy := ComputableInPolyTime.fst (encProd encDir encCellCode) encUnary
  exact returnOn_poly (hv.comp hy) ((ComputableInPolyTime.snd encDir encCellCode).comp hy)
    (ComputableInPolyTime.snd (encProd encDir encCellCode) encUnary)

private theorem compositeTest_poly :
    ComputableInPolyTime compositeTest (encProd encDecision encBits) encBool :=
  valid_and_poly (bothSides_poly returnsAt_poly)

/-- The raw verifier runs in polynomial time in the encoded input and witness. -/
theorem verifyExact_poly :
    ComputableInPolyTime verifyExact (encProd encDecision encBits) encBool :=
  ComputableInPolyTime.bool_and'
    ((ComputableInPolyTime.length_bits_comp
        (ComputableInPolyTime.snd encDecision encBits)).decide_eq'
      (payload_poly.comp (ComputableInPolyTime.fst encDecision encBits)))
    (ComputableInPolyTime.bool_and' rowTest_poly
      (ComputableInPolyTime.bool_and' pairTest_poly compositeTest_poly))

end Certificates

end TDA.Reeb.Complexity
