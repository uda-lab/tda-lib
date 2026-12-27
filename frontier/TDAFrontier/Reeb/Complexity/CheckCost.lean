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
expects. -/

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

private theorem reachInit_eq {x : DecisionCode} {g : Grid n} {L N : Layers n} {r : Radius}
    (h : readR x = some ⟨n, g, L, N, r⟩) (c : Cell n) :
    reachInit (x, cellToCode c) = (reachSeed g L c, reachSeed g N c) := by
  have hv : validReeb x = true := by simp [validReeb_eq_readR_isSome, h]
  obtain ⟨hL, hN⟩ := readR_layer_reads h
  simp [reachInit, hv, ← (readR_counts h).1, validCell_cellToCode, seedCode_eq g hL,
    seedCode_eq g hN]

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

private def payloadCode (x : DecisionCode) : ℕ :=
  if validReeb x then
    2 * (cellCodes (aroundCode x.2.1 x.1)).length * (tokenCodes x.2.2.1).length *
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
    simp [proofBits, cellCodes_gridRead (aroundCode_gridRead hg hr), tokenCodes_length_of_read hL,
      tokenCodes_length_of_read hN]

/-- The expected witness length is computable in unary in polynomial time. -/
theorem payload_poly : ComputableInPolyTime payload encDecision encUnary := by
  have hcells := ComputableInPolyTime.length_list' (cellCodes_poly.comp
    (aroundCode_poly.comp (heights_poly.prod (ComputableInPolyTime.fst encFraction encIso))))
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

end TDA.Reeb.Complexity
