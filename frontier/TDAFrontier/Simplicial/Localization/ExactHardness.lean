import TDA.Simplicial.Localization.Wire
import TDA.Simplicial.Localization.ExactSource
import TDAFrontier.Basic.ListCounts
import CslibFrontier.Computability.Complexity.Problems.ThreeDimensionalMatching
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

set_option autoImplicit false

namespace TDA.Simplicial.Localization

open Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open TDAFrontier.Basic
open scoped Matrix

/-- The right-nested binary encoding of an equation wire. -/
def encEq : EquationWire ↪ List Bool :=
  encProd encUnary (encProd (encList (encList encUnary))
    (encProd (encList encBool) encNat))

private def tripleInRange (q : ℕ) (t : ThreeDMTriple) : Bool :=
  decide (t.w < q) && decide (t.x < q) && decide (t.y < q)

private def candidatesInRange (inst : ThreeDMInstance) : Bool :=
  inst.triples.all (tripleInRange inst.size)

private theorem candidatesInRange_iff (inst : ThreeDMInstance) :
    candidatesInRange inst = true ↔
      ∀ t ∈ inst.triples, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size := by
  simp [candidatesInRange, tripleInRange, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

private def coordinateEquivModel (q : ℕ) :
    (Fin 3 × Fin q) × Fin (q + 1) ≃ Fin (3 * q * (q + 1)) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private def rowEquivModel (q m : ℕ) :
    ((Fin 3 × Fin q) × Fin (q + 1)) ⊕ Fin m ≃ Fin (3 * q * (q + 1) + m) :=
  (Equiv.sumCongr (coordinateEquivModel q) (Equiv.refl _)).trans finSumFinEquiv

@[simp] private theorem finCast_val {n m : ℕ} (h : n = m) (i : Fin n) :
    (Fin.cast h i).val = i.val := by
  cases h
  rfl

private def rowCastEquiv (q m : ℕ) :
    Fin (3 * q * (q + 1) + m) ≃ Fin (rows q m) :=
  finCongr (by simp [rows])

@[simp] private theorem rowCastEquiv_val (q m : ℕ) (i : Fin (3 * q * (q + 1) + m)) :
    (rowCastEquiv q m i).val = i.val := by
  exact finCongr_apply_coe (by simp [rows]) i

private theorem rowEquivModel_selector_val (q m : ℕ) (j : Fin m) :
    (rowEquivModel q m (Sum.inr j)).val = 3 * q * (q + 1) + j.val := by
  rfl

@[simp] private theorem rhs_eq_one_iff (q m : ℕ) (i : Fin (rows q m)) :
    rhs q m i = 1 ↔ i.val < 3 * q * (q + 1) := by
  unfold rhs
  change (match (rowEquivModel q m).symm i with
    | Sum.inl _ => (1 : F)
    | Sum.inr _ => 0) = 1 ↔ i.val < 3 * q * (q + 1)
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [rowEquivModel, coordinateEquivModel, rows]
  · intro j
    simp [rowEquivModel, coordinateEquivModel, rows]

private def coordinateRows (q a p : ℕ) : List ℕ :=
  (List.range (q + 1)).map fun t => (p * q + a) * (q + 1) + t

private def coordinateCopiesModel (q m : ℕ) (p : Fin 3) (a : Fin q) :
    List (Fin (rows q m)) :=
  (List.finRange (q + 1)).map fun t =>
    rowCastEquiv q m (rowEquivModel q m (Sum.inl ((p, a), t)))

private theorem coordinateCopiesModel_val (q m : ℕ) (p : Fin 3) (a : Fin q) :
    (coordinateCopiesModel q m p a).map Fin.val = coordinateRows q a.val p.val := by
  apply List.ext_getElem
  · simp [coordinateCopiesModel, coordinateRows, List.length_finRange]
  · intro i hi₁ hi₂
    simp only [coordinateCopiesModel, List.getElem_map, List.getElem_finRange,
      Fin.cast_mk]
    rw [rowCastEquiv_val]
    simp [coordinateRows, rowEquivModel, coordinateEquivModel, finProdFinEquiv]
    ac_rfl

private def rawColumn (q : ℕ) (entry : ThreeDMTriple × ℕ) : List ℕ :=
  coordinateRows q entry.1.w 0 ++ coordinateRows q entry.1.x 1 ++
    coordinateRows q entry.1.y 2 ++ [3 * q * (q + 1) + entry.2]

private def rawValidWire (inst : ThreeDMInstance) : EquationWire :=
  let q := inst.size
  let m := inst.triples.length
  let coordinates := 3 * q * (q + 1)
  (coordinates + m, inst.triples.zipIdx.map (rawColumn q),
    (List.range (coordinates + m)).map fun i => decide (i < coordinates), q)

private theorem systemColumn_raw (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (j : Fin T.length) :
    ((system q T).rows j).map Fin.val =
      rawColumn q (⟨(T.get j).1.val, (T.get j).2.1.val, (T.get j).2.2.val⟩, j.val) := by
  change ((coordinateCopiesModel q T.length 0 (T.get j).1 ++
      coordinateCopiesModel q T.length 1 (T.get j).2.1 ++
        coordinateCopiesModel q T.length 2 (T.get j).2.2 ++
          [rowCastEquiv q T.length (rowEquivModel q T.length (Sum.inr j))]).map Fin.val) = _
  simp only [List.map_append, coordinateCopiesModel_val, List.map_singleton]
  have hlast :
      (rowCastEquiv q T.length (rowEquivModel q T.length (Sum.inr j))).val =
        3 * q * (q + 1) + j.val := by
    calc
      _ = (rowEquivModel q T.length (Sum.inr j)).val := rowCastEquiv_val _ _ _
      _ = 3 * q * (q + 1) + j.val := rowEquivModel_selector_val q T.length j
  rw [hlast]
  rfl

private def rejectedWire (q : ℕ) : EquationWire :=
  (q + 1, [], List.replicate (q + 1) true, q)

private def finiteTripleAt (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin inst.triples.length) : Fin inst.size × Fin inst.size × Fin inst.size :=
  let t := inst.triples.get i
  (⟨t.w, (hbound t (List.get_mem ..)).1⟩,
    ⟨t.x, (hbound t (List.get_mem ..)).2.1⟩,
    ⟨t.y, (hbound t (List.get_mem ..)).2.2⟩)

private def finiteTriples (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) :
    List (Fin inst.size × Fin inst.size × Fin inst.size) :=
  List.ofFn (finiteTripleAt inst hbound)

private def toFiniteIndex (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin inst.triples.length) : Fin (finiteTriples inst hbound).length :=
  Fin.cast (by simp [finiteTriples]) i

private def toSourceIndex (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) : Fin inst.triples.length :=
  Fin.cast (by simp [finiteTriples]) i

private theorem toSourceIndex_toFiniteIndex (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin inst.triples.length) :
    toSourceIndex inst hbound (toFiniteIndex inst hbound i) = i := by
  apply Fin.ext
  rfl

private theorem finiteTriples_get (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) :
    (finiteTriples inst hbound).get i = finiteTripleAt inst hbound (toSourceIndex inst hbound i) := by
  simpa [finiteTriples, toSourceIndex] using
    (List.get_ofFn (finiteTripleAt inst hbound) i)

private theorem finiteTriples_w_val (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) :
    ((finiteTriples inst hbound).get i).1.val =
      (inst.triples.get (toSourceIndex inst hbound i)).w := by
  rw [finiteTriples_get]
  rfl

private theorem finiteTriples_x_val (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) :
    ((finiteTriples inst hbound).get i).2.1.val =
      (inst.triples.get (toSourceIndex inst hbound i)).x := by
  rw [finiteTriples_get]
  rfl

private theorem finiteTriples_y_val (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) :
    ((finiteTriples inst hbound).get i).2.2.val =
      (inst.triples.get (toSourceIndex inst hbound i)).y := by
  rw [finiteTriples_get]
  rfl

private def h6Wire (q : ℕ) (T : List (Fin q × Fin q × Fin q)) : EquationWire :=
  let P := system q T
  (rows q T.length,
    (List.finRange T.length).map fun j => (P.rows j).map Fin.val,
    List.ofFn fun i : Fin (rows q T.length) => decide (rhs q T.length i = 1),
    q)

private theorem rhsBits_eq_range (q m : ℕ) :
    List.ofFn (fun i : Fin (rows q m) => decide (rhs q m i = 1)) =
      (List.range (rows q m)).map (fun i => decide (i < 3 * q * (q + 1))) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    have hir : i < rows q m := by simpa [rows] using hi₂
    have hiff := rhs_eq_one_iff q m ⟨i, hir⟩
    by_cases hp : rhs q m ⟨i, hir⟩ = 1
    · have hq := hiff.mp hp
      simp [hp, hq]
    · have hq : ¬ i < 3 * q * (q + 1) := fun h => hp (hiff.mpr h)
      simp [hp, hq]

private theorem h6Columns_eq_raw (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) :
    (List.finRange (finiteTriples inst hbound).length).map
      (fun j => ((system inst.size (finiteTriples inst hbound)).rows j).map Fin.val) =
      inst.triples.zipIdx.map (rawColumn inst.size) := by
  apply List.ext_getElem
  · simp [finiteTriples]
  · intro i hleft hright
    have hi : i < inst.triples.length := by simpa [finiteTriples] using hleft
    let j : Fin (finiteTriples inst hbound).length :=
      ⟨i, by simpa [finiteTriples] using hleft⟩
    have hsource : toSourceIndex inst hbound j = (⟨i, hi⟩ : Fin inst.triples.length) := by
      apply Fin.ext
      rfl
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getElem_zipIdx]
    rw [systemColumn_raw]
    have hget : (finiteTriples inst hbound).get j =
        finiteTripleAt inst hbound (⟨i, hi⟩ : Fin inst.triples.length) := by
      rw [finiteTriples_get, hsource]
    rw [hget]
    apply congrArg (rawColumn inst.size)
    apply Prod.ext
    · apply ThreeDMTriple.ext
      · simp [finiteTripleAt]
      · simp [finiteTripleAt]
      · simp [finiteTripleAt]
    · simp

/-- Serialize a 3DM instance to H6's equation system, rejecting any instance with an
out-of-range candidate coordinate. Candidate occurrences retain their input order and
multiplicity. -/
def systemOfDM (inst : ThreeDMInstance) : EquationWire :=
  if h : candidatesInRange inst = true then
    h6Wire inst.size (finiteTriples inst ((candidatesInRange_iff inst).mp h))
  else rejectedWire inst.size

private def rawSystemOfDM (inst : ThreeDMInstance) : EquationWire :=
  if candidatesInRange inst = true then rawValidWire inst else rejectedWire inst.size

private theorem h6Wire_eq_rawValid (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) :
    h6Wire inst.size (finiteTriples inst hbound) = rawValidWire inst := by
  have hlen : (finiteTriples inst hbound).length = inst.triples.length := by
    simp [finiteTriples]
  apply Prod.ext
  · simp [h6Wire, rawValidWire, rows, finiteTriples]
  · apply Prod.ext
    · exact h6Columns_eq_raw inst hbound
    · apply Prod.ext
      · simpa [h6Wire, rawValidWire, rows, hlen] using
          rhsBits_eq_range inst.size (finiteTriples inst hbound).length
      · rfl

private theorem systemOfDM_eq_raw (inst : ThreeDMInstance) :
    systemOfDM inst = rawSystemOfDM inst := by
  by_cases h : candidatesInRange inst = true
  · have hbound := (candidatesInRange_iff inst).mp h
    simp [systemOfDM, rawSystemOfDM, h, h6Wire_eq_rawValid]
  · simp [systemOfDM, rawSystemOfDM, h]

private theorem h6Wire_valid (q : ℕ) (T : List (Fin q × Fin q × Fin q)) :
    equationValid (h6Wire q T) := by
  change (((h6Wire q T).2.2.1.length == (h6Wire q T).1) &&
    ((h6Wire q T).2.1.all fun col => col.all fun row => row < (h6Wire q T).1)) = true
  simp only [Bool.and_eq_true]
  constructor
  · simp [h6Wire, rows]
  · apply List.all_eq_true.mpr
    intro col hcol
    rcases List.mem_map.mp hcol with ⟨j, hj, rfl⟩
    apply List.all_eq_true.mpr
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
    exact decide_eq_true r.isLt

private theorem decodePorts_h6Wire_row (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (hvalid : equationValid (h6Wire q T))
    (hcols : (h6Wire q T).2.1.length = T.length)
    (j : Fin (h6Wire q T).2.1.length) :
    (decodePorts (h6Wire q T) hvalid).rows j =
      (system q T).rows (Fin.cast hcols j) := by
  apply (List.map_injective_iff.2 Fin.val_injective)
  rw [decodePorts_row_values]
  change (((List.finRange T.length).map
      (fun j => ((system q T).rows j).map Fin.val)).get (Fin.cast (by rfl) j)) =
    ((system q T).rows (Fin.cast hcols j)).map Fin.val
  rw [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
  have hj : Fin.cast hcols j = ⟨j.val, by simpa [h6Wire] using j.isLt⟩ := by
    apply Fin.ext
    rfl
  rw [hj]
  apply congrArg (fun i : Fin T.length => ((system q T).rows i).map Fin.val)
  apply Fin.ext
  rfl

private theorem residualLE_cast
    {r c c' : ℕ} {P : Patch.Ports r c} {Q : Patch.Ports r c'}
    (hcols : c' = c)
    (hrows : ∀ j : Fin c', Q.rows j = P.rows (Fin.cast hcols j))
    (b : Fin r → F) (k : ℕ) :
    residualLE Q b k ↔ residualLE P b k := by
  cases hcols
  cases P with
  | mk pRows =>
    cases Q with
    | mk qRows =>
      have hPQ : qRows = pRows := funext hrows
      subst qRows
      rfl

private theorem binaryField_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  have hv := a.val_lt
  have hval : a.val = 0 ∨ a.val = 1 := by omega
  rcases hval with h0 | h1
  · exact Or.inl ((ZMod.val_eq_zero a).mp h0)
  · exact Or.inr ((ZMod.val_eq_one (by norm_num) a).mp h1)

private theorem decodeEquationBit (a : F) :
    (if decide (a = 1) then (1 : F) else 0) = a := by
  rcases binaryField_eq_zero_or_one a with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem decodeTarget_h6Wire (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (hvalid : equationValid (h6Wire q T)) :
    decodeTarget (h6Wire q T) hvalid = rhs q T.length := by
  funext i
  have hi : i.val < (h6Wire q T).2.2.1.length := by
    simpa [h6Wire] using i.isLt
  change (if (h6Wire q T).2.2.1.getD i.val false then (1 : F) else 0) = rhs q T.length i
  rw [← List.getElem_eq_getD false (h := hi)]
  simp only [h6Wire, List.getElem_ofFn]
  exact decodeEquationBit (rhs q T.length i)

private theorem rejectedWire_valid (q : ℕ) : equationValid (rejectedWire q) := by
  change (((List.replicate (q + 1) true).length == q + 1) &&
    ([] : List (List ℕ)).all (fun col => col.all fun row => row < q + 1)) = true
  simp

private theorem rejected_residual_weight (q : ℕ)
    (hvalid : equationValid (rejectedWire q)) (x : Fin 0 → F) :
    wt (decodeTarget (rejectedWire q) hvalid +
      Patch.mat (decodePorts (rejectedWire q) hvalid) *ᵥ x) = q + 1 := by
  have hp : decodePorts (rejectedWire q) hvalid = ⟨fun _ => []⟩ := by
    apply congrArg Patch.Ports.mk
    funext j
    exact Fin.elim0 j
  have hb : decodeTarget (rejectedWire q) hvalid = fun _ => (1 : F) := by
    funext i
    have hi : i.val < (rejectedWire q).2.2.1.length := by
      simpa [rejectedWire] using i.isLt
    change (if (rejectedWire q).2.2.1.getD i.val false then (1 : F) else 0) = 1
    rw [← List.getElem_eq_getD false (h := hi)]
    simp [rejectedWire, List.getElem_replicate]
  have hx : x = 0 := by
    funext i
    exact Fin.elim0 i
  rw [hb, hx]
  have hzero : Patch.mat (decodePorts (rejectedWire q) hvalid) *ᵥ
      (0 : Fin 0 → F) = 0 := by
    exact Matrix.mulVec_zero _
  rw [hzero]
  change hammingNorm (fun _ : Fin (q + 1) => (1 : F)) = q + 1
  change (Finset.univ.filter fun _ : Fin (q + 1) => (1 : F) ≠ 0).card = q + 1
  have hset :
      (Finset.univ.filter fun _ : Fin (q + 1) => (1 : F) ≠ 0) = Finset.univ := by
    ext i
    simp
  rw [hset]
  simp

private theorem h6Wire_yes_iff_residual (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) :
    h6Wire q T ∈ equationYes ↔ residualLE (system q T) (rhs q T.length) q := by
  have hv := h6Wire_valid q T
  have hc : (h6Wire q T).2.1.length = T.length := by simp [h6Wire]
  have hrows := decodePorts_h6Wire_row q T hv hc
  have htransport := residualLE_cast hc hrows (rhs q T.length) q
  constructor
  · rintro ⟨hv', hr⟩
    have hp : hv' = hv := Subsingleton.elim _ _
    rw [hp, decodeTarget_h6Wire q T hv] at hr
    exact htransport.mp hr
  · intro hr
    refine ⟨hv, ?_⟩
    have hres := htransport.mpr hr
    have hthr : (h6Wire q T).2.2.2 = q := rfl
    rw [decodeTarget_h6Wire q T hv, hthr]
    exact hres

private theorem h6Wire_yes_iff_perfect (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) :
    h6Wire q T ∈ equationYes ↔ Perfect q T := by
  exact (h6Wire_yes_iff_residual q T).trans
    ((threshold_iff (system q T) (rhs q T.length) q).symm.trans
      (perfect_iff q T).symm)

private theorem rejected_not_equationYes (q : ℕ) :
    rejectedWire q ∉ equationYes := by
  have hv := rejectedWire_valid q
  intro hs
  rcases hs with ⟨hv', hres⟩
  have : hv' = hv := Subsingleton.elim _ _
  rw [this] at hres
  rcases hres with ⟨x, hx⟩
  rw [rejected_residual_weight q hv x] at hx
  have hle : q + 1 ≤ q := hx
  omega

private theorem selected_coordinate_perm {q m : ℕ} (S : Finset (Fin m))
    (f : Fin m → Fin q)
    (hcard : ∀ a : Fin q, (S.filter fun i => f i = a).card = 1) :
    (S.toList.map fun i => (f i).val).Perm (List.range q) := by
  classical
  apply List.perm_iff_count.mpr
  intro n
  by_cases hn : n < q
  · let a : Fin q := ⟨n, hn⟩
    have hfin : (S.toList.map f).count a = 1 := by
      rw [count_map_eq_card_filter_toFinset S.nodup_toList]
      simpa using hcard a
    have hnat : (S.toList.map fun i => (f i).val).count n = 1 := by
      have hmap : (S.toList.map f).map Fin.val =
          S.toList.map (fun i => (f i).val) := by
        rw [List.map_map]
        rfl
      calc
        _ = ((S.toList.map f).map Fin.val).count a.val := by
          rw [← hmap]
        _ = 1 := by
          rw [List.count_map_of_injective (S.toList.map f) Fin.val Fin.val_injective a]
          exact hfin
    simpa [List.count_range, hn] using hnat
  · have hq : q ≤ n := Nat.le_of_not_gt hn
    have hzero : (S.toList.map fun i => (f i).val).count n = 0 := by
      apply List.count_eq_zero.mpr
      intro hnmem
      rcases List.mem_map.mp hnmem with ⟨i, hi, hval⟩
      have hlt := (f i).isLt
      omega
    simpa [List.count_range, Nat.not_lt_of_ge hq] using hzero

private noncomputable def occurrenceIndex (inst : ThreeDMInstance)
    (t : {t // t ∈ inst.triples}) : Fin inst.triples.length :=
  Classical.choose (exists_fin_get t.property)

private theorem occurrenceIndex_get (inst : ThreeDMInstance)
    (t : {t // t ∈ inst.triples}) : inst.triples.get (occurrenceIndex inst t) = t.1 :=
  Classical.choose_spec (exists_fin_get t.property)

private theorem occurrenceIndex_injective (inst : ThreeDMInstance) :
    Function.Injective (occurrenceIndex inst) := by
  intro t u h
  apply Subtype.ext
  calc
    t.1 = inst.triples.get (occurrenceIndex inst t) := (occurrenceIndex_get inst t).symm
    _ = inst.triples.get (occurrenceIndex inst u) := congrArg _ h
    _ = u.1 := occurrenceIndex_get inst u

private theorem perfect_iff_matching (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) :
    Perfect inst.size (finiteTriples inst hbound) ↔ ∃ M, IsThreeDM inst M := by
  classical
  constructor
  · rintro ⟨S, hw, hx, hy⟩
    let M := S.toList.map fun i =>
      inst.triples.get (toSourceIndex inst hbound i)
    have hpermW : (M.map ThreeDMTriple.w).Perm (List.range inst.size) := by
      have hperm := selected_coordinate_perm S
        (fun i => ((finiteTriples inst hbound).get i).1) hw
      have hmap : M.map ThreeDMTriple.w =
          S.toList.map fun i => ((finiteTriples inst hbound).get i).1.val := by
        dsimp [M]
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        symm
        exact finiteTriples_w_val inst hbound i
      exact hmap ▸ hperm
    have hpermX : (M.map ThreeDMTriple.x).Perm (List.range inst.size) := by
      have hperm := selected_coordinate_perm S
        (fun i => ((finiteTriples inst hbound).get i).2.1) hx
      have hmap : M.map ThreeDMTriple.x =
          S.toList.map fun i => ((finiteTriples inst hbound).get i).2.1.val := by
        dsimp [M]
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        symm
        exact finiteTriples_x_val inst hbound i
      exact hmap ▸ hperm
    have hpermY : (M.map ThreeDMTriple.y).Perm (List.range inst.size) := by
      have hperm := selected_coordinate_perm S
        (fun i => ((finiteTriples inst hbound).get i).2.2) hy
      have hmap : M.map ThreeDMTriple.y =
          S.toList.map fun i => ((finiteTriples inst hbound).get i).2.2.val := by
        dsimp [M]
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        symm
        exact finiteTriples_y_val inst hbound i
      exact hmap ▸ hperm
    refine ⟨M, ?_, hpermW, hpermX, hpermY⟩
    intro t ht
    rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
    exact List.get_mem ..
  · rintro ⟨M, hM⟩
    let occ : {t // t ∈ M} → Fin inst.triples.length := fun t =>
      occurrenceIndex inst ⟨t.1, hM.subset_triples t.1 t.2⟩
    let occFin : {t // t ∈ M} → Fin (finiteTriples inst hbound).length :=
      fun t => toFiniteIndex inst hbound (occ t)
    let I := M.attach.map occFin
    have hinj : Function.Injective occ := by
      intro t u h
      apply Subtype.ext
      have hsource :
          (⟨t.1, hM.subset_triples t.1 t.2⟩ : {t // t ∈ inst.triples}) =
            ⟨u.1, hM.subset_triples u.1 u.2⟩ := occurrenceIndex_injective inst h
      exact congrArg (fun v : {t // t ∈ inst.triples} => v.1) hsource
    have hinjFin : Function.Injective occFin := by
      intro t u h
      apply Subtype.ext
      have hval : (occ t).val = (occ u).val := by
        simpa [occFin, toFiniteIndex] using congrArg Fin.val h
      exact congrArg Subtype.val (hinj (Fin.ext hval))
    have hI : I.Nodup := by
      exact (List.nodup_attach.mpr hM.nodup).map hinjFin
    let S := I.toFinset
    have hmapW : (I.map fun i => ((finiteTriples inst hbound).get i).1.val) =
        M.map ThreeDMTriple.w := by
      dsimp [I]
      rw [List.map_map]
      calc
        M.attach.map (fun t => ((finiteTriples inst hbound).get (occFin t)).1.val) =
            M.attach.map (fun t => t.1.w) := by
              apply List.map_congr_left
              intro t ht
              have hsource :
                  inst.triples.get (occ t) = t.1 :=
                occurrenceIndex_get inst ⟨t.1, hM.subset_triples t.1 t.2⟩
              rw [finiteTriples_get]
              have hindex : toSourceIndex inst hbound (occFin t) = occ t := by
                dsimp [occFin]
                exact toSourceIndex_toFiniteIndex inst hbound (occ t)
              rw [hindex]
              exact congrArg ThreeDMTriple.w hsource
        _ = M.map ThreeDMTriple.w := by
          calc
            M.attach.map (fun t => t.1.w) =
                (M.attach.map Subtype.val).map ThreeDMTriple.w := by
              rw [List.map_map]
              rfl
            _ = M.map ThreeDMTriple.w := by rw [List.attach_map_subtype_val]
    have hmapX : (I.map fun i => ((finiteTriples inst hbound).get i).2.1.val) =
        M.map ThreeDMTriple.x := by
      dsimp [I]
      rw [List.map_map]
      calc
        M.attach.map (fun t => ((finiteTriples inst hbound).get (occFin t)).2.1.val) =
            M.attach.map (fun t => t.1.x) := by
              apply List.map_congr_left
              intro t ht
              have hsource :
                  inst.triples.get (occ t) = t.1 :=
                occurrenceIndex_get inst ⟨t.1, hM.subset_triples t.1 t.2⟩
              rw [finiteTriples_get]
              have hindex : toSourceIndex inst hbound (occFin t) = occ t := by
                dsimp [occFin]
                exact toSourceIndex_toFiniteIndex inst hbound (occ t)
              rw [hindex]
              exact congrArg ThreeDMTriple.x hsource
        _ = M.map ThreeDMTriple.x := by
          calc
            M.attach.map (fun t => t.1.x) =
                (M.attach.map Subtype.val).map ThreeDMTriple.x := by
              rw [List.map_map]
              rfl
            _ = M.map ThreeDMTriple.x := by rw [List.attach_map_subtype_val]
    have hmapY : (I.map fun i => ((finiteTriples inst hbound).get i).2.2.val) =
        M.map ThreeDMTriple.y := by
      dsimp [I]
      rw [List.map_map]
      calc
        M.attach.map (fun t => ((finiteTriples inst hbound).get (occFin t)).2.2.val) =
            M.attach.map (fun t => t.1.y) := by
              apply List.map_congr_left
              intro t ht
              have hsource :
                  inst.triples.get (occ t) = t.1 :=
                occurrenceIndex_get inst ⟨t.1, hM.subset_triples t.1 t.2⟩
              rw [finiteTriples_get]
              have hindex : toSourceIndex inst hbound (occFin t) = occ t := by
                dsimp [occFin]
                exact toSourceIndex_toFiniteIndex inst hbound (occ t)
              rw [hindex]
              exact congrArg ThreeDMTriple.y hsource
        _ = M.map ThreeDMTriple.y := by
          calc
            M.attach.map (fun t => t.1.y) =
                (M.attach.map Subtype.val).map ThreeDMTriple.y := by
              rw [List.map_map]
              rfl
            _ = M.map ThreeDMTriple.y := by rw [List.attach_map_subtype_val]
    refine ⟨S, ?_, ?_, ?_⟩
    · intro a
      calc
        (S.filter fun i => ((finiteTriples inst hbound).get i).1 = a).card =
            (I.map fun i => ((finiteTriples inst hbound).get i).1).count a := by
              symm
              exact count_map_eq_card_filter_toFinset hI _ a
        _ = (M.map ThreeDMTriple.w).count a.val := by
              calc
                _ = ((I.map fun i => ((finiteTriples inst hbound).get i).1).map Fin.val).count a.val :=
                  (List.count_map_of_injective _ Fin.val Fin.val_injective a).symm
                _ = (M.map ThreeDMTriple.w).count a.val := by
                  apply congrArg (fun xs : List ℕ => xs.count a.val)
                  calc
                    (I.map fun i => ((finiteTriples inst hbound).get i).1).map Fin.val =
                        I.map fun i => ((finiteTriples inst hbound).get i).1.val := by
                          rw [List.map_map]
                          rfl
                    _ = M.map ThreeDMTriple.w := hmapW
        _ = 1 := by
              have hc := (List.perm_iff_count.mp hM.perm_w) a.val
              simpa [List.count_range, a.isLt] using hc
    · intro a
      calc
        (S.filter fun i => ((finiteTriples inst hbound).get i).2.1 = a).card =
            (I.map fun i => ((finiteTriples inst hbound).get i).2.1).count a := by
              symm
              exact count_map_eq_card_filter_toFinset hI _ a
        _ = (M.map ThreeDMTriple.x).count a.val := by
              calc
                _ = ((I.map fun i => ((finiteTriples inst hbound).get i).2.1).map Fin.val).count a.val :=
                  (List.count_map_of_injective _ Fin.val Fin.val_injective a).symm
                _ = (M.map ThreeDMTriple.x).count a.val := by
                  apply congrArg (fun xs : List ℕ => xs.count a.val)
                  calc
                    (I.map fun i => ((finiteTriples inst hbound).get i).2.1).map Fin.val =
                        I.map fun i => ((finiteTriples inst hbound).get i).2.1.val := by
                          rw [List.map_map]
                          rfl
                    _ = M.map ThreeDMTriple.x := hmapX
        _ = 1 := by
              have hc := (List.perm_iff_count.mp hM.perm_x) a.val
              simpa [List.count_range, a.isLt] using hc
    · intro a
      calc
        (S.filter fun i => ((finiteTriples inst hbound).get i).2.2 = a).card =
            (I.map fun i => ((finiteTriples inst hbound).get i).2.2).count a := by
              symm
              exact count_map_eq_card_filter_toFinset hI _ a
        _ = (M.map ThreeDMTriple.y).count a.val := by
              calc
                _ = ((I.map fun i => ((finiteTriples inst hbound).get i).2.2).map Fin.val).count a.val :=
                  (List.count_map_of_injective _ Fin.val Fin.val_injective a).symm
                _ = (M.map ThreeDMTriple.y).count a.val := by
                  apply congrArg (fun xs : List ℕ => xs.count a.val)
                  calc
                    (I.map fun i => ((finiteTriples inst hbound).get i).2.2).map Fin.val =
                        I.map fun i => ((finiteTriples inst hbound).get i).2.2.val := by
                          rw [List.map_map]
                          rfl
                    _ = M.map ThreeDMTriple.y := hmapY
        _ = 1 := by
              have hc := (List.perm_iff_count.mp hM.perm_y) a.val
              simpa [List.count_range, a.isLt] using hc

/-- A 3DM instance is YES exactly when its serialized equation system is feasible. -/
theorem systemOfDM_iff (inst : ThreeDMInstance) :
    inst ∈ ThreeDM ↔ systemOfDM inst ∈ equationYes := by
  classical
  change (∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) ∧
    (∃ M, IsThreeDM inst M) ↔ systemOfDM inst ∈ equationYes
  by_cases h : candidatesInRange inst = true
  · let hb := (candidatesInRange_iff inst).mp h
    have hwire : systemOfDM inst = h6Wire inst.size (finiteTriples inst hb) := by
      simp [systemOfDM, h]
    rw [hwire]
    constructor
    · rintro ⟨_, hmatching⟩
      have hperfect := (perfect_iff_matching inst hb).2 hmatching
      exact (h6Wire_yes_iff_perfect _ _).2 hperfect
    · intro heq
      have hperfect := (h6Wire_yes_iff_perfect _ _).1 heq
      exact ⟨hb, (perfect_iff_matching inst hb).1 hperfect⟩
  · have hnot : ¬ (∀ t ∈ inst.triples,
        t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) := by
      intro hb
      exact h ((candidatesInRange_iff inst).2 hb)
    have hwire : systemOfDM inst = rejectedWire inst.size := by
      simp [systemOfDM, h]
    rw [hwire]
    constructor
    · rintro ⟨hb, _⟩
      exact (hnot hb).elim
    · intro heq
      exact (rejected_not_equationYes inst.size heq).elim

/-- The exact source-to-equation reduction is polynomial time under the pinned encodings. -/
theorem dm_poly : ComputableInPolyTime systemOfDM encThreeDM encEq := by
  have hraw : ComputableInPolyTime rawSystemOfDM encThreeDM encEq := by
    polytime [rawSystemOfDM, rawValidWire, rawColumn, coordinateRows, rejectedWire,
      candidatesInRange, tripleInRange]
  exact hraw.of_enc_eq fun inst => congrArg encEq (systemOfDM_eq_raw inst)

end TDA.Simplicial.Localization
