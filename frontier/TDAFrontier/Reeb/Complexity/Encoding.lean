import TDA.Reeb.Complexity.Wire
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

set_option autoImplicit false

open Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

/-- The signed numerator magnitude and denominator in a wire fraction. -/
def encFraction : FractionCode ↪ List Bool :=
  encProd encBool (encProd encNat encNat)

/-- The vertex-marker blocks and arc-occurrence blocks of a common-grid diagram. -/
def encDiagram : DiagramCode ↪ List Bool :=
  encProd (encList (encList encBool))
    (encList (encList (encProd encNat encNat)))

/-- One common height list and two diagram codes. -/
def encIso : IsoCode ↪ List Bool :=
  encProd (encList encFraction) (encProd encDiagram encDiagram)

/-- A radius followed by a common-grid decision code. -/
def encDecision : DecisionCode ↪ List Bool := encProd encFraction encIso

private def signedNumerator (c : FractionCode) : ℤ :=
  if c.1 then -(c.2.1 : ℤ) else c.2.1

/-- Interpret the raw signed numerator magnitude divided by its denominator. -/
def fractionValue (c : FractionCode) : ℚ := mkRat (signedNumerator c) c.2.2

@[simp] theorem fractionValue_positive (num den : ℕ) :
    fractionValue (false, num, den) = (num : ℚ) / den := by
  simp [fractionValue, signedNumerator, Rat.mkRat_eq_div]

@[simp] theorem fractionValue_negative (num den : ℕ) :
    fractionValue (true, num, den) = -(num : ℚ) / den := by
  simp [fractionValue, signedNumerator, Rat.mkRat_eq_div]

/-- A raw fraction is valid exactly when its denominator is positive and it is not negative zero.
-/
def fractionValid (c : FractionCode) : Bool :=
  decide (0 < c.2.2) && (!c.1 || decide (0 < c.2.1))

/-- A raw radius has a nonnegative sign and positive denominator. -/
def validRadius (c : FractionCode) : Bool :=
  !c.1 && decide (0 < c.2.2)

/-- The raw heights have exactly the levels of `g` and decode to that grid. -/
def GridRead (hs : List FractionCode) {n : ℕ} (g : Grid n) : Prop :=
  hs.length = n + 1 ∧
    WireFraction.readGrid
      (fun i : Fin (n + 1) => hs.getD i.val (false, 0, 1)) = some g

private def crossLeft (p : FractionCode × FractionCode) : ℤ :=
  signedNumerator p.1 * (p.2.2.2 : ℤ)

private def crossRight (p : FractionCode × FractionCode) : ℤ :=
  signedNumerator p.2 * (p.1.2.2 : ℤ)

/-- Compare raw fractions by signed cross multiplication. Invalid operands compare false. -/
def fractionLT (p : FractionCode × FractionCode) : Bool :=
  if fractionValid p.1 && fractionValid p.2 then
    decide (crossLeft p < crossRight p)
  else false

/-- Compare raw fractions by signed cross multiplication. Invalid operands compare false. -/
def fractionLE (p : FractionCode × FractionCode) : Bool :=
  if fractionValid p.1 && fractionValid p.2 then
    decide (crossLeft p ≤ crossRight p)
  else false

/-- Compare raw fractions by rational value. Invalid operands compare false. -/
def fractionEq (p : FractionCode × FractionCode) : Bool :=
  fractionLE p && fractionLE (p.2, p.1)

private def shiftedNumerator (p : FractionCode × (FractionCode × Bool)) : ℤ :=
  let left := signedNumerator p.1 * (p.2.1.2.2 : ℤ)
  let right := signedNumerator p.2.1 * (p.1.2.2 : ℤ)
  if p.2.2 then left - right else left + right

/-- Add or subtract raw fractions using an explicit product denominator. Invalid operands return
`0/1`; a negative zero result is always canonicalized to positive zero. -/
def shiftFraction (p : FractionCode × (FractionCode × Bool)) : FractionCode :=
  if fractionValid p.1 && fractionValid p.2.1 then
    (decide (shiftedNumerator p < 0), (shiftedNumerator p).natAbs,
      p.1.2.2 * p.2.1.2.2)
  else (false, 0, 1)

/-- Accept a nonempty list of valid fractions whose adjacent rational values strictly increase. -/
def validGrid (hs : List FractionCode) : Bool :=
  !hs.isEmpty && hs.all fractionValid &&
    (List.range (hs.length - 1)).all (fun i =>
      fractionLT (hs.getD i (false, 0, 1), hs.getD (i + 1) (false, 0, 1)))

/-- Number of vertex markers and arc occurrences in a diagram code. -/
def diagramOccurrenceCount (d : DiagramCode) : ℕ :=
  (d.1.map List.length).sum + (d.2.map List.length).sum

/-- Number of heights, vertex markers, and arc occurrences in an isomorphism code. -/
def isoOccurrenceCount (x : IsoCode) : ℕ :=
  x.1.length + diagramOccurrenceCount x.2.1 + diagramOccurrenceCount x.2.2

private theorem signedNumerator_cross_lt_iff {a b : FractionCode}
    (ha : a.2.2 ≠ 0) (hb : b.2.2 ≠ 0) :
    signedNumerator a * (b.2.2 : ℤ) < signedNumerator b * (a.2.2 : ℤ) ↔
      fractionValue a < fractionValue b := by
  have haPos : (0 : ℚ) < a.2.2 := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hbPos : (0 : ℚ) < b.2.2 := by exact_mod_cast Nat.pos_of_ne_zero hb
  rw [fractionValue, fractionValue, Rat.mkRat_eq_div, Rat.mkRat_eq_div,
    div_lt_div_iff₀ haPos hbPos]
  exact_mod_cast Iff.rfl

private theorem signedNumerator_cross_le_iff {a b : FractionCode}
    (ha : a.2.2 ≠ 0) (hb : b.2.2 ≠ 0) :
    signedNumerator a * (b.2.2 : ℤ) ≤ signedNumerator b * (a.2.2 : ℤ) ↔
      fractionValue a ≤ fractionValue b := by
  have haPos : (0 : ℚ) < a.2.2 := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hbPos : (0 : ℚ) < b.2.2 := by exact_mod_cast Nat.pos_of_ne_zero hb
  rw [fractionValue, fractionValue, Rat.mkRat_eq_div, Rat.mkRat_eq_div,
    div_le_div_iff₀ haPos hbPos]
  exact_mod_cast Iff.rfl

theorem fractionValid_spec (c : FractionCode) :
    fractionValid c = true ↔ c.2.2 ≠ 0 ∧ (c.1 = true → c.2.1 ≠ 0) := by
  cases hs : c.1 <;> simp [fractionValid, hs, Nat.pos_iff_ne_zero]

theorem validRadius_spec (c : FractionCode) :
    validRadius c = true ↔ ∃ r, WireFraction.readRadius c = some r := by
  have hEq : validRadius c = (WireFraction.readRadius c).isSome := by
    cases c with
    | mk sign pair =>
      cases pair with
      | mk numerator denominator =>
        by_cases hs : sign = false <;> by_cases hd : denominator = 0 <;>
          simp [validRadius, WireFraction.readRadius, hs, hd, Nat.pos_iff_ne_zero]
  rw [hEq]
  cases hr : WireFraction.readRadius c <;> simp

theorem fractionLT_spec {a b : FractionCode}
    (ha : fractionValid a = true) (hb : fractionValid b = true) :
    fractionLT (a, b) = decide (fractionValue a < fractionValue b) := by
  have hda := (fractionValid_spec a).mp ha |>.1
  have hdb := (fractionValid_spec b).mp hb |>.1
  simp [fractionLT, crossLeft, crossRight, ha, hb,
    signedNumerator_cross_lt_iff hda hdb]

theorem fractionLT_invalid {a b : FractionCode}
    (h : fractionValid a = false ∨ fractionValid b = false) :
    fractionLT (a, b) = false := by
  rcases h with ha | hb
  · simp [fractionLT, ha]
  · simp [fractionLT, hb]

theorem fractionLE_spec {a b : FractionCode}
    (ha : fractionValid a = true) (hb : fractionValid b = true) :
    fractionLE (a, b) = decide (fractionValue a ≤ fractionValue b) := by
  have hda := (fractionValid_spec a).mp ha |>.1
  have hdb := (fractionValid_spec b).mp hb |>.1
  simp [fractionLE, crossLeft, crossRight, ha, hb,
    signedNumerator_cross_le_iff hda hdb]

theorem fractionLE_invalid {a b : FractionCode}
    (h : fractionValid a = false ∨ fractionValid b = false) :
    fractionLE (a, b) = false := by
  rcases h with ha | hb
  · simp [fractionLE, ha]
  · simp [fractionLE, hb]

theorem fractionEq_spec {a b : FractionCode}
    (ha : fractionValid a = true) (hb : fractionValid b = true) :
    fractionEq (a, b) = decide (fractionValue a = fractionValue b) := by
  rw [fractionEq, fractionLE_spec ha hb, fractionLE_spec hb ha]
  simp [le_antisymm_iff]

theorem fractionEq_invalid {a b : FractionCode}
    (h : fractionValid a = false ∨ fractionValid b = false) :
    fractionEq (a, b) = false := by
  rcases h with ha | hb
  · simp [fractionEq, fractionLE_invalid (a := a) (b := b) (Or.inl ha),
      fractionLE_invalid (a := b) (b := a) (Or.inr ha)]
  · simp [fractionEq, fractionLE_invalid (a := a) (b := b) (Or.inr hb),
      fractionLE_invalid (a := b) (b := a) (Or.inl hb)]

private theorem signedMagnitude_value (z : ℤ) :
    (if decide (z < 0) then -(z.natAbs : ℤ) else z.natAbs) = z := by
  by_cases hz : z < 0
  · simp [hz, Int.ofNat_natAbs_of_nonpos hz.le]
  · simp [hz, Int.natAbs_of_nonneg (le_of_not_gt hz)]

theorem shiftFraction_value {a b : FractionCode} (subtract : Bool)
    (ha : fractionValid a = true) (hb : fractionValid b = true) :
    fractionValue (shiftFraction (a, (b, subtract))) =
      if subtract then fractionValue a - fractionValue b
      else fractionValue a + fractionValue b := by
  have hda := (fractionValid_spec a).mp ha |>.1
  have hdb := (fractionValid_spec b).mp hb |>.1
  have hdaQ : (a.2.2 : ℚ) ≠ 0 := by exact_mod_cast hda
  have hdbQ : (b.2.2 : ℚ) ≠ 0 := by exact_mod_cast hdb
  have hdenQ : ((a.2.2 * b.2.2 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero hda hdb
  let z := shiftedNumerator (a, (b, subtract))
  have hsign : signedNumerator (decide (z < 0), z.natAbs, a.2.2 * b.2.2) = z := by
    simpa [signedNumerator] using signedMagnitude_value z
  have hrepresentation : fractionValue (shiftFraction (a, (b, subtract))) =
      (z : ℚ) / (a.2.2 * b.2.2 : ℚ) := by
    simp only [shiftFraction, ha, hb, Bool.true_and, ite_true]
    simp only [fractionValue, Rat.mkRat_eq_div]
    dsimp [z]
    rw [hsign]
    congr 1
    exact Nat.cast_mul _ _
  rw [hrepresentation]
  simp only [fractionValue, Rat.mkRat_eq_div]
  by_cases hsa : a.1 = true <;> by_cases hsb : b.1 = true <;> cases subtract <;>
    simp [z, shiftedNumerator, signedNumerator, hsa, hsb] <;>
    field_simp [hdaQ, hdbQ, hdenQ] <;> ring

theorem shiftFraction_valid {a b : FractionCode} (subtract : Bool)
    (ha : fractionValid a = true) (hb : fractionValid b = true) :
    fractionValid (shiftFraction (a, (b, subtract))) = true := by
  have hda := (fractionValid_spec a).mp ha |>.1
  have hdb := (fractionValid_spec b).mp hb |>.1
  have hden : a.2.2 * b.2.2 ≠ 0 := Nat.mul_ne_zero hda hdb
  simp only [shiftFraction, ha, hb, Bool.true_and, ite_true]
  apply (fractionValid_spec _).2
  refine ⟨hden, ?_⟩
  intro hs
  have hneg : shiftedNumerator (a, (b, subtract)) < 0 := of_decide_eq_true hs
  intro hzero
  have hz : shiftedNumerator (a, (b, subtract)) = 0 := Int.natAbs_eq_zero.mp hzero
  omega

theorem shiftFraction_invalid {a b : FractionCode} (subtract : Bool)
    (h : fractionValid a = false ∨ fractionValid b = false) :
    shiftFraction (a, (b, subtract)) = (false, 0, 1) := by
  rcases h with ha | hb
  · simp [shiftFraction, ha]
  · simp [shiftFraction, hb]

theorem validGrid_spec (hs : List FractionCode) :
    validGrid hs = true ↔ ∃ (n : ℕ) (g : Grid n), GridRead hs g := by
  constructor
  · intro hscan
    cases hs with
    | nil => simp [validGrid] at hscan
    | cons first rest =>
      let hs : List FractionCode := first :: rest
      have hnonempty : hs ≠ [] := by simp
      have hlenPos : 0 < hs.length := List.length_pos_iff.mpr hnonempty
      let n := hs.length - 1
      have hlen : hs.length = n + 1 := by
        dsimp [n]
        omega
      have hscan' : hs.all fractionValid = true ∧
          (List.range (hs.length - 1)).all (fun i =>
            fractionLT (hs.getD i (false, 0, 1), hs.getD (i + 1) (false, 0, 1))) = true := by
        have ht := hscan
        change (!hs.isEmpty && hs.all fractionValid &&
          (List.range (hs.length - 1)).all (fun i =>
            fractionLT (hs.getD i (false, 0, 1), hs.getD (i + 1) (false, 0, 1)))) = true at ht
        simp only [Bool.and_eq_true] at ht
        exact ⟨ht.1.2, ht.2⟩
      have hvalid : ∀ i : Fin (n + 1),
          fractionValid (hs.getD i.val (false, 0, 1)) = true := by
        intro i
        apply (List.all_eq_true.mp hscan'.1)
        simp [i.isLt, hlen]
      have hadj : ∀ e : Fin n,
          fractionLT (hs.getD e.val (false, 0, 1),
            hs.getD (e.val + 1) (false, 0, 1)) = true := by
        intro e
        have hi : e.val ∈ List.range (hs.length - 1) := by
          apply List.mem_range.mpr
          omega
        simpa [hlen] using (List.all_eq_true.mp hscan'.2 e.val hi)
      let f : Fin (n + 1) → FractionCode :=
        fun i => hs.getD i.val (false, 0, 1)
      let g : Grid n :=
        ⟨fun i => fractionValue (f i), Fin.strictMono_iff_lt_succ.mpr (by
          intro e
          have ha := hvalid e.castSucc
          have hb := hvalid e.succ
          have hlt := hadj e
          have hdecide :
              decide (fractionValue (f e.castSucc) < fractionValue (f e.succ)) = true := by
            rw [← fractionLT_spec ha hb]
            exact hlt
          exact of_decide_eq_true hdecide)⟩
      have hcond :
          (∀ i, (f i).2.2 ≠ 0 ∧ ((f i).1 = true → (f i).2.1 ≠ 0)) ∧
            (∀ e : Fin n, crossLeft (f e.castSucc, f e.succ) <
              crossRight (f e.castSucc, f e.succ)) := by
        constructor
        · intro i
          exact (fractionValid_spec (f i)).mp (hvalid i)
        · intro e
          have ha := hvalid e.castSucc
          have hb := hvalid e.succ
          have hlt : fractionLT (f e.castSucc, f e.succ) = true := by
            simpa [f] using hadj e
          change (if fractionValid (f e.castSucc) && fractionValid (f e.succ) then
            decide (crossLeft (f e.castSucc, f e.succ) < crossRight (f e.castSucc, f e.succ))
            else false) = true at hlt
          rw [ha, hb] at hlt
          change decide (crossLeft (f e.castSucc, f e.succ) <
            crossRight (f e.castSucc, f e.succ)) = true at hlt
          exact of_decide_eq_true hlt
      have hread : WireFraction.readGrid f = some g := by
        unfold WireFraction.readGrid
        split
        · rfl
        · rename_i hfalse
          exact False.elim (hfalse hcond)
      exact ⟨n, g, hlen, hread⟩
  · rintro ⟨n, g, ⟨hlen, hread⟩⟩
    have hcond :
        (∀ i : Fin (n + 1),
          (hs.getD i.val (false, 0, 1)).2.2 ≠ 0 ∧
            ((hs.getD i.val (false, 0, 1)).1 = true →
              (hs.getD i.val (false, 0, 1)).2.1 ≠ 0)) ∧
        (∀ e : Fin n, crossLeft
          (hs.getD e.castSucc.val (false, 0, 1),
            hs.getD e.succ.val (false, 0, 1)) < crossRight
          (hs.getD e.castSucc.val (false, 0, 1),
            hs.getD e.succ.val (false, 0, 1))) := by
      unfold WireFraction.readGrid at hread
      split at hread
      · rename_i h
        exact h
      · simp at hread
    have hvalid : ∀ i : Fin (n + 1),
        fractionValid (hs.getD i.val (false, 0, 1)) = true := by
      intro i
      apply (fractionValid_spec _).2
      exact hcond.1 i
    have hlistEq :
        List.ofFn (fun i : Fin (n + 1) => hs.getD i.val (false, 0, 1)) = hs := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂
        rw [List.getElem_ofFn]
        exact List.getD_eq_getElem hs (false, 0, 1) hi₂
    have hAll : hs.all fractionValid = true := by
      rw [← hlistEq]
      apply List.all_eq_true.mpr
      rw [List.forall_mem_ofFn_iff]
      exact hvalid
    have hAdjacent :
        (List.range (hs.length - 1)).all (fun i =>
          fractionLT (hs.getD i (false, 0, 1), hs.getD (i + 1) (false, 0, 1))) = true := by
      rw [hlen]
      apply List.all_eq_true.mpr
      intro i hi
      have hiN : i < n := by simpa using List.mem_range.mp hi
      let e : Fin n := ⟨i, hiN⟩
      have hcross := hcond.2 e
      have hlt : fractionLT
          (hs.getD e.castSucc.val (false, 0, 1), hs.getD e.succ.val (false, 0, 1)) = true := by
        have ha := hvalid e.castSucc
        have hb := hvalid e.succ
        change (if fractionValid (hs.getD e.castSucc.val (false, 0, 1)) &&
            fractionValid (hs.getD e.succ.val (false, 0, 1)) then
          decide (crossLeft (hs.getD e.castSucc.val (false, 0, 1),
            hs.getD e.succ.val (false, 0, 1)) <
            crossRight (hs.getD e.castSucc.val (false, 0, 1),
              hs.getD e.succ.val (false, 0, 1))) else false) = true
        rw [ha, hb]
        change decide (crossLeft (hs.getD e.castSucc.val (false, 0, 1),
          hs.getD e.succ.val (false, 0, 1)) <
          crossRight (hs.getD e.castSucc.val (false, 0, 1),
            hs.getD e.succ.val (false, 0, 1))) = true
        exact decide_eq_true hcross
      simpa [e, hlen] using hlt
    have hnonempty : hs ≠ [] := by
      intro hnil
      simp [hnil] at hlen
    unfold validGrid
    rw [hAll, hAdjacent]
    simp [hnonempty]

@[fun_prop]
theorem fractionValid_poly :
    ComputableInPolyTime fractionValid encFraction encBool := by
  polytime [fractionValid, encFraction]

@[fun_prop]
theorem validRadius_poly :
    ComputableInPolyTime validRadius encFraction encBool := by
  polytime [validRadius, encFraction]

@[fun_prop]
theorem fractionLT_poly :
    ComputableInPolyTime fractionLT (encProd encFraction encFraction) encBool := by
  polytime [fractionLT, crossLeft, crossRight, signedNumerator]

@[fun_prop]
theorem fractionLE_poly :
    ComputableInPolyTime fractionLE (encProd encFraction encFraction) encBool := by
  polytime [fractionLE, crossLeft, crossRight, signedNumerator]

@[fun_prop]
theorem fractionEq_poly :
    ComputableInPolyTime fractionEq (encProd encFraction encFraction) encBool := by
  polytime [fractionEq]

@[fun_prop]
theorem validGrid_poly :
    ComputableInPolyTime validGrid (encList encFraction) encBool := by
  polytime [validGrid]

@[fun_prop]
theorem shiftFraction_poly :
    ComputableInPolyTime shiftFraction
      (encProd encFraction (encProd encFraction encBool)) encFraction := by
  polytime [shiftFraction, shiftedNumerator, signedNumerator]

private theorem nestedListOccurrenceCount_le {α : Type} (enc : α ↪ List Bool)
    (blocks : List (List α)) :
    (blocks.map List.length).sum ≤ (encList (encList enc) blocks).length := by
  calc
    (blocks.map List.length).sum ≤
        (blocks.map fun xs => (encList enc xs).length).sum := by
      apply List.sum_le_sum
      intro xs hxs
      exact Turing.MultiTapeTM.length_le_length_encList enc xs
    _ ≤ (encList (encList enc) blocks).length :=
      Turing.MultiTapeTM.sum_length_le_length_encList (encList enc) blocks

theorem diagramOccurrenceCount_le_encDiagram_length (d : DiagramCode) :
    diagramOccurrenceCount d ≤ (encDiagram d).length := by
  have hverts := nestedListOccurrenceCount_le encBool d.1
  have harcs := nestedListOccurrenceCount_le (encProd encNat encNat) d.2
  simp only [diagramOccurrenceCount, encDiagram, Turing.MultiTapeTM.length_encProd]
  omega

theorem isoOccurrenceCount_le_encIso_length (x : IsoCode) :
    isoOccurrenceCount x ≤ (encIso x).length := by
  have hheight : x.1.length ≤ (encList encFraction x.1).length :=
    Turing.MultiTapeTM.length_le_length_encList encFraction x.1
  have hleft := diagramOccurrenceCount_le_encDiagram_length x.2.1
  have hright := diagramOccurrenceCount_le_encDiagram_length x.2.2
  simp only [isoOccurrenceCount, encIso, Turing.MultiTapeTM.length_encProd]
  omega

theorem decisionOccurrenceCount_le_encDecision_length (x : DecisionCode) :
    isoOccurrenceCount x.2 ≤ (encDecision x).length := by
  have h := isoOccurrenceCount_le_encIso_length x.2
  exact h.trans (Turing.MultiTapeTM.length_le_encProd_right encFraction encIso x)

private theorem signedNumerator_size (c : FractionCode) :
    (signedNumerator c).natAbs.size = c.2.1.size := by
  by_cases hs : c.1 <;> simp [signedNumerator, hs]

private theorem one_shift_numerator_size_bound (a b : FractionCode) (subtract : Bool) :
    (shiftedNumerator (a, (b, subtract))).natAbs.size ≤
      a.2.1.size + a.2.2.size + b.2.1.size + b.2.2.size + 2 := by
  have hm₁ := Int.size_natAbs_mul_le (signedNumerator a) (b.2.2 : ℤ)
  have hm₂ := Int.size_natAbs_mul_le (signedNumerator b) (a.2.2 : ℤ)
  have hm₁' : (signedNumerator a * (b.2.2 : ℤ)).natAbs.size ≤
      a.2.1.size + b.2.2.size := by
    simpa only [Int.natAbs_natCast, signedNumerator_size] using hm₁
  have hm₂' : (signedNumerator b * (a.2.2 : ℤ)).natAbs.size ≤
      b.2.1.size + a.2.2.size := by
    simpa only [Int.natAbs_natCast, signedNumerator_size] using hm₂
  by_cases hs : subtract
  · simp [shiftedNumerator, hs]
    have hsub := Int.size_natAbs_sub_le
      (signedNumerator a * (b.2.2 : ℤ)) (signedNumerator b * (a.2.2 : ℤ))
    have hmax : max
        (signedNumerator a * (b.2.2 : ℤ)).natAbs.size
        (signedNumerator b * (a.2.2 : ℤ)).natAbs.size ≤
          a.2.1.size + a.2.2.size + b.2.1.size + b.2.2.size := by
      apply Nat.max_le.mpr
      constructor <;> omega
    have hbound := Nat.add_le_add_right hmax 1
    exact hsub.trans (hbound.trans (by omega))
  · simp [shiftedNumerator, hs]
    have hadd := Int.size_natAbs_add_le
      (signedNumerator a * (b.2.2 : ℤ)) (signedNumerator b * (a.2.2 : ℤ))
    have hmax : max
        (signedNumerator a * (b.2.2 : ℤ)).natAbs.size
        (signedNumerator b * (a.2.2 : ℤ)).natAbs.size ≤
          a.2.1.size + a.2.2.size + b.2.1.size + b.2.2.size := by
      apply Nat.max_le.mpr
      constructor <;> omega
    have hbound := Nat.add_le_add_right hmax 1
    exact hadd.trans (hbound.trans (by omega))

private theorem one_shift_denominator_size_bound (a b : FractionCode) :
    (a.2.2 * b.2.2).size ≤ a.2.2.size + b.2.2.size := Nat.size_mul_le _ _

private theorem two_shift_denominator_size_bound (a b c : FractionCode) :
    (a.2.2 * b.2.2 * c.2.2).size ≤
      a.2.2.size + b.2.2.size + c.2.2.size := by
  calc
    (a.2.2 * b.2.2 * c.2.2).size ≤ (a.2.2 * b.2.2).size + c.2.2.size :=
      Nat.size_mul_le _ _
    _ ≤ a.2.2.size + b.2.2.size + c.2.2.size := by
      have h := Nat.size_mul_le a.2.2 b.2.2
      omega

private theorem encFraction_length (c : FractionCode) :
    (encFraction c).length = 2 * c.2.1.size + c.2.2.size + 4 := by
  change (encProd encBool (encProd encNat encNat) c).length = _
  rw [length_encProd, length_encProd]
  simp only [encBool_apply, List.length_singleton, encNat_apply, Nat.size_eq_bits_len]
  omega

/-- One exact signed fraction shift has output encoding length linear in its two raw inputs. -/
theorem shiftFraction_encFraction_length_le (a b : FractionCode) (subtract : Bool) :
    (encFraction (shiftFraction (a, (b, subtract)))).length ≤
      3 * ((encFraction a).length + (encFraction b).length) := by
  by_cases ha : fractionValid a = true
  · by_cases hb : fractionValid b = true
    · have hn := one_shift_numerator_size_bound a b subtract
      have hd := one_shift_denominator_size_bound a b
      simp only [shiftFraction, ha, hb, Bool.true_and, ite_true, encFraction_length]
      omega
    · simp [shiftFraction, ha, hb, encFraction_length]
      omega
  · simp [shiftFraction, ha, encFraction_length]
    omega

example : fractionLT ((true, 2, 4), (false, 1, 2)) = true := by decide
example : fractionLE ((false, 1, 2), (false, 2, 4)) = true := by decide
example : fractionEq ((false, 1, 2), (false, 2, 4)) = true := by decide
example : shiftFraction ((true, 2, 4), ((false, 3, 2), false)) = (false, 8, 8) := by decide
example : shiftFraction ((false, 1, 2), ((false, 2, 4), true)) = (false, 0, 8) := by decide
example : shiftFraction ((false, 1, 2), ((false, 3, 2), true)) = (true, 4, 4) := by decide
example : fractionValid (false, 1, 0) = false := by decide
example : fractionValid (true, 0, 1) = false := by decide
example : shiftFraction ((false, 1, 0), ((false, 1, 2), false)) = (false, 0, 1) := by decide
example : shiftFraction ((false, 1, 2), ((true, 0, 1), false)) = (false, 0, 1) := by decide
example : validGrid [] = false := by decide
example : validGrid [(false, 1, 2), (false, 2, 4)] = false := by decide
example : validGrid [(false, 1, 2), (false, 3, 2)] = true := by decide

end TDA.Reeb.Complexity

namespace TDA.Reeb.Complexity

private abbrev rawArcBlock (d : DiagramCode) (n : ℕ) (he : d.2.length = n)
    (e : Fin n) : List (ℕ × ℕ) := d.2[e.val]'(he.symm ▸ e.isLt)

private abbrev rawVertexBlock (d : DiagramCode) (n : ℕ) (hv : d.1.length = n + 1)
    (i : Fin (n + 1)) : List Bool := d.1[i.val]'(hv.symm ▸ i.isLt)

private theorem rawArcBlock_eq_getD (d : DiagramCode) (n : ℕ)
    (he : d.2.length = n) (e : Fin n) :
    rawArcBlock d n he e = d.2.getD e.val [] := by
  simpa [rawArcBlock] using
    (List.getD_eq_getElem d.2 [] (by omega)).symm

private theorem rawVertexBlock_eq_getD (d : DiagramCode) (n : ℕ)
    (hv : d.1.length = n + 1) (i : Fin (n + 1)) :
    rawVertexBlock d n hv i = d.1.getD i.val [] := by
  simpa [rawVertexBlock] using
    (List.getD_eq_getElem d.1 [] (by omega)).symm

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
        have h := List.getD_eq_getElem (d.2.getD e.val []) (0, 0) haLt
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
        have h := (List.getD_eq_getElem (d.2.getD e []) (0, 0) haLt).symm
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
private def singletonLevel : DiagramCode := ([[false]], [])
private def twoHeights : List FractionCode := [zeroRadius, (false, 1, 1)]
private def noHeights : IsoCode := ([], singletonLevel, singletonLevel)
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
example : validPair ([zeroRadius], ([[false], [false]], []), levelEmpty) = false := by decide
example : validPair (twoHeights, ([[false], [false]], []), ordinaryGap) = false := by decide
example : validReeb ((true, 1, 2), (twoHeights, ordinaryGap, ordinaryGap)) = false := by
  decide


end TDA.Reeb.Complexity
