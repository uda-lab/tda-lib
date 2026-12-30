import TDAFrontier.Persistence.InterleavingComplexity.Encoding
import TDA.Persistence.InterleavingComplexity.Check
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput
open Turing.MultiTapeTM

/-- Recover the signed integer numerator from a wire rational's sign and magnitude fields. -/
def ratCodeNumerator (r : RatCode) : ℤ :=
  if r.1 then -(r.2.1 : ℤ) else r.2.1

/-- Compare two raw wire rationals with a natural shift on the right. Rational-order semantics
require both encoded denominators to be positive. -/
def shiftedRatCodeLE (x : RatCode × (RatCode × ℕ)) : Bool :=
  let r := x.1
  let s := x.2.1
  let k := x.2.2
  decide (ratCodeNumerator r * (s.2.2 : ℤ) ≤
    ratCodeNumerator s * (r.2.2 : ℤ) + (k : ℤ) * (r.2.2 : ℤ) * (s.2.2 : ℤ))

private theorem ratCodeValue_eq_div (r : RatCode) :
    ratCodeValue r = (ratCodeNumerator r : ℚ) / (r.2.2 : ℚ) := by
  rcases r with ⟨negative, numerator, denominator⟩
  cases negative
  · simp [ratCodeValue, ratCodeNumerator]
  · simp [ratCodeValue, ratCodeNumerator]
    ring

/-- The signed cross-product comparison agrees with rational order for positive denominators. -/
theorem shiftedRatCodeLE_correct (r s : RatCode) (k : ℕ)
    (hr : 0 < r.2.2) (hs : 0 < s.2.2) :
    shiftedRatCodeLE (r, (s, k)) = true ↔ ratCodeValue r ≤ ratCodeValue s + k := by
  have hb : (0 : ℚ) < (r.2.2 : ℚ) := by exact_mod_cast hr
  have hd : (0 : ℚ) < (s.2.2 : ℚ) := by exact_mod_cast hs
  have hsum : (ratCodeNumerator s : ℚ) / (s.2.2 : ℚ) + (k : ℚ) =
      ((ratCodeNumerator s : ℚ) + (k : ℚ) * (s.2.2 : ℚ)) / (s.2.2 : ℚ) := by
    field_simp
  have hcross :
      (ratCodeNumerator r : ℚ) * (s.2.2 : ℚ) ≤
        (ratCodeNumerator s : ℚ) * (r.2.2 : ℚ) + (k : ℚ) * (r.2.2 : ℚ) * (s.2.2 : ℚ) ↔
      (ratCodeNumerator r : ℚ) / (r.2.2 : ℚ) ≤
        (ratCodeNumerator s : ℚ) / (s.2.2 : ℚ) + (k : ℚ) := by
    rw [hsum, div_le_div_iff₀ hb hd]
    rw [show (ratCodeNumerator s : ℚ) * (r.2.2 : ℚ) +
        (k : ℚ) * (r.2.2 : ℚ) * (s.2.2 : ℚ) =
          ((ratCodeNumerator s : ℚ) + (k : ℚ) * (s.2.2 : ℚ)) *
            (r.2.2 : ℚ) by ring]
  unfold shiftedRatCodeLE
  simp only [decide_eq_true_eq]
  rw [ratCodeValue_eq_div r, ratCodeValue_eq_div s]
  exact_mod_cast hcross

/-- Accept exactly parsed pairs whose two raw presentations pass graded-support validation. -/
def gradedSupportOK (z : PairCode) : Bool :=
  match parse z with
  | none => false
  | some I =>
    match validateInput I with
    | .ok _ => true
    | .error _ => false

private theorem validateInput_eq_ok_iff (I : RawInput) :
    (∃ J, validateInput I = .ok J) ↔
      supportCheck I.left = true ∧ supportCheck I.right = true := by
  constructor
  · rintro ⟨J, hJ⟩
    unfold validateInput at hJ
    cases hl : validate I.left with
    | error e =>
      rw [hl] at hJ
      change Except.error e = Except.ok J at hJ
      contradiction
    | ok left =>
      cases hr : validate I.right with
      | error e =>
        rw [hl, hr] at hJ
        change Except.error e = Except.ok J at hJ
        contradiction
      | ok right =>
        have hleft : supportCheck I.left = true := by
          unfold validate at hl
          split at hl
          · assumption
          · contradiction
        have hright : supportCheck I.right = true := by
          unfold validate at hr
          split at hr
          · assumption
          · contradiction
        exact ⟨hleft, hright⟩
  · rintro ⟨hl, hr⟩
    refine ⟨⟨⟨I.left, (supportCheck_eq_true_iff I.left).mp hl⟩,
      ⟨I.right, (supportCheck_eq_true_iff I.right).mp hr⟩⟩, ?_⟩
    exact validateInput_eq_ok_of_support I
      ((supportCheck_eq_true_iff I.left).mp hl)
      ((supportCheck_eq_true_iff I.right).mp hr)

/-- The accepted wire pairs are exactly parsed inputs with support-valid presentations. -/
theorem gradedSupportOK_eq_true_iff (z : PairCode) :
    gradedSupportOK z = true ↔
      ∃ I, parse z = some I ∧ supportCheck I.left = true ∧ supportCheck I.right = true := by
  cases hp : parse z with
  | none => simp [gradedSupportOK, hp]
  | some I =>
    simp only [gradedSupportOK, hp]
    constructor
    · intro h
      cases hv : validateInput I with
      | error e => simp [hv] at h
      | ok J =>
        have hs := (validateInput_eq_ok_iff I).mp ⟨J, hv⟩
        exact ⟨I, rfl, hs.1, hs.2⟩
    · rintro ⟨I', hI', hleft, hright⟩
      have hI : I' = I := Option.some.inj hI'.symm
      subst I'
      have hvalid := (validateInput_eq_ok_iff I).mpr ⟨hleft, hright⟩
      obtain ⟨J, hJ⟩ := hvalid
      simp [hJ]

private def presentationSupportEntryScan (p : PresCode) (i j : ℕ) : Bool :=
  let generator := p.1.getD j ((false, 0, 1), (false, 0, 1))
  let relation := p.2.1.getD i ((false, 0, 1), (false, 0, 1))
  if (p.2.2.getD i []).getD j false then
    shiftedRatCodeLE (generator.1, (relation.1, 0)) &&
      shiftedRatCodeLE (generator.2, (relation.2, 0))
  else true

private def presentationSupportScan (p : PresCode) : Bool :=
  (List.range p.2.1.length).all fun i =>
    (List.range p.1.length).all fun j => presentationSupportEntryScan p i j

private def gradedSupportWireScan (z : PairCode) : Bool :=
  if wireShapeOK z then
    presentationSupportScan z.1 && presentationSupportScan z.2
  else false

/-- Signed cross multiplication is polynomial-time on the exact raw rational encoding. -/
@[fun_prop] theorem shiftedRatCodeLE_poly :
    ComputableInPolyTime shiftedRatCodeLE
      (encProd encRatCode (encProd encRatCode encNat)) encBool := by
  polytime [shiftedRatCodeLE, ratCodeNumerator]

private theorem presentationSupportScan_poly :
    ComputableInPolyTime presentationSupportScan encPresCode encBool := by
  polytime [presentationSupportScan, presentationSupportEntryScan]

private theorem gradedSupportWireScan_poly :
    ComputableInPolyTime gradedSupportWireScan encPair encBool := by
  have hpair : ComputableInPolyTime
      (fun z => presentationSupportScan z.1 && presentationSupportScan z.2)
      encPair encBool := by
    have hleft := presentationSupportScan_poly.comp
      (ComputableInPolyTime.fst encPresCode encPresCode)
    have hright := presentationSupportScan_poly.comp
      (ComputableInPolyTime.snd encPresCode encPresCode)
    exact ComputableInPolyTime.bool_and.comp (hleft.prod hright)
  exact wireShapeOK_poly.ite' hpair (ComputableInPolyTime.const false)

private theorem presentationSupportEntryScan_eq_true_iff
    (p : PresCode) (X : RawPresentation) (hp : parsePresentation p = some X)
    (i : Fin X.relationCount) (j : Fin X.generatorCount)
    (hi : i.val < p.2.1.length) (hj : j.val < p.1.length) :
    presentationSupportEntryScan p i.val j.val = true ↔
      X.coefficients i j = 0 ∨ ∀ c, X.generatorGrade j c ≤ X.relationGrade i c := by
  have hshape := (parsePresentation_isSome_iff p).mp (by rw [hp]; rfl)
  let generator := p.1.getD j.val ((false, 0, 1), (false, 0, 1))
  let relation := p.2.1.getD i.val ((false, 0, 1), (false, 0, 1))
  have hgenmem : generator ∈ p.1 := by
    have hget : generator = p.1[j.val] := List.getD_eq_getElem _ _ hj
    rw [hget]
    exact List.mem_iff_getElem.mpr ⟨j.val, hj, rfl⟩
  have hrelmem : relation ∈ p.2.1 := by
    have hget : relation = p.2.1[i.val] := List.getD_eq_getElem _ _ hi
    rw [hget]
    exact List.mem_iff_getElem.mpr ⟨i.val, hi, rfl⟩
  have hgenpos := hshape.2.2.1 generator hgenmem
  have hrelpos := hshape.2.2.2 relation hrelmem
  have hgen0 : X.generatorGrade j 0 = ratCodeValue generator.1 := by
    simpa [generator, pointCodeValue] using parsePresentation_generatorGrade_eq hp j 0
  have hgen1 : X.generatorGrade j 1 = ratCodeValue generator.2 := by
    simpa [generator, pointCodeValue] using parsePresentation_generatorGrade_eq hp j 1
  have hrel0 : X.relationGrade i 0 = ratCodeValue relation.1 := by
    simpa [relation, pointCodeValue] using parsePresentation_relationGrade_eq hp i 0
  have hrel1 : X.relationGrade i 1 = ratCodeValue relation.2 := by
    simpa [relation, pointCodeValue] using parsePresentation_relationGrade_eq hp i 1
  have hcmp0 : shiftedRatCodeLE (generator.1, (relation.1, 0)) = true ↔
      X.generatorGrade j 0 ≤ X.relationGrade i 0 := by
    calc
      _ ↔ ratCodeValue generator.1 ≤ ratCodeValue relation.1 + 0 :=
        shiftedRatCodeLE_correct _ _ 0 hgenpos.1 hrelpos.1
      _ ↔ X.generatorGrade j 0 ≤ X.relationGrade i 0 := by simp [hgen0, hrel0]
  have hcmp1 : shiftedRatCodeLE (generator.2, (relation.2, 0)) = true ↔
      X.generatorGrade j 1 ≤ X.relationGrade i 1 := by
    calc
      _ ↔ ratCodeValue generator.2 ≤ ratCodeValue relation.2 + 0 :=
        shiftedRatCodeLE_correct _ _ 0 hgenpos.2 hrelpos.2
      _ ↔ X.generatorGrade j 1 ≤ X.relationGrade i 1 := by simp [hgen1, hrel1]
  have hcoeff := parsePresentation_coefficient_eq hp i j
  change X.coefficients i j =
    (if (p.2.2.getD i.val []).getD j.val false then (1 : ZMod 2) else 0) at hcoeff
  cases hb : (p.2.2.getD i.val []).getD j.val false with
  | false =>
    have hcoeff' := hcoeff
    rw [hb] at hcoeff'
    have hzero : X.coefficients i j = 0 := by simpa using hcoeff'
    constructor
    · intro _
      exact Or.inl hzero
    · intro _
      change (if (p.2.2.getD i.val []).getD j.val false then
        shiftedRatCodeLE (generator.1, (relation.1, 0)) &&
          shiftedRatCodeLE (generator.2, (relation.2, 0)) else true) = true
      rw [hb]
      rfl
  | true =>
    have hcoeff' := hcoeff
    rw [hb] at hcoeff'
    have hone : X.coefficients i j = 1 := by simpa using hcoeff'
    have hnonzero : X.coefficients i j ≠ 0 := by rw [hone]; exact one_ne_zero
    constructor
    · intro hscan
      have hboth :
          shiftedRatCodeLE (generator.1, (relation.1, 0)) = true ∧
            shiftedRatCodeLE (generator.2, (relation.2, 0)) = true := by
        change (if (p.2.2.getD i.val []).getD j.val false then
          shiftedRatCodeLE (generator.1, (relation.1, 0)) &&
            shiftedRatCodeLE (generator.2, (relation.2, 0)) else true) = true at hscan
        rw [hb] at hscan
        simpa using hscan
      right
      intro c
      fin_cases c
      · exact hcmp0.mp hboth.1
      · exact hcmp1.mp hboth.2
    · intro hs
      rcases hs with hzero | hcoords
      · exact False.elim (hnonzero hzero)
      · have hboth :
            shiftedRatCodeLE (generator.1, (relation.1, 0)) = true ∧
              shiftedRatCodeLE (generator.2, (relation.2, 0)) = true :=
          ⟨hcmp0.mpr (hcoords 0), hcmp1.mpr (hcoords 1)⟩
        change (if (p.2.2.getD i.val []).getD j.val false then
          shiftedRatCodeLE (generator.1, (relation.1, 0)) &&
            shiftedRatCodeLE (generator.2, (relation.2, 0)) else true) = true
        rw [hb]
        simp [hboth]

private theorem presentationSupportScan_eq_true_iff
    (p : PresCode) (X : RawPresentation) (hp : parsePresentation p = some X) :
    presentationSupportScan p = true ↔ supportCheck X = true := by
  have hcounts := parsePresentation_counts hp
  constructor
  · intro h
    apply (supportCheck_eq_true_iff X).mpr
    intro i j hcoef c
    have hi : i.val < p.2.1.length := by rw [← hcounts.2]; exact i.isLt
    have hj : j.val < p.1.length := by rw [← hcounts.1]; exact j.isLt
    have hentry := (List.all_eq_true.mp ((List.all_eq_true.mp h)
      i.val (List.mem_range.mpr hi))) j.val (List.mem_range.mpr hj)
    rcases (presentationSupportEntryScan_eq_true_iff p X hp i j hi hj).mp hentry with
      hzero | hcoords
    · exact False.elim (hcoef hzero)
    · exact hcoords c
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    have hiLt : i < p.2.1.length := List.mem_range.mp hi
    have hjLt : j < p.1.length := List.mem_range.mp hj
    have hiFin : i < X.relationCount := by rw [hcounts.2]; exact hiLt
    have hjFin : j < X.generatorCount := by rw [hcounts.1]; exact hjLt
    let iFin : Fin X.relationCount := ⟨i, hiFin⟩
    let jFin : Fin X.generatorCount := ⟨j, hjFin⟩
    apply (presentationSupportEntryScan_eq_true_iff p X hp iFin jFin hiLt hjLt).mpr
    by_cases hzero : X.coefficients iFin jFin = 0
    · exact Or.inl hzero
    · exact Or.inr fun c =>
        (supportCheck_eq_true_iff X).mp h iFin jFin hzero c

private theorem gradedSupportWireScan_eq (z : PairCode) :
    gradedSupportWireScan z = gradedSupportOK z := by
  cases hp : parse z with
  | none => simp [gradedSupportWireScan, wireShapeOK, gradedSupportOK, hp]
  | some I =>
    cases hl : parsePresentation z.1 with
    | none => simp [parse, hl] at hp
    | some left =>
      cases hr : parsePresentation z.2 with
      | none => simp [parse, hl, hr] at hp
      | some right =>
        have hpair : RawInput.mk left right = I := by
          simpa [parse, hl, hr] using hp
        cases hpair
        have hleft := (presentationSupportScan_eq_true_iff z.1 left hl)
        have hright := (presentationSupportScan_eq_true_iff z.2 right hr)
        cases hv : validateInput ⟨left, right⟩ with
        | error e =>
          have hnot : ¬ (supportCheck left = true ∧ supportCheck right = true) := by
            intro hs
            obtain ⟨J, hJ⟩ := (validateInput_eq_ok_iff ⟨left, right⟩).mpr hs
            rw [hv] at hJ
            contradiction
          cases hls : presentationSupportScan z.1 with
          | false => simp [gradedSupportWireScan, wireShapeOK, gradedSupportOK, hp, hv, hls]
          | true =>
            cases hrs : presentationSupportScan z.2 with
            | false => simp [gradedSupportWireScan, wireShapeOK, gradedSupportOK, hp, hv, hls, hrs]
            | true =>
              have hbad := hnot ⟨hleft.mp hls, hright.mp hrs⟩
              contradiction
        | ok J =>
          have hs := (validateInput_eq_ok_iff ⟨left, right⟩).mp ⟨J, hv⟩
          have hls : presentationSupportScan z.1 = true := hleft.mpr hs.1
          have hrs : presentationSupportScan z.2 = true := hright.mpr hs.2
          simp [gradedSupportWireScan, wireShapeOK, gradedSupportOK, hp, hv, hls, hrs]

/-- The exact validator-backed support predicate has a polynomial-time wire scan. -/
theorem gradedSupportOK_poly :
    ComputableInPolyTime gradedSupportOK encPair encBool := by
  have hscan := gradedSupportWireScan_poly
  have heq : gradedSupportWireScan = gradedSupportOK := funext gradedSupportWireScan_eq
  rw [← heq]
  exact hscan

end TDA.Persistence.InterleavingComplexity
