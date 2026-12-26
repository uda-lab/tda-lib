import TDA.Persistence.InterleavingComplexity.Check
import TDA.Persistence.InterleavingComplexity.Gap
import TDA.Persistence.InterleavingComplexity.Wire.Format
import TDA.Persistence.InterleavingComplexity.Wire.Mask

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput

/-- Codes with a zero denominator are rejected by the wire parser. -/
private def malformedPresentation : PresCode :=
  ([((false, 0, 0), (false, 0, 1))], [], [])

private def malformedPair : PairCode := (malformedPresentation, malformedPresentation)

private theorem parse_malformedPair : parse malformedPair = none := by
  rfl

/-- The wire decision problem consists of parsable inputs with a positive answer. -/
def problem : Set PairCode :=
  {z | ∃ I, parse z = some I ∧ oneYes I}

/-- Emit the concrete presentation pair for valid syntax and a fixed rejected pair otherwise. -/
def emit (φ : CNFCode) : PairCode :=
  match maskOf φ with
  | some ⟨_, M⟩ => emitMask M
  | none => malformedPair

/-- The fixed rejected code used outside the source syntax has constant wire size. -/
theorem wireSize_emit_none_le {φ : CNFCode} (h : maskOf φ = none) :
    wireSize (emit φ) ≤ 100 := by
  simp only [emit, h]
  decide

private theorem oneYes_emitMask {n : ℕ} (M : Mask n) (hn : 0 < n) :
    oneYes ⟨(presentation (left M)).raw, (presentation (right M)).raw⟩ ↔ InverseOK M := by
  constructor
  · rintro ⟨J, hJ, hi⟩
    have hvalid := validate_emitMask M
    have hEq : J = ⟨presentation (left M), presentation (right M)⟩ :=
      Except.ok.inj (hJ.symm.trans hvalid)
    subst J
    have hradius : AtRadius M 1 := by
      simpa [AtRadius] using hi
    have hthreshold := (atRadius_iff M hn 1).1 hradius
    rcases hthreshold with ⟨_, hinv⟩ | hlarge
    · exact hinv
    · norm_num at hlarge
  · intro hinv
    refine ⟨⟨presentation (left M), presentation (right M)⟩, validate_emitMask M, ?_⟩
    exact (atRadius_iff M hn 1).2 (Or.inl ⟨by norm_num, hinv⟩)

/-- The emitted pair is a positive wire instance exactly for satisfiable valid CNF syntax. -/
theorem emit_iff (φ : CNFCode) : emit φ ∈ problem ↔ GoodSat φ := by
  unfold problem
  cases hmask : maskOf φ with
  | none =>
      have hnot : ¬ SyntaxOK φ := (maskOf_none_iff φ).mp hmask
      constructor
      · rintro ⟨I, hparse, _⟩
        rw [emit, hmask, parse_malformedPair] at hparse
        cases hparse
      · intro hgood
        exact False.elim (hnot hgood.1)
  | some result =>
      rcases result with ⟨n, M⟩
      have hpos : 0 < n := maskOf_success_pos hmask
      have hinviff : InverseOK M ↔ GoodSat φ := maskOf_success_inverse_iff hmask
      constructor
      · rintro ⟨I, hparse, hyes⟩
        have hparse' : parse (emitMask M) = some I := by
          simpa [emit, hmask] using hparse
        have hparsed := parse_emitMask M
        have hI : I = ⟨(presentation (left M)).raw, (presentation (right M)).raw⟩ :=
          Option.some.inj (hparse'.symm.trans hparsed)
        subst I
        exact hinviff.mp ((oneYes_emitMask M hpos).mp hyes)
      · intro hgood
        refine ⟨⟨(presentation (left M)).raw, (presentation (right M)).raw⟩,
          (by simpa [emit, hmask] using parse_emitMask M), ?_⟩
        exact (oneYes_emitMask M hpos).mpr (hinviff.mpr hgood)

end TDA.Persistence.InterleavingComplexity
