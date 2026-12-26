import TDA.Persistence.InterleavingComplexity.Wire

namespace TDA.Persistence.InterleavingComplexity

private def clientCNF : CNFCode :=
  [[(7, true), (101, false), (4096, true)],
    [(7, false), (101, true), (2048, true)]]

private theorem clientCNF_good : GoodSat clientCNF := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [clientCNF] at hc
    rcases hc with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  · refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp [clientCNF] at hc
    rcases hc with rfl | rfl
    · exact ⟨(7, true), by simp, rfl⟩
    · exact ⟨(101, true), by simp, rfl⟩

private theorem clientCNF_emits_positive : emit clientCNF ∈ problem :=
  (emit_iff clientCNF).2 clientCNF_good

private theorem clientCNF_reaches_shiftOne_checker :
    ∃ I w, parse (emit clientCNF) = some I ∧ checkOne I w = true := by
  rcases (emit_iff clientCNF).2 clientCNF_good with ⟨I, hparse, hyes⟩
  obtain ⟨w, hw⟩ := (checkOne_iff I).2 hyes
  exact ⟨I, w, hparse, hw⟩

private theorem clientCNF_has_uniform_size_bound :
    ∃ C : ℕ, ∀ φ : CNFCode,
      wireSize (emit φ) ≤ C * (literalCount φ + 1)^16 :=
  wireSize_emit_bound

private theorem clientCNF_has_explicit_size_bound :
    wireSize (emit clientCNF) ≤ 10^18 * (literalCount clientCNF + 1)^16 :=
  wireSize_emit_bound_explicit clientCNF

private def malformedCNF : CNFCode := [[(7, true), (101, false)]]

private theorem malformedCNF_rejected : emit malformedCNF ∉ problem := by
  intro hmem
  have hgood : GoodSat malformedCNF := (emit_iff malformedCNF).mp hmem
  have hbad : ¬ SyntaxOK malformedCNF := by decide
  exact hbad hgood.1

#eval (maskOf malformedCNF).isSome
#eval wireSize (emit malformedCNF)

private def emptyClientPresentation : TDA.Persistence.RationalPresentationInput.RawPresentation where
  generatorCount := 0
  relationCount := 0
  generatorGrade := fun i => Fin.elim0 i
  relationGrade := fun i => Fin.elim0 i
  coefficients := fun i _ => Fin.elim0 i

private def emptyClientInput : TDA.Persistence.RationalPresentationInput.RawInput :=
  ⟨emptyClientPresentation, emptyClientPresentation⟩

#eval checkOne emptyClientInput []
#eval checkOne emptyClientInput [true]

end TDA.Persistence.InterleavingComplexity
