import TDA.Persistence.RationalSliceStoredValidation

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput

/-- The exact value, kind, chart point and presence of a matching in a public result. -/
def Result.report (r : Result) : WithTop ℚ × ChartPointKind × Stored.Point × Bool :=
  (r.value, r.chartKind, r.chartPoint, r.matching.isSome)

private theorem kind_injective : Function.Injective observeKind := by
  intro a b
  cases a <;> cases b <;> simp [observeKind]

private theorem report_of_observe (x : Except ValidationError Result)
    {v : WithTop ℚ} {k : ChartPointKind} {z : Stored.Point} {b : Bool}
    (h : (x.toOption.map fun r => observe r.winner).map Stored.Entry.report =
      some (v, observeKind k, z, b)) :
    x.map Result.report = .ok (v, k, z, b) := by
  cases x with
  | error e =>
    change none = some (v, observeKind k, z, b) at h
    cases h
  | ok r =>
    change some (Stored.Entry.report (observe r.winner)) = _ at h
    simp only [Stored.Entry.report, observe, Option.isSome_map, Option.some.injEq,
      Prod.mk.injEq, kind_injective.eq_iff] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl

/-- Transfer a successful standalone kernel report to the public stored computation. -/
theorem computeStored_report_of_eval {I : RawInput} {v : WithTop ℚ} {k : ChartPointKind}
    {z : Stored.Point} {b : Bool}
    (h : (Stored.compute (encode I)).map Stored.Entry.report =
      some (v, observeKind k, z, b)) :
    (computeStored I).map Result.report = .ok (v, k, z, b) := by
  apply report_of_observe
  rw [observe_computeStored]
  exact h

end TDA.Persistence.RationalSliceMatching
