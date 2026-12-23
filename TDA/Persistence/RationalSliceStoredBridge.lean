import TDA.Persistence.RationalSliceStoredObservation
import TDA.Persistence.RationalSliceStoredResult

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput

private theorem points_encode (I : RawInput) :
    candidatePointsStored I = Stored.points (encode I) := by
  unfold candidatePointsStored Stored.points
  apply congrArg₂ Stored.pointsAt
  · exact rationalShearBound_eq_foldr I
  · rfl

private theorem observe_argmax (xs : List CandidateEvaluation) :
    (xs.map observe).argmax Stored.Entry.value =
      (xs.argmax CandidateEvaluation.value).map observe := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.map_append, List.map_singleton, List.argmax_concat, List.argmax_concat, ih]
    cases xs.argmax CandidateEvaluation.value with
    | none => rfl
    | some a =>
      simp only [Option.map_some]
      change (if a.value < x.value then some (observe x) else some (observe a)) =
        Option.map observe (if a.value < x.value then some x else some a)
      split <;> rfl

private theorem observes (I : RawInput) :
    (Stored.points (encode I)).map (Stored.evaluate (encode I)) =
      ((candidatePointsStored I).map (evaluateCandidateStored I)).map observe := by
  rw [← points_encode, List.map_map]
  exact congrArg (fun f => (candidatePointsStored I).map f)
    (funext (observe_evaluateCandidateStored I)).symm

/-- For validated input `X`, observing `runStored X` equals `Stored.run` on its encoded raw pair. -/
theorem observe_runStored (X : ValidatedInput) :
    observe (runStored X).winner = Stored.run (encode ⟨X.left.raw, X.right.raw⟩) := by
  dsimp only [Stored.run]
  rw [observes, observe_argmax, runStored_argmax X, Option.map_some, Option.getD_some]

end TDA.Persistence.RationalSliceMatching
