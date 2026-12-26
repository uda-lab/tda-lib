import TDA.Sheaf.RationalPLPipelineCorrectness

/-! Fresh client data for the rational PL reference run and its lower bound. -/

set_option autoImplicit false

noncomputable section

namespace TDA.Sheaf.RationalPLPipeline.ClientExamples

open CategoryTheory DerivedCategory
open RationalPLStars BandConvolution
open RationalPointProjection (Pt)

attribute [local instance] HasDerivedCategory.standard

private def clientA : PL 2 :=
  (fun i => if i = 0 then (0, 0) else (1, 0), [{0, 1}])

private def clientB : PL 2 :=
  (fun i => if i = 0 then (0, 1) else (2, 1), [{0, 1}])

private def directions : List Pt := [(1, 0), (0, 1)]

#eval (run clientA clientB directions).map (fun result => result.1.length)
#eval (run clientA clientB [(1, 0), 0]).isNone

example :
    ∃ rs c, run clientA clientB directions = some (rs, c) ∧
      rs = directions.map (row clientA clientB) ∧
      val c = (⨆ v ∈ directions,
        distanceB (proj clientA v) (proj clientB v)) ^ 2 ∧
      val c ≤ planeDistance clientA clientB ^ 2 := by
  have hnonempty : directions ≠ [] := by decide
  have hnoZero : (0 : Pt) ∉ directions := by decide
  have hrun : run clientA clientB directions ≠ none := by
    intro hnone
    rcases (invalid clientA clientB directions).1 hnone with hempty | hzero
    · exact hnonempty hempty
    · exact hnoZero hzero
  cases h : run clientA clientB directions with
  | none => exact (hrun h).elim
  | some result =>
      rcases result with ⟨rs, c⟩
      obtain ⟨hrows, hcost, hbound⟩ := run_ok clientA clientB h
      exact ⟨rs, c, rfl, hrows, hcost, hbound⟩

example : run clientA clientB [(1, 0), 0] = none := by
  apply (invalid clientA clientB [(1, 0), 0]).2
  simp

end TDA.Sheaf.RationalPLPipeline.ClientExamples
