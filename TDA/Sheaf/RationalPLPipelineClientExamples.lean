import TDA.Sheaf.RationalPLPipelineCorrectness

/-! Fresh client data for the rational PL reference run and its lower bound. -/

set_option autoImplicit false

noncomputable section

namespace TDA.Sheaf.RationalPLPipeline.ClientExamples

open CategoryTheory DerivedCategory
open RationalPLStars BandConvolution RationalGraded
open RationalPointProjection (Pt)
open TDA.Filtration.RationalAlpha (castPoint)

attribute [local instance] HasDerivedCategory.standard

private def clientA : PL 2 :=
  (fun i => if i = 0 then (0, 0) else (1, 0), [{0, 1}])

private def clientB : PL 2 :=
  (fun i => if i = 0 then (0, 1) else (2, 1), [{0, 1}])

private def directions : List Pt := [(1, 0), (0, 1)]

#eval (run clientA clientB directions).map (fun result =>
  (result.1.map (fun row =>
    (row.1, row.2.1.length, row.2.2.1.length, decide (row.2.2.2 = (1 : Cost)))),
   decide (result.2 = (1 : Cost))))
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

private def horizontal : Pt := (1, 0)
private def vertical : Pt := (0, 1)

private theorem horizontal_ne_zero : horizontal ≠ 0 := by
  norm_num [horizontal]

private theorem vertical_ne_zero : vertical ≠ 0 := by
  norm_num [vertical]

private def horizontalUnit : UnitDir := unit horizontal horizontal_ne_zero
private def verticalUnit : UnitDir := unit vertical vertical_ne_zero
private def clientUnitDirections : Finset UnitDir := {horizontalUnit, verticalUnit}

private theorem clientUnitDirections_nonempty : clientUnitDirections.Nonempty := by
  simp [clientUnitDirections]

example :
    directionMax (ZMod 2) (K clientA) (castPoint ∘ clientA.1)
      (K clientB) (castPoint ∘ clientB.1) clientUnitDirections
      clientUnitDirections_nonempty ≤ planeDistance clientA clientB := by
  exact directionMax_le_convolutionDistance (ZMod 2) (K clientA)
    (castPoint ∘ clientA.1) (K clientB) (castPoint ∘ clientB.1)
    clientUnitDirections clientUnitDirections_nonempty

example : run clientA clientB [(1, 0), 0] = none := by
  apply (invalid clientA clientB [(1, 0), 0]).2
  simp

end TDA.Sheaf.RationalPLPipeline.ClientExamples
