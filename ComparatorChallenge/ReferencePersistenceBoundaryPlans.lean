import ComparatorChallenge.ReferencePersistenceBoundaryTransportGeometryCore

set_option autoImplicit false

noncomputable section

namespace TDA.Persistence.BoundaryTransport

open Set MeasureTheory
open scoped ENNReal

def interiorIncl (x : Interior) : ClosedHalfPlane := ⟨x.1, x.2.le⟩

abbrev PlanSpace := {z : ClosedHalfPlane × ClosedHalfPlane //
  z.1.1.1 < z.1.1.2 ∨ z.2.1.1 < z.2.1.2}

def firstFiber (s : Set Interior) : Set PlanSpace :=
  {z | z.1.1 ∈ interiorIncl '' s}

def secondFiber (s : Set Interior) : Set PlanSpace :=
  {z | z.1.2 ∈ interiorIncl '' s}

structure IsBoundaryPlan (π : Measure PlanSpace) (μ ν : Measure Interior) : Prop where
  first : ∀ s, MeasurableSet s → π (firstFiber s) = μ s
  second : ∀ s, MeasurableSet s → π (secondFiber s) = ν s

def planPowerCost (p : ℝ) (z : PlanSpace) : ℝ≥0∞ :=
  ENNReal.ofReal ((dist z.1.1 z.1.2) ^ p)

def boundaryTransportPowerValue (p : ℝ) (μ ν : Measure Interior) : ℝ≥0∞ :=
  ⨅ (π : Measure PlanSpace) (_ : IsBoundaryPlan π μ ν),
    ∫⁻ z, planPowerCost p z ∂π

end TDA.Persistence.BoundaryTransport
