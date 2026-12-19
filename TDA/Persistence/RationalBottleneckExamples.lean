import TDA.Persistence.RationalBottleneck

namespace TDA.Persistence.RationalBottleneck.Examples

open TDA.Persistence

def empty : RationalDiagram := ⟨[], []⟩

def fractional : RationalDiagram := ⟨[(0, (1 / 3 : ℚ))], []⟩

def farLeft : RationalDiagram := ⟨[(0, 10)], []⟩

def farRight : RationalDiagram := ⟨[(100, 110)], []⟩

def repeatedLeft : RationalDiagram := ⟨[(0, 4), (0, 4)], []⟩

def repeatedRight : RationalDiagram := ⟨[(0, 4)], []⟩

def essentialOne : RationalDiagram := ⟨[], [0]⟩

def repeatedEssentialLeft : RationalDiagram := ⟨[], [0, 0]⟩

def repeatedEssentialRight : RationalDiagram := ⟨[], [0, 0]⟩

example : denominatorProduct [2, 3, 4] = 24 := by decide +kernel

example : commonDenominator fractional empty = 3 := by decide +kernel

example : scaledInteger 3 (1 / 3 : ℚ) = 1 := by decide +kernel

example : integerPoints 3 fractional = [(0, (1 : WithTop ℤ))] := by decide +kernel

example : integerPresentation 3 fractional = ⟨[(0, 1)], []⟩ := by decide +kernel

example : (run fractional empty).twiceDistance = 1 := by decide +kernel

example : exactBottleneck fractional empty = ((1 / 6 : ℚ) : WithTop ℚ) := by
  decide +kernel

example : (run farLeft farRight).twiceDistance = 10 := by decide +kernel

example : (run farLeft farRight).matching.map IntegerBottleneck.Candidate.finitePairs =
    some [] := by decide +kernel

example : exactBottleneck farLeft farRight = (5 : WithTop ℚ) := by decide +kernel

example : (integerPoints (commonDenominator repeatedLeft repeatedRight) repeatedLeft).length = 2 :=
  by decide +kernel

example : exactBottleneck repeatedLeft repeatedRight = (2 : WithTop ℚ) := by decide +kernel

theorem repeated_essential_occurrences_preserved :
    integerPoints 1 repeatedEssentialLeft = [(0, ⊤), (0, ⊤)] ∧
    integerPoints 1 repeatedEssentialRight = [(0, ⊤), (0, ⊤)] := by
  decide +kernel

theorem repeated_essential_bottleneck_zero :
    exactBottleneck repeatedEssentialLeft repeatedEssentialRight = (0 : WithTop ℚ) := by
  decide +kernel

example : exactBottleneck empty essentialOne = ⊤ := by decide +kernel

example : (run empty essentialOne).matching = none := by decide +kernel

example : exactBottleneck empty empty = (0 : WithTop ℚ) := by decide +kernel

def fractionalWitness : Candidate fractional empty :=
  IntegerBottleneck.deleteFinite
    (integerPresentation (commonDenominator fractional empty) fractional)
    (integerPresentation (commonDenominator fractional empty) empty)
    (by
      rw [integerPresentation_essential_length, integerPresentation_essential_length]
      simp [fractional, empty])

example : (run fractional empty).matching = some fractionalWitness := by decide +kernel

theorem fractionalWitness_cost :
    fractionalWitness.toMatching.cost
        (fun i => rationalFiniteAt (commonDenominator fractional empty) fractional i)
        (fun j => rationalFiniteAt (commonDenominator fractional empty) empty j)
        (rationalEssentialAt (commonDenominator fractional empty) fractional)
        (rationalEssentialAt (commonDenominator fractional empty) empty) =
      embedValue (exactBottleneck fractional empty) :=
  run_witness_cost fractional empty fractionalWitness (by decide +kernel)

theorem fractional_real_correct :
    embedValue (exactBottleneck fractional empty) =
      bottleneck fractional.toRealDiagram empty.toRealDiagram :=
  exactBottleneck_correct fractional empty

end TDA.Persistence.RationalBottleneck.Examples
