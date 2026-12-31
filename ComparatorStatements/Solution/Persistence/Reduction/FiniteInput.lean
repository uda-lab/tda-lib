import TDA.Persistence.Reduction.FiniteInput

namespace ComparatorStatement.TDA.Persistence.Reduction.FiniteInput

open _root_.TDA.Persistence.Reduction.FiniteInput
open _root_.TDA.Simplicial _root_.TDA.Filtration _root_.TDA.Persistence

theorem outputDiagram_eq_dgm (xs : Input) (h : Valid xs) (p : ℕ) :
    letI := faceFintype xs h
    outputDiagram xs p = dgm (ZMod 2) (gradeFilter xs h) p := by
  exact _root_.TDA.Persistence.Reduction.FiniteInput.outputDiagram_eq_dgm xs h p

end ComparatorStatement.TDA.Persistence.Reduction.FiniteInput
