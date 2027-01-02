import TDAFrontier.Persistence.InterleavingComplexity.Membership

open _root_.TDA.Persistence.InterleavingComplexity _root_.TDA.Persistence.RationalPresentationInput
open Cslib.Complexity Turing.MultiTapeTM

namespace ComparatorStatement.TDA.Persistence.InterleavingComplexity

theorem one_mem_NP : problem ∈ NP encPair := by
  exact _root_.TDA.Persistence.InterleavingComplexity.one_mem_NP

end ComparatorStatement.TDA.Persistence.InterleavingComplexity
