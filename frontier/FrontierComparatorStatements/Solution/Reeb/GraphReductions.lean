import TDAFrontier.Reeb.Complexity.GraphReductions

open Cslib.Complexity _root_.TDA.Reeb.Complexity

namespace ComparatorStatement.TDA.Reeb.Complexity

theorem gi_to_reeb :
    PolyTimeReducible encGraphIsomorphism encIso GraphIsomorphism isoProblem := by
  exact _root_.TDA.Reeb.Complexity.gi_to_reeb

end ComparatorStatement.TDA.Reeb.Complexity
