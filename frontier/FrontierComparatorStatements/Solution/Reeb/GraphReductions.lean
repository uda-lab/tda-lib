import TDAFrontier.Reeb.Complexity.GraphReductions

open Cslib.Complexity _root_.TDA.Reeb.Complexity

namespace ComparatorStatement.TDA.Reeb.Complexity

theorem gi_to_reeb :
    PolyTimeReducible encGraphIsomorphism encIso GraphIsomorphism isoProblem := by
  exact _root_.TDA.Reeb.Complexity.gi_to_reeb

theorem reeb_to_gi :
    PolyTimeReducible encIso encGraphIsomorphism isoProblem GraphIsomorphism := by
  exact _root_.TDA.Reeb.Complexity.reeb_to_gi

end ComparatorStatement.TDA.Reeb.Complexity
