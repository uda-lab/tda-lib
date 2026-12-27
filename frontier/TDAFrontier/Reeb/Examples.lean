import TDAFrontier.Reeb.Complexity.Encoding

namespace TDAFrontier.Reeb.Examples

open TDA.Reeb.Complexity

private def twoHeights : List FractionCode := [(true, 2, 4), (false, 3, 2)]
private def descendingHeights : List FractionCode := [(false, 3, 2), (true, 2, 4)]
private def unitRadius : FractionCode := (false, 1, 1)
private def zeroRadius : FractionCode := (false, 0, 1)
private def firstExpansion : List FractionCode :=
  [(true, 6, 4), (true, 2, 4), (false, 1, 2), (false, 3, 2), (false, 5, 2)]
private def secondExpansion : List FractionCode :=
  [(true, 10, 4), (true, 6, 4), (true, 2, 4), (false, 1, 2), (false, 3, 2),
    (false, 5, 2), (false, 7, 2)]

example : aroundCode twoHeights unitRadius = firstExpansion := by decide

example : firstExpansion.map fractionValue =
    [(-3 : ℚ) / 2, (-1 : ℚ) / 2, (1 : ℚ) / 2, (3 : ℚ) / 2, (5 : ℚ) / 2] := by
  norm_num [firstExpansion]

example : aroundCode (aroundCode twoHeights unitRadius) unitRadius = secondExpansion := by decide

example : secondExpansion.map fractionValue =
    [(-5 : ℚ) / 2, (-3 : ℚ) / 2, (-1 : ℚ) / 2, (1 : ℚ) / 2, (3 : ℚ) / 2,
      (5 : ℚ) / 2, (7 : ℚ) / 2] := by
  norm_num [secondExpansion]

example : (aroundCode twoHeights unitRadius).length = 5 := by decide

example : (cellCodes twoHeights).length = 7 := by decide

example : (cellCodes (aroundCode twoHeights unitRadius)).length = 22 := by decide

example : (cellCodes (aroundCode (aroundCode twoHeights unitRadius) unitRadius)).length =
    37 := by decide

example : aroundCode twoHeights zeroRadius = twoHeights := by decide

example : (cellCodes (aroundCode twoHeights zeroRadius)).length = 7 := by decide

example : aroundCode [] unitRadius = [] := by decide

example : cellCodes [] = [] := by decide

example : aroundCode [(false, 1, 0)] unitRadius = [] := by decide

example : cellCodes [(false, 1, 0)] = [] := by decide

example : aroundCode [(true, 0, 1)] unitRadius = [] := by decide

example : cellCodes [(true, 0, 1)] = [] := by decide

example : aroundCode [(false, 1, 2), (false, 2, 4)] unitRadius = [] := by decide

example : cellCodes [(false, 1, 2), (false, 2, 4)] = [] := by decide

example : aroundCode descendingHeights unitRadius = [] := by decide

example : cellCodes descendingHeights = [] := by decide

example : aroundCode twoHeights (false, 0, 0) = [] := by decide

example : aroundCode twoHeights (true, 1, 1) = [] := by decide

example : aroundCode twoHeights (true, 0, 1) = [] := by decide

end TDAFrontier.Reeb.Examples
