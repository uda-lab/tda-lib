import TDAFrontier.Reeb.Complexity.CheckCost
import TDAFrontier.Reeb.Complexity.Encoding

namespace TDAFrontier.Reeb.Examples

open TDA.Reeb.Complexity Turing.MultiTapeTM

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

/-! ## Outward rounding from the first expansion to the original grid -/

example : roundCellCode twoHeights (aroundCode twoHeights unitRadius) unitRadius (some (2, 3)) =
    some (0, 2) := by decide

example : roundCellCode twoHeights (aroundCode twoHeights unitRadius) unitRadius none = none := by
  decide

/-- The lower endpoint meets a target height exactly and the upper one passes the last height. -/
example : roundCellCode twoHeights (aroundCode twoHeights unitRadius) unitRadius (some (3, 4)) =
    some (1, 3) := by decide

example : (cellCodes twoHeights).map (roundCellCode twoHeights twoHeights zeroRadius) =
    cellCodes twoHeights := by decide

example : ∀ c ∈ cellCodes (aroundCode twoHeights unitRadius),
    roundCellCode twoHeights (aroundCode twoHeights unitRadius) unitRadius c ∈
      cellCodes twoHeights := by decide

example : roundCellCode [] twoHeights unitRadius (some (0, 1)) = none := by decide

example : roundCellCode twoHeights descendingHeights unitRadius (some (0, 1)) = none := by decide

example : roundCellCode twoHeights twoHeights (true, 1, 1) (some (0, 1)) = none := by decide

example : roundCellCode twoHeights twoHeights unitRadius (some (2, 2)) = none := by decide

example : roundCellCode twoHeights twoHeights unitRadius (some (1, 4)) = none := by decide

example : roundCellCode twoHeights twoHeights zeroRadius (some (0, 2 ^ 64)) = none := by decide

/-! ## Syntax scans on complete inputs -/

/-- A valid input with two equal diagrams is a yes-instance at every radius. -/
private theorem reeb_yes_of_eq {x : DecisionCode} (hx : validReeb x = true)
    (heq : x.2.2.1 = x.2.2.2) : x ∈ reebProblem := by
  rw [validReeb_eq_readR_isSome] at hx
  obtain ⟨⟨n, g, L, N, r⟩, hread⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hL, hN⟩ := readR_layer_reads hread
  have hLN : L = N := Option.some.inj (hL.symm.trans ((congrArg _ heq).trans hN))
  subst hLN
  rw [mem_reebProblem_iff, hread]
  exact (reebAt_iff g L L (eps r)).2
    ⟨TDA.Reeb.RGraph.GeometricInterleaving.refl (eps r) ((TDA.Reeb.RGraph.toRGraph g.real).obj L.data)⟩

private def twoLevels : List FractionCode := [(false, 0, 1), (false, 1, 1)]
private def oneVertexEach : DiagramCode := ([[false], [false]], [[(0, 0)]])

private def emptyHeights : DecisionCode := (zeroRadius, [], ([], []), ([], []))

example : validReeb emptyHeights = false ∧ validMerge emptyHeights = false := by decide

private def zeroWidth : DecisionCode := (zeroRadius, [(false, 0, 1)], ([[]], []), ([[]], []))

example : zeroWidth ∈ reebProblem := reeb_yes_of_eq (by decide) rfl

example : validMerge zeroWidth = false := by decide

private def parallelArcs : DecisionCode :=
  (zeroRadius, twoLevels, ([[false], [false]], [[(0, 0), (0, 0)]]),
    ([[false], [false]], [[(0, 0), (0, 0)]]))

example : parallelArcs ∈ reebProblem := reeb_yes_of_eq (by decide) rfl

example : validMerge parallelArcs = false := by decide

example : validPair (twoLevels, oneVertexEach, oneVertexEach) = true := by decide

example : validPair ([(false, 0, 1), (false, 1, 0)], oneVertexEach, oneVertexEach) = false := by
  decide

example : validPair ([(true, 0, 1), (false, 1, 1)], oneVertexEach, oneVertexEach) = false := by
  decide

example : validPair ([(false, 1, 2), (false, 2, 4)], oneVertexEach, oneVertexEach) = false := by
  decide

example : validPair (twoLevels, oneVertexEach, ([[false], [false]], [[(0, 2 ^ 64)]])) = false := by
  decide

/-- The rejected endpoint is encoded by `65` binary digits. -/
example : (encNat (2 ^ 64)).length = 65 := by decide

/-! ## Reachability on Boolean matrices -/

example : warshall [] = [] := by decide

/-- One row of length zero is not a square matrix. -/
example : warshall [[]] = [] := by decide

example : warshall [[false]] = [[false]] := by decide

/-- A ragged matrix is unchanged before the first pivot, and `warshall` rejects it. -/
example : (warshallPrefix [[true, true]] 0, warshall [[true, true]]) = ([[true, true]], []) := by
  decide

private def chain : BoolSquare :=
  [[true, true, false, false], [true, true, true, false],
    [false, true, true, true], [false, false, true, true]]

/-- The ends of the chain `0 - 1 - 2 - 3` are first joined by the pivot `2`. -/
example : (List.range 5).map (fun k => reachEntry (warshallPrefix chain k) 0 3) =
    [false, false, false, true, true] := by decide

example : warshall chain = List.replicate 4 (List.replicate 4 true) := by decide

/-- Pivots beyond the matrix size do nothing. -/
example : warshallPrefix chain 9 = warshall chain := by decide

/-- The size bound is attained: a square matrix of side 4 has `4 * (6 * 4 + 1)` encoded bits. -/
example : (encSquare (warshall chain)).length = 100 := by decide

end TDAFrontier.Reeb.Examples
