import TDA.Reeb.Complexity.Wire

open CategoryTheory

namespace TDA.Reeb.Complexity

private def zeroRadius : FractionCode := (false, 0, 1)
private def negativeHeight : FractionCode := (true, 1, 1)
private def levelOne : DiagramCode := ([[false]], [])
private def levelEmpty : DiagramCode := ([[]], [])
private def twoHeights : List FractionCode := [zeroRadius, (false, 1, 1)]

private def singletonHeight : IsoCode := ([negativeHeight], levelOne, levelOne)
private def emptyLevel : IsoCode := ([negativeHeight], levelEmpty, levelEmpty)

private def noHeights : IsoCode := ([], ([], []), ([], []))

example : (readPair noHeights).isNone = true := by decide
example : (readR (zeroRadius, noHeights)).isNone = true := by decide
example : (readM (zeroRadius, noHeights)).isNone = true := by decide

example : (readPair singletonHeight).isSome = true := by decide
example : (readR (zeroRadius, singletonHeight)).isSome = true := by decide
example : (readM (zeroRadius, singletonHeight)).isSome = true := by decide

example : (readPair singletonHeight |>.map fun z => (z.2.1.q 0).num) = some (-1) := by decide

example : (readPair emptyLevel).isSome = true := by decide
example : (readR (zeroRadius, emptyLevel)).isSome = true := by decide
example : (readM (zeroRadius, emptyLevel)).isNone = true := by decide

private def emptyGap : DiagramCode := ([[], [false]], [[]])

example : validMerge (zeroRadius, twoHeights, emptyGap, emptyGap) = true := by decide

private def ordinaryGap : DiagramCode := ([[false], [false]], [[(0, 0)]])

example :
    (readPair ([(false, 1, 2), (false, 2, 4)], ordinaryGap, ordinaryGap)).isNone = true := by
  decide

example :
    (readPair ([(false, 1, 2), (false, 4, 6)], ordinaryGap, ordinaryGap)).isSome = true := by
  decide

example : (readPair ([(false, 1, 0)], levelOne, levelOne)).isNone = true := by decide
example : (readPair ([(true, 0, 1)], levelOne, levelOne)).isNone = true := by decide
example : (readR ((true, 1, 2), singletonHeight)).isNone = true := by decide
example : (readM ((true, 1, 2), singletonHeight)).isNone = true := by decide
example : (readR ((false, 0, 0), singletonHeight)).isNone = true := by decide

private def badRight : DiagramCode := ([[false], [false]], [[(0, 1)]])
private def badLeft : DiagramCode := ([[false], [false]], [[(1, 0)]])
private def largeIndex : DiagramCode := ([[false], [false]], [[(0, 2 ^ 64)]])

example : (readPair (twoHeights, ordinaryGap, badRight)).isNone = true := by decide
example : (readPair (twoHeights, badLeft, ordinaryGap)).isNone = true := by decide
example : (readPair (twoHeights, ordinaryGap, largeIndex)).isNone = true := by decide
example : (readPair ([zeroRadius], ([[true]], []), levelOne)).isNone = true := by decide
example : (readPair (twoHeights, levelOne, ordinaryGap)).isNone = true := by decide
example :
    (readPair (twoHeights, ([[false], [false]], []), ordinaryGap)).isNone = true := by decide

private def parallelGap : DiagramCode := ([[false], [false]], [[(0, 0), (0, 0)]])

example :
    (readR (zeroRadius, twoHeights, parallelGap, ordinaryGap) |>.map fun z =>
      ((List.ofFn z.2.2.1.arcs).sum, (List.ofFn z.2.2.2.1.arcs).sum)) = some (2, 1) := by
  decide

private def reversedGap : DiagramCode := ([[false, false], [false]], [[(1, 0), (0, 0)]])

example : (readR (zeroRadius, twoHeights, reversedGap, ordinaryGap)).isSome = true := by decide
example : (readM (zeroRadius, twoHeights, reversedGap, ordinaryGap)).isNone = true := by decide

private def threeHeights : List FractionCode := twoHeights ++ [(false, 2, 1)]
private def branchingIn : DiagramCode :=
  ([[false], [false, false], [false]], [[(0, 0)], [(0, 0), (1, 0)]])

example :
    (readM (zeroRadius, threeHeights, branchingIn, branchingIn) |>.map fun z =>
      (List.ofFn z.2.2.1.size,
        List.ofFn fun e => List.ofFn fun a => (z.2.2.1.step e a).val)) =
      some ([1, 2, 1], [[0], [0, 0]]) := by decide

private def pointGrid : Grid 0 :=
  ⟨fun _ => -1, Fin.strictMono_iff_lt_succ.mpr Fin.elim0⟩

private def pointTree : Merge 0 := ⟨fun _ => 1, Fin.elim0, rfl⟩
private def radiusZero : Radius := ⟨0, le_rfl⟩

example :
    readPair (writePair pointGrid pointTree.layers pointTree.layers) =
      some ⟨0, pointGrid, pointTree.layers, pointTree.layers⟩ :=
  readPair_writePair _ _ _

example :
    readR (writeDecision pointGrid pointTree.layers pointTree.layers radiusZero) =
      some ⟨0, pointGrid, pointTree.layers, pointTree.layers, radiusZero⟩ :=
  readR_of_readM (readM_writeDecision _ pointTree pointTree _)

example :
    validMerge (writeDecision pointGrid pointTree.layers pointTree.layers radiusZero) = true := by
  rw [validMerge_eq_isSome, readM_writeDecision]
  rfl

example : writePair pointGrid pointTree.layers pointTree.layers = singletonHeight := by rfl

/-- The code for the one-vertex point tree paired with itself is an isomorphism instance. -/
example : singletonHeight ∈ isoProblem := by
  apply (mem_isoProblem_iff _).mpr
  change (match readPair (writePair pointGrid pointTree.layers pointTree.layers) with
    | none => False
    | some ⟨_, g, L, N⟩ => IsoYes g L N)
  rw [readPair_writePair]
  exact (isoYes_iff _ _ _).mpr ⟨Iso.refl _⟩

/-- The two copies of the point tree admit a Reeb interleaving at radius one. -/
example :
    writeDecision pointGrid pointTree.layers pointTree.layers ⟨1, by decide⟩ ∈
      reebProblem := by
  apply (mem_reebProblem_iff _).mpr
  rw [readR_writeDecision]
  exact ⟨TDA.Reeb.Interleaving.refl _ _⟩

/-- The two copies of the point tree admit a strict-cut merge interleaving at radius one. -/
example :
    writeDecision pointGrid pointTree.layers pointTree.layers ⟨1, by decide⟩ ∈
      mergeProblem := by
  apply (mem_mergeProblem_iff _).mpr
  rw [readM_writeDecision]
  exact ⟨TDA.Stability.Flow.Interleaving.refl _ _ _⟩

end TDA.Reeb.Complexity
