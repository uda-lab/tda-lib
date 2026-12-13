import TDA.Persistence.Morse.MatchingSchedule
import TDA.Sheaf.RationalPLPipeline
import TDA.Sheaf.RationalPLPipelineCertificates
import TDA.Sheaf.RationalPointProjectionExamples

/-!
# Exact outputs for rational PL projections

The window encodings determine the basis sizes and the target-by-source matrices.
Each rank table certifies the recovered bars before matching. For the three-cut inputs,
the arrows occur in order 1 → 0, 1 → 2, 3 → 2, 3 → 4, 5 → 4, 5 → 6.
-/

set_option autoImplicit false

namespace TDA.Sheaf.RationalPLPipeline

open TDA.Persistence.Morse.MatchingInput (boundary_eq_coverIncidence)
open TDA.Persistence.Reduction.FiniteInput AlternatingDiagram RealStratification
open RationalPLStars RationalPointProjection RationalGraded RationalPLBarcode
open RationalPLNerve (facets encode res F)

variable {n : ℕ}

/-- Grade-zero nerve inputs in order of stars, including the two exterior windows
when there is at least one cut. -/
def nerves (X : PL n) (v : Pt) : List Input :=
  List.ofFn fun i => encode X v (win (cuts X v) i)

private def size (xs : Input) (d : ℕ) := (activeRepresentatives xs d 0).length

private def rows (small large : Input) (d : ℕ) : List (List F) :=
  List.ofFn fun i => List.ofFn fun j => (res small large d).getD 0 i j

private theorem rows_eq (xs ys : Input) (d : ℕ) :
    rows xs ys d =
      List.ofFn fun i : Fin (size xs d) => List.ofFn fun j : Fin (size ys d) =>
        match runHomologyMap xs ys d 0 0 id with
        | none => (0 : F)
        | some rs => ((rs[j.val]?).bind fun r => r[i.val]?).getD 0 := by
  unfold rows res
  cases runHomologyMap xs ys d 0 0 id <;> rfl

private def readNerves (m : ℕ) (ns : List Input) (d : ℕ) :=
  let U := fun i : Fin (2 * m + 1) => ns[i.val]?.getD []
  (List.ofFn fun i => size (U i) d,
    List.ofFn fun a => rows (U (tgt (orient m) a)) (U (src (orient m) a)) d)

private theorem read_stars (X : PL n) (v : Pt) (d : ℕ) :
    restrictions (stars X v d) = readNerves (cuts X v).length (nerves X v) d := by
  simp only [readNerves, nerves, List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some]
  rfl

private def fromRows (N : ℕ) (ts : List (List ℕ)) : ImageRankTable N :=
  Vector.ofFn fun i => Vector.ofFn fun j => ((ts[i.val]?.getD [])[j.val]?).getD 0

private theorem fromRows_ranks {m : ℕ} {o : Fin m → Bool} (A : PathData o) :
    fromRows (m + 1) (ranks A) = Recovery.rankTable A := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [fromRows, Vector.getElem_ofFn, ranks, List.getElem?_ofFn, hi, hj,
    dite_true, Option.getD_some, imageRank]

private def fromRanks (p : List ℚ) (d : ℕ) (ts : List (List ℕ)) : List Bar :=
  if h : p.Pairwise (· < ·) then
    let hp : StrictMono p.get := fun _ _ hij => List.pairwise_iff_get.1 h _ _ hij
    (imageBarcodeOfTable (fromRows (2 * p.length + 1) ts)).map fun J =>
      (decorate p.get hp J, (d : ℤ))
  else []

private theorem assemble (X : PL n) (v : Pt) :
    bars X v = (List.range (facets X).length).flatMap fun d =>
      fromRanks (cuts X v) d (ranks (stars X v d)) := by
  simp only [fromRanks, dite_eq_left (cuts_pairwise X v), fromRows_ranks]
  rfl

/-- Horizontal direction. -/
def x : Pt := (1, 0)

/-- Vertical direction. -/
def y : Pt := (0, 1)

/-- Diagonal direction of squared length two. -/
def g : Pt := (1, 1)

/-- Isolated vertices on the diagonal of the unit square. -/
def A : PL 2 := (![(0, 0), (1, 1)], [])

/-- Isolated vertices on the other diagonal. -/
def B : PL 2 := (![(0, 1), (1, 0)], [])

private theorem cuts_Ax : cuts A x = [0, 1] := by decide +kernel

theorem nerves_Ax : nerves A x = [[], [({0}, 0)], [], [({1}, 0)], []] := by
  decide +kernel

theorem restrictions_Ax_0 : restrictions (stars A x 0) = ([0, 1, 0, 1, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_Ax, nerves_Ax]
  decide +kernel

theorem ranks_Ax_0 :
    ranks (stars A x 0) =
      [[0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 0, 1, 0] _ ?_ ?_
  · rw [restrictions_Ax_0, cuts_Ax]
    decide +kernel
  · rw [cuts_Ax]
    decide +kernel

theorem restrictions_Ax_1 : restrictions (stars A x 1) = ([0, 0, 0, 0, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_Ax, nerves_Ax]
  decide +kernel

theorem ranks_Ax_1 :
    ranks (stars A x 1) =
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_Ax_1, cuts_Ax]
    decide +kernel
  · rw [cuts_Ax]
    decide +kernel

theorem bars_Ax : bars A x = [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)] := by
  have hf : List.range (facets A).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_Ax_0, ranks_Ax_1, cuts_Ax]
  decide +kernel

private theorem cuts_Ay : cuts A y = [0, 1] := by decide +kernel

theorem nerves_Ay : nerves A y = [[], [({0}, 0)], [], [({1}, 0)], []] := by
  decide +kernel

theorem restrictions_Ay_0 : restrictions (stars A y 0) = ([0, 1, 0, 1, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_Ay, nerves_Ay]
  decide +kernel

theorem ranks_Ay_0 :
    ranks (stars A y 0) =
      [[0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 0, 1, 0] _ ?_ ?_
  · rw [restrictions_Ay_0, cuts_Ay]
    decide +kernel
  · rw [cuts_Ay]
    decide +kernel

theorem restrictions_Ay_1 : restrictions (stars A y 1) = ([0, 0, 0, 0, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_Ay, nerves_Ay]
  decide +kernel

theorem ranks_Ay_1 :
    ranks (stars A y 1) =
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_Ay_1, cuts_Ay]
    decide +kernel
  · rw [cuts_Ay]
    decide +kernel

theorem bars_Ay : bars A y = [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)] := by
  have hf : List.range (facets A).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_Ay_0, ranks_Ay_1, cuts_Ay]
  decide +kernel

private theorem cuts_Bx : cuts B x = [0, 1] := by decide +kernel

theorem nerves_Bx : nerves B x = [[], [({0}, 0)], [], [({1}, 0)], []] := by
  decide +kernel

theorem restrictions_Bx_0 : restrictions (stars B x 0) = ([0, 1, 0, 1, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_Bx, nerves_Bx]
  decide +kernel

theorem ranks_Bx_0 :
    ranks (stars B x 0) =
      [[0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 0, 1, 0] _ ?_ ?_
  · rw [restrictions_Bx_0, cuts_Bx]
    decide +kernel
  · rw [cuts_Bx]
    decide +kernel

theorem restrictions_Bx_1 : restrictions (stars B x 1) = ([0, 0, 0, 0, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_Bx, nerves_Bx]
  decide +kernel

theorem ranks_Bx_1 :
    ranks (stars B x 1) =
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_Bx_1, cuts_Bx]
    decide +kernel
  · rw [cuts_Bx]
    decide +kernel

theorem bars_Bx : bars B x = [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)] := by
  have hf : List.range (facets B).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_Bx_0, ranks_Bx_1, cuts_Bx]
  decide +kernel

private theorem cuts_By : cuts B y = [0, 1] := by decide +kernel

theorem nerves_By : nerves B y = [[], [({1}, 0)], [], [({0}, 0)], []] := by
  decide +kernel

theorem restrictions_By_0 : restrictions (stars B y 0) = ([0, 1, 0, 1, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_By, nerves_By]
  decide +kernel

theorem ranks_By_0 :
    ranks (stars B y 0) =
      [[0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 0, 1, 0] _ ?_ ?_
  · rw [restrictions_By_0, cuts_By]
    decide +kernel
  · rw [cuts_By]
    decide +kernel

theorem restrictions_By_1 : restrictions (stars B y 1) = ([0, 0, 0, 0, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_By, nerves_By]
  decide +kernel

theorem ranks_By_1 :
    ranks (stars B y 1) =
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_By_1, cuts_By]
    decide +kernel
  · rw [cuts_By]
    decide +kernel

theorem bars_By : bars B y = [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)] := by
  have hf : List.range (facets B).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_By_0, ranks_By_1, cuts_By]
  decide +kernel

private theorem cuts_Ag : cuts A g = [0, 2] := by decide +kernel

theorem nerves_Ag : nerves A g = [[], [({0}, 0)], [], [({1}, 0)], []] := by
  decide +kernel

theorem restrictions_Ag_0 : restrictions (stars A g 0) = ([0, 1, 0, 1, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_Ag, nerves_Ag]
  decide +kernel

theorem ranks_Ag_0 :
    ranks (stars A g 0) =
      [[0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 0, 1, 0] _ ?_ ?_
  · rw [restrictions_Ag_0, cuts_Ag]
    decide +kernel
  · rw [cuts_Ag]
    decide +kernel

theorem restrictions_Ag_1 : restrictions (stars A g 1) = ([0, 0, 0, 0, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_Ag, nerves_Ag]
  decide +kernel

theorem ranks_Ag_1 :
    ranks (stars A g 1) =
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_Ag_1, cuts_Ag]
    decide +kernel
  · rw [cuts_Ag]
    decide +kernel

theorem bars_Ag : bars A g = [(.icc 0 0 le_rfl, 0), (.icc 2 2 le_rfl, 0)] := by
  have hf : List.range (facets A).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_Ag_0, ranks_Ag_1, cuts_Ag]
  decide +kernel

private theorem cuts_Bg : cuts B g = [1] := by decide +kernel

theorem nerves_Bg : nerves B g = [[], [({0}, 0), ({1}, 0)], []] := by
  decide +kernel

theorem restrictions_Bg_0 : restrictions (stars B g 0) = ([0, 2, 0], [[], []]) := by
  rw [read_stars, cuts_Bg, nerves_Bg]
  decide +kernel

theorem ranks_Bg_0 : ranks (stars B g 0) = [[0, 0, 0], [0, 2, 0], [0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 2, 0] _ ?_ ?_
  · rw [restrictions_Bg_0, cuts_Bg]
    decide +kernel
  · rw [cuts_Bg]
    decide +kernel

theorem restrictions_Bg_1 : restrictions (stars B g 1) = ([0, 0, 0], [[], []]) := by
  rw [read_stars, cuts_Bg, nerves_Bg]
  decide +kernel

theorem ranks_Bg_1 : ranks (stars B g 1) = [[0, 0, 0], [0, 0, 0], [0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0] _ ?_ ?_
  · rw [restrictions_Bg_1, cuts_Bg]
    decide +kernel
  · rw [cuts_Bg]
    decide +kernel

theorem bars_Bg : bars B g = [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 0)] := by
  have hf : List.range (facets B).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_Bg_0, ranks_Bg_1, cuts_Bg]
  decide +kernel

private theorem axes_best :
    best [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)]
      [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)] = 0 := by
  decide +kernel

private theorem diagonal_best :
    best [(.icc 0 0 le_rfl, 0), (.icc 2 2 le_rfl, 0)]
      [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 0)] = 1 := by
  decide +kernel

theorem run_axes :
    run A B [x, y] = some
      ([(x, [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)],
          [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)], 0),
        (y, [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)],
          [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)], 0)], 0) := by
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row,
    bars_Ax, bars_Bx, bars_Ay, bars_By, axes_best]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

theorem run_clouds :
    run A B [x, y, g] = some
      ([(x, [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)],
          [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)], 0),
        (y, [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)],
          [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)], 0),
        (g, [(.icc 0 0 le_rfl, 0), (.icc 2 2 le_rfl, 0)],
          [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 0)], ↑(1 / 2 : ℚ))], ↑(1 / 2 : ℚ)) := by
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row,
    bars_Ax, bars_Bx, bars_Ay, bars_By, bars_Ag, bars_Bg, axes_best, diagonal_best]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

theorem run_repeat :
    run A B [x, y, g, g] = some
      ([(x, [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)],
          [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)], 0),
        (y, [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)],
          [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)], 0),
        (g, [(.icc 0 0 le_rfl, 0), (.icc 2 2 le_rfl, 0)],
          [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 0)], ↑(1 / 2 : ℚ)),
        (g, [(.icc 0 0 le_rfl, 0), (.icc 2 2 le_rfl, 0)],
          [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 0)], ↑(1 / 2 : ℚ))], ↑(1 / 2 : ℚ)) := by
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row,
    bars_Ax, bars_Bx, bars_Ay, bars_By, bars_Ag, bars_Bg, axes_best, diagonal_best]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

private def pilotValue (c : Cost) : SquaredDistance :=
  c.recTopCoe .infinite SquaredDistance.finite

example : (run A B [x, y, g]).map (fun r => r.1.map fun t => pilotValue t.2.2.2) =
    some [squaredDistance x diagonalCloud offDiagonalCloud,
      squaredDistance y diagonalCloud offDiagonalCloud,
      squaredDistance g diagonalCloud offDiagonalCloud] := by
  rw [run_clouds, x, y, g, fixture_horizontal, fixture_vertical, fixture_diagonal]
  decide +kernel

/-- The presentation with no vertex labels. -/
def emptyPL : PL 0 := (Fin.elim0, [])

theorem nerves_emptyPL : nerves emptyPL x = [[]] := by
  decide +kernel

theorem bars_emptyPL : bars emptyPL x = [] := by
  have hf : List.range (facets emptyPL).length = [] := by decide +kernel
  rw [assemble, hf]
  rfl

theorem run_emptyPL_emptyPL : run emptyPL emptyPL [x] = some ([(x, [], [], 0)], 0) := by
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_emptyPL]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

theorem run_no_directions : run emptyPL emptyPL [] = none := by
  exact (invalid _ _ _).2 (by decide)

theorem run_zero_direction : run emptyPL emptyPL [x, 0] = none := by
  exact (invalid _ _ _).2 (by decide)

/-- One isolated point at height one. -/
def point : PL 1 := (fun _ => (1, 0), [])

private theorem cuts_point : cuts point x = [1] := by decide +kernel

theorem nerves_point : nerves point x = [[], [({0}, 0)], []] := by
  decide +kernel

theorem restrictions_point_0 : restrictions (stars point x 0) = ([0, 1, 0], [[], []]) := by
  rw [read_stars, cuts_point, nerves_point]
  decide +kernel

theorem ranks_point_0 : ranks (stars point x 0) = [[0, 0, 0], [0, 1, 0], [0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 0] _ ?_ ?_
  · rw [restrictions_point_0, cuts_point]
    decide +kernel
  · rw [cuts_point]
    decide +kernel

theorem bars_point : bars point x = [(.icc 1 1 le_rfl, 0)] := by
  have hf : List.range (facets point).length = [0] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_point_0, cuts_point]
  decide +kernel

/-- Two coincident vertices with distinct labels and no edges. -/
def doublePoint : PL 2 := (fun _ => (1, 0), [])

private theorem cuts_doublePoint : cuts doublePoint x = [1] := by decide +kernel

theorem nerves_doublePoint : nerves doublePoint x = [[], [({0}, 0), ({1}, 0)], []] := by
  decide +kernel

theorem restrictions_doublePoint_0 :
    restrictions (stars doublePoint x 0) = ([0, 2, 0], [[], []]) := by
  rw [read_stars, cuts_doublePoint, nerves_doublePoint]
  decide +kernel

theorem ranks_doublePoint_0 :
    ranks (stars doublePoint x 0) = [[0, 0, 0], [0, 2, 0], [0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 2, 0] _ ?_ ?_
  · rw [restrictions_doublePoint_0, cuts_doublePoint]
    decide +kernel
  · rw [cuts_doublePoint]
    decide +kernel

theorem restrictions_doublePoint_1 :
    restrictions (stars doublePoint x 1) = ([0, 0, 0], [[], []]) := by
  rw [read_stars, cuts_doublePoint, nerves_doublePoint]
  decide +kernel

theorem ranks_doublePoint_1 :
    ranks (stars doublePoint x 1) = [[0, 0, 0], [0, 0, 0], [0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0] _ ?_ ?_
  · rw [restrictions_doublePoint_1, cuts_doublePoint]
    decide +kernel
  · rw [cuts_doublePoint]
    decide +kernel

theorem bars_doublePoint : bars doublePoint x = [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 0)] := by
  have hf : List.range (facets doublePoint).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_doublePoint_0,
    ranks_doublePoint_1, cuts_doublePoint]
  decide +kernel

theorem run_point_doublePoint :
    run point doublePoint [x] = some
      ([(x, [(.icc 1 1 le_rfl, 0)], [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 0)], ⊤)], ⊤) := by
  have h : best [(.icc 1 1 le_rfl, 0)]
      [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 0)] = ⊤ := by decide +kernel
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_point, bars_doublePoint, h]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

/-- The two-edge path with a plateau at height two. -/
def Q : PL 3 := (![(0, 0), (2, 0), (2, 0)], [{0, 1}, {1, 2}])

private theorem cuts_Q : cuts Q x = [0, 2] := by decide +kernel

theorem nerves_Q :
    nerves Q x =
      [[],
       [({0}, 0)],
       [({0}, 0)],
       [({0}, 0), ({1}, 0), ({0, 1}, 0)],
       []] := by
  decide +kernel

theorem restrictions_Q_0 :
    restrictions (stars Q x 0) = ([0, 1, 1, 1, 0], [[], [[1]], [[1]], []]) := by
  rw [read_stars, cuts_Q, nerves_Q]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_Q_0 :
    ranks (stars Q x 0) =
      [[0, 0, 0, 0, 0], [0, 1, 1, 1, 0], [0, 0, 1, 1, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 1, 1, 0] _ ?_ ?_
  · rw [restrictions_Q_0, cuts_Q]
    decide +kernel
  · rw [cuts_Q]
    decide +kernel

theorem restrictions_Q_1 : restrictions (stars Q x 1) = ([0, 0, 0, 0, 0], [[], [], [], []]) := by
  rw [read_stars, cuts_Q, nerves_Q]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_Q_1 :
    ranks (stars Q x 1) =
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_Q_1, cuts_Q]
    decide +kernel
  · rw [cuts_Q]
    decide +kernel

theorem bars_Q : bars Q x = [(.icc 0 2 (by decide), 0)] := by
  have hf : List.range (facets Q).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_Q_0, ranks_Q_1, cuts_Q]
  decide +kernel

/-- The filled triangle with distinct heights zero, one and two. -/
def D : PL 3 := (![(0, 0), (1, 0), (2, 0)], [{0, 1, 2}])

private theorem cuts_D : cuts D x = [0, 1, 2] := by decide +kernel

theorem nerves_D :
    nerves D x =
      [[],
       [({0}, 0)],
       [({0}, 0)],
       [({0}, 0)],
       [({0}, 0)],
       [({0}, 0)],
       []] := by
  decide +kernel

theorem restrictions_D_0 :
    restrictions (stars D x 0) =
      ([0, 1, 1, 1, 1, 1, 0], [[], [[1]], [[1]], [[1]], [[1]], []]) := by
  rw [read_stars, cuts_D, nerves_D]
  decide +kernel

theorem ranks_D_0 :
    ranks (stars D x 0) =
      [[0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 0],
       [0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 0],
       [0, 0, 0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 1, 1, 1, 1, 0] _ ?_ ?_
  · rw [restrictions_D_0, cuts_D]
    decide +kernel
  · rw [cuts_D]
    decide +kernel

theorem bars_D : bars D x = [(.icc 0 2 (by decide), 0)] := by
  have hf : List.range (facets D).length = [0] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_D_0, cuts_D]
  decide +kernel

/-- The triangle boundary at constant height one. -/
def C : PL 3 := (fun _ => (1, 0), [{0, 1}, {1, 2}, {2, 0}])

private theorem cuts_C : cuts C x = [1] := by decide +kernel

theorem nerves_C :
    nerves C x =
      [[],
       [({0}, 0), ({1}, 0), ({2}, 0), ({0, 1}, 0), ({0, 2}, 0), ({1, 2}, 0)],
       []] := by
  decide +kernel

theorem restrictions_C_0 : restrictions (stars C x 0) = ([0, 1, 0], [[], []]) := by
  rw [read_stars, cuts_C, nerves_C]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_C_0 : ranks (stars C x 0) = [[0, 0, 0], [0, 1, 0], [0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 0] _ ?_ ?_
  · rw [restrictions_C_0, cuts_C]
    decide +kernel
  · rw [cuts_C]
    decide +kernel

theorem restrictions_C_1 : restrictions (stars C x 1) = ([0, 1, 0], [[], []]) := by
  rw [read_stars, cuts_C, nerves_C]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_C_1 : ranks (stars C x 1) = [[0, 0, 0], [0, 1, 0], [0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 0] _ ?_ ?_
  · rw [restrictions_C_1, cuts_C]
    decide +kernel
  · rw [cuts_C]
    decide +kernel

theorem restrictions_C_2 : restrictions (stars C x 2) = ([0, 0, 0], [[], []]) := by
  rw [read_stars, cuts_C, nerves_C]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_C_2 : ranks (stars C x 2) = [[0, 0, 0], [0, 0, 0], [0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0] _ ?_ ?_
  · rw [restrictions_C_2, cuts_C]
    decide +kernel
  · rw [cuts_C]
    decide +kernel

theorem bars_C : bars C x = [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 1)] := by
  have hf : List.range (facets C).length = [0, 1, 2] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_C_0, ranks_C_1, ranks_C_2, cuts_C]
  decide +kernel

theorem run_D_C :
    run D C [x] = some
      ([(x, [(.icc 0 2 (by decide), 0)],
          [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 1)], ⊤)], ⊤) := by
  have h : best [(.icc 0 2 (by decide), 0)]
      [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 1)] = ⊤ := by decide +kernel
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_D, bars_C, h]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

theorem run_C_point :
    run C point [x] = some
      ([(x, [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 1)], [(.icc 1 1 le_rfl, 0)], ⊤)], ⊤) := by
  have h : best [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 1)]
      [(.icc 1 1 le_rfl, 0)] = ⊤ := by decide +kernel
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_C, bars_point, h]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

/-- The two-edge path with a strict maximum at its middle vertex. -/
def P : PL 3 := (![(0, 0), (2, 0), (1, 0)], [{0, 1}, {1, 2}])

private theorem cuts_P : cuts P x = [0, 1, 2] := by decide +kernel

theorem nerves_P :
    nerves P x =
      [[],
       [({0}, 0)],
       [({0}, 0)],
       [({0}, 0), ({1}, 0)],
       [({0}, 0), ({1}, 0)],
       [({0}, 0), ({1}, 0), ({0, 1}, 0)],
       []] := by
  decide +kernel

theorem restrictions_P_0 :
    restrictions (stars P x 0) =
      ([0, 1, 1, 2, 2, 1, 0], [[], [[1]], [[1, 0]], [[1, 0], [0, 1]], [[1], [1]], []]) := by
  rw [read_stars, cuts_P, nerves_P]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_P_0 :
    ranks (stars P x 0) =
      [[0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 0],
       [0, 0, 0, 2, 2, 1, 0], [0, 0, 0, 0, 2, 1, 0], [0, 0, 0, 0, 0, 1, 0],
       [0, 0, 0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 1, 2, 2, 1, 0] _ ?_ ?_
  · rw [restrictions_P_0, cuts_P]
    decide +kernel
  · rw [cuts_P]
    decide +kernel

theorem restrictions_P_1 :
    restrictions (stars P x 1) = ([0, 0, 0, 0, 0, 0, 0], [[], [], [], [], [], []]) := by
  rw [read_stars, cuts_P, nerves_P]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_P_1 :
    ranks (stars P x 1) =
      [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_P_1, cuts_P]
    decide +kernel
  · rw [cuts_P]
    decide +kernel

theorem bars_P : bars P x = [(.icc 0 2 (by decide), 0), (.ico 1 2 (by decide), 0)] := by
  have hf : List.range (facets P).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_P_0, ranks_P_1, cuts_P]
  decide +kernel

theorem run_P_Q :
    run P Q [x] = some
      ([(x, [(.icc 0 2 (by decide), 0), (.ico 1 2 (by decide), 0)],
          [(.icc 0 2 (by decide), 0)], ↑(1 / 4 : ℚ))], ↑(1 / 4 : ℚ)) := by
  have h : best [(.icc 0 2 (by decide), 0), (.ico 1 2 (by decide), 0)]
      [(.icc 0 2 (by decide), 0)] = ↑(1 / 2 : ℚ) := by decide +kernel
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_P, bars_Q, h]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

theorem run_P_D :
    run P D [x] = some
      ([(x, [(.icc 0 2 (by decide), 0), (.ico 1 2 (by decide), 0)],
          [(.icc 0 2 (by decide), 0)], ↑(1 / 4 : ℚ))], ↑(1 / 4 : ℚ)) := by
  have h : best [(.icc 0 2 (by decide), 0), (.ico 1 2 (by decide), 0)]
      [(.icc 0 2 (by decide), 0)] = ↑(1 / 2 : ℚ) := by decide +kernel
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_P, bars_D, h]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

/-- Reflection of the two-edge path across the vertical axis. -/
def R : PL 3 := (![(0, 0), (-2, 0), (-1, 0)], [{0, 1}, {1, 2}])

private theorem cuts_R : cuts R x = [-2, -1, 0] := by decide +kernel

theorem nerves_R :
    nerves R x =
      [[],
       [({0}, 0), ({1}, 0), ({0, 1}, 0)],
       [({0}, 0), ({1}, 0)],
       [({0}, 0), ({1}, 0)],
       [({0}, 0)],
       [({0}, 0)],
       []] := by
  decide +kernel

theorem restrictions_R_0 :
    restrictions (stars R x 0) =
      ([0, 1, 2, 2, 1, 1, 0], [[], [[1], [1]], [[1, 0], [0, 1]], [[1, 0]], [[1]], []]) := by
  rw [read_stars, cuts_R, nerves_R]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_R_0 :
    ranks (stars R x 0) =
      [[0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0], [0, 0, 2, 2, 1, 1, 0],
       [0, 0, 0, 2, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 0],
       [0, 0, 0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 2, 2, 1, 1, 0] _ ?_ ?_
  · rw [restrictions_R_0, cuts_R]
    decide +kernel
  · rw [cuts_R]
    decide +kernel

theorem restrictions_R_1 :
    restrictions (stars R x 1) = ([0, 0, 0, 0, 0, 0, 0], [[], [], [], [], [], []]) := by
  rw [read_stars, cuts_R, nerves_R]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_R_1 :
    ranks (stars R x 1) =
      [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_R_1, cuts_R]
    decide +kernel
  · rw [cuts_R]
    decide +kernel

theorem bars_R : bars R x = [(.icc (-2) 0 (by decide), 0), (.ioc (-2) (-1) (by decide), 0)] := by
  have hf : List.range (facets R).length = [0, 1] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_R_0, ranks_R_1, cuts_R]
  decide +kernel

theorem run_R_Q :
    run R Q [x] = some
      ([(x, [(.icc (-2) 0 (by decide), 0), (.ioc (-2) (-1) (by decide), 0)],
          [(.icc 0 2 (by decide), 0)], 4)], 4) := by
  have h : best [(.icc (-2) 0 (by decide), 0), (.ioc (-2) (-1) (by decide), 0)]
      [(.icc 0 2 (by decide), 0)] = 2 := by decide +kernel
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_R, bars_Q, h]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

theorem run_P_R :
    run P R [x] = some
      ([(x, [(.icc 0 2 (by decide), 0), (.ico 1 2 (by decide), 0)],
          [(.icc (-2) 0 (by decide), 0), (.ioc (-2) (-1) (by decide), 0)], 4)], 4) := by
  have h : best [(.icc 0 2 (by decide), 0), (.ico 1 2 (by decide), 0)]
      [(.icc (-2) 0 (by decide), 0), (.ioc (-2) (-1) (by decide), 0)] = 2 := by decide +kernel
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_P, bars_R, h]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

/-- The boundary of the triangle with distinct heights zero, one and two. -/
def T : PL 3 := (![(0, 0), (1, 0), (2, 0)], [{0, 1}, {1, 2}, {2, 0}])

private theorem cuts_T : cuts T x = [0, 1, 2] := by decide +kernel

theorem nerves_T :
    nerves T x =
      [[],
       [({0}, 0), ({2}, 0), ({0, 2}, 0)],
       [({0}, 0), ({2}, 0)],
       [({0}, 0), ({1}, 0), ({2}, 0), ({0, 1}, 0)],
       [({1}, 0), ({2}, 0)],
       [({1}, 0), ({2}, 0), ({1, 2}, 0)],
       []] := by
  decide +kernel

theorem restrictions_T_0 :
    restrictions (stars T x 0) =
      ([0, 1, 2, 2, 2, 1, 0],
        [[], [[1], [1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]], [[1], [1]], []]) := by
  rw [read_stars, cuts_T, nerves_T]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_T_0 :
    ranks (stars T x 0) =
      [[0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0], [0, 0, 2, 2, 2, 1, 0],
       [0, 0, 0, 2, 2, 1, 0], [0, 0, 0, 0, 2, 1, 0], [0, 0, 0, 0, 0, 1, 0],
       [0, 0, 0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 1, 2, 2, 2, 1, 0] _ ?_ ?_
  · rw [restrictions_T_0, cuts_T]
    decide +kernel
  · rw [cuts_T]
    decide +kernel

theorem restrictions_T_1 :
    restrictions (stars T x 1) = ([0, 0, 0, 0, 0, 0, 0], [[], [], [], [], [], []]) := by
  rw [read_stars, cuts_T, nerves_T]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_T_1 :
    ranks (stars T x 1) =
      [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_T_1, cuts_T]
    decide +kernel
  · rw [cuts_T]
    decide +kernel

theorem restrictions_T_2 :
    restrictions (stars T x 2) = ([0, 0, 0, 0, 0, 0, 0], [[], [], [], [], [], []]) := by
  rw [read_stars, cuts_T, nerves_T]
  simp only [readNerves, rows_eq, size, runHomologyMap, homologyMapRows_eq_map,
    normalCoordinateVector, activeRepresentatives, representedOccurrences,
    pairedRepresentative, pairedVector, change,
    essentialIndices, pivotPairs, reduced, trace, boundary_eq_coverIncidence]
  decide +kernel

theorem ranks_T_2 :
    ranks (stars T x 2) =
      [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0]] := by
  refine ranks_of_restrictions _ [0, 0, 0, 0, 0, 0, 0] _ ?_ ?_
  · rw [restrictions_T_2, cuts_T]
    decide +kernel
  · rw [cuts_T]
    decide +kernel

theorem bars_T : bars T x = [(.icc 0 2 (by decide), 0), (.ioo 0 2 (by decide), 0)] := by
  have hf : List.range (facets T).length = [0, 1, 2] := by decide +kernel
  rw [assemble, hf]
  simp only [List.flatMap_cons, List.flatMap_nil, ranks_T_0, ranks_T_1, ranks_T_2, cuts_T]
  decide +kernel

theorem run_T_C :
    run T C [x] = some
      ([(x, [(.icc 0 2 (by decide), 0), (.ioo 0 2 (by decide), 0)],
          [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 1)], 1)], 1) := by
  have h : best [(.icc 0 2 (by decide), 0), (.ioo 0 2 (by decide), 0)]
      [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 1)] = 1 := by decide +kernel
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_T, bars_C, h]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

theorem run_T_D :
    run T D [x] = some
      ([(x, [(.icc 0 2 (by decide), 0), (.ioo 0 2 (by decide), 0)],
          [(.icc 0 2 (by decide), 0)], ⊤)], ⊤) := by
  have h : best [(.icc 0 2 (by decide), 0), (.ioo 0 2 (by decide), 0)]
      [(.icc 0 2 (by decide), 0)] = ⊤ := by decide +kernel
  rw [run, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, row, bars_T, bars_D, h]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_self, true_and, and_true]
  decide +kernel

theorem degree_shift :
    pair (.ioo 0 2 (by decide), 0) (.icc 1 1 le_rfl, 1) = 1 ∧
    pair (.ioo 0 2 (by decide), 1) (.icc 1 1 le_rfl, 0) = ⊤ := by
  decide +kernel

/-! ## Pair charges and optimal partial assignments -/

private def charges (xs ys : List Bar) := xs.map fun u => ys.map (pair u)

private def optimal (xs ys : List Bar) (f : ChoiceMap xs ys) (c : Cost) : Prop :=
  Legal xs ys f ∧ score xs ys f = c ∧ best xs ys = c

private instance (xs ys : List Bar) (f : ChoiceMap xs ys) (c : Cost) :
    Decidable (optimal xs ys f c) := by
  unfold optimal
  infer_instance

example :
    let xs : List Bar := [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)]
    let ys : List Bar := [(.icc 0 0 le_rfl, 0), (.icc 1 1 le_rfl, 0)]
    charges xs ys = [[0, 1], [1, 0]] ∧
    optimal xs ys ![some 0, some 1] 0 := by
  decide +kernel

example :
    let xs : List Bar := [(.icc 0 0 le_rfl, 0), (.icc 2 2 le_rfl, 0)]
    let ys : List Bar := [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 0)]
    charges xs ys = [[1, 1], [1, 1]] ∧
    optimal xs ys ![some 0, some 1] 1 ∧
    optimal xs ys ![some 1, some 0] 1 := by
  decide +kernel

example :
    let xs : List Bar := [(.icc 0 2 (by decide), 0), (.ico 1 2 (by decide), 0)]
    let ys : List Bar := [(.icc 0 2 (by decide), 0)]
    charges xs ys = [[0], [⊤]] ∧
    optimal xs ys ![some 0, none] ↑(1 / 2 : ℚ) := by
  decide +kernel

example :
    let xs : List Bar := [(.icc (-2) 0 (by decide), 0), (.ioc (-2) (-1) (by decide), 0)]
    let ys : List Bar := [(.icc 0 2 (by decide), 0)]
    charges xs ys = [[2], [⊤]] ∧
    optimal xs ys ![some 0, none] 2 := by
  decide +kernel

example :
    let xs : List Bar := [(.icc 0 2 (by decide), 0), (.ico 1 2 (by decide), 0)]
    let ys : List Bar := [(.icc (-2) 0 (by decide), 0), (.ioc (-2) (-1) (by decide), 0)]
    charges xs ys = [[2, ⊤], [⊤, ↑(1 / 2 : ℚ)]] ∧
    optimal xs ys ![some 0, some 1] 2 ∧
    optimal xs ys ![some 0, none] 2 := by
  decide +kernel

example :
    let xs : List Bar := [(.icc (-2) 0 (by decide), 0), (.ioc (-2) (-1) (by decide), 0)]
    let ys : List Bar := [(.icc (-2) 0 (by decide), 0), (.ioc (-2) (-1) (by decide), 0)]
    charges xs ys = [[0, ⊤], [⊤, 0]] ∧
    optimal xs ys ![some 0, some 1] 0 := by
  decide +kernel

example :
    let xs : List Bar := [(.icc 0 2 (by decide), 0), (.ioo 0 2 (by decide), 0)]
    let ys : List Bar := [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 1)]
    charges xs ys = [[1, ⊤], [⊤, 1]] ∧
    optimal xs ys ![some 0, some 1] 1 := by
  decide +kernel

example :
    let xs : List Bar := [(.icc 0 2 (by decide), 0), (.ioo 0 2 (by decide), 0)]
    let ys : List Bar := [(.icc 0 2 (by decide), 0)]
    charges xs ys = [[0], [⊤]] ∧
    optimal xs ys ![some 0, none] ⊤ := by
  decide +kernel

example :
    let xs : List Bar := [(.icc 0 2 (by decide), 0)]
    let ys : List Bar := [(.icc 1 1 le_rfl, 0), (.icc 1 1 le_rfl, 1)]
    charges xs ys = [[1, ⊤]] ∧
    optimal xs ys ![some 0] ⊤ := by
  decide +kernel

end TDA.Sheaf.RationalPLPipeline
