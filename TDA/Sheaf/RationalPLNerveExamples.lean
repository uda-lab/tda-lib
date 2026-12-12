import TDA.Sheaf.RationalPLNerve

/-! Kernel checks for the exact rational window oracle. -/

namespace TDA.Sheaf.RationalPLNerve

open RationalPointProjection (Pt)
open TDA.Persistence.Reduction.FiniteInput
open RationalPLStars

private def axis : Pt := (1, 0)

private def arms : PL 3 :=
  (fun i => if i = 0 then (0, 0) else (1, 0), [{0, 1}, {0, 2}])

private def plateau : PL 2 := (fun _ => (1, 0), [{0, 1}])

private def withIsolated : PL 3 :=
  (fun i => if i = 2 then (2, 0) else (0, 0), [{0, 1}, ∅, {0}, {0, 1}])

private def emptyPL : PL 0 := (Fin.elim0, [])

example : encode arms axis (some (-1), some 1) = [({0}, 0), ({1}, 0), ({0, 1}, 0)] := by
  decide +kernel

example : encode arms axis (some 0, some 1) = [({0}, 0), ({1}, 0)] := by
  decide +kernel

example : encode arms axis (some 1, some 2) = [] := by decide +kernel

example : encode arms axis (some 1, some 1) = [] := by decide +kernel

example : encode arms axis (some (1 / 2), some (1 / 2)) = [] := by decide +kernel

example : encode plateau axis (some 0, some 2) = [({0}, 0)] := by decide +kernel

example : encode plateau axis (some 1, some 2) = [] := by decide +kernel

example : facets withIsolated = [{0, 1}, {2}] := by decide +kernel

example : encode withIsolated axis (some 1, none) = [({1}, 0)] := by decide +kernel

example : encode emptyPL axis (none, none) = [] := by decide +kernel

example : ∃ h : Valid [({0}, 0), ({1}, 0)],
    (gradeFilter [({0}, 0), ({1}, 0)] h).sublevel 0 =
      N arms axis 2 (Ω 2 (some 0, some 1)) := by
  have hrows : encode arms axis (some 0, some 1) = [({0}, 0), ({1}, 0)] := by
    decide +kernel
  let reflects (xs : Input) : Prop :=
    ∃ h : Valid xs, (gradeFilter xs h).sublevel 0 =
      N arms axis 2 (Ω 2 (some 0, some 1))
  exact Eq.mp (congrArg reflects hrows) (encode_ok arms axis 2 (by norm_num) (some 0, some 1))

end TDA.Sheaf.RationalPLNerve
