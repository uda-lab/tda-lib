import TDA.Persistence.InterleavingComplexity.Slots

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open TDA.Persistence
open scoped NNReal

example : width 0 = 2 := rfl

example (M : Mask 0) : left M = fun i => i.elim0 := funext fun i => i.elim0

example (M : Mask 0) : right M = fun j => j.elim0 := funext fun j => j.elim0

/-- Both directions are banned at the only pair. -/
private def bothBanned : Mask 1 where
  banF _ _ := true
  banG _ _ := true

example : List.ofFn (left bothBanned 0) =
    [![0, 0], ![9, -8], ![16, -16], ![27, -24]] := by
  decide +kernel

example : List.ofFn (right bothBanned 0) =
    [![1, 0], ![8, -8], ![19, -16], ![24, -24]] := by
  decide +kernel

example : directedFiniteUpsetCost (m := width 1) (l := width 1) (by decide) (by decide)
    (realBirth (left bothBanned) 0) (realBirth (right bothBanned) 0) = 3 :=
  forward_cost bothBanned 0 0

example : directedFiniteUpsetCost (m := width 1) (l := width 1) (by decide) (by decide)
    (realBirth (right bothBanned) 0) (realBirth (left bothBanned) 0) = 3 :=
  reverse_cost bothBanned 0 0

/-- Only `banF 1 0` and `banG 1 0` hold, so both transposed entries are allowed. -/
private def oneSided : Mask 2 where
  banF j i := decide (j = 1 ∧ i = 0)
  banG i j := decide (i = 1 ∧ j = 0)

example : List.ofFn (left oneSided 0) =
    [![0, 0], ![9, -8], ![16, -16], ![24, -24], ![34, -32],
     ![42, -40], ![49, -48], ![57, -56], ![65, -64], ![73, -72]] := by
  decide +kernel

example : List.ofFn (left oneSided 1) =
    [![0, 0], ![9, -8], ![18, -16], ![26, -24], ![32, -32],
     ![40, -40], ![49, -48], ![57, -56], ![67, -64], ![73, -72]] := by
  decide +kernel

example : List.ofFn (right oneSided 0) =
    [![1, 0], ![8, -8], ![17, -16], ![25, -24], ![33, -32],
     ![41, -40], ![48, -48], ![58, -56], ![64, -64], ![74, -72]] := by
  decide +kernel

example : List.ofFn (right oneSided 1) =
    [![1, 0], ![8, -8], ![17, -16], ![27, -24], ![33, -32],
     ![41, -40], ![50, -48], ![56, -56], ![66, -64], ![72, -72]] := by
  decide +kernel

/-- Different summands may repeat a grade. -/
example : left oneSided 0 (0 : Fin 10) = left oneSided 1 (0 : Fin 10) := by
  decide +kernel

example : directedFiniteUpsetCost (m := width 2) (l := width 2) (by decide) (by decide)
    (realBirth (left oneSided) 0) (realBirth (right oneSided) 1) = 3 :=
  forward_cost oneSided 0 1

example : directedFiniteUpsetCost (m := width 2) (l := width 2) (by decide) (by decide)
    (realBirth (right oneSided) 1) (realBirth (left oneSided) 0) = 1 :=
  reverse_cost oneSided 0 1

example : directedFiniteUpsetCost (m := width 2) (l := width 2) (by decide) (by decide)
    (realBirth (right oneSided) 0) (realBirth (left oneSided) 1) = 3 :=
  reverse_cost oneSided 1 0

example : directedFiniteUpsetCost (m := width 2) (l := width 2) (by decide) (by decide)
    (realBirth (left oneSided) 1) (realBirth (right oneSided) 0) = 1 :=
  forward_cost oneSided 1 0

end TDA.Persistence.InterleavingComplexity.Examples
