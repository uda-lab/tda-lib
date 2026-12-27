import TDAFrontier.Persistence.InterleavingComplexity.Hardness

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence

private def zeroMaskInput : MaskInput :=
  ⟨0, ⟨fun i _ => Fin.elim0 i, fun i _ => Fin.elim0 i⟩⟩

private def fixedForwardBanMask : Mask 1 where
  banF _ _ := true
  banG _ _ := false

private def fixedForwardBanInput : MaskInput := ⟨1, fixedForwardBanMask⟩

/-- The mask of size `0` emits empty grade lists and empty coefficient rows on both sides, and
the emitted pair of empty presentations has a seven-bit `encPair` encoding. -/
theorem maskZero_emit_fixture :
    maskToBirthLists zeroMaskInput = (([], []), ([], [])) ∧
      relationRows zeroMaskInput = ([], []) ∧
      (encPair (emitMaskLists
        (maskToBirthLists zeroMaskInput, relationRows zeroMaskInput))).length = 7 := by
  refine ⟨Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_), Prod.ext ?_ ?_, ?_⟩ <;> decide +kernel

/-- In the mask of size `1` whose only forward entry is banned, the left relation row
`ridx 0 0 2` has grade `(16, 0)` and coefficient row `[true, false, true, false]`. -/
theorem fixedForwardBanRowFixture :
    let x : MaskInput := fixedForwardBanInput
    let k := (ridx (0 : Fin 1) (0 : Fin 4) (2 : Fin 4)).val
    (maskToBirthLists x).1.2.getD k ((false, 0, 1), (false, 0, 1)) =
        ((false, 16, 1), (false, 0, 1)) ∧
      (relationRows x).1.getD k [] = [true, false, true, false] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The left and right births of the mask of size `1` whose only forward entry is banned, the
`64` coefficient bits on each side, the zero diagonal rows, and the directed costs `3` forward
and `1` in reverse. -/
theorem fixedForwardBanShapeFixture :
    let x : MaskInput := fixedForwardBanInput
    (maskToBirthLists x).1.1 =
        [((false, 0, 1), (false, 0, 1)),
         ((false, 9, 1), (true, 8, 1)),
         ((false, 16, 1), (true, 16, 1)),
         ((false, 25, 1), (true, 24, 1))] ∧
      (maskToBirthLists x).2.1 =
        [((false, 1, 1), (false, 0, 1)),
         ((false, 8, 1), (true, 8, 1)),
         ((false, 19, 1), (true, 16, 1)),
         ((false, 24, 1), (true, 24, 1))] ∧
      ((relationRows x).1.map List.length).sum = 64 ∧
      ((relationRows x).2.map List.length).sum = 64 ∧
      (∀ t : Fin 4,
        (relationRows x).1.getD (ridx (0 : Fin 1) t t).val [] =
          List.replicate 4 false) ∧
      (∀ t : Fin 4,
        (relationRows x).2.getD (ridx (0 : Fin 1) t t).val [] =
          List.replicate 4 false) ∧
      directedFiniteUpsetCost (m := width 1) (l := width 1)
          (by unfold width; omega) (by unfold width; omega)
          (realBirth (left fixedForwardBanMask) 0) (realBirth (right fixedForwardBanMask) 0) =
        3 ∧
      directedFiniteUpsetCost (m := width 1) (l := width 1)
          (by unfold width; omega) (by unfold width; omega)
          (realBirth (right fixedForwardBanMask) 0) (realBirth (left fixedForwardBanMask) 0) =
        1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [forward_cost]
    simp [fixedForwardBanMask]
  · rw [reverse_cost]
    simp [fixedForwardBanMask]

end TDA.Persistence.InterleavingComplexity
