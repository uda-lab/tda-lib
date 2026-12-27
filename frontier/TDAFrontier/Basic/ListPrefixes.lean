import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Basic
import Batteries.Data.List.Scan

namespace TDAFrontier.Basic

/-- Read the exclusive prefix sum stored at an index of a dropped-last partial-sum list. -/
theorem partialSums_dropLast_getD (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (xs.partialSums.dropLast).getD i 0 = (xs.take i).sum := by
  have hdrop : i < xs.partialSums.dropLast.length := by simpa using hi
  have hsum : i < xs.partialSums.length := by
    simp only [List.length_partialSums]
    omega
  rw [List.getD_eq_getElem _ _ hdrop, List.getElem_dropLast hdrop]
  exact List.getElem_partialSums hsum

/-- Zip each item with its exclusive partial-sum offset, preserving encounter order. -/
theorem zip_map_partialSums_dropLast_eq_prefix {α β : Type} [DecidableEq α]
    (xs : List α) (key : α → β) (width : α → ℕ) (hn : xs.Nodup) :
    (xs.map key).zip ((xs.map width).partialSums.dropLast) =
      xs.map fun x => (key x, ((xs.take (xs.idxOf x)).map width).sum) := by
  classical
  let : BEq α := instBEqOfDecidableEq
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : (xs.map width).partialSums ≠ [] := List.partialSums_ne_nil
    have hOffsets :
        ((x :: xs).map width).partialSums.dropLast =
          0 :: ((xs.map width).partialSums.dropLast).map (width x + ·) := by
      simp only [List.map_cons, List.partialSums_cons]
      rw [show (0 :: (xs.map width).partialSums.map (width x + ·)).dropLast =
          0 :: (xs.map width).partialSums.dropLast.map (width x + ·) by
        cases h : (xs.map width).partialSums with
        | nil => exact False.elim (hne h)
        | cons head tail =>
          cases tail with
          | nil => rfl
          | cons next tail =>
            calc
              (0 :: (head :: next :: tail).map (width x + ·)).dropLast =
                  0 :: ((head :: next :: tail).map (width x + ·)).dropLast := rfl
              _ = 0 :: (head :: next :: tail).dropLast.map (width x + ·) :=
                congrArg (fun zs => 0 :: zs) List.map_dropLast.symm]
    have hx : (((x :: xs).take ((x :: xs).idxOf x)).map width).sum = 0 := by simp
    have hnot : x ∉ xs := (List.nodup_cons.mp hn).1
    have htail : xs.Nodup := (List.nodup_cons.mp hn).2
    rw [hOffsets]
    simp only [List.map_cons, List.zip_cons_cons, hx]
    rw [List.zip_map_right, ih htail]
    apply congrArg (fun zs => (key x, 0) :: zs)
    rw [List.map_map]
    apply List.map_congr_left
    intro y hy
    have hyx : y ≠ x := by
      intro he
      subst y
      exact hnot hy
    have hidx : (x :: xs).idxOf y = xs.idxOf y + 1 := by
      simpa only [Nat.succ_eq_add_one] using
        List.idxOf_cons_ne (l := xs) (a := y) (b := x) (Ne.symm hyx)
    rw [hidx]
    simp

end TDAFrontier.Basic
