import CslibFrontier.Computability.Complexity.Problems.ThreePartition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-! # Unary 3-Partition as a source problem

`valid3` decides the validity of a 3-Partition instance, and `prefixOffset` adds the sizes of the
items before a given position. Both run in polynomial time on unary numbers. -/

set_option autoImplicit false

open Cslib.Complexity Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

/-! ## Validity of an instance -/

private def valid3 (x : ThreePartitionInstance) : Bool :=
  decide (0 < x.numGroups) &&
  decide (x.numbers.length = 3 * x.numGroups) &&
  decide (x.numbers.sum = x.numGroups * x.target) &&
  (x.numbers.all fun s =>
    decide (x.target < 4 * s) && decide (2 * s < x.target))

private theorem valid3_iff (x : ThreePartitionInstance) :
    valid3 x = true ↔ ThreePartitionInstance.Valid x := by
  simp only [valid3, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  exact ⟨fun ⟨hm, hl, hs, hb⟩ => ⟨hm, hl, hs, hb⟩, fun ⟨hm, hl, hs, hb⟩ => ⟨hm, hl, hs, hb⟩⟩

private theorem numbers_poly : ComputableInPolyTime ThreePartitionInstance.numbers
    encThreePartitionUnary (encList encUnary) :=
  encThreePartitionUnary_numbers_polyTime ComputableInPolyTime.id'

private theorem numGroups_poly : ComputableInPolyTime ThreePartitionInstance.numGroups
    encThreePartitionUnary encUnary :=
  encThreePartitionUnary_numGroups_polyTime ComputableInPolyTime.id'

private theorem target_poly : ComputableInPolyTime ThreePartitionInstance.target
    encThreePartitionUnary encUnary :=
  encThreePartitionUnary_target_polyTime ComputableInPolyTime.id'

private theorem valid3_poly :
    ComputableInPolyTime valid3 encThreePartitionUnary encBool := by
  have hscan : ComputableInPolyTime (fun x : ThreePartitionInstance => x.numbers.all fun s =>
      decide (x.target < 4 * s) && decide (2 * s < x.target)) encThreePartitionUnary encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encUnary)
      (test := fun (x : ThreePartitionInstance) s =>
        decide (x.target < 4 * s) && decide (2 * s < x.target)) numbers_poly ?_
    have ht := target_poly.comp (ComputableInPolyTime.fst encThreePartitionUnary encUnary)
    have hs (k : ℕ) := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k)
      (ComputableInPolyTime.snd encThreePartitionUnary encUnary)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_lt' ht (hs 4))
      (ComputableInPolyTime.unary_lt' (hs 2) ht)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) numGroups_poly)
      ((ComputableInPolyTime.length_list' numbers_poly).decide_eq'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) numGroups_poly)))
    ((ComputableInPolyTime.unary_sum.comp numbers_poly).decide_eq'
      (ComputableInPolyTime.unary_mul' numGroups_poly target_poly))) hscan

/-! ## Offsets of the item blocks -/

private def prefixOffset (p : List ℕ × ℕ) : ℕ := (p.1.take p.2).sum

private theorem prefixOffset_poly :
    ComputableInPolyTime prefixOffset (encProd (encList encUnary) encUnary) encUnary :=
  ComputableInPolyTime.unary_sum.comp (ComputableInPolyTime.listTakeWithInput
    (ComputableInPolyTime.fst (encList encUnary) encUnary)
    (ComputableInPolyTime.snd (encList encUnary) encUnary))

end TDA.Reeb.Complexity
