import CslibFrontier.Computability.Complexity.Problems.ThreePartition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import TDA.Reeb.Complexity.Packing
import TDA.Reeb.Complexity.Wire
import TDAFrontier.Reeb.Complexity.Encoding

/-! # Unary 3-Partition as a source problem

`valid3` decides the validity of a 3-Partition instance, and `emitEarly` writes the merge tree of
its items. The atoms of the item `i` have consecutive ranks from `prefixOffset`, which adds the
sizes of the items before `i`. All three functions run in polynomial time on unary numbers. -/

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

/-! ## Arcs of the item blocks -/

/-- One arc for every unit of every item, from its rank to the position of the item. -/
private def itemArcs (xs : List ℕ) : List (ℕ × ℕ) :=
  (List.range xs.length).flatMap fun i =>
    (List.range (xs.getD i 0)).map fun k => (prefixOffset (xs, i) + k, i)

private def identityArcs (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun a => (a, a)

private def rootArcs (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun a => (a, 0)

private theorem flatMap_range_append {β : Type} (f : List ℕ → ℕ → List β) (xs : List ℕ) (s : ℕ)
    (h : ∀ i < xs.length, f (xs ++ [s]) i = f xs i) :
    (List.range (xs ++ [s]).length).flatMap (f (xs ++ [s])) =
      (List.range xs.length).flatMap (f xs) ++ f (xs ++ [s]) xs.length := by
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
    List.flatMap_singleton]
  exact congrArg (· ++ _) (List.flatMap_congr fun i hi => h i (List.mem_range.1 hi))

private theorem zip_ranks_eq_itemArcs (xs : List ℕ) :
    (List.range xs.sum).zip
        ((List.range xs.length).flatMap fun i => List.replicate (xs.getD i 0) i) =
      itemArcs xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs s ih =>
    have hlength : (List.range xs.sum).length =
        ((List.range xs.length).flatMap fun i => List.replicate (xs.getD i 0) i).length := by
      rw [← ofFn_blocks_group, List.length_ofFn, List.length_range]
    rw [itemArcs, flatMap_range_append (fun xs i => List.replicate (xs.getD i 0) i) xs s
        fun i hi => by rw [List.getD_append _ _ _ _ hi],
      flatMap_range_append (fun xs i =>
          (List.range (xs.getD i 0)).map fun k => (prefixOffset (xs, i) + k, i)) xs s
        fun i hi => by
          rw [List.getD_append _ _ _ _ hi, prefixOffset, prefixOffset,
            List.take_append_of_le_length hi.le],
      List.sum_append, List.sum_singleton, List.range_add, List.zip_append hlength, ih, itemArcs]
    congr 1
    apply List.ext_getElem <;> simp [prefixOffset]

/-- The arcs from the atoms to their groups, in the order of the atoms. -/
private theorem ofFn_blocks_arcs (xs : List ℕ) :
    List.ofFn (fun a : Fin (blocks xs).atoms => (a.val, ((blocks xs).group a).val)) =
      itemArcs xs := by
  rw [← zip_ranks_eq_itemArcs, ← ofFn_blocks_group]
  apply List.ext_getElem <;> simp

private theorem ofFn_identityArcs (n : ℕ) :
    List.ofFn (fun a : Fin n => (a.val, a.val)) = identityArcs n := by
  apply List.ext_getElem <;> simp [identityArcs]

private theorem ofFn_rootArcs (n : ℕ) :
    List.ofFn (fun a : Fin n => (a.val, 0)) = rootArcs n := by
  apply List.ext_getElem <;> simp [rootArcs]

private theorem itemArcs_poly :
    ComputableInPolyTime itemArcs (encList encUnary) (encList (encProd encNat encNat)) := by
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (f := fun xs i => (List.range (xs.getD i 0)).map fun k => (prefixOffset (xs, i) + k, i))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list' ComputableInPolyTime.id'))
    ?_
  refine ComputableInPolyTime.listTabulate
    (g := fun (p : List ℕ × ℕ) k => (prefixOffset (p.1, p.2) + k, p.2))
    (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst (encList encUnary) encUnary)
      (ComputableInPolyTime.snd (encList encUnary) encUnary) 0) ?_
  have hp := ComputableInPolyTime.fst (encProd (encList encUnary) encUnary) encUnary
  exact (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (prefixOffset_poly.comp hp)
        (ComputableInPolyTime.snd (encProd (encList encUnary) encUnary) encUnary))).prod
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd (encList encUnary) encUnary).comp hp))

private theorem identityArcs_poly :
    ComputableInPolyTime identityArcs encUnary (encList (encProd encNat encNat)) := by
  have ha := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary)
  exact ComputableInPolyTime.listTabulate (g := fun (_ : ℕ) a => (a, a)) ComputableInPolyTime.id'
    (ha.prod ha)

private theorem rootArcs_poly :
    ComputableInPolyTime rootArcs encUnary (encList (encProd encNat encNat)) :=
  ComputableInPolyTime.listTabulate (g := fun (_ : ℕ) a => (a, 0)) ComputableInPolyTime.id'
    ((ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encUnary encUnary)).prod (ComputableInPolyTime.const 0))

/-! ## The diagram of the items -/

/-- The code of the merge tree of the items: the atoms join their items in the first gap, and all
items join in the last gap. -/
private def emitEarly (x : ThreePartitionInstance) : DiagramCode :=
  WireDiagram.write (early (blocks x.numbers)).layers

private def emitEarlyRaw (x : ThreePartitionInstance) : DiagramCode :=
  ([List.replicate x.numbers.sum false, List.replicate x.numbers.length false,
      List.replicate x.numbers.length false, List.replicate 1 false],
    [itemArcs x.numbers, identityArcs x.numbers.length, rootArcs x.numbers.length])

private theorem emitEarly_eq_raw (x : ThreePartitionInstance) : emitEarly x = emitEarlyRaw x := by
  rw [emitEarlyRaw, ← ofFn_blocks_arcs, ← ofFn_identityArcs, ← ofFn_rootArcs]
  rfl

private theorem markers_poly {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => List.replicate (n x) false) enc (encList encBool) :=
  ComputableInPolyTime.replicate hn (ComputableInPolyTime.const false)

private theorem emitEarly_poly :
    ComputableInPolyTime emitEarly encThreePartitionUnary encDiagram := by
  have hsum := ComputableInPolyTime.unary_sum.comp numbers_poly
  have hlength := ComputableInPolyTime.length_list' numbers_poly
  have h : ComputableInPolyTime emitEarlyRaw encThreePartitionUnary encDiagram :=
    (ComputableInPolyTime.cons' (markers_poly hsum) (ComputableInPolyTime.cons'
      (markers_poly hlength) (ComputableInPolyTime.cons' (markers_poly hlength)
        (ComputableInPolyTime.const [List.replicate 1 false])))).prod
    (ComputableInPolyTime.cons' (itemArcs_poly.comp numbers_poly) (ComputableInPolyTime.cons'
      (identityArcs_poly.comp hlength) (ComputableInPolyTime.cons' (rootArcs_poly.comp hlength)
        (ComputableInPolyTime.const []))))
  exact (funext emitEarly_eq_raw : emitEarly = emitEarlyRaw) ▸ h

end TDA.Reeb.Complexity
