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
import TDAFrontier.Reeb.Complexity.Membership

/-! # NP-completeness of Reeb and merge interleavings

For valid finite common-grid decision codes under `encDecision`, with the nonnegative rational
radius supplied in the input, deciding a Reeb interleaving or a strict-cut merge interleaving is
NP-complete. Separate hardness statements restrict to the heights `0, 3, 4, 5` and radius one.
The hardness comes from 3-Partition with unary numbers.

`toTrees` maps a 3-Partition instance to a decision code with that radius and these heights. For a
valid instance the first diagram is the merge tree of the items, written by `emitEarly`, and the
second is the merge tree of the bins, written by `emitLate`. An invalid instance, detected by
`valid3`, gives the constant `fixedNoCode`. The atoms of the item `i` have consecutive ranks from
`prefixOffset`, which adds the sizes of the items before `i`. The map runs in polynomial time on
unary numbers, and `toTrees_reeb` and `toTrees_merge` show that it is a reduction to each of the two
languages. -/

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

/-! ## The diagram of the bins -/

/-- One arc for every atom of every bin, from its rank to the position of the bin. -/
private def binArcs (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  (List.range p.1).flatMap fun j => (List.range p.2).map fun k => (j * p.2 + k, j)

private theorem itemArcs_replicate (m B : ℕ) : itemArcs (List.replicate m B) = binArcs (m, B) := by
  rw [itemArcs, List.length_replicate, binArcs]
  refine List.flatMap_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_replicate, prefixOffset,
    List.take_replicate, min_eq_left hj.le, List.sum_replicate, smul_eq_mul]

private theorem binArcs_poly :
    ComputableInPolyTime binArcs (encProd encUnary encUnary) (encList (encProd encNat encNat)) := by
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (f := fun (p : ℕ × ℕ) j => (List.range p.2).map fun k => (j * p.2 + k, j))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)) ?_
  have hp := ComputableInPolyTime.fst (encProd encUnary encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd encUnary encUnary) encUnary
  have hB := (ComputableInPolyTime.snd encUnary encUnary).comp hp
  refine ComputableInPolyTime.listTabulate
    (g := fun (q : (ℕ × ℕ) × ℕ) k => (q.2 * q.1.2 + k, q.2)) hB ?_
  have hq := ComputableInPolyTime.fst (encProd (encProd encUnary encUnary) encUnary) encUnary
  exact (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (hj.comp hq) (hB.comp hq))
      (ComputableInPolyTime.snd (encProd (encProd encUnary encUnary) encUnary) encUnary))).prod
    (ComputableInPolyTime.unary_to_binary.comp (hj.comp hq))

/-- The code of the merge tree of the bins: the atoms stay apart in the first gap, join their bins
in the second gap, and all bins join in the last gap. -/
private def emitLate (x : ThreePartitionInstance) : DiagramCode :=
  WireDiagram.write (late (bins x.numGroups x.target)).layers

private def emitLateRaw (x : ThreePartitionInstance) : DiagramCode :=
  ([List.replicate (x.numGroups * x.target) false, List.replicate (x.numGroups * x.target) false,
      List.replicate x.numGroups false, List.replicate 1 false],
    [identityArcs (x.numGroups * x.target), binArcs (x.numGroups, x.target),
      rootArcs x.numGroups])

private theorem emitLate_eq_raw (x : ThreePartitionInstance) : emitLate x = emitLateRaw x := by
  have hsum : (List.replicate x.numGroups x.target).sum = x.numGroups * x.target := by
    rw [List.sum_replicate, smul_eq_mul]
  have hlength : (List.replicate x.numGroups x.target).length = x.numGroups :=
    List.length_replicate
  have h : emitLate x =
      ([List.replicate (List.replicate x.numGroups x.target).sum false,
          List.replicate (List.replicate x.numGroups x.target).sum false,
          List.replicate (List.replicate x.numGroups x.target).length false,
          List.replicate 1 false],
        [identityArcs (List.replicate x.numGroups x.target).sum,
          itemArcs (List.replicate x.numGroups x.target),
          rootArcs (List.replicate x.numGroups x.target).length]) := by
    rw [← ofFn_blocks_arcs, ← ofFn_identityArcs, ← ofFn_rootArcs]
    rfl
  rw [h, itemArcs_replicate, hsum, hlength, emitLateRaw]

private theorem emitLate_poly :
    ComputableInPolyTime emitLate encThreePartitionUnary encDiagram := by
  have hatoms := ComputableInPolyTime.unary_mul' numGroups_poly target_poly
  have h : ComputableInPolyTime emitLateRaw encThreePartitionUnary encDiagram :=
    (ComputableInPolyTime.cons' (markers_poly hatoms) (ComputableInPolyTime.cons'
      (markers_poly hatoms) (ComputableInPolyTime.cons' (markers_poly numGroups_poly)
        (ComputableInPolyTime.const [List.replicate 1 false])))).prod
    (ComputableInPolyTime.cons' (identityArcs_poly.comp hatoms) (ComputableInPolyTime.cons'
      (binArcs_poly.comp (numGroups_poly.prod target_poly)) (ComputableInPolyTime.cons'
        (rootArcs_poly.comp numGroups_poly) (ComputableInPolyTime.const []))))
  exact (funext emitLate_eq_raw : emitLate = emitLateRaw) ▸ h

/-! ## The reduction -/

/-- The radius one. -/
def unitRadius : Radius := ⟨1, by norm_num⟩

/-- The decision code with radius one, the heights `0, 3, 4, 5` and the two given diagrams. -/
private def decisionFromDiagrams (p : DiagramCode × DiagramCode) : DecisionCode :=
  (WireFraction.write unitRadius.val,
    (List.ofFn (fun i : Fin 4 => WireFraction.write (levels0345.q i)), p.1, p.2))

private theorem decisionFromDiagrams_write (L N : Layers 3) :
    decisionFromDiagrams (WireDiagram.write L, WireDiagram.write N) =
      writeDecision levels0345 L N unitRadius := rfl

private theorem decisionFromDiagrams_poly :
    ComputableInPolyTime decisionFromDiagrams (encProd encDiagram encDiagram) encDecision :=
  (ComputableInPolyTime.const (WireFraction.write unitRadius.val)).prod
    ((ComputableInPolyTime.const
      (List.ofFn (fun i : Fin 4 => WireFraction.write (levels0345.q i)))).prod
        ((ComputableInPolyTime.fst encDiagram encDiagram).prod
          (ComputableInPolyTime.snd encDiagram encDiagram)))

/-- The decision code of one item of size two and two bins of size one. It is in neither of the
languages `reebProblem` and `mergeProblem`. -/
def fixedNoCode : DecisionCode :=
  decisionFromDiagrams (WireDiagram.write (early (blocks [2])).layers,
    WireDiagram.write (late (bins 2 1)).layers)

/-- The merge tree of the items and the merge tree of the bins of a valid instance, at radius one.
An invalid instance gives `fixedNoCode`. -/
def toTrees (x : ThreePartitionInstance) : DecisionCode :=
  if valid3 x then decisionFromDiagrams (emitEarly x, emitLate x) else fixedNoCode

/-- The map `toTrees` runs in polynomial time on unary numbers. -/
theorem toTrees_poly : ComputableInPolyTime toTrees encThreePartitionUnary encDecision :=
  ComputableInPolyTime.ite' valid3_poly
    (decisionFromDiagrams_poly.comp (emitEarly_poly.prod emitLate_poly))
    (ComputableInPolyTime.const fixedNoCode)

private theorem fixedNoCode_readR :
    readR fixedNoCode = some ⟨3, levels0345, (early (blocks [2])).layers,
      (late (bins 2 1)).layers, unitRadius⟩ := by
  rw [fixedNoCode, decisionFromDiagrams_write, readR_writeDecision]

private theorem fixedNoCode_readM :
    readM fixedNoCode =
      some ⟨3, levels0345, early (blocks [2]), late (bins 2 1), unitRadius⟩ := by
  rw [fixedNoCode, decisionFromDiagrams_write, readM_writeDecision]

private theorem toTrees_of_valid (x : ThreePartitionInstance)
    (h : ThreePartitionInstance.Valid x) :
    toTrees x = writeDecision levels0345 (early (blocks x.numbers)).layers
      (late (bins x.numGroups x.target)).layers unitRadius := by
  rw [toTrees, ite_eq_left ((valid3_iff x).2 h)]
  exact decisionFromDiagrams_write _ _

private theorem toTrees_readR (x : ThreePartitionInstance)
    (h : ThreePartitionInstance.Valid x) :
    readR (toTrees x) = some ⟨3, levels0345, (early (blocks x.numbers)).layers,
      (late (bins x.numGroups x.target)).layers, unitRadius⟩ := by
  rw [toTrees_of_valid x h, readR_writeDecision]

private theorem toTrees_readM (x : ThreePartitionInstance)
    (h : ThreePartitionInstance.Valid x) :
    readM (toTrees x) = some ⟨3, levels0345, early (blocks x.numbers),
      late (bins x.numGroups x.target), unitRadius⟩ := by
  rw [toTrees_of_valid x h, readM_writeDecision]

/-! ## Correctness -/

private theorem threePartition_assignment_iff_packs (x : ThreePartitionInstance) :
    (∃ assign, IsThreePartition x assign) ↔ Packs x.numbers x.numGroups x.target := by
  simp only [IsThreePartition, Packs, List.get_eq_getElem, Fin.getElem_fin]

private theorem mem_threePartition_iff_packs {x : ThreePartitionInstance}
    (h : ThreePartitionInstance.Valid x) :
    x ∈ ThreePartition ↔ Packs x.numbers x.numGroups x.target :=
  (and_iff_right h).trans (threePartition_assignment_iff_packs x)

private theorem numbers_pos {x : ThreePartitionInstance} (h : ThreePartitionInstance.Valid x) :
    ∀ s ∈ x.numbers, 0 < s := fun s hs => by
  have := (h.bounds s hs).1
  omega

private theorem target_pos {x : ThreePartitionInstance} (h : ThreePartitionInstance.Valid x) :
    0 < x.target := by
  have hm := h.numGroups_pos
  have hl := h.length_eq
  obtain ⟨s, hs⟩ := List.exists_mem_of_length_pos (l := x.numbers) (by omega)
  have := (h.bounds s hs).2
  omega

private theorem not_packs_fixed : ¬ Packs [2] 2 1 := by decide

private theorem eps_unitRadius : eps unitRadius = 1 :=
  NNReal.eq Rat.cast_one

private theorem toTrees_of_not_valid {x : ThreePartitionInstance}
    (h : ¬ ThreePartitionInstance.Valid x) : toTrees x = fixedNoCode :=
  ite_eq_right fun hv => h ((valid3_iff x).1 hv)

/-- An instance is in `ThreePartition`, that is, valid with a solution, exactly when the two
diagrams of `toTrees` have a Reeb interleaving at radius one. -/
theorem toTrees_reeb (x : ThreePartitionInstance) :
    x ∈ ThreePartition ↔ toTrees x ∈ reebProblem := by
  by_cases h : ThreePartitionInstance.Valid x
  · rw [mem_reebProblem_iff, toTrees_readR x h]
    change _ ↔ ReebAt _ _ _ (eps unitRadius)
    rw [eps_unitRadius, mem_threePartition_iff_packs h]
    exact packing_reeb_iff (numbers_pos h) h.numGroups_pos (target_pos h) h.sum_eq
  · rw [toTrees_of_not_valid h, mem_reebProblem_iff, fixedNoCode_readR]
    change _ ↔ ReebAt _ _ _ (eps unitRadius)
    rw [eps_unitRadius, ← packing_reeb_iff (by decide) (by decide) (by decide) (by decide)]
    exact iff_of_false (fun hx => h hx.1) not_packs_fixed

/-- An instance is in `ThreePartition`, that is, valid with a solution, exactly when the two merge
trees of `toTrees` have a strict-cut interleaving at radius one. -/
theorem toTrees_merge (x : ThreePartitionInstance) :
    x ∈ ThreePartition ↔ toTrees x ∈ mergeProblem := by
  by_cases h : ThreePartitionInstance.Valid x
  · rw [mem_mergeProblem_iff, toTrees_readM x h]
    change _ ↔ TreeAt _ _ _ .strict (eps unitRadius)
    rw [eps_unitRadius, mem_threePartition_iff_packs h]
    exact packing_tree_strict_iff (numbers_pos h) h.numGroups_pos (target_pos h) h.sum_eq
  · rw [toTrees_of_not_valid h, mem_mergeProblem_iff, fixedNoCode_readM]
    change _ ↔ TreeAt _ _ _ .strict (eps unitRadius)
    rw [eps_unitRadius, ← packing_tree_strict_iff (by decide) (by decide) (by decide) (by decide)]
    exact iff_of_false (fun hx => h hx.1) not_packs_fixed

/-! ## Hardness and completeness -/

/-- The code has the heights `0, 3, 4, 5` and radius one. -/
def fourHeightUnitRadius (x : DecisionCode) : Prop :=
  ∃ L N : Layers 3, readR x = some ⟨3, levels0345, L, N, unitRadius⟩

private theorem toTrees_fourHeightUnitRadius (x : ThreePartitionInstance) :
    fourHeightUnitRadius (toTrees x) := by
  by_cases h : ThreePartitionInstance.Valid x
  · exact ⟨_, _, toTrees_readR x h⟩
  · rw [toTrees_of_not_valid h]
    exact ⟨_, _, fixedNoCode_readR⟩

private theorem toTrees_reeb_slice (x : ThreePartitionInstance) :
    x ∈ ThreePartition ↔
      toTrees x ∈ {y : DecisionCode | y ∈ reebProblem ∧ fourHeightUnitRadius y} :=
  (toTrees_reeb x).trans (and_iff_left (toTrees_fourHeightUnitRadius x)).symm

private theorem toTrees_merge_slice (x : ThreePartitionInstance) :
    x ∈ ThreePartition ↔
      toTrees x ∈ {y : DecisionCode | y ∈ mergeProblem ∧ fourHeightUnitRadius y} :=
  (toTrees_merge x).trans (and_iff_left (toTrees_fourHeightUnitRadius x)).symm

/-- Reeb interleaving is NP-hard for `encDecision` codes with heights `0, 3, 4, 5` and radius
one. -/
theorem reeb_fourHeightUnitRadius_npHard :
    NPHard encDecision {x : DecisionCode | x ∈ reebProblem ∧ fourHeightUnitRadius x} :=
  ThreePartition_npHard_unary.trans ⟨toTrees, toTrees_poly, toTrees_reeb_slice⟩

/-- Strict-cut merge interleaving is NP-hard for `encDecision` codes with heights `0, 3, 4, 5` and
radius one. -/
theorem merge_fourHeightUnitRadius_npHard :
    NPHard encDecision {x : DecisionCode | x ∈ mergeProblem ∧ fourHeightUnitRadius x} :=
  ThreePartition_npHard_unary.trans ⟨toTrees, toTrees_poly, toTrees_merge_slice⟩

/-- Reeb interleaving on valid finite common-grid codes under `encDecision`, with the
nonnegative rational radius supplied in the input, is NP-complete. -/
theorem reeb_npComplete : NPComplete encDecision reebProblem :=
  ⟨reeb_mem_NP, ThreePartition_npHard_unary.trans ⟨toTrees, toTrees_poly, toTrees_reeb⟩⟩

/-- Strict-cut merge interleaving on valid finite common-grid codes under `encDecision`, with the
nonnegative rational radius supplied in the input and valid merge syntax, is NP-complete. -/
theorem merge_npComplete : NPComplete encDecision mergeProblem :=
  ⟨merge_mem_NP, ThreePartition_npHard_unary.trans ⟨toTrees, toTrees_poly, toTrees_merge⟩⟩

end TDA.Reeb.Complexity
