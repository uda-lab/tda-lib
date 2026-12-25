import TDA.Reeb.Complexity.Verifier

namespace TDA.Reeb.Complexity

private def radiusZero : Radius := ⟨0, le_rfl⟩

private def oneGrid : Grid 0 where
  q := fun _ => 0
  increasing := by intro i j hij; omega

private def emptyLayers : Layers 0 where
  verts := fun _ => 0
  arcs := fun e => Fin.elim0 e
  left := fun e => Fin.elim0 e
  right := fun e => Fin.elim0 e

private def singletonLayers : Layers 0 where
  verts := fun _ => 1
  arcs := fun e => Fin.elim0 e
  left := fun e => Fin.elim0 e
  right := fun e => Fin.elim0 e

private def twoIsolates : Layers 0 where
  verts := fun _ => 2
  arcs := fun e => Fin.elim0 e
  left := fun e => Fin.elim0 e
  right := fun e => Fin.elim0 e

private def oneHotIdentity : List Bool :=
  [false, false, true, false, false, false, true, false]

private theorem aroundOneGridZero : (around oneGrid radiusZero).1 = 0 := by
  decide +kernel

private theorem oneGridCellsLength : (cells (around oneGrid radiusZero).1).length = 4 := by
  rw [aroundOneGridZero]
  decide +kernel

private theorem oneGridSingletonBits :
    proofBits oneGrid singletonLayers singletonLayers radiusZero = 8 := by
  unfold proofBits
  rw [oneGridCellsLength]
  have h : (tokens singletonLayers).length = 1 := by decide +kernel
  rw [h]

private theorem oneGridTwoBits :
    proofBits oneGrid twoIsolates twoIsolates radiusZero = 32 := by
  unfold proofBits
  rw [oneGridCellsLength]
  have h : (tokens twoIsolates).length = 2 := by decide +kernel
  rw [h]

private theorem oneGridMixedBits :
    proofBits oneGrid singletonLayers twoIsolates radiusZero = 16 := by
  unfold proofBits
  rw [oneGridCellsLength]
  have h₁ : (tokens singletonLayers).length = 1 := by decide +kernel
  have h₂ : (tokens twoIsolates).length = 2 := by decide +kernel
  rw [h₁, h₂]

private theorem checkReeb_false_of_length_ne (g : Grid 0) (L N : Layers 0) (r : Radius)
    (z : List Bool) (h : z.length ≠ proofBits g L N r) : checkReeb g L N r z = false := by
  cases hz : checkReeb g L N r z with
  | false => rfl
  | true => exact False.elim (h (checkReeb_length g L N r z hz))

private def twoIdentityBlock : List Bool :=
  List.replicate 8 false ++ [true, false, false, true] ++ List.replicate 4 false

private def oneToTwoBlock : List Bool :=
  [false, false, true, false, false, false, false, false]

private def twoToOneBlock : List Bool :=
  [false, false, false, false, true, true, false, false]

example : proofBits oneGrid emptyLayers emptyLayers radiusZero = 0 := by
  decide +kernel

example : checkReeb oneGrid emptyLayers emptyLayers radiusZero [] = true := by
  decide +kernel

example : checkReeb oneGrid emptyLayers singletonLayers radiusZero [] = false := by
  decide +kernel

example : checkReeb oneGrid singletonLayers emptyLayers radiusZero [] = false := by
  decide +kernel

example : checkReeb oneGrid singletonLayers singletonLayers radiusZero oneHotIdentity = true := by
  have hlen : oneHotIdentity.length = proofBits oneGrid singletonLayers singletonLayers radiusZero := by
    rw [oneGridSingletonBits]
    rfl
  simp [checkReeb, hlen]
  all_goals decide +kernel

example : checkReeb oneGrid singletonLayers singletonLayers radiusZero
    (oneHotIdentity.dropLast) = false := by
  have hlen : (oneHotIdentity.dropLast).length ≠
      proofBits oneGrid singletonLayers singletonLayers radiusZero := by
    rw [oneGridSingletonBits]
    decide
  exact checkReeb_false_of_length_ne oneGrid singletonLayers singletonLayers radiusZero _ hlen

example : checkReeb oneGrid singletonLayers singletonLayers radiusZero
    (oneHotIdentity ++ [false]) = false := by
  have hlen : (oneHotIdentity ++ [false]).length ≠
      proofBits oneGrid singletonLayers singletonLayers radiusZero := by
    rw [oneGridSingletonBits]
    decide
  exact checkReeb_false_of_length_ne oneGrid singletonLayers singletonLayers radiusZero _ hlen

example : checkReeb oneGrid singletonLayers singletonLayers radiusZero
    ([true, false, true, false] ++ oneHotIdentity.drop 4) = false := by
  decide +kernel

example : checkReeb oneGrid twoIsolates twoIsolates radiusZero
    (twoIdentityBlock ++ twoIdentityBlock) = true := by
  have hlen : (twoIdentityBlock ++ twoIdentityBlock).length =
      proofBits oneGrid twoIsolates twoIsolates radiusZero := by
    rw [oneGridTwoBits]
    decide
  simp [checkReeb, hlen]
  all_goals decide +kernel

example : checkReeb oneGrid twoIsolates twoIsolates radiusZero
    (List.replicate 8 false ++ [true, true, false, true] ++ List.replicate 4 false ++
      twoIdentityBlock) = false := by
  decide +kernel

example : proofBits oneGrid singletonLayers twoIsolates radiusZero = 16 := by
  exact oneGridMixedBits

example : checkReeb oneGrid singletonLayers twoIsolates radiusZero
    (oneToTwoBlock ++ twoToOneBlock) = false := by
  have hlen : (oneToTwoBlock ++ twoToOneBlock).length =
      proofBits oneGrid singletonLayers twoIsolates radiusZero := by
    rw [oneGridMixedBits]
    decide
  simp [checkReeb, hlen]
  all_goals decide +kernel

private def twoLevelGrid : Grid 1 where
  q := fun i => if i.val = 0 then 0 else 2
  increasing := by
    intro i j hij
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj] at hij ⊢ <;> omega

private theorem aroundTwoLevelZero : (around twoLevelGrid radiusZero).1 = 1 := by
  decide +kernel

private def twoLowerIsolates : Layers 1 where
  verts := fun i => if i.val = 0 then 2 else 0
  arcs := fun _ => 0
  left := fun _ a => Fin.elim0 a
  right := fun _ a => Fin.elim0 a

private def swapCell : Cell (around twoLevelGrid radiusZero).1 := by
  rw [aroundTwoLevelZero]
  exact some ⟨(0, 2), by decide⟩

private def encodeBlock {n : ℕ} (g : Grid n) (L N : Layers n) (r : Radius)
    (pick : Cell (around g r).1 → ℕ → ℕ) : List Bool :=
  let t := (around g r).2
  (cells (around g r).1).flatMap fun c =>
    (tokens L).zipIdx.flatMap fun (x, xi) =>
      if activeBit g L (roundCell g t radiusZero c) x then
        (List.range (tokens N).length).map fun yi => decide (yi = pick c xi)
      else List.replicate (tokens N).length false

private def encodedPair {n : ℕ} (g : Grid n) (L N : Layers n) (r : Radius)
    (forward backward : Cell (around g r).1 → ℕ → ℕ) : List Bool :=
  encodeBlock g L N r forward ++ encodeBlock g N L r backward

private def swapAtSelectedCell : List Bool :=
  encodedPair twoLevelGrid twoLowerIsolates twoLowerIsolates radiusZero
    (fun c i => if c = swapCell then 1 - i else i)
    (fun c i => if c = swapCell then 1 - i else i)

example : checkReeb twoLevelGrid twoLowerIsolates twoLowerIsolates radiusZero
    swapAtSelectedCell = false := by
  decide +kernel

private def halfRadius : Radius := ⟨1 / 2, by norm_num⟩

private def mergeGrid : Grid 1 where
  q := fun i => if i.val = 0 then 0 else 1 / 2
  increasing := by
    intro i j hij
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj] at hij ⊢ <;> norm_num at hij ⊢ <;> omega

private def mergeSource : Layers 1 where
  verts := fun i => if i.val = 0 then 2 else 1
  arcs := fun _ => 2
  left := fun _ a => if a.val = 0 then 0 else 1
  right := fun _ _ => 0

private def mergeTarget : Layers 1 where
  verts := fun _ => 1
  arcs := fun _ => 1
  left := fun _ _ => 0
  right := fun _ _ => 0

private def mergeForwardPick (_c : Cell (around mergeGrid halfRadius).1) (i : ℕ) : ℕ :=
  if i < 2 then 0 else if i = 2 then 1 else 2

private def mergeBackwardPick (_c : Cell (around mergeGrid halfRadius).1) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then 2 else 3

private def mergeCertificate : List Bool :=
  encodedPair mergeGrid mergeSource mergeTarget halfRadius mergeForwardPick mergeBackwardPick

example : proofBits mergeGrid mergeSource mergeTarget halfRadius = 480 := by
  decide +kernel

example : mergeCertificate.length = 480 := by
  decide +kernel

example : checkReeb mergeGrid mergeSource mergeTarget halfRadius mergeCertificate = true := by
  decide +kernel

example : ReebAt oneGrid singletonLayers singletonLayers (eps radiusZero) :=
  (checkReeb_iff oneGrid singletonLayers singletonLayers radiusZero).1
    ⟨oneHotIdentity, by decide +kernel⟩

-- The lower vertex on branch 1 returns to branch 0, which is connected to it after the double shift.
example : ReebAt mergeGrid mergeSource mergeTarget (eps halfRadius) :=
  (checkReeb_iff mergeGrid mergeSource mergeTarget halfRadius).1
    ⟨mergeCertificate, by decide +kernel⟩

private theorem noReebAt_of_rejected_empty (L N : Layers 0)
    (hlen : proofBits oneGrid L N radiusZero = 0)
    (hcheck : checkReeb oneGrid L N radiusZero [] = false) :
    ¬ ReebAt oneGrid L N (eps radiusZero) := by
  intro h
  obtain ⟨z, hz⟩ := (checkReeb_iff oneGrid L N radiusZero).2 h
  have hzlen := (checkReeb_length oneGrid L N radiusZero z hz).trans hlen
  rw [List.length_eq_zero_iff.1 hzlen, hcheck] at hz
  exact Bool.false_ne_true hz

example : ¬ ReebAt oneGrid emptyLayers singletonLayers (eps radiusZero) :=
  noReebAt_of_rejected_empty emptyLayers singletonLayers (by decide +kernel) (by decide +kernel)

example : ¬ ReebAt oneGrid singletonLayers emptyLayers (eps radiusZero) :=
  noReebAt_of_rejected_empty singletonLayers emptyLayers (by decide +kernel) (by decide +kernel)

end TDA.Reeb.Complexity
