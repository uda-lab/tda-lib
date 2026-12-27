import TDA.Reeb.Complexity.Reach
import TDAFrontier.Reeb.Complexity.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! # Polynomial-time reachability on Boolean matrices

`warshall` closes a square Boolean matrix under the pivots `0, …, t - 1` of the core
reachability table. The size of every intermediate matrix is bounded by the input, so the whole
iteration has a polynomial-time machine certificate. -/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

/-- A Boolean matrix as a list of rows. -/
abbrev BoolSquare := List (List Bool)

/-- Boolean matrices as framed lists of framed rows. -/
def encSquare : BoolSquare ↪ List Bool := encList (encList encBool)

/-- One pivot update: entry `(i, j)` becomes true if it was true or if `(i, p)` and `(p, j)` were
true. The output has as many columns as the input has rows. -/
def warshallPivot (M : BoolSquare) (p : ℕ) : BoolSquare := reachStep M p

/-- The matrix after the pivots `0, …, min k M.length - 1`. -/
def warshallPrefix (M : BoolSquare) (k : ℕ) : BoolSquare :=
  (List.range (min k M.length)).foldl warshallPivot M

/-- The matrix after all pivots, or `[]` if some row length differs from the number of rows. -/
def warshall (M : BoolSquare) : BoolSquare :=
  if M.all fun row => decide (row.length = M.length) then warshallPrefix M M.length else []

private def IsSquare (t : ℕ) (M : BoolSquare) : Prop :=
  M.length = t ∧ ∀ row ∈ M, row.length = t

private theorem warshallPivot_square (M : BoolSquare) (p : ℕ) :
    IsSquare M.length (warshallPivot M p) := by
  constructor
  · simp [warshallPivot, reachStep]
  · intro row hrow
    simp only [warshallPivot, reachStep, List.mem_map] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    simp

private theorem encSquare_length {t : ℕ} {M : BoolSquare} (h : IsSquare t M) :
    (encSquare M).length = t * (6 * t + 1) := by
  rw [encSquare, length_encList_of_forall (k := 3 * t), h.1]
  · ring
  · intro row hrow
    rw [length_encList_encBool, h.2 row hrow]

/-- Every prefix of the iteration keeps a square matrix square, with encoded size at most
`t * (6 * t + 1)` for side `t`. -/
theorem warshallPrefix_size (t k : ℕ) (M : BoolSquare) (hM : M.length = t)
    (hrows : ∀ row ∈ M, row.length = t) :
    (warshallPrefix M k).length = t ∧ (∀ row ∈ warshallPrefix M k, row.length = t) ∧
      (encSquare (warshallPrefix M k)).length ≤ t * (6 * t + 1) := by
  have h : IsSquare t (warshallPrefix M k) := by
    unfold warshallPrefix
    generalize List.range (min k M.length) = pivots
    have hsquare : IsSquare t M := ⟨hM, hrows⟩
    clear hM hrows
    induction pivots generalizing M with
    | nil => exact hsquare
    | cons p pivots ih => exact ih _ (hsquare.1 ▸ warshallPivot_square M p)
  exact ⟨h.1, h.2, (encSquare_length h).le⟩

section Reachability

variable {n : ℕ}

/-- On the seed of a cell, the iteration computes the core reachability table for every number of
pivots. -/
theorem warshallPrefix_eq_reachTable (g : Grid n) (L : Layers n) (c : Cell n) (k : ℕ) :
    warshallPrefix (reachSeed g L c) k = reachTable g L c k := by
  have h : (reachSeed g L c).length = (tokens L).length := by simp [reachSeed]
  rw [warshallPrefix, h]
  rfl

/-- On the seed of a cell, the full iteration computes the final core reachability table. -/
theorem warshall_reachTable (g : Grid n) (L : Layers n) (c : Cell n) :
    warshall (reachSeed g L c) = reachTable g L c (tokens L).length := by
  have hsquare : (reachSeed g L c).all
      (fun row => decide (row.length = (reachSeed g L c).length)) = true := by
    simp [reachSeed]
  have h : (reachSeed g L c).length = (tokens L).length := by simp [reachSeed]
  rw [warshall, ite_eq_left hsquare, warshallPrefix_eq_reachTable, h]

end Reachability

private theorem rowCount_poly : ComputableInPolyTime List.length encSquare encUnary :=
  ComputableInPolyTime.length_list (encList encBool)

private theorem reachEntry_poly {γ : Type} {enc : γ ↪ List Bool} {M : γ → BoolSquare}
    {i j : γ → ℕ} (hM : ComputableInPolyTime M enc encSquare)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => reachEntry (M x) (i x) (j x)) enc encBool :=
  ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (encA := encList encBool) hM hi []) hj false

/-- One pivot update is polynomial-time, uniformly in the matrix and the unary pivot. -/
theorem warshallPivot_poly :
    ComputableInPolyTime (fun p : BoolSquare × ℕ => warshallPivot p.1 p.2)
      (encProd encSquare encUnary) encSquare := by
  have hrange := ComputableInPolyTime.range.comp
    (rowCount_poly.comp (ComputableInPolyTime.fst encSquare encUnary))
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encBool)
    (f := fun (q : BoolSquare × ℕ) i => (List.range q.1.length).map fun j =>
      reachEntry q.1 i j || (reachEntry q.1 i q.2 && reachEntry q.1 q.2 j)) hrange ?_
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBool)
    (f := fun (q : (BoolSquare × ℕ) × ℕ) j =>
      reachEntry q.1.1 q.2 j || (reachEntry q.1.1 q.2 q.1.2 && reachEntry q.1.1 q.1.2 j))
    (hrange.comp (ComputableInPolyTime.fst _ encUnary)) ?_
  have houter := ComputableInPolyTime.fst (encProd (encProd encSquare encUnary) encUnary) encUnary
  have hinput := (ComputableInPolyTime.fst (encProd encSquare encUnary) encUnary).comp houter
  have hM := (ComputableInPolyTime.fst encSquare encUnary).comp hinput
  have hp := (ComputableInPolyTime.snd encSquare encUnary).comp hinput
  have hi := (ComputableInPolyTime.snd (encProd encSquare encUnary) encUnary).comp houter
  have hj := ComputableInPolyTime.snd (encProd (encProd encSquare encUnary) encUnary) encUnary
  exact ComputableInPolyTime.bool_or' (reachEntry_poly hM hi hj)
    (ComputableInPolyTime.bool_and' (reachEntry_poly hM hi hp) (reachEntry_poly hM hp hj))

/-- The iteration is polynomial-time, uniformly in the matrix and the unary number of pivots. -/
theorem warshallPrefix_poly :
    ComputableInPolyTime (fun p : BoolSquare × ℕ => warshallPrefix p.1 p.2)
      (encProd encSquare encUnary) encSquare := by
  have hM := ComputableInPolyTime.fst encSquare encUnary
  have hcount := rowCount_poly.comp hM
  have hrows : PolyBounded (fun p : BoolSquare × ℕ => (encProd encSquare encUnary p).length)
      fun p => p.1.length := by
    simpa using hcount.polyBounded_length
  refine (ComputableInPolyTime.foldl_spec (encL := encList encUnary) (step := warshallPivot)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_min' (ComputableInPolyTime.snd encSquare encUnary) hcount))
    hM warshallPivot_poly
    (fun p _ state => state = p.1 ∨ IsSquare p.1.length state)
    (fun _ => Or.inl rfl) ?_
    (size := fun p => (encSquare p.1).length + p.1.length * (6 * p.1.length + 1))
    (hM.polyBounded_length.add (hrows.mul (((PolyBounded.const 6).mul hrows).add
      (PolyBounded.const 1)))) ?_).1
  · rintro p _ state pivot _ (rfl | h)
    · exact Or.inr (warshallPivot_square _ pivot)
    · exact Or.inr (h.1 ▸ warshallPivot_square state pivot)
  · rintro p _ state _ (rfl | h)
    · exact Nat.le_add_right _ _
    · exact (encSquare_length h).le.trans (Nat.le_add_left _ _)

/-- Closing a matrix under all pivots is polynomial-time on every input, square or not. -/
theorem warshall_poly : ComputableInPolyTime warshall encSquare encSquare := by
  have hsquare : ComputableInPolyTime
      (fun M : BoolSquare => M.all fun row => decide (row.length = M.length))
      encSquare encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encList encBool)
      (test := fun (M : BoolSquare) row => decide (row.length = M.length))
      ComputableInPolyTime.id' ?_
    exact ((ComputableInPolyTime.length_list encBool).comp
      (ComputableInPolyTime.snd encSquare (encList encBool))).decide_eq'
        (rowCount_poly.comp (ComputableInPolyTime.fst encSquare (encList encBool)))
  exact ComputableInPolyTime.ite hsquare
    (warshallPrefix_poly.comp (ComputableInPolyTime.id'.prod rowCount_poly))
    (ComputableInPolyTime.const [])

end TDA.Reeb.Complexity
