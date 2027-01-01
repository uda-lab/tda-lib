import ComparatorChallenge.ReferencePersistenceF2GridRep

set_option autoImplicit false

namespace TDA.Persistence

open scoped TDA.Persistence NNReal

namespace RatGrid

def pointList : {n : ℕ} → RatGrid n → List (Fin n → ℚ)
  | 0, _ => [Fin.elim0]
  | _ + 1, V => (V 0).flatMap fun a => (pointList fun i => V i.succ).map fun f => Fin.cons a f

variable {n : ℕ}

def erosionBreakpoints (V W : RatGrid n) (e : ℚ) : RatGrid n := fun i =>
  (V i ++ W i ++ (V i).map (· + e) ++ (V i).map (· - e) ++ (W i).map (· + e) ++
    (W i).map (· - e)).dedup

def radius (e : ℚ) (he : 0 ≤ e) : ℝ≥0 := ⟨(e : ℝ), Rat.cast_nonneg.mpr he⟩

def lower (e : ℚ) (x : Fin n → ℚ) : Fin n → ℚ := fun i => x i - e

def upper (e : ℚ) (x : Fin n → ℚ) : Fin n → ℚ := fun i => x i + e

end RatGrid

namespace F2GridRep

open RatGrid

variable {n : ℕ}

structure ErosionFailure (n : ℕ) where
  firstWide : Bool
  source : Fin n → ℚ
  target : Fin n → ℚ
  wideRank : ℕ
  narrowRank : ℕ
  deriving DecidableEq, Repr

def erosionFailureAt (R S : F2GridRep n) (e : ℚ) (p q : Fin n → ℚ) :
    Option (ErosionFailure n) :=
  if S.rankAt p q < R.rankAt (lower e p) (upper e q) then
    some ⟨true, p, q, R.rankAt (lower e p) (upper e q), S.rankAt p q⟩
  else if R.rankAt p q < S.rankAt (lower e p) (upper e q) then
    some ⟨false, p, q, S.rankAt (lower e p) (upper e q), R.rankAt p q⟩
  else none

def erosionFailure? (R S : F2GridRep n) (e : ℚ) : Option (ErosionFailure n) :=
  let T := (erosionBreakpoints R.values S.values e).pointList
  T.findSome? fun p => T.findSome? fun q => if p ≤ q then erosionFailureAt R S e p q else none

inductive ErosionResult (n : ℕ) where
  | invalid
  | pass
  | fail (w : ErosionFailure n)
  deriving DecidableEq, Repr

def runErosion (R S : F2GridRep n) (e : ℚ) : ErosionResult n :=
  if R.Valid ∧ S.Valid ∧ 0 ≤ e then
    match erosionFailure? R S e with
    | none => .pass
    | some w => .fail w
  else .invalid

end F2GridRep

end TDA.Persistence
