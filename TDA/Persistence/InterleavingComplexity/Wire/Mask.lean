import TDA.Persistence.InterleavingComplexity.Corner
import TDA.Persistence.InterleavingComplexity.Wire.Format
import Mathlib.Data.List.NodupEquivFin

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- Every clause has exactly three occurrences with distinct variable names. -/
def SyntaxOK (φ : CNFCode) : Prop :=
  ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup

/-- A syntactically valid formula is satisfiable by a Boolean assignment on natural names. -/
def GoodSat (φ : CNFCode) : Prop :=
  SyntaxOK φ ∧ ∃ σ : ℕ → Bool, ∀ c ∈ φ, ∃ l ∈ c, σ l.1 = l.2

private def syntaxCheck (φ : CNFCode) : Bool :=
  φ.all (fun c => decide (c.length = 3) && decide ((c.map Prod.fst).Nodup))

private theorem syntaxCheck_eq_true_iff (φ : CNFCode) :
    syntaxCheck φ = true ↔ SyntaxOK φ := by
  simp [syntaxCheck, SyntaxOK, List.all_eq_true]

instance (φ : CNFCode) : Decidable (SyntaxOK φ) :=
  decidable_of_iff (syntaxCheck φ = true) (syntaxCheck_eq_true_iff φ)

/-- Distinct variable names in order of first occurrence. -/
def denseNames (φ : CNFCode) : List ℕ :=
  (φ.flatMap (fun c => c.map Prod.fst)).eraseDups

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ xs : List α, xs.eraseDups.Nodup
  | [] => by simp
  | x :: xs => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨?_, eraseDups_nodup (xs.filter fun y => !(y == x))⟩
    · intro hx
      have hx' : x ∈ xs.filter fun y => !(y == x) := List.mem_eraseDups.mp hx
      have hnot : !(x == x) = true := (List.mem_filter.mp hx').2
      simp at hnot
termination_by xs => xs.length
decreasing_by
  exact lt_of_le_of_lt (List.length_filter_le _ _) (Nat.lt_succ_self _)

private theorem denseNames_nodup (φ : CNFCode) : (denseNames φ).Nodup := by
  exact eraseDups_nodup (φ.flatMap (fun c => c.map Prod.fst))

private def denseIndex (φ : CNFCode) (x : ℕ) (hx : x ∈ denseNames φ) :
    Fin (denseNames φ).length :=
  (List.Nodup.getEquiv (denseNames φ) (denseNames_nodup φ)).symm ⟨x, hx⟩

private theorem denseIndex_get (φ : CNFCode) (x : ℕ) (hx : x ∈ denseNames φ) :
    (denseNames φ).get (denseIndex φ x hx) = x := by
  simp [denseIndex, List.Nodup.getEquiv]

private theorem literalName_mem_denseNames (φ : CNFCode) {c : Fin φ.length}
    {l : ℕ × Bool} (hl : l ∈ φ.get c) : l.1 ∈ denseNames φ := by
  have hflat : l.1 ∈ φ.flatMap (fun row => row.map Prod.fst) := by
    apply List.mem_flatMap.mpr
    refine ⟨φ.get c, List.get_mem φ c, ?_⟩
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  simpa [denseNames] using hflat

/-- Replace each natural variable name by its first-occurrence dense index. -/
def denseFormula (φ : CNFCode) (h : SyntaxOK φ) :
    Formula (denseNames φ).length φ.length := fun c j =>
  let clause := φ.get c
  let hc : clause.length = 3 := (h clause (List.get_mem φ c)).1
  let literal := clause.get (Fin.cast hc.symm j)
  (denseIndex φ literal.1
    (literalName_mem_denseNames φ (List.get_mem clause (Fin.cast hc.symm j))), literal.2)

/-- The first component of `denseFormula` is the index of its source name in `denseNames`. -/
theorem denseFormula_index_eq_idxOf (φ : CNFCode) (h : SyntaxOK φ)
    (c : Fin φ.length) (j : Fin 3) :
    (denseFormula φ h c j).1.val =
      (denseNames φ).idxOf
        ((φ.get c).get (Fin.cast ((h (φ.get c) (List.get_mem φ c)).1).symm j)).1 := by
  rfl

private theorem denseFormula_sat_iff (φ : CNFCode) (h : SyntaxOK φ) :
    Sat (denseFormula φ h) ↔
      ∃ σ : ℕ → Bool, ∀ c ∈ φ, ∃ l ∈ c, σ l.1 = l.2 := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun x => if hx : x ∈ denseNames φ then σ (denseIndex φ x hx) else false, ?_⟩
    rw [List.forall_mem_iff_get]
    intro c
    obtain ⟨j, hj⟩ := hσ c
    let clause := φ.get c
    have hclause : clause.length = 3 := (h clause (List.get_mem φ c)).1
    let literal := clause.get (Fin.cast hclause.symm j)
    have hliteral : literal ∈ clause := List.get_mem clause (Fin.cast hclause.symm j)
    have hname : literal.1 ∈ denseNames φ := literalName_mem_denseNames φ hliteral
    have hj' : σ (denseIndex φ literal.1 hname) = literal.2 := by
      exact hj
    refine ⟨literal, hliteral, ?_⟩
    simpa [hname] using hj'
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ ((denseNames φ).get i), ?_⟩
    intro c
    let clause := φ.get c
    have hclause : clause.length = 3 := (h clause (List.get_mem φ c)).1
    obtain ⟨literal, hliteral, htruth⟩ := hσ clause (List.get_mem φ c)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hliteral
    let j : Fin 3 := Fin.cast hclause i
    have hname : literal.1 ∈ denseNames φ := literalName_mem_denseNames φ hliteral
    have hfirst : (clause.get i).1 = literal.1 := congrArg Prod.fst hi
    have hsecond : (clause.get i).2 = literal.2 := congrArg Prod.snd hi
    have hcast : Fin.cast hclause.symm j = i := by simp [j]
    refine ⟨j, ?_⟩
    have hdense : (denseFormula φ h c j).1 = denseIndex φ literal.1 hname := by
      apply Fin.ext
      change List.idxOf (clause.get (Fin.cast hclause.symm j)).1 (denseNames φ) =
        List.idxOf literal.1 (denseNames φ)
      rw [hcast, hfirst]
    have hbool : (denseFormula φ h c j).2 = literal.2 := by
      change (clause.get (Fin.cast hclause.symm j)).2 = literal.2
      rw [hcast, hsecond]
    change σ ((denseNames φ).get ((denseFormula φ h c j).1)) =
      (denseFormula φ h c j).2
    rw [hdense, denseIndex_get, hbool]
    exact htruth

/-- Convert valid three-literal syntax to its two-sided inverse-mask instance. -/
def maskOf (φ : CNFCode) : Option (Σ n : ℕ, Mask n) :=
  if h : SyntaxOK φ then
    some
      ⟨dim ((denseNames φ).length + 2) (2 * (denseNames φ).length + 1)
          (1 + 3 * (denseNames φ).length + φ.length),
        corner (tests (denseFormula φ h))⟩
  else
    none

/-- The mask encoder rejects exactly the formulas outside the source syntax. -/
theorem maskOf_none_iff (φ : CNFCode) : maskOf φ = none ↔ ¬ SyntaxOK φ := by
  by_cases h : SyntaxOK φ
  · simp [maskOf, h]
  · simp [maskOf, h]

/-- On valid syntax the encoder returns the concrete `corner (tests denseFormula)` mask. -/
theorem maskOf_of_syntax (φ : CNFCode) (h : SyntaxOK φ) :
    maskOf φ =
      some ⟨dim ((denseNames φ).length + 2) (2 * (denseNames φ).length + 1)
          (1 + 3 * (denseNames φ).length + φ.length),
        corner (tests (denseFormula φ h))⟩ := by
  simp [maskOf, h]

/-- Every successful CNF mask has positive dimension. -/
theorem maskOf_success_pos {φ : CNFCode} {n : ℕ} {M : Mask n}
    (h : maskOf φ = some ⟨n, M⟩) : 0 < n := by
  have hsyntax : SyntaxOK φ := by
    by_contra hnot
    rw [(maskOf_none_iff φ).2 hnot] at h
    cases h
  rw [maskOf_of_syntax φ hsyntax] at h
  cases Option.some.inj h
  unfold dim
  omega

/-- Inverse feasibility of a successful mask is exactly satisfiability of the source CNF. -/
theorem maskOf_success_inverse_iff {φ : CNFCode} {n : ℕ} {M : Mask n}
    (h : maskOf φ = some ⟨n, M⟩) : InverseOK M ↔ GoodSat φ := by
  have hsyntax : SyntaxOK φ := by
    by_contra hnot
    rw [(maskOf_none_iff φ).2 hnot] at h
    cases h
  rw [maskOf_of_syntax φ hsyntax] at h
  cases Option.some.inj h
  simp only [GoodSat, hsyntax, true_and]
  exact (corner_iff _).trans ((tests_iff _).trans (denseFormula_sat_iff φ hsyntax))

end TDA.Persistence.InterleavingComplexity
