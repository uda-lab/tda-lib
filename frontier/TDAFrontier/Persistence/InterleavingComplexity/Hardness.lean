import TDA.Persistence.InterleavingComplexity.Wire.Format
import TDA.Persistence.InterleavingComplexity.Wire.Mask
import TDA.Persistence.InterleavingComplexity.Wire.Emitter
import TDA.Persistence.InterleavingComplexity.Wire.Size
import TDA.Persistence.InterleavingComplexity.Gap
import TDAFrontier.Persistence.InterleavingComplexity.Encoding
import TDAFrontier.Persistence.InterleavingComplexity.Membership
import CslibFrontier.Foundations.Data.List.SelectDistinct
import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput
open Cslib.Logic.PL
open Cslib.Complexity
open Turing.MultiTapeTM
open scoped ENNReal

/-- The dimension-tagged carrier for the two forbidden-entry matrices. -/
abbrev MaskInput := Σ n : ℕ, Mask n

private def maskRows {n : ℕ} (f : Fin n → Fin n → Bool) : List (List Bool) :=
  List.ofFn fun i => List.ofFn fun j => f i j

private theorem maskRows_injective {n : ℕ} {f g : Fin n → Fin n → Bool}
    (h : maskRows f = maskRows g) : f = g := by
  funext i j
  have houter := List.ofFn_injective h
  have hinner := congrFun houter i
  exact congrFun (List.ofFn_injective hinner) j

/-- Encode the dimension and both row-major Boolean matrices of a mask. -/
def encMask : MaskInput ↪ List Bool where
  toFun x :=
    encProd encNat
      (encProd (encList (encList encBool)) (encList (encList encBool)))
      (x.1, (maskRows x.2.banF, maskRows x.2.banG))
  inj' := by
    intro x y h
    rcases x with ⟨n, M⟩
    rcases y with ⟨m, N⟩
    change encProd encNat
        (encProd (encList (encList encBool)) (encList (encList encBool)))
        (n, (maskRows M.banF, maskRows M.banG)) =
      encProd encNat
        (encProd (encList (encList encBool)) (encList (encList encBool)))
        (m, (maskRows N.banF, maskRows N.banG)) at h
    have hpair := (encProd encNat
      (encProd (encList (encList encBool)) (encList (encList encBool)))).injective h
    have hn : n = m := congrArg Prod.fst hpair
    have hrows : (maskRows M.banF, maskRows M.banG) =
        (maskRows N.banF, maskRows N.banG) := congrArg Prod.snd hpair
    subst m
    have hbanF : maskRows M.banF = maskRows N.banF := congrArg Prod.fst hrows
    have hbanG : maskRows M.banG = maskRows N.banG := congrArg Prod.snd hrows
    have hF := maskRows_injective hbanF
    have hG := maskRows_injective hbanG
    have hMN : M = N := by
      cases M
      cases N
      simp_all
    subst N
    rfl

/-- The generator and relation grade lists of each emitted presentation. -/
abbrev PresGradeLists := List PointCode × List PointCode

/-- The grade lists for the left and right emitted presentations. -/
abbrev PairGradeLists := PresGradeLists × PresGradeLists

/-- The coefficient rows for the left and right emitted presentations. -/
abbrev PairRows := List (List Bool) × List (List Bool)

/-- Encode generator and relation grades in one presentation. -/
def encPresGradeLists : PresGradeLists ↪ List Bool :=
  encProd (encList encPointCode) (encList encPointCode)

/-- Encode the grade lists of both presentations. -/
def encPairGradeLists : PairGradeLists ↪ List Bool :=
  encProd encPresGradeLists encPresGradeLists

/-- Encode the coefficient rows of both presentations. -/
def encPairRows : PairRows ↪ List Bool :=
  encProd (encList (encList encBool)) (encList (encList encBool))

/-- I11 and Frontier list the same occurring variable names in first-occurrence order. -/
theorem denseNames_eq_distinctVars (φ : CNFCode) :
    denseNames φ = Cslib.Logic.PL.CNF.distinctVars φ := by
  rw [Cslib.Logic.PL.CNF.distinctVars, Cslib.Logic.PL.CNF.vars]
  rw [Cslib.Complexity.selectDistinct_replicate_eq_eraseDups]
  simp [denseNames, List.flatMap_def]

/-- I11's literal indices agree entrywise with Frontier's dense relabeling. -/
theorem denseFormula_matches_denseRelabel (φ : CNF ℕ)
    (h : SyntaxOK φ) (c : Fin φ.length) (j : Fin 3) :
    ((denseFormula φ h c j).1.val, (denseFormula φ h c j).2) =
      ((Cslib.Logic.PL.CNF.denseRelabel φ).getD c.val []).getD j.val (0, false) := by
  classical
  let l := (φ.get c).get (Fin.cast ((h (φ.get c) (List.get_mem φ c)).1).symm j)
  have hidx := denseFormula_index_eq_idxOf φ h c j
  have hnames := denseNames_eq_distinctVars φ
  let c' : Fin (Cslib.Logic.PL.CNF.denseRelabel φ).length :=
    ⟨c.val, by simp [Cslib.Logic.PL.CNF.denseRelabel,
      Cslib.Logic.PL.CNF.relabel]⟩
  have hclause : (φ.get c).length = 3 := (h (φ.get c) (List.get_mem φ c)).1
  have hlen : ((Cslib.Logic.PL.CNF.denseRelabel φ).get c').length =
      (φ.get c).length := by
    simp [Cslib.Logic.PL.CNF.denseRelabel, Cslib.Logic.PL.CNF.relabel, c']
  let j' : Fin ((Cslib.Logic.PL.CNF.denseRelabel φ).get c').length :=
    ⟨j.val, by
      rw [hlen, hclause]
      exact j.isLt⟩
  have hright :
      ((Cslib.Logic.PL.CNF.denseRelabel φ).getD c.val []).getD j.val (0, false) =
        ((Cslib.Logic.PL.CNF.distinctVars φ).idxOf l.1, l.2) := by
    rw [List.getD_eq_get (i := c')]
    rw [List.getD_eq_get (i := j')]
    simp [l, c', j', Cslib.Logic.PL.CNF.denseRelabel, Cslib.Logic.PL.CNF.relabel,
      Cslib.Logic.PL.Clause.relabel]
    rfl
  rw [hright]
  apply Prod.ext
  · simpa [hnames, l] using hidx
  · rfl

/-- I11's valid-CNF emitter is the concrete mask emitter on the same dense formula. -/
theorem emit_eq_emitMask_of_syntax (φ : CNFCode) (h : SyntaxOK φ) :
    emit φ = emitMask (corner (tests (denseFormula φ h))) := by
  rw [emit, maskOf_of_syntax φ h]

end TDA.Persistence.InterleavingComplexity
