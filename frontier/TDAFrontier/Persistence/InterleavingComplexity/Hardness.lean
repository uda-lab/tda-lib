import TDA.Persistence.InterleavingComplexity.Wire.Format
import TDA.Persistence.InterleavingComplexity.Wire.Mask
import TDA.Persistence.InterleavingComplexity.Wire.Emitter
import TDA.Persistence.InterleavingComplexity.Wire.Size
import TDA.Persistence.InterleavingComplexity.Gap
import TDAFrontier.Persistence.InterleavingComplexity.Encoding
import TDAFrontier.Persistence.InterleavingComplexity.Membership
import CslibFrontier.Foundations.Data.List.SelectDistinct
import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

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

/-! ### Certified CNF-to-mask construction -/

section MaskCertificate

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem natConst_poly (c : ℕ) :
    ComputableInPolyTime (fun _ : γ => c) encIn encUnary :=
  ComputableInPolyTime.const c

private theorem testsAllowANat_poly {N i k : γ → ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => testsAllowANat (N x) (i x) (k x)) encIn encBool := by
  have h2N := ComputableInPolyTime.unary_mul' (natConst_poly 2) hN
  have hfirst := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_lt' hk h2N)
    (ComputableInPolyTime.unary_decide_eq
      (ComputableInPolyTime.unary_div' hk (natConst_poly 2)) hi)
  have hlast := ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_decide_eq hi hN)
    (ComputableInPolyTime.const true) (ComputableInPolyTime.unary_decide_eq hk h2N)
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hi hN) hfirst hlast

private theorem testsMustNat_poly {N i j : γ → ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => testsMustNat (N x) (i x) (j x)) encIn encBool := by
  have hN1 := ComputableInPolyTime.unary_add' hN (natConst_poly 1)
  have hj1 := ComputableInPolyTime.unary_sub' hj (natConst_poly 1)
  have hq := ComputableInPolyTime.unary_div' hj1 (natConst_poly 3)
  have hr := ComputableInPolyTime.unary_mod' hj1 (natConst_poly 3)
  have hiN := ComputableInPolyTime.unary_decide_eq hi hN
  have hiN1 := ComputableInPolyTime.unary_decide_eq hi hN1
  have hiq := ComputableInPolyTime.unary_decide_eq hi hq
  have hslot := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq hr (natConst_poly 2))
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hiq hiN1) hiN) hiq
  have hvar := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_le' hj (ComputableInPolyTime.unary_mul' (natConst_poly 3) hN))
    hslot hiN
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq hj (natConst_poly 0))
    (ComputableInPolyTime.bool_or' hiN hiN1) hvar

/-- Unary encoding of a densely relabeled formula. -/
private abbrev encDense : CNF ℕ ↪ List Bool := encList (encList (encProd encUnary encBool))

private theorem literalCodeAt_poly {ψ : γ → CNF ℕ} {c : γ → ℕ} (p : ℕ)
    (hψ : ComputableInPolyTime ψ encIn encDense) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime
      (fun x => literalCode (((ψ x).getD (c x) []).getD p (0, false))) encIn encUnary := by
  have hclause := ComputableInPolyTime.listGetDWithInput hψ hc []
  have hlit := ComputableInPolyTime.listGetDWithInput hclause (natConst_poly p) (0, false)
  have hv := (ComputableInPolyTime.fst encUnary encBool).comp' hlit
  have hs := ComputableInPolyTime.bool_toUnary.comp'
    ((ComputableInPolyTime.snd encUnary encBool).comp' hlit)
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (natConst_poly 2) hv) hs

private theorem testsAllowBNat_poly {N k j : γ → ℕ} {ψ : γ → CNF ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hψ : ComputableInPolyTime ψ encIn encDense)
    (hk : ComputableInPolyTime k encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime
      (fun x => testsAllowBNat (N x) (fun c p => ((ψ x).getD c []).getD p (0, false))
        (k x) (j x)) encIn encBool := by
  have h2N := ComputableInPolyTime.unary_mul' (natConst_poly 2) hN
  have h3N := ComputableInPolyTime.unary_mul' (natConst_poly 3) hN
  have hguard := ComputableInPolyTime.unary_decide_eq hk h2N
  have hj1 := ComputableInPolyTime.unary_sub' hj (natConst_poly 1)
  have hq := ComputableInPolyTime.unary_div' hj1 (natConst_poly 3)
  have hr := ComputableInPolyTime.unary_mod' hj1 (natConst_poly 3)
  have h2q := ComputableInPolyTime.unary_mul' (natConst_poly 2) hq
  have hfree := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or' hguard (ComputableInPolyTime.unary_decide_eq hk h2q))
    (ComputableInPolyTime.unary_decide_eq hk
      (ComputableInPolyTime.unary_add' h2q (natConst_poly 1)))
  have hslot := ComputableInPolyTime.unary_decide_eq hk
    (ComputableInPolyTime.unary_add' h2q hr)
  have hc := ComputableInPolyTime.unary_sub' hj
    (ComputableInPolyTime.unary_add' (natConst_poly 1) h3N)
  have hclause := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_decide_eq hk (literalCodeAt_poly 0 hψ hc))
      (ComputableInPolyTime.unary_decide_eq hk (literalCodeAt_poly 1 hψ hc)))
    (ComputableInPolyTime.unary_decide_eq hk (literalCodeAt_poly 2 hψ hc))
  have hvar := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq hr (natConst_poly 2)) hfree hslot
  have hmid := ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_le' hj h3N)
    hvar hclause
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq hj (natConst_poly 0)) hguard hmid

private abbrev encUnaryPair : ℕ × ℕ ↪ List Bool := encProd encUnary encUnary

private theorem callback_poly {f : γ → ℕ → ℕ → Bool} {p q : γ → ℕ}
    (hf : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => f y.1 y.2.1 y.2.2)
      (encProd encIn encUnaryPair) encBool)
    (hp : ComputableInPolyTime p encIn encUnary) (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x => f x (p x) (q x)) encIn encBool :=
  hf.comp' (ComputableInPolyTime.prod ComputableInPolyTime.id' (ComputableInPolyTime.prod hp hq))

private theorem cornerSlackNat_poly {a p q : γ → ℕ} {must : γ → ℕ → ℕ → Bool}
    (ha : ComputableInPolyTime a encIn encUnary) (hp : ComputableInPolyTime p encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary)
    (hmust : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => must y.1 y.2.1 y.2.2)
      (encProd encIn encUnaryPair) encBool) :
    ComputableInPolyTime (fun x => cornerSlackNat (a x) (must x) (p x) (q x)) encIn encBool := by
  have hm := callback_poly hmust hp (ComputableInPolyTime.unary_sub' hq ha)
  have htested := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_lt' hp ha)
      (ComputableInPolyTime.unary_le' ha hq)) hm
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_ne hp hq)
    (ComputableInPolyTime.bool_not.comp' htested)

private theorem cornerBanFNat_poly {a d b i j : γ → ℕ} {allowA must : γ → ℕ → ℕ → Bool}
    (ha : ComputableInPolyTime a encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hallowA : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => allowA y.1 y.2.1 y.2.2)
      (encProd encIn encUnaryPair) encBool)
    (hmust : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => must y.1 y.2.1 y.2.2)
      (encProd encIn encUnaryPair) encBool) :
    ComputableInPolyTime
      (fun x => cornerBanFNat (a x) (d x) (b x) (allowA x) (must x) (i x) (j x))
      encIn encBool := by
  have ht := ComputableInPolyTime.unary_add' ha hb
  have h1d := ComputableInPolyTime.unary_add' (natConst_poly 1) hd
  have hdata := ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hi ha)
    (ComputableInPolyTime.bool_not.comp'
      (callback_poly hallowA hi (ComputableInPolyTime.unary_sub' hj (natConst_poly 1))))
    (ComputableInPolyTime.const true)
  have hv := ComputableInPolyTime.unary_sub' hj h1d
  have hp := ComputableInPolyTime.unary_div' hv ht
  have hq := ComputableInPolyTime.unary_mod' hv ht
  have hslack := ComputableInPolyTime.bool_not.comp'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_decide_eq hp hi)
      (cornerSlackNat_poly ha hp hq hmust))
  have hbound := ComputableInPolyTime.unary_lt' hj
    (ComputableInPolyTime.unary_add' h1d (ComputableInPolyTime.unary_mul' ht ht))
  have htail := ComputableInPolyTime.ite_decide hbound hslack (ComputableInPolyTime.const true)
  have hcore := ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_le' hj hd)
    hdata htail
  have hnonanchor := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq hj (natConst_poly 0))
    (ComputableInPolyTime.const false) hcore
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_le' ht hi)
    (ComputableInPolyTime.const false) hnonanchor

private theorem cornerBanGNat_poly {a d b i j : γ → ℕ} {allowB must : γ → ℕ → ℕ → Bool}
    (ha : ComputableInPolyTime a encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hallowB : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => allowB y.1 y.2.1 y.2.2)
      (encProd encIn encUnaryPair) encBool)
    (hmust : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => must y.1 y.2.1 y.2.2)
      (encProd encIn encUnaryPair) encBool) :
    ComputableInPolyTime
      (fun x => cornerBanGNat (a x) (d x) (b x) (allowB x) (must x) (i x) (j x))
      encIn encBool := by
  have ht := ComputableInPolyTime.unary_add' ha hb
  have h1d := ComputableInPolyTime.unary_add' (natConst_poly 1) hd
  have hdata := ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hj ha)
    (ComputableInPolyTime.const true)
    (ComputableInPolyTime.bool_not.comp'
      (callback_poly hallowB (ComputableInPolyTime.unary_sub' hi (natConst_poly 1))
        (ComputableInPolyTime.unary_sub' hj ha)))
  have hv := ComputableInPolyTime.unary_sub' hi h1d
  have hp := ComputableInPolyTime.unary_div' hv ht
  have hq := ComputableInPolyTime.unary_mod' hv ht
  have hslack := ComputableInPolyTime.bool_not.comp'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_decide_eq hq hj)
      (cornerSlackNat_poly ha hp hq hmust))
  have hbound := ComputableInPolyTime.unary_lt' hi
    (ComputableInPolyTime.unary_add' h1d (ComputableInPolyTime.unary_mul' ht ht))
  have htail := ComputableInPolyTime.ite_decide hbound hslack (ComputableInPolyTime.const true)
  have hcore := ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_le' hi hd)
    hdata htail
  have hnonanchor := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq hi (natConst_poly 0))
    (ComputableInPolyTime.const false) hcore
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_le' ht hj)
    (ComputableInPolyTime.const false) hnonanchor

end MaskCertificate

/-- The data the mask entries are computed from: the densely relabeled formula, the number of
distinct variables and the number of clauses. -/
private abbrev MaskCtx := CNF ℕ × (ℕ × ℕ)

private abbrev encMaskCtx : MaskCtx ↪ List Bool := encProd encDense encUnaryPair

private def maskCtx (φ : CNF ℕ) : MaskCtx :=
  (CNF.denseRelabel φ, (CNF.numVars φ, φ.length))

private def ctxDim (x : MaskCtx) : ℕ :=
  dim (x.2.1 + 2) (2 * x.2.1 + 1) (1 + 3 * x.2.1 + x.2.2)

private def banFEntry (x : MaskCtx) (i j : ℕ) : Bool :=
  cornerBanFNat (x.2.1 + 2) (2 * x.2.1 + 1) (1 + 3 * x.2.1 + x.2.2)
    (testsAllowANat x.2.1) (testsMustNat x.2.1) i j

private def banGEntry (x : MaskCtx) (i j : ℕ) : Bool :=
  cornerBanGNat (x.2.1 + 2) (2 * x.2.1 + 1) (1 + 3 * x.2.1 + x.2.2)
    (testsAllowBNat x.2.1 (fun c p => (x.1.getD c []).getD p (0, false)))
    (testsMustNat x.2.1) i j

private def ctxRows (e : MaskCtx → ℕ → ℕ → Bool) (x : MaskCtx) : List (List Bool) :=
  (List.range (ctxDim x)).map fun i => (List.range (ctxDim x)).map fun j => e x i j

private abbrev MaskCode := ℕ × (List (List Bool) × List (List Bool))

private abbrev encMaskCode : MaskCode ↪ List Bool :=
  encProd encNat (encProd (encList (encList encBool)) (encList (encList encBool)))

private def ctxCode (x : MaskCtx) : MaskCode :=
  (ctxDim x, (ctxRows banFEntry x, ctxRows banGEntry x))

private def maskCode (φ : CNF ℕ) : Option MaskCode :=
  if EUThreeSAT.syntaxCheck φ then some (ctxCode (maskCtx φ)) else none

private abbrev encMaskCell : (MaskCtx × ℕ) × ℕ ↪ List Bool :=
  encProd (encProd encMaskCtx encUnary) encUnary

private theorem maskCtx_poly : ComputableInPolyTime maskCtx encCNF encMaskCtx := by
  have hdense : ComputableInPolyTime (CNF.denseRelabel (V := ℕ)) encCNF encDense :=
    CNF.computableInPolyTime_denseRelabel_unary encNat
  have hlength : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    ComputableInPolyTime.length_list (encList (encProd encNat encBool))
  exact ComputableInPolyTime.prod hdense
    (ComputableInPolyTime.prod SAT.computableInPolyTime_numVars hlength)

private theorem ctxVars_poly :
    ComputableInPolyTime (fun x : MaskCtx => x.2.1) encMaskCtx encUnary :=
  (ComputableInPolyTime.fst encUnary encUnary).comp'
    (ComputableInPolyTime.snd encDense encUnaryPair)

private theorem ctxClauses_poly :
    ComputableInPolyTime (fun x : MaskCtx => x.2.2) encMaskCtx encUnary :=
  (ComputableInPolyTime.snd encUnary encUnary).comp'
    (ComputableInPolyTime.snd encDense encUnaryPair)

private theorem ctxFormula_poly :
    ComputableInPolyTime (fun x : MaskCtx => x.1) encMaskCtx encDense :=
  ComputableInPolyTime.fst encDense encUnaryPair

private theorem ctxDim_poly : ComputableInPolyTime ctxDim encMaskCtx encUnary := by
  have hN := ctxVars_poly
  have ha := ComputableInPolyTime.unary_add' hN (natConst_poly 2)
  have hd := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (natConst_poly 2) hN)
    (natConst_poly 1)
  have hb := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (natConst_poly 1)
      (ComputableInPolyTime.unary_mul' (natConst_poly 3) hN)) ctxClauses_poly
  have ht := ComputableInPolyTime.unary_add' ha hb
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' ht (natConst_poly 1)) hd)
    (ComputableInPolyTime.unary_mul' ht ht)

/-- Lift a certificate on the mask data to a callback context. -/
private theorem cellCtx_poly {β : Type} {encB : β ↪ List Bool} {f : MaskCtx → β}
    (hf : ComputableInPolyTime f encMaskCtx encB) :
    ComputableInPolyTime (fun y : ((MaskCtx × ℕ) × ℕ) × (ℕ × ℕ) => f y.1.1.1)
      (encProd encMaskCell encUnaryPair) encB :=
  hf.comp' ((ComputableInPolyTime.fst encMaskCtx encUnary).comp'
    ((ComputableInPolyTime.fst (encProd encMaskCtx encUnary) encUnary).comp'
      (ComputableInPolyTime.fst encMaskCell encUnaryPair)))

private theorem cellArgs_poly :
    ComputableInPolyTime (fun y : ((MaskCtx × ℕ) × ℕ) × (ℕ × ℕ) => y.2.1)
        (encProd encMaskCell encUnaryPair) encUnary ∧
      ComputableInPolyTime (fun y : ((MaskCtx × ℕ) × ℕ) × (ℕ × ℕ) => y.2.2)
        (encProd encMaskCell encUnaryPair) encUnary :=
  ⟨(ComputableInPolyTime.fst encUnary encUnary).comp'
      (ComputableInPolyTime.snd encMaskCell encUnaryPair),
    (ComputableInPolyTime.snd encUnary encUnary).comp'
      (ComputableInPolyTime.snd encMaskCell encUnaryPair)⟩

private theorem cellMust_poly :
    ComputableInPolyTime
      (fun y : ((MaskCtx × ℕ) × ℕ) × (ℕ × ℕ) => testsMustNat y.1.1.1.2.1 y.2.1 y.2.2)
      (encProd encMaskCell encUnaryPair) encBool :=
  testsMustNat_poly (cellCtx_poly ctxVars_poly) cellArgs_poly.1 cellArgs_poly.2

private theorem cellPart_poly :
    ComputableInPolyTime (fun y : (MaskCtx × ℕ) × ℕ => y.1.1) encMaskCell encMaskCtx ∧
      ComputableInPolyTime (fun y : (MaskCtx × ℕ) × ℕ => y.1.2) encMaskCell encUnary ∧
      ComputableInPolyTime (fun y : (MaskCtx × ℕ) × ℕ => y.2) encMaskCell encUnary :=
  ⟨(ComputableInPolyTime.fst encMaskCtx encUnary).comp'
      (ComputableInPolyTime.fst (encProd encMaskCtx encUnary) encUnary),
    (ComputableInPolyTime.snd encMaskCtx encUnary).comp'
      (ComputableInPolyTime.fst (encProd encMaskCtx encUnary) encUnary),
    ComputableInPolyTime.snd (encProd encMaskCtx encUnary) encUnary⟩

private theorem banFEntry_poly :
    ComputableInPolyTime (fun y : (MaskCtx × ℕ) × ℕ => banFEntry y.1.1 y.1.2 y.2)
      encMaskCell encBool := by
  obtain ⟨hx, hi, hj⟩ := cellPart_poly
  have hN := ctxVars_poly.comp' hx
  have hm := ctxClauses_poly.comp' hx
  have ha := ComputableInPolyTime.unary_add' hN (natConst_poly 2)
  have hd := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (natConst_poly 2) hN)
    (natConst_poly 1)
  have hb := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (natConst_poly 1)
      (ComputableInPolyTime.unary_mul' (natConst_poly 3) hN)) hm
  have hallowA : ComputableInPolyTime
      (fun y : ((MaskCtx × ℕ) × ℕ) × (ℕ × ℕ) => testsAllowANat y.1.1.1.2.1 y.2.1 y.2.2)
      (encProd encMaskCell encUnaryPair) encBool :=
    testsAllowANat_poly (cellCtx_poly ctxVars_poly) cellArgs_poly.1 cellArgs_poly.2
  exact cornerBanFNat_poly ha hd hb hi hj hallowA cellMust_poly

private theorem banGEntry_poly :
    ComputableInPolyTime (fun y : (MaskCtx × ℕ) × ℕ => banGEntry y.1.1 y.1.2 y.2)
      encMaskCell encBool := by
  obtain ⟨hx, hi, hj⟩ := cellPart_poly
  have hN := ctxVars_poly.comp' hx
  have hm := ctxClauses_poly.comp' hx
  have ha := ComputableInPolyTime.unary_add' hN (natConst_poly 2)
  have hd := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (natConst_poly 2) hN)
    (natConst_poly 1)
  have hb := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (natConst_poly 1)
      (ComputableInPolyTime.unary_mul' (natConst_poly 3) hN)) hm
  have hallowB : ComputableInPolyTime
      (fun y : ((MaskCtx × ℕ) × ℕ) × (ℕ × ℕ) =>
        testsAllowBNat y.1.1.1.2.1 (fun c p => (y.1.1.1.1.getD c []).getD p (0, false))
          y.2.1 y.2.2)
      (encProd encMaskCell encUnaryPair) encBool :=
    testsAllowBNat_poly (cellCtx_poly ctxVars_poly) (cellCtx_poly ctxFormula_poly)
      cellArgs_poly.1 cellArgs_poly.2
  exact cornerBanGNat_poly ha hd hb hi hj hallowB cellMust_poly

private theorem ctxRows_poly {e : MaskCtx → ℕ → ℕ → Bool}
    (he : ComputableInPolyTime (fun y : (MaskCtx × ℕ) × ℕ => e y.1.1 y.1.2 y.2)
      encMaskCell encBool) :
    ComputableInPolyTime (ctxRows e) encMaskCtx (encList (encList encBool)) := by
  have hdim := ctxDim_poly.comp' (ComputableInPolyTime.fst encMaskCtx encUnary)
  have hrow : ComputableInPolyTime
      (fun q : MaskCtx × ℕ => (List.range (ctxDim q.1)).map fun j => e q.1 q.2 j)
      (encProd encMaskCtx encUnary) (encList encBool) :=
    ComputableInPolyTime.listTabulate (n := fun q : MaskCtx × ℕ => ctxDim q.1)
      (g := fun q j => e q.1 q.2 j) hdim he
  exact ComputableInPolyTime.listTabulate (n := ctxDim)
    (g := fun x i => (List.range (ctxDim x)).map fun j => e x i j) ctxDim_poly hrow

private theorem maskCode_poly : ComputableInPolyTime maskCode encCNF (encOption encMaskCode) := by
  have hcode : ComputableInPolyTime ctxCode encMaskCtx encMaskCode :=
    ComputableInPolyTime.prod (ComputableInPolyTime.unary_to_binary.comp' ctxDim_poly)
      (ComputableInPolyTime.prod (ctxRows_poly banFEntry_poly) (ctxRows_poly banGEntry_poly))
  have hsome := (ComputableInPolyTime.optionSome encMaskCode).comp' (hcode.comp' maskCtx_poly)
  exact ComputableInPolyTime.ite' EUThreeSAT.computableInPolyTime_syntaxCheck hsome
    (ComputableInPolyTime.const none)

private theorem maskRows_eq_range {n : ℕ} (f : Fin n → Fin n → Bool) (g : ℕ → ℕ → Bool)
    (h : ∀ i j : Fin n, f i j = g i.val j.val) :
    maskRows f = (List.range n).map fun i => (List.range n).map fun j => g i j := by
  unfold maskRows
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  apply List.ext_getElem (by simp)
  intro j h₃ h₄
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h _ _

private theorem numVars_eq_denseNames (φ : CNF ℕ) :
    CNF.numVars φ = (denseNames φ).length := by
  rw [denseNames_eq_distinctVars, CNF.length_distinctVars]

private theorem ctxCode_maskCtx (φ : CNF ℕ) (h : SyntaxOK φ) :
    ctxCode (maskCtx φ) =
      (dim ((denseNames φ).length + 2) (2 * (denseNames φ).length + 1)
          (1 + 3 * (denseNames φ).length + φ.length),
        (maskRows (corner (tests (denseFormula φ h))).banF,
          maskRows (corner (tests (denseFormula φ h))).banG)) := by
  have hN := numVars_eq_denseNames φ
  have hdim : ctxDim (maskCtx φ) =
      dim ((denseNames φ).length + 2) (2 * (denseNames φ).length + 1)
        (1 + 3 * (denseNames φ).length + φ.length) := by
    simp only [ctxDim, maskCtx, hN]
  have hF : ∀ i j, (corner (tests (denseFormula φ h))).banF i j =
      banFEntry (maskCtx φ) i.val j.val := by
    intro i j
    simp only [banFEntry, maskCtx, hN]
    exact corner_banF_eq _ _ _ (tests_allowA_eq (denseFormula φ h))
      (tests_must_eq (denseFormula φ h)) i j
  have hlit : ∀ (c : Fin φ.length) (p : Fin 3),
      ((CNF.denseRelabel φ).getD c.val []).getD p.val (0, false) =
        ((denseFormula φ h c p).1.val, (denseFormula φ h c p).2) :=
    fun c p => (denseFormula_matches_denseRelabel φ h c p).symm
  have hG : ∀ i j, (corner (tests (denseFormula φ h))).banG i j =
      banGEntry (maskCtx φ) i.val j.val := by
    intro i j
    simp only [banGEntry, maskCtx, hN]
    exact corner_banG_eq _ _ _
      (tests_allowB_eq (denseFormula φ h) _ hlit) (tests_must_eq (denseFormula φ h)) i j
  refine Prod.ext hdim (Prod.ext ?_ ?_)
  · change ctxRows banFEntry (maskCtx φ) = _
    rw [maskRows_eq_range _ _ hF, ctxRows, hdim]
  · change ctxRows banGEntry (maskCtx φ) = _
    rw [maskRows_eq_range _ _ hG, ctxRows, hdim]

private theorem maskOf_encoded (φ : CNF ℕ) :
    encOption encMask (maskOf φ) = encOption encMaskCode (maskCode φ) := by
  by_cases h : SyntaxOK φ
  · have hc : EUThreeSAT.syntaxCheck φ = true := (EUThreeSAT.syntaxCheck_iff φ).2 h
    rw [maskOf_of_syntax φ h]
    simp only [maskCode, hc, ↓reduceIte, encSilentOption_some, ctxCode_maskCtx φ h]
    rfl
  · have hc : EUThreeSAT.syntaxCheck φ = false := by
      rw [← Bool.not_eq_true, EUThreeSAT.syntaxCheck_iff]
      exact h
    rw [(maskOf_none_iff φ).2 h]
    simp [maskCode, hc]

/-- I11's CNF-to-mask encoder `maskOf` is polynomial-time from the ordinary binary CNF encoding
to the optional `encMask` encoding. -/
theorem cnfToMask_poly : ComputableInPolyTime maskOf encCNF (encOption encMask) :=
  ComputableInPolyTime.of_enc_eq maskCode_poly maskOf_encoded

/-! ### The masked-pair emitter -/

/-- The generator and relation grade lists of both presentations emitted for a mask. -/
def maskToBirthLists (x : MaskInput) : PairGradeLists :=
  (((emitMask x.2).1.1, (emitMask x.2).1.2.1), ((emitMask x.2).2.1, (emitMask x.2).2.2.1))

/-- The coefficient rows of both presentations emitted for a mask. -/
def relationRows (x : MaskInput) : PairRows :=
  ((emitMask x.2).1.2.2, (emitMask x.2).2.2.2)

/-- Assemble a presentation pair code from its grade lists and coefficient rows. -/
def emitMaskLists (x : PairGradeLists × PairRows) : PairCode :=
  ((x.1.1.1, x.1.1.2, x.2.1), (x.1.2.1, x.1.2.2, x.2.2))

/-- The masked-pair emitter factors through the grade lists and the coefficient rows. -/
theorem emitMask_eq_emitMaskLists {n : ℕ} (M : Mask n) :
    emitMask M = emitMaskLists (maskToBirthLists ⟨n, M⟩, relationRows ⟨n, M⟩) :=
  rfl

private def maskInputCode (x : MaskInput) : MaskCode :=
  (x.1, (maskRows x.2.banF, maskRows x.2.banG))

private theorem maskInputCode_poly : ComputableInPolyTime maskInputCode encMask encMaskCode :=
  ComputableInPolyTime.of_eq fun _ => rfl

private def rowsLookup (rows : List (List Bool)) (p q : ℕ) : Bool :=
  (rows.getD p []).getD q false

private def codeN (x : MaskCode) : ℕ := x.2.1.length

private def codeW (x : MaskCode) : ℕ := 2 + 2 * codeN x * codeN x

private def natCode (k : ℕ) : RatCode := (false, k, 1)

private def negCode (k : ℕ) : RatCode := (decide (0 < k), k, 1)

private def genCode (off : ℕ → ℕ → ℕ) (w g : ℕ) : PointCode :=
  (natCode (8 * (g % w) + off (g / w) (g % w)), negCode (8 * (g % w)))

private def relCode (off : ℕ → ℕ → ℕ) (w r : ℕ) : PointCode :=
  (natCode (max (8 * (r % (w * w) / w) + off (r / (w * w)) (r % (w * w) / w))
      (8 * (r % (w * w) % w) + off (r / (w * w)) (r % (w * w) % w))),
    negCode (min (8 * (r % (w * w) / w)) (8 * (r % (w * w) % w))))

private def coeffCode (w r g : ℕ) : Bool :=
  decide (r / (w * w) = g / w) &&
    (decide (g % w = r % (w * w) / w) ^^ decide (g % w = r % (w * w) % w))

private def leftOff (x : MaskCode) : ℕ → ℕ → ℕ := leftOffsetNat (codeN x) (rowsLookup x.2.2)

private def rightOff (x : MaskCode) : ℕ → ℕ → ℕ := rightOffsetNat (codeN x) (rowsLookup x.2.1)

private def gensCode (off : MaskCode → ℕ → ℕ → ℕ) (x : MaskCode) : List PointCode :=
  (List.range (codeN x * codeW x)).map (genCode (off x) (codeW x))

private def relsCode (off : MaskCode → ℕ → ℕ → ℕ) (x : MaskCode) : List PointCode :=
  (List.range (codeN x * (codeW x * codeW x))).map (relCode (off x) (codeW x))

private def rowsCode (x : MaskCode) : List (List Bool) :=
  (List.range (codeN x * (codeW x * codeW x))).map fun r =>
    (List.range (codeN x * codeW x)).map (coeffCode (codeW x) r)

private def birthListsCode (x : MaskCode) : PairGradeLists :=
  ((gensCode leftOff x, relsCode leftOff x), (gensCode rightOff x, relsCode rightOff x))

private def relationRowsCode (x : MaskCode) : PairRows :=
  (rowsCode x, rowsCode x)

/-! #### Semantic equations -/

private def pointCodeOf (p : Fin 2 → ℚ) : PointCode :=
  ((decide ((p 0).num < 0), (p 0).num.natAbs, (p 0).den),
    (decide ((p 1).num < 0), (p 1).num.natAbs, (p 1).den))

private theorem encodePresentation_eq (X : RawPresentation) :
    encodePresentation X =
      (List.ofFn fun j => pointCodeOf (X.generatorGrade j),
        List.ofFn fun i => pointCodeOf (X.relationGrade i),
        List.ofFn fun i => List.ofFn fun j => decide (X.coefficients i j = 1)) :=
  rfl

private theorem pointCodeOf_stair (a b : ℕ) :
    pointCodeOf ![(a : ℚ), -(b : ℚ)] = (natCode a, negCode b) := by
  have ha : ¬ ((a : ℤ) < 0) := not_lt.mpr (Int.natCast_nonneg a)
  simp [pointCodeOf, natCode, negCode, ha]

private theorem idx_decode {n s g : ℕ} (hg : g < n * s) (hs : 0 < s) :
    ∃ (hi : g / s < n) (ht : g % s < s), (idx (⟨g / s, hi⟩ : Fin n) ⟨g % s, ht⟩).val = g := by
  refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg), Nat.mod_lt g hs, ?_⟩
  rw [idx_value]
  exact Nat.div_add_mod g s

private theorem ridx_decode {n s r : ℕ} (hr : r < n * (s * s)) (hs : 0 < s) :
    ∃ (hi : r / (s * s) < n) (ht : r % (s * s) / s < s) (hu : r % (s * s) % s < s),
      (ridx (⟨r / (s * s), hi⟩ : Fin n) ⟨r % (s * s) / s, ht⟩ ⟨r % (s * s) % s, hu⟩).val = r := by
  have hss : 0 < s * s := Nat.mul_pos hs hs
  refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr),
    Nat.div_lt_of_lt_mul (Nat.mod_lt r hss), Nat.mod_lt _ hs, ?_⟩
  rw [ridx_value, Nat.add_assoc, Nat.div_add_mod, Nat.div_add_mod]

/-- The births of a staircase family with natural offsets `off`. -/
private def StairOffsets {n s : ℕ} (L : Family n s) (off : ℕ → ℕ → ℕ) : Prop :=
  ∀ (i : Fin n) (t : Fin s),
    L i t = ![8 * (t.val : ℚ) + (off i.val t.val : ℚ), -(8 * (t.val : ℚ))]

private theorem stair_cast {n s : ℕ} {L : Family n s} {off : ℕ → ℕ → ℕ}
    (hL : StairOffsets L off) (i : Fin n) (t : Fin s) :
    L i t = ![((8 * t.val + off i.val t.val : ℕ) : ℚ), -((8 * t.val : ℕ) : ℚ)] := by
  rw [hL]
  push_cast
  rfl

private theorem gens_eq {n s : ℕ} (hs : 0 < s) {L : Family n s} {off : ℕ → ℕ → ℕ}
    (hL : StairOffsets L off) :
    (encodePresentation (presentation L).raw).1 =
      (List.range (n * s)).map (genCode off s) := by
  rw [encodePresentation_eq]
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range]
    rfl
  intro g h₁ h₂
  have hg : g < n * s := by simpa using h₂
  obtain ⟨hi, ht, hval⟩ := idx_decode hg hs
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have key : ∀ j : Fin (presentation L).raw.generatorCount, j.val = g →
      pointCodeOf ((presentation L).raw.generatorGrade j) = genCode off s g := by
    intro j hjg
    have hj : j = idx (⟨g / s, hi⟩ : Fin n) ⟨g % s, ht⟩ := Fin.ext (hjg.trans hval.symm)
    subst hj
    have hgrade : (presentation L).raw.generatorGrade (idx (⟨g / s, hi⟩ : Fin n) ⟨g % s, ht⟩) =
        L ⟨g / s, hi⟩ ⟨g % s, ht⟩ := by
      funext c
      exact presentation_generatorGrade_apply L _ _ c
    rw [hgrade, stair_cast hL, pointCodeOf_stair]
    rfl
  exact key _ rfl

private theorem rels_eq {n s : ℕ} (hs : 0 < s) {L : Family n s} {off : ℕ → ℕ → ℕ}
    (hL : StairOffsets L off) :
    (encodePresentation (presentation L).raw).2.1 =
      (List.range (n * (s * s))).map (relCode off s) := by
  rw [encodePresentation_eq]
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range]
    rfl
  intro r h₁ h₂
  have hr : r < n * (s * s) := by simpa using h₂
  obtain ⟨hi, ht, hu, hval⟩ := ridx_decode hr hs
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have hgrade : (presentation L).raw.relationGrade
      (ridx (⟨r / (s * s), hi⟩ : Fin n) ⟨r % (s * s) / s, ht⟩ ⟨r % (s * s) % s, hu⟩) =
      ![(((max (8 * (r % (s * s) / s) + off (r / (s * s)) (r % (s * s) / s))
          (8 * (r % (s * s) % s) + off (r / (s * s)) (r % (s * s) % s))) : ℕ) : ℚ),
        -(((min (8 * (r % (s * s) / s)) (8 * (r % (s * s) % s))) : ℕ) : ℚ)] := by
    funext c
    rw [presentation_relationGrade_apply, stair_cast hL, stair_cast hL]
    fin_cases c
    · simp [Nat.cast_max]
    · simp [Nat.cast_min, max_neg_neg]
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 8)]
  have key : ∀ j : Fin (presentation L).raw.relationCount, j.val = r →
      pointCodeOf ((presentation L).raw.relationGrade j) = relCode off s r := by
    intro j hjr
    have hj : j = ridx (⟨r / (s * s), hi⟩ : Fin n) ⟨r % (s * s) / s, ht⟩ ⟨r % (s * s) % s, hu⟩ :=
      Fin.ext (hjr.trans hval.symm)
    subst hj
    rw [hgrade, pointCodeOf_stair]
    rfl
  exact key _ rfl

private theorem coeff_bit (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    decide ((if a then (if b then (1 : ZMod 2) else 0) + (if c then 1 else 0) else 0) = 1) =
      (decide a && (decide b ^^ decide c)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private theorem rows_eq {n s : ℕ} (hs : 0 < s) (L : Family n s) :
    (encodePresentation (presentation L).raw).2.2 =
      (List.range (n * (s * s))).map fun r => (List.range (n * s)).map (coeffCode s r) := by
  rw [encodePresentation_eq]
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range]
    rfl
  intro r h₁ h₂
  have hr : r < n * (s * s) := by simpa using h₂
  obtain ⟨hi, ht, hu, hrval⟩ := ridx_decode hr hs
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range]
    rfl
  intro g h₃ h₄
  have hg : g < n * s := by simpa using h₄
  obtain ⟨hj, hv, hgval⟩ := idx_decode hg hs
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have key : ∀ (x : Fin (presentation L).raw.relationCount)
      (y : Fin (presentation L).raw.generatorCount), x.val = r → y.val = g →
      decide ((presentation L).raw.coefficients x y = 1) = coeffCode s r g := by
    intro x y hx hy
    have hrow : x =
        ridx (⟨r / (s * s), hi⟩ : Fin n) ⟨r % (s * s) / s, ht⟩ ⟨r % (s * s) % s, hu⟩ :=
      Fin.ext (hx.trans hrval.symm)
    have hcol : y = idx (⟨g / s, hj⟩ : Fin n) ⟨g % s, hv⟩ := Fin.ext (hy.trans hgval.symm)
    subst hrow hcol
    rw [presentation_coefficients_apply, coeff_bit]
    simp only [coeffCode, Fin.ext_iff]
  exact key _ _ rfl rfl

private theorem maskRows_length {n : ℕ} (f : Fin n → Fin n → Bool) : (maskRows f).length = n := by
  simp [maskRows]

private theorem rowsLookup_maskRows {n : ℕ} (f : Fin n → Fin n → Bool) (p q : Fin n) :
    f p q = rowsLookup (maskRows f) p.val q.val := by
  simp [rowsLookup, maskRows, List.getD_eq_getElem?_getD]

private theorem width_pos (n : ℕ) : 0 < width n := by
  unfold width
  omega

private theorem codeW_maskInputCode {n : ℕ} (M : Mask n) :
    codeW (maskInputCode ⟨n, M⟩) = width n := by
  simp [codeW, codeN, maskInputCode, maskRows_length, width]

private theorem maskToBirthLists_eq (x : MaskInput) :
    maskToBirthLists x = birthListsCode (maskInputCode x) := by
  rcases x with ⟨n, M⟩
  have hN : codeN (maskInputCode ⟨n, M⟩) = n := maskRows_length M.banF
  have hW := codeW_maskInputCode M
  have hleft : StairOffsets (left M) (leftOff (maskInputCode ⟨n, M⟩)) := by
    intro i t
    rw [leftOff, hN]
    exact left_apply_nat M _ (rowsLookup_maskRows M.banG) i t
  have hright : StairOffsets (right M) (rightOff (maskInputCode ⟨n, M⟩)) := by
    intro j t
    rw [rightOff, hN]
    exact right_apply_nat M _ (rowsLookup_maskRows M.banF) j t
  simp only [maskToBirthLists, emitMask, birthListsCode, gensCode, relsCode, hN, hW,
    gens_eq (width_pos n) hleft, rels_eq (width_pos n) hleft,
    gens_eq (width_pos n) hright, rels_eq (width_pos n) hright]

private theorem relationRows_eq (x : MaskInput) :
    relationRows x = relationRowsCode (maskInputCode x) := by
  rcases x with ⟨n, M⟩
  have hN : codeN (maskInputCode ⟨n, M⟩) = n := maskRows_length M.banF
  have hW := codeW_maskInputCode M
  simp only [relationRows, emitMask, relationRowsCode, rowsCode, hN, hW,
    rows_eq (width_pos n) (left M), rows_eq (width_pos n) (right M)]

/-! #### Certificates -/

section EmitterCertificate

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem natCode_poly {k : γ → ℕ} (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => natCode (k x)) encIn encRatCode :=
  ComputableInPolyTime.prod (ComputableInPolyTime.const false)
    (ComputableInPolyTime.prod (ComputableInPolyTime.unary_to_binary.comp' hk)
      (ComputableInPolyTime.const 1))

private theorem negCode_poly {k : γ → ℕ} (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => negCode (k x)) encIn encRatCode :=
  ComputableInPolyTime.prod (ComputableInPolyTime.unary_lt' (natConst_poly 0) hk)
    (ComputableInPolyTime.prod (ComputableInPolyTime.unary_to_binary.comp' hk)
      (ComputableInPolyTime.const 1))

private theorem natCallback_poly {f : γ → ℕ → ℕ → ℕ} {p q : γ → ℕ}
    (hf : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => f y.1 y.2.1 y.2.2)
      (encProd encIn encUnaryPair) encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x => f x (p x) (q x)) encIn encUnary :=
  hf.comp' (ComputableInPolyTime.prod ComputableInPolyTime.id' (ComputableInPolyTime.prod hp hq))

private theorem genCode_poly {off : γ → ℕ → ℕ → ℕ} {w g : γ → ℕ}
    (hoff : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => off y.1 y.2.1 y.2.2)
      (encProd encIn encUnaryPair) encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => genCode (off x) (w x) (g x)) encIn encPointCode := by
  have ht := ComputableInPolyTime.unary_mod' hg hw
  have hi := ComputableInPolyTime.unary_div' hg hw
  have h8t := ComputableInPolyTime.unary_mul' (natConst_poly 8) ht
  exact ComputableInPolyTime.prod
    (natCode_poly (ComputableInPolyTime.unary_add' h8t (natCallback_poly hoff hi ht)))
    (negCode_poly h8t)

private theorem relCode_poly {off : γ → ℕ → ℕ → ℕ} {w r : γ → ℕ}
    (hoff : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => off y.1 y.2.1 y.2.2)
      (encProd encIn encUnaryPair) encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => relCode (off x) (w x) (r x)) encIn encPointCode := by
  have hww := ComputableInPolyTime.unary_mul' hw hw
  have hi := ComputableInPolyTime.unary_div' hr hww
  have hm := ComputableInPolyTime.unary_mod' hr hww
  have ht := ComputableInPolyTime.unary_div' hm hw
  have hu := ComputableInPolyTime.unary_mod' hm hw
  have h8t := ComputableInPolyTime.unary_mul' (natConst_poly 8) ht
  have h8u := ComputableInPolyTime.unary_mul' (natConst_poly 8) hu
  exact ComputableInPolyTime.prod
    (natCode_poly (ComputableInPolyTime.unary_max'
      (ComputableInPolyTime.unary_add' h8t (natCallback_poly hoff hi ht))
      (ComputableInPolyTime.unary_add' h8u (natCallback_poly hoff hi hu))))
    (negCode_poly (ComputableInPolyTime.unary_min' h8t h8u))

private theorem coeffCode_poly {w r g : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary) (hr : ComputableInPolyTime r encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => coeffCode (w x) (r x) (g x)) encIn encBool := by
  have hww := ComputableInPolyTime.unary_mul' hw hw
  have hm := ComputableInPolyTime.unary_mod' hr hww
  have hv := ComputableInPolyTime.unary_mod' hg hw
  have hsame := ComputableInPolyTime.unary_decide_eq (ComputableInPolyTime.unary_div' hr hww)
    (ComputableInPolyTime.unary_div' hg hw)
  have ht := ComputableInPolyTime.unary_decide_eq hv (ComputableInPolyTime.unary_div' hm hw)
  have hu := ComputableInPolyTime.unary_decide_eq hv (ComputableInPolyTime.unary_mod' hm hw)
  exact ComputableInPolyTime.bool_and' hsame
    (ComputableInPolyTime.bool_xor.comp' (ComputableInPolyTime.prod ht hu))

private theorem rowsLookup_poly {rows : γ → List (List Bool)} {p q : γ → ℕ}
    (hrows : ComputableInPolyTime rows encIn (encList (encList encBool)))
    (hp : ComputableInPolyTime p encIn encUnary) (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x => rowsLookup (rows x) (p x) (q x)) encIn encBool :=
  ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.listGetDWithInput hrows hp []) hq
    false

private theorem leftOffsetNat_poly {N i t : γ → ℕ} {rows : γ → List (List Bool)}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encList (encList encBool)))
    (hi : ComputableInPolyTime i encIn encUnary) (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => leftOffsetNat (N x) (rowsLookup (rows x)) (i x) (t x))
      encIn encUnary := by
  have hNN := ComputableInPolyTime.unary_add' (natConst_poly 2)
    (ComputableInPolyTime.unary_mul' hN hN)
  have hk := ComputableInPolyTime.unary_sub' ht hNN
  have hp := ComputableInPolyTime.unary_div' hk hN
  have hq := ComputableInPolyTime.unary_mod' hk hN
  have hrev := ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_decide_eq hi hp)
    (ComputableInPolyTime.ite' (rowsLookup_poly hrows hi hq) (natConst_poly 3) (natConst_poly 1))
    (natConst_poly 1)
  have hfwd := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq hi
      (ComputableInPolyTime.unary_div' (ComputableInPolyTime.unary_sub' ht (natConst_poly 2)) hN))
    (natConst_poly 0) (natConst_poly 2)
  have hmid := ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' ht hNN) hfwd hrev
  have hone := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq ht (natConst_poly 1)) (natConst_poly 1) hmid
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq ht (natConst_poly 0)) (natConst_poly 0) hone

private theorem rightOffsetNat_poly {N j t : γ → ℕ} {rows : γ → List (List Bool)}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encList (encList encBool)))
    (hj : ComputableInPolyTime j encIn encUnary) (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => rightOffsetNat (N x) (rowsLookup (rows x)) (j x) (t x))
      encIn encUnary := by
  have hNN := ComputableInPolyTime.unary_add' (natConst_poly 2)
    (ComputableInPolyTime.unary_mul' hN hN)
  have hk := ComputableInPolyTime.unary_sub' ht hNN
  have hrev := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq hj (ComputableInPolyTime.unary_mod' hk hN))
    (natConst_poly 0) (natConst_poly 2)
  have ht2 := ComputableInPolyTime.unary_sub' ht (natConst_poly 2)
  have hfwd := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq hj (ComputableInPolyTime.unary_mod' ht2 hN))
    (ComputableInPolyTime.ite' (rowsLookup_poly hrows hj (ComputableInPolyTime.unary_div' ht2 hN))
      (natConst_poly 3) (natConst_poly 1))
    (natConst_poly 1)
  have hmid := ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' ht hNN) hfwd hrev
  have hone := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq ht (natConst_poly 1)) (natConst_poly 0) hmid
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_decide_eq ht (natConst_poly 0)) (natConst_poly 1) hone

private theorem codeF_poly {c : γ → MaskCode} (hc : ComputableInPolyTime c encIn encMaskCode) :
    ComputableInPolyTime (fun x => (c x).2.1) encIn (encList (encList encBool)) :=
  (ComputableInPolyTime.fst (encList (encList encBool)) (encList (encList encBool))).comp'
    ((ComputableInPolyTime.snd encNat
      (encProd (encList (encList encBool)) (encList (encList encBool)))).comp' hc)

private theorem codeG_poly {c : γ → MaskCode} (hc : ComputableInPolyTime c encIn encMaskCode) :
    ComputableInPolyTime (fun x => (c x).2.2) encIn (encList (encList encBool)) :=
  (ComputableInPolyTime.snd (encList (encList encBool)) (encList (encList encBool))).comp'
    ((ComputableInPolyTime.snd encNat
      (encProd (encList (encList encBool)) (encList (encList encBool)))).comp' hc)

private theorem codeN_poly {c : γ → MaskCode} (hc : ComputableInPolyTime c encIn encMaskCode) :
    ComputableInPolyTime (fun x => codeN (c x)) encIn encUnary :=
  ComputableInPolyTime.length_list' (codeF_poly hc)

private theorem codeW_poly {c : γ → MaskCode} (hc : ComputableInPolyTime c encIn encMaskCode) :
    ComputableInPolyTime (fun x => codeW (c x)) encIn encUnary :=
  ComputableInPolyTime.unary_add' (natConst_poly 2)
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (natConst_poly 2) (codeN_poly hc)) (codeN_poly hc))

end EmitterCertificate

private abbrev encOffCtx : (MaskCode × ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encProd (encProd encMaskCode encUnary) encUnaryPair

private theorem offCtx_poly :
    ComputableInPolyTime (fun y : (MaskCode × ℕ) × (ℕ × ℕ) => y.1.1) encOffCtx encMaskCode ∧
      ComputableInPolyTime (fun y : (MaskCode × ℕ) × (ℕ × ℕ) => y.2.1) encOffCtx encUnary ∧
      ComputableInPolyTime (fun y : (MaskCode × ℕ) × (ℕ × ℕ) => y.2.2) encOffCtx encUnary :=
  ⟨(ComputableInPolyTime.fst encMaskCode encUnary).comp'
      (ComputableInPolyTime.fst (encProd encMaskCode encUnary) encUnaryPair),
    (ComputableInPolyTime.fst encUnary encUnary).comp'
      (ComputableInPolyTime.snd (encProd encMaskCode encUnary) encUnaryPair),
    (ComputableInPolyTime.snd encUnary encUnary).comp'
      (ComputableInPolyTime.snd (encProd encMaskCode encUnary) encUnaryPair)⟩

private theorem leftOff_poly :
    ComputableInPolyTime (fun y : (MaskCode × ℕ) × (ℕ × ℕ) => leftOff y.1.1 y.2.1 y.2.2)
      encOffCtx encUnary := by
  obtain ⟨hx, hi, ht⟩ := offCtx_poly
  exact leftOffsetNat_poly (codeN_poly hx) (codeG_poly hx) hi ht

private theorem rightOff_poly :
    ComputableInPolyTime (fun y : (MaskCode × ℕ) × (ℕ × ℕ) => rightOff y.1.1 y.2.1 y.2.2)
      encOffCtx encUnary := by
  obtain ⟨hx, hj, ht⟩ := offCtx_poly
  exact rightOffsetNat_poly (codeN_poly hx) (codeF_poly hx) hj ht

private theorem tabCtx_poly :
    ComputableInPolyTime (fun q : MaskCode × ℕ => q.1) (encProd encMaskCode encUnary)
        encMaskCode ∧
      ComputableInPolyTime (fun q : MaskCode × ℕ => q.2) (encProd encMaskCode encUnary)
        encUnary :=
  ⟨ComputableInPolyTime.fst encMaskCode encUnary, ComputableInPolyTime.snd encMaskCode encUnary⟩

private theorem gensCode_poly {off : MaskCode → ℕ → ℕ → ℕ}
    (hoff : ComputableInPolyTime (fun y : (MaskCode × ℕ) × (ℕ × ℕ) => off y.1.1 y.2.1 y.2.2)
      encOffCtx encUnary) :
    ComputableInPolyTime (gensCode off) encMaskCode (encList encPointCode) := by
  obtain ⟨hx, hg⟩ := tabCtx_poly
  have hcell : ComputableInPolyTime (fun q : MaskCode × ℕ => genCode (off q.1) (codeW q.1) q.2)
      (encProd encMaskCode encUnary) encPointCode :=
    genCode_poly (off := fun q : MaskCode × ℕ => off q.1) hoff (codeW_poly hx) hg
  exact ComputableInPolyTime.listTabulate (n := fun x => codeN x * codeW x)
    (g := fun x => genCode (off x) (codeW x))
    (ComputableInPolyTime.unary_mul' (codeN_poly ComputableInPolyTime.id')
      (codeW_poly ComputableInPolyTime.id')) hcell

private theorem relsCode_poly {off : MaskCode → ℕ → ℕ → ℕ}
    (hoff : ComputableInPolyTime (fun y : (MaskCode × ℕ) × (ℕ × ℕ) => off y.1.1 y.2.1 y.2.2)
      encOffCtx encUnary) :
    ComputableInPolyTime (relsCode off) encMaskCode (encList encPointCode) := by
  obtain ⟨hx, hr⟩ := tabCtx_poly
  have hcell : ComputableInPolyTime (fun q : MaskCode × ℕ => relCode (off q.1) (codeW q.1) q.2)
      (encProd encMaskCode encUnary) encPointCode :=
    relCode_poly (off := fun q : MaskCode × ℕ => off q.1) hoff (codeW_poly hx) hr
  have hW := codeW_poly (ComputableInPolyTime.id' (encIn := encMaskCode))
  exact ComputableInPolyTime.listTabulate (n := fun x => codeN x * (codeW x * codeW x))
    (g := fun x => relCode (off x) (codeW x))
    (ComputableInPolyTime.unary_mul' (codeN_poly ComputableInPolyTime.id')
      (ComputableInPolyTime.unary_mul' hW hW)) hcell

private theorem rowsCode_poly :
    ComputableInPolyTime rowsCode encMaskCode (encList (encList encBool)) := by
  obtain ⟨hx, hr⟩ := tabCtx_poly
  have hcell : ComputableInPolyTime
      (fun q : (MaskCode × ℕ) × ℕ => coeffCode (codeW q.1.1) q.1.2 q.2)
      (encProd (encProd encMaskCode encUnary) encUnary) encBool :=
    coeffCode_poly
      (codeW_poly ((ComputableInPolyTime.fst encMaskCode encUnary).comp'
        (ComputableInPolyTime.fst (encProd encMaskCode encUnary) encUnary)))
      ((ComputableInPolyTime.snd encMaskCode encUnary).comp'
        (ComputableInPolyTime.fst (encProd encMaskCode encUnary) encUnary))
      (ComputableInPolyTime.snd (encProd encMaskCode encUnary) encUnary)
  have hrow : ComputableInPolyTime
      (fun q : MaskCode × ℕ => (List.range (codeN q.1 * codeW q.1)).map (coeffCode (codeW q.1) q.2))
      (encProd encMaskCode encUnary) (encList encBool) :=
    ComputableInPolyTime.listTabulate (n := fun q : MaskCode × ℕ => codeN q.1 * codeW q.1)
      (g := fun q => coeffCode (codeW q.1) q.2)
      (ComputableInPolyTime.unary_mul' (codeN_poly hx) (codeW_poly hx)) hcell
  have hW := codeW_poly (ComputableInPolyTime.id' (encIn := encMaskCode))
  exact ComputableInPolyTime.listTabulate (n := fun x => codeN x * (codeW x * codeW x))
    (g := fun x r => (List.range (codeN x * codeW x)).map (coeffCode (codeW x) r))
    (ComputableInPolyTime.unary_mul' (codeN_poly ComputableInPolyTime.id')
      (ComputableInPolyTime.unary_mul' hW hW)) hrow

/-- The grade lists of both emitted presentations are polynomial-time from the mask encoding. -/
theorem maskToBirthLists_poly :
    ComputableInPolyTime maskToBirthLists encMask encPairGradeLists := by
  have hcode : ComputableInPolyTime birthListsCode encMaskCode encPairGradeLists :=
    ComputableInPolyTime.prod
      (ComputableInPolyTime.prod (gensCode_poly leftOff_poly) (relsCode_poly leftOff_poly))
      (ComputableInPolyTime.prod (gensCode_poly rightOff_poly) (relsCode_poly rightOff_poly))
  exact ComputableInPolyTime.of_enc_eq (hcode.comp' maskInputCode_poly)
    fun x => by rw [maskToBirthLists_eq]

/-- The coefficient rows of both emitted presentations are polynomial-time from the mask
encoding. -/
theorem relationRows_poly : ComputableInPolyTime relationRows encMask encPairRows := by
  have hcode : ComputableInPolyTime relationRowsCode encMaskCode encPairRows :=
    ComputableInPolyTime.prod rowsCode_poly rowsCode_poly
  exact ComputableInPolyTime.of_enc_eq (hcode.comp' maskInputCode_poly)
    fun x => by rw [relationRows_eq]

/-- Assembling the pair code from grade lists and coefficient rows is polynomial-time. -/
theorem emitMaskLists_poly :
    ComputableInPolyTime emitMaskLists (encProd encPairGradeLists encPairRows) encPair := by
  have hG := ComputableInPolyTime.fst encPairGradeLists encPairRows
  have hR := ComputableInPolyTime.snd encPairGradeLists encPairRows
  have hGL := (ComputableInPolyTime.fst encPresGradeLists encPresGradeLists).comp' hG
  have hGR := (ComputableInPolyTime.snd encPresGradeLists encPresGradeLists).comp' hG
  have hRL := (ComputableInPolyTime.fst (encList (encList encBool))
    (encList (encList encBool))).comp' hR
  have hRR := (ComputableInPolyTime.snd (encList (encList encBool))
    (encList (encList encBool))).comp' hR
  have hGLg := (ComputableInPolyTime.fst (encList encPointCode) (encList encPointCode)).comp' hGL
  have hGLr := (ComputableInPolyTime.snd (encList encPointCode) (encList encPointCode)).comp' hGL
  have hGRg := (ComputableInPolyTime.fst (encList encPointCode) (encList encPointCode)).comp' hGR
  have hGRr := (ComputableInPolyTime.snd (encList encPointCode) (encList encPointCode)).comp' hGR
  exact ComputableInPolyTime.prod
    (ComputableInPolyTime.prod hGLg (ComputableInPolyTime.prod hGLr hRL))
    (ComputableInPolyTime.prod hGRg (ComputableInPolyTime.prod hGRr hRR))

/-- The encoded grade lists have length polynomial in the encoded mask. -/
theorem maskToBirthLists_length_bound :
    PolyBounded (fun x : MaskInput => (encMask x).length)
      (fun x => (encPairGradeLists (maskToBirthLists x)).length) :=
  ComputableInPolyTime.polyBounded_length maskToBirthLists_poly

/-- The encoded coefficient rows have length polynomial in the encoded mask. -/
theorem relationRows_length_bound :
    PolyBounded (fun x : MaskInput => (encMask x).length)
      (fun x => (encPairRows (relationRows x)).length) :=
  ComputableInPolyTime.polyBounded_length relationRows_poly

/-- The encoded pair code has length polynomial in the encoded grade lists and rows. -/
theorem emitMaskLists_length_bound :
    PolyBounded
      (fun x : PairGradeLists × PairRows => (encProd encPairGradeLists encPairRows x).length)
      (fun x => (encPair (emitMaskLists x)).length) :=
  ComputableInPolyTime.polyBounded_length emitMaskLists_poly

end TDA.Persistence.InterleavingComplexity
