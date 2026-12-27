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

end TDA.Persistence.InterleavingComplexity
