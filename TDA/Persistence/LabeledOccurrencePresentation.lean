import TDA.Persistence.LeftBoundedPfdInterleaving
import TDA.Persistence.LeftBoundedFamilyMultiplicity
import TDA.Persistence.ScalarOccurrencePresentation
import TDA.Persistence.DiagramBottleneckLaws
import TDA.Persistence.LocallyFiniteDiagramBottleneckLaws

/-!
# Client occurrence labels for interval-family presentations

A labeled support-interval presentation writes a module as an algebraic family of interval
modules indexed by `F ⊕ E`: each finite label `i : F` carries a decorated cut pair with finite
death and each essential label `b : E` a decorated birth cut with death at `infinityCut`. Every
summand has positive width.

The canonical finite and essential occurrence tokens of a left-bounded pointwise
finite-dimensional module with such a presentation are equivalent to `F` and `E`, and the
equivalences retain the exact decorated cuts. An occurrence matching on the labels is relabeled
to the canonical tokens; its finite labeled cost bounds the canonical `matchingCost`, so a
labeled cost below `ε` gives `RealInterleaving ε M N`.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence

open CategoryTheory RealIntervalDecomposition RectangleMeasure
open scoped NNReal ENNReal

/-- A presentation of `M` as an interval family whose summands are labeled by finite labels
`F` with decorated cut pairs of finite death and essential labels `E` with decorated birth cuts
and death at `infinityCut`. Every summand has positive width. -/
structure LabeledSupportIntervalPresentation {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) (F E : Type) where
  /-- The support of each summand. -/
  support : F ⊕ E → Set ℝ
  ordConnected : ∀ j, (support j).OrdConnected
  /-- The module is isomorphic to the labeled interval family. -/
  iso : M ≅ AlgebraicFamily.familyModule
    (fun j => SupportInterval.module (k := k) (support j) (ordConnected j))
  /-- The decorated cut pair of each finite label. -/
  finiteCut : F → Cut ℝ × Cut ℝ
  finite_support : ∀ i, support (.inl i) = Cut.support (finiteCut i).1 (finiteCut i).2
  finite_death_ne : ∀ i, (finiteCut i).2 ≠ infinityCut
  /-- The decorated birth cut of each essential label. -/
  essentialBirth : E → Cut ℝ
  essential_support : ∀ b, support (.inr b) = Cut.support (essentialBirth b) infinityCut
  positiveWidth : ∀ j, ∃ s t : ℝ, s < t ∧ s ∈ support j ∧ t ∈ support j

namespace LabeledSupportIntervalPresentation

variable {k : Type u} [Field k] {M : PModule.{u,0,u} k ℝ} {F E : Type}
variable (P : LabeledSupportIntervalPresentation M F E)

/-- The decorated cut pair of a summand label. -/
noncomputable def cutPair : F ⊕ E → Cut ℝ × Cut ℝ
  | .inl i => P.finiteCut i
  | .inr b => (P.essentialBirth b, infinityCut)

/-- Each summand support is the support of its label's decorated cut pair. -/
theorem support_eq_cutPair (j : F ⊕ E) :
    P.support j = Cut.support (P.cutPair j).1 (P.cutPair j).2 := by
  cases j with
  | inl i => exact P.finite_support i
  | inr b => exact P.essential_support b

/-- Real endpoints of a finite label, as used by the bottleneck cost. -/
noncomputable def finitePoint (i : F) : ℝ × ℝ :=
  (cutEndpoint (P.finiteCut i).1, cutEndpoint (P.finiteCut i).2)

/-- Real birth endpoint of an essential label. -/
noncomputable def essentialPoint (b : E) : ℝ :=
  cutEndpoint (P.essentialBirth b)

private theorem support_nonempty (j : F ⊕ E) : (P.support j).Nonempty := by
  obtain ⟨s, -, -, hs, -⟩ := P.positiveWidth j
  exact ⟨s, hs⟩

section Tokens

variable [∀ t, FiniteDimensional k (M.obj t)]

private theorem exists_scalarEquiv :
    ∃ σ : (F ⊕ E) ≃ ScalarIndex M, ∀ j, scalarSupport M (σ j) = P.support j :=
  AlgebraicFamily.exists_equiv_support_of_iso_of_iso P.support P.ordConnected
    P.support_nonempty
    (scalarSupport M) (scalarSupport_ordConnected M) (scalarSupport_nonempty M)
    P.iso (scalarIso M).symm

private noncomputable def scalarEquiv : (F ⊕ E) ≃ ScalarIndex M :=
  Classical.choose P.exists_scalarEquiv

private theorem scalarEquiv_support (j : F ⊕ E) :
    scalarSupport M (P.scalarEquiv j) = P.support j :=
  Classical.choose_spec P.exists_scalarEquiv j

private theorem scalarEquiv_cut (j : F ⊕ E) : (P.scalarEquiv j).1.val = P.cutPair j := by
  obtain ⟨s, -, -, hs, -⟩ := P.positiveWidth j
  have h := P.scalarEquiv_support j
  rw [P.support_eq_cutPair j] at h
  have hs' : s ∈ Cut.support (P.scalarEquiv j).1.val.1 (P.scalarEquiv j).1.val.2 := by
    change s ∈ scalarSupport M (P.scalarEquiv j)
    rw [h, ← P.support_eq_cutPair j]
    exact hs
  exact cutPair_eq_of_support_eq h hs'

private theorem scalarEquiv_width (j : F ⊕ E) : PositiveScalarWidth M (P.scalarEquiv j) := by
  obtain ⟨s, t, hst, hs, ht⟩ := P.positiveWidth j
  exact ⟨s, t, hst, (P.scalarEquiv_support j).symm ▸ hs, (P.scalarEquiv_support j).symm ▸ ht⟩

private noncomputable def finiteScalarEquiv : F ≃ FiniteScalarOccurrences M :=
  Equiv.ofBijective
    (fun i => ⟨P.scalarEquiv (.inl i), P.scalarEquiv_width _, by
      rw [P.scalarEquiv_cut]; exact P.finite_death_ne i⟩)
    ⟨fun i i' h => Sum.inl_injective (P.scalarEquiv.injective (congrArg Subtype.val h)),
      fun x => by
        cases hj : P.scalarEquiv.symm x.1 with
        | inl i =>
          exact ⟨i, Subtype.ext (by simp [← hj])⟩
        | inr b =>
          exfalso
          apply x.2.2
          have hx : P.scalarEquiv (.inr b) = x.1 := by rw [← hj, Equiv.apply_symm_apply]
          have h := P.scalarEquiv_cut (.inr b)
          rw [hx] at h
          rw [h]
          rfl⟩

private noncomputable def essentialScalarEquiv : E ≃ EssentialScalarOccurrences M :=
  Equiv.ofBijective
    (fun b => ⟨P.scalarEquiv (.inr b), P.scalarEquiv_width _, by
      rw [P.scalarEquiv_cut]; rfl⟩)
    ⟨fun b b' h => Sum.inr_injective (P.scalarEquiv.injective (congrArg Subtype.val h)),
      fun x => by
        cases hj : P.scalarEquiv.symm x.1 with
        | inl i =>
          exfalso
          have hx : P.scalarEquiv (.inl i) = x.1 := by rw [← hj, Equiv.apply_symm_apply]
          have h := P.scalarEquiv_cut (.inl i)
          rw [hx] at h
          have hd := x.2.2
          rw [h] at hd
          exact P.finite_death_ne i hd
        | inr b =>
          exact ⟨b, Subtype.ext (by simp [← hj])⟩⟩

/-- The canonical finite occurrence tokens are equivalent to the finite labels. Only the
decorated cut pair of each token is determined (`finiteOccurrenceEquiv_cut`); among labels with
the same pair, the assignment is a chosen bijection. -/
noncomputable def finiteOccurrenceEquiv (hL : M.IsLeftBounded) :
    (canonicalLeftBoundedPfdDiagram M).finiteOccurrences ≃ F :=
  (finiteOccurrenceScalarEquiv M hL).trans P.finiteScalarEquiv.symm

/-- Each finite token keeps the exact decorated cut pair of its label. -/
theorem finiteOccurrenceEquiv_cut (hL : M.IsLeftBounded)
    (o : (canonicalLeftBoundedPfdDiagram M).finiteOccurrences) :
    o.1.1 = P.finiteCut (P.finiteOccurrenceEquiv hL o) := by
  have h := finiteOccurrenceScalarEquiv_preserves_cuts M hL o
  rw [← h, ← P.finiteScalarEquiv.apply_symm_apply (finiteOccurrenceScalarEquiv M hL o)]
  exact P.scalarEquiv_cut _

/-- The canonical essential occurrence tokens are equivalent to the essential labels. Only the
decorated birth cut of each token is determined (`essentialOccurrenceEquiv_birth`); among labels
with the same birth, the assignment is a chosen bijection. -/
noncomputable def essentialOccurrenceEquiv (hL : M.IsLeftBounded) :
    (canonicalLeftBoundedPfdDiagram M).essentialOccurrences ≃ E :=
  (essentialOccurrenceScalarEquiv M hL).trans P.essentialScalarEquiv.symm

/-- Each essential token keeps the exact decorated birth cut of its label. -/
theorem essentialOccurrenceEquiv_birth (hL : M.IsLeftBounded)
    (o : (canonicalLeftBoundedPfdDiagram M).essentialOccurrences) :
    o.1.1 = P.essentialBirth (P.essentialOccurrenceEquiv hL o) := by
  have h := essentialOccurrenceScalarEquiv_preserves_cuts M hL o
  rw [← P.essentialScalarEquiv.apply_symm_apply (essentialOccurrenceScalarEquiv M hL o)] at h
  have hc := P.scalarEquiv_cut (.inr (P.essentialOccurrenceEquiv hL o))
  exact congrArg Prod.fst (h.symm.trans hc)

private theorem card_eq_card_labels (hL : M.IsLeftBounded) (p : Cut ℝ × Cut ℝ)
    (A : Type) (hA : {j : F ⊕ E // P.cutPair j = p} ≃ A) :
    (canonicalLeftBoundedPfdDiagram M).multiplicity p = Nat.card A := by
  change moduleExtendedDiagramMultiplicity M _ p = _
  rw [leftBounded_pfd_multiplicity_eq_card_family M P.support P.ordConnected
    P.support_nonempty P.iso hL p]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun j => ?_).trans hA)
  rw [P.support_eq_cutPair j]
  constructor
  · rintro ⟨h, s, -, -, hs, -⟩
    exact cutPair_eq_of_support_eq h hs
  · intro h
    refine ⟨by rw [h], ?_⟩
    simpa only [P.support_eq_cutPair j] using P.positiveWidth j

/-- Finite-death multiplicity counts the finite labels with that exact decorated pair,
so repeated occurrences are counted with their repetitions. -/
theorem multiplicity_eq_card_finite (hL : M.IsLeftBounded) (p : Cut ℝ × Cut ℝ)
    (hp : p.2 ≠ infinityCut) :
    (canonicalLeftBoundedPfdDiagram M).multiplicity p = Nat.card {i : F // P.finiteCut i = p} :=
  P.card_eq_card_labels hL p _
    { toFun := fun j => match j with
        | ⟨.inl i, h⟩ => ⟨i, h⟩
        | ⟨.inr _, h⟩ => absurd (congrArg Prod.snd h).symm hp
      invFun := fun i => ⟨.inl i.1, i.2⟩
      left_inv := by
        rintro ⟨j | j, h⟩
        · rfl
        · exact absurd (congrArg Prod.snd h).symm hp
      right_inv := fun _ => rfl }

/-- Essential multiplicity counts the essential labels with that exact decorated birth. -/
theorem multiplicity_eq_card_essential (hL : M.IsLeftBounded) (b : Cut ℝ) :
    (canonicalLeftBoundedPfdDiagram M).multiplicity (b, infinityCut) =
      Nat.card {e : E // P.essentialBirth e = b} :=
  P.card_eq_card_labels hL (b, infinityCut) _
    { toFun := fun j => match j with
        | ⟨.inl i, h⟩ => absurd (congrArg Prod.snd h) (P.finite_death_ne i)
        | ⟨.inr e, h⟩ => ⟨e, congrArg Prod.fst h⟩
      invFun := fun e => ⟨.inr e.1, by simp [cutPair, e.2]⟩
      left_inv := by
        rintro ⟨j | j, h⟩
        · exact absurd (congrArg Prod.snd h) (P.finite_death_ne j)
        · rfl
      right_inv := fun _ => rfl }

end Tokens

section Matching

variable {N : PModule.{u,0,u} k ℝ} {G E' : Type}
variable [∀ t, FiniteDimensional k (M.obj t)] [∀ t, FiniteDimensional k (N.obj t)]
variable (Q : LabeledSupportIntervalPresentation N G E')

/-- An occurrence matching on client labels, relabeled to the canonical tokens. -/
noncomputable def canonicalMatching (hLM : M.IsLeftBounded) (hLN : N.IsLeftBounded)
    (A : OccurrenceMatching F G E E') :
    OccurrenceMatching (canonicalLeftBoundedPfdDiagram M).finiteOccurrences
      (canonicalLeftBoundedPfdDiagram N).finiteOccurrences
      (canonicalLeftBoundedPfdDiagram M).essentialOccurrences
      (canonicalLeftBoundedPfdDiagram N).essentialOccurrences :=
  A.relabel (P.finiteOccurrenceEquiv hLM) (Q.finiteOccurrenceEquiv hLN)
    (P.essentialOccurrenceEquiv hLM) (Q.essentialOccurrenceEquiv hLN)

private theorem finitePoint_token (hL : M.IsLeftBounded)
    (o : (canonicalLeftBoundedPfdDiagram M).finiteOccurrences) :
    (canonicalLeftBoundedPfdDiagram M).finitePoint o =
      P.finitePoint (P.finiteOccurrenceEquiv hL o) := by
  simp only [LocallyFiniteDecoratedDiagram.finitePoint, finitePoint,
    P.finiteOccurrenceEquiv_cut hL o]

/-- The finite labeled cost bounds the canonical matching cost of the relabeled matching. -/
theorem matchingCost_canonicalMatching_le (hLM : M.IsLeftBounded) (hLN : N.IsLeftBounded)
    [Fintype F] [Fintype G] [Fintype E] [Fintype E'] (A : OccurrenceMatching F G E E') :
    LocallyFiniteDecoratedDiagram.matchingCost (P.canonicalMatching Q hLM hLN A) ≤
      A.cost P.finitePoint Q.finitePoint P.essentialPoint Q.essentialPoint := by
  classical
  apply LocallyFiniteDecoratedDiagram.matchingCost_le_of_pointwise_bounds
  · intro o
    have h := A.source_le_cost P.finitePoint Q.finitePoint P.essentialPoint Q.essentialPoint
      (P.finiteOccurrenceEquiv hLM o)
    simp only [canonicalMatching, OccurrenceMatching.relabel]
    cases hA : A.finite (P.finiteOccurrenceEquiv hLM o) with
    | none => simpa [hA, P.finitePoint_token hLM o] using h
    | some j => simpa [hA, P.finitePoint_token hLM o, Q.finitePoint_token hLN] using h
  · intro o
    by_cases hm : ∃ i, (P.canonicalMatching Q hLM hLN A).finite i = some o
    · simp [hm]
    · have hA : ¬ ∃ i, A.finite i = some (Q.finiteOccurrenceEquiv hLN o) := by
        rintro ⟨i, hi⟩
        apply hm
        refine ⟨(P.finiteOccurrenceEquiv hLM).symm i, ?_⟩
        simp [canonicalMatching, OccurrenceMatching.relabel, hi]
      have h := A.target_le_cost P.finitePoint Q.finitePoint P.essentialPoint Q.essentialPoint
        (Q.finiteOccurrenceEquiv hLN o)
      simpa [hm, hA, Q.finitePoint_token hLN o] using h
  · intro b
    have h := A.essential_le_cost P.finitePoint Q.finitePoint P.essentialPoint
      Q.essentialPoint (P.essentialOccurrenceEquiv hLM b)
    simpa [canonicalMatching, OccurrenceMatching.relabel,
      LocallyFiniteDecoratedDiagram.essentialBirth, essentialPoint,
      P.essentialOccurrenceEquiv_birth hLM b, Q.essentialOccurrenceEquiv_birth hLN] using h

/-- A labeled occurrence matching of finite cost strictly below `ε` gives an
`ε`-interleaving of the presented modules. -/
noncomputable def realInterleaving (hLM : M.IsLeftBounded) (hLN : N.IsLeftBounded)
    [Fintype F] [Fintype G] [Fintype E] [Fintype E'] (ε : ℝ≥0)
    (A : OccurrenceMatching F G E E')
    (hcost : A.cost P.finitePoint Q.finitePoint P.essentialPoint Q.essentialPoint <
      (ε : ℝ≥0∞)) :
    RealInterleaving ε M N :=
  realInterleaving_of_occurrenceMatching M N hLM hLN ε (P.canonicalMatching Q hLM hLN A)
    ((P.matchingCost_canonicalMatching_le Q hLM hLN A).trans_lt hcost)

end Matching

end LabeledSupportIntervalPresentation

end TDA.Persistence
