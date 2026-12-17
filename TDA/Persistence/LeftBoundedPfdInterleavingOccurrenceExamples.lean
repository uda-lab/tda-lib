import TDA.Persistence.DecoratedOccurrenceMatchingDatum
import TDA.Persistence.ScalarOccurrencePresentation

/-!
# Occurrence-token equivalences for interval-family examples

These client helpers identify canonical occurrence tokens with the indices of a family whose
supports all have one fixed decorated cut pair. They use the public token/scalar equivalences
and interval-decomposition uniqueness, so example matchings are built on actual canonical
diagram tokens.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence.LeftBoundedPfdInterleavingOccurrenceExamples

open RealIntervalDecomposition RectangleMeasure

private noncomputable def scalarIndexEquivFamilyData
    {k : Type u} [Field k] {J : Type}
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (I : J → Set ℝ) (hI : ∀ j, (I j).OrdConnected)
    (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j : J => SupportInterval.module (k := k) (I j) (hI j))) :
    {σ : J ≃ ScalarIndex M // ∀ j, scalarSupport M (σ j) = I j} := by
  let h := AlgebraicFamily.exists_equiv_support_of_iso_of_iso I hI hne
    (scalarSupport M) (scalarSupport_ordConnected M) (scalarSupport_nonempty M)
    e (scalarIso M).symm
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

private theorem scalarIndex_cut_eq_of_uniform_support
    {k : Type u} [Field k] {J : Type}
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (I : J → Set ℝ) (hI : ∀ j, (I j).OrdConnected)
    (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j : J => SupportInterval.module (k := k) (I j) (hI j)))
    (p : Cut ℝ × Cut ℝ) (hIcut : ∀ j, I j = Cut.support p.1 p.2)
    (hwidth : ∃ s t : ℝ, s < t ∧ s ∈ Cut.support p.1 p.2 ∧
      t ∈ Cut.support p.1 p.2) (i : ScalarIndex M) :
    i.1.val = p := by
  let d := scalarIndexEquivFamilyData M I hI hne e
  have hsupp : scalarSupport M i = Cut.support p.1 p.2 := by
    calc
      scalarSupport M i = I (d.1.symm i) := by
        simpa using d.2 (d.1.symm i)
      _ = Cut.support p.1 p.2 := hIcut _
  rcases hwidth with ⟨s, t, hst, hs, ht⟩
  have hs' : s ∈ Cut.support i.1.val.1 i.1.val.2 := by
    change s ∈ scalarSupport M i
    rw [hsupp]
    exact hs
  change Cut.support i.1.val.1 i.1.val.2 = Cut.support p.1 p.2 at hsupp
  exact cutPair_eq_of_support_eq hsupp hs'

/-- The finite occurrence tokens of a canonical diagram whose interval-family summands all
have one finite decorated cut pair are equivalent to the summand indices. -/
noncomputable def finiteOccurrenceEquivOfUniformSupport
    {k : Type u} [Field k] {J : Type}
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hL : M.IsLeftBounded) (I : J → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j : J => SupportInterval.module (k := k) (I j) (hI j)))
    (p : Cut ℝ × Cut ℝ) (hIcut : ∀ j, I j = Cut.support p.1 p.2)
    (hwidth : ∃ s t : ℝ, s < t ∧ s ∈ Cut.support p.1 p.2 ∧
      t ∈ Cut.support p.1 p.2) (hfinite : p.2 ≠ infinityCut) :
    (canonicalLeftBoundedPfdDiagram M).finiteOccurrences ≃ J := by
  let d := scalarIndexEquivFamilyData M I hI hne e
  let σ := d.1
  have hfiniteData (j : J) :
      PositiveScalarWidth M (σ j) ∧ (σ j).1.val.2 ≠ infinityCut := by
    obtain ⟨s, t, hst, hs, ht⟩ := hwidth
    refine ⟨⟨s, t, hst, ?_, ?_⟩, ?_⟩
    · rw [d.2 j, hIcut j]
      exact hs
    · rw [d.2 j, hIcut j]
      exact ht
    · have hcut := scalarIndex_cut_eq_of_uniform_support M I hI hne e p hIcut
        (⟨s, t, hst, hs, ht⟩) (σ j)
      intro h
      apply hfinite
      simpa [hcut] using h
  let eScalar : FiniteScalarOccurrences M ≃ J :=
    { toFun := fun i => σ.symm i.1
      invFun := fun j => ⟨σ j, hfiniteData j⟩
      left_inv := by
        intro i
        apply Subtype.ext
        exact σ.apply_symm_apply i.1
      right_inv := by
        intro j
        exact σ.symm_apply_apply j }
  exact (finiteOccurrenceScalarEquiv M hL).trans eScalar

/-- The finite tokens in the preceding equivalence all retain the specified decorated pair. -/
theorem finiteOccurrenceEquivOfUniformSupport_preserves_cut
    {k : Type u} [Field k] {J : Type}
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hL : M.IsLeftBounded) (I : J → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j : J => SupportInterval.module (k := k) (I j) (hI j)))
    (p : Cut ℝ × Cut ℝ) (hIcut : ∀ j, I j = Cut.support p.1 p.2)
    (hwidth : ∃ s t : ℝ, s < t ∧ s ∈ Cut.support p.1 p.2 ∧
      t ∈ Cut.support p.1 p.2)
    (o : (canonicalLeftBoundedPfdDiagram M).finiteOccurrences) :
    o.1.1 = p := by
  have htoken := finiteOccurrenceScalarEquiv_preserves_cuts M hL o
  have hcut := scalarIndex_cut_eq_of_uniform_support M I hI hne e p hIcut hwidth
    (finiteOccurrenceScalarEquiv M hL o).1
  calc
    o.1.1 = (finiteOccurrenceScalarEquiv M hL o).1.1.val := htoken.symm
    _ = p := hcut

/-- Essential occurrence tokens of a canonical diagram whose family summands all have one
finite-birth ray support are equivalent to the summand indices. -/
noncomputable def essentialOccurrenceEquivOfUniformSupport
    {k : Type u} [Field k] {J : Type}
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hL : M.IsLeftBounded) (I : J → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j : J => SupportInterval.module (k := k) (I j) (hI j)))
    (b : Cut ℝ) (hIcut : ∀ j, I j = Cut.support b infinityCut)
    (hwidth : ∃ s t : ℝ, s < t ∧ s ∈ Cut.support b infinityCut ∧
      t ∈ Cut.support b infinityCut) :
    (canonicalLeftBoundedPfdDiagram M).essentialOccurrences ≃ J := by
  let d := scalarIndexEquivFamilyData M I hI hne e
  let σ := d.1
  have hessentialData (j : J) :
      PositiveScalarWidth M (σ j) ∧ (σ j).1.val.2 = infinityCut := by
    obtain ⟨s, t, hst, hs, ht⟩ := hwidth
    refine ⟨⟨s, t, hst, ?_, ?_⟩, ?_⟩
    · rw [d.2 j, hIcut j]
      exact hs
    · rw [d.2 j, hIcut j]
      exact ht
    · have hcut := scalarIndex_cut_eq_of_uniform_support M I hI hne e
        (b, infinityCut) hIcut (⟨s, t, hst, hs, ht⟩) (σ j)
      simp [hcut]
  let eScalar : EssentialScalarOccurrences M ≃ J :=
    { toFun := fun i => σ.symm i.1
      invFun := fun j => ⟨σ j, hessentialData j⟩
      left_inv := by
        intro i
        apply Subtype.ext
        exact σ.apply_symm_apply i.1
      right_inv := by
        intro j
        exact σ.symm_apply_apply j }
  exact (essentialOccurrenceScalarEquiv M hL).trans eScalar

/-- Each token in the preceding essential equivalence retains its finite birth cut. -/
theorem essentialOccurrenceEquivOfUniformSupport_preserves_birth
    {k : Type u} [Field k] {J : Type}
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hL : M.IsLeftBounded) (I : J → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j : J => SupportInterval.module (k := k) (I j) (hI j)))
    (b : Cut ℝ) (hIcut : ∀ j, I j = Cut.support b infinityCut)
    (hwidth : ∃ s t : ℝ, s < t ∧ s ∈ Cut.support b infinityCut ∧
      t ∈ Cut.support b infinityCut)
    (o : (canonicalLeftBoundedPfdDiagram M).essentialOccurrences) :
    o.1.1 = b := by
  have htoken := essentialOccurrenceScalarEquiv_preserves_cuts M hL o
  have hcut := scalarIndex_cut_eq_of_uniform_support M I hI hne e
    (b, infinityCut) hIcut hwidth (essentialOccurrenceScalarEquiv M hL o).1
  have hb₁ := congrArg Prod.fst htoken
  have hb₂ := congrArg Prod.fst hcut
  calc
    o.1.1 = ((essentialOccurrenceScalarEquiv M hL o).1.1.val).1 := hb₁.symm
    _ = b := hb₂

/-- An essential-only uniform family has no finite-death canonical occurrence tokens. -/
noncomputable def finiteOccurrenceEquivOfUniformEssentialSupport
    {k : Type u} [Field k] {J : Type}
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hL : M.IsLeftBounded) (I : J → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j : J => SupportInterval.module (k := k) (I j) (hI j)))
    (b : Cut ℝ) (hIcut : ∀ j, I j = Cut.support b infinityCut)
    (hwidth : ∃ s t : ℝ, s < t ∧ s ∈ Cut.support b infinityCut ∧
      t ∈ Cut.support b infinityCut) :
    (canonicalLeftBoundedPfdDiagram M).finiteOccurrences ≃ Empty := by
  have hEmpty : IsEmpty (FiniteScalarOccurrences M) := ⟨fun i => by
    have hcut := scalarIndex_cut_eq_of_uniform_support M I hI hne e
      (b, infinityCut) hIcut hwidth i.1
    have hdeath : i.1.1.val.2 = infinityCut := by
      simp [hcut]
    exact i.2.2 hdeath⟩
  let eScalar : FiniteScalarOccurrences M ≃ Empty :=
    { toFun := fun i => False.elim (hEmpty.false i)
      invFun := Empty.elim
      left_inv := fun i => False.elim (hEmpty.false i)
      right_inv := by intro x; cases x }
  exact (finiteOccurrenceScalarEquiv M hL).trans eScalar

/-- A finite-death uniform family has no essential canonical occurrence tokens. -/
noncomputable def essentialOccurrenceEquivOfUniformFiniteSupport
    {k : Type u} [Field k] {J : Type}
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hL : M.IsLeftBounded) (I : J → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j : J => SupportInterval.module (k := k) (I j) (hI j)))
    (p : Cut ℝ × Cut ℝ) (hIcut : ∀ j, I j = Cut.support p.1 p.2)
    (hwidth : ∃ s t : ℝ, s < t ∧ s ∈ Cut.support p.1 p.2 ∧
      t ∈ Cut.support p.1 p.2) (hfinite : p.2 ≠ infinityCut) :
    (canonicalLeftBoundedPfdDiagram M).essentialOccurrences ≃ Empty := by
  have hEmpty : IsEmpty (EssentialScalarOccurrences M) := ⟨fun i => by
    have hcut := scalarIndex_cut_eq_of_uniform_support M I hI hne e p hIcut hwidth i.1
    have hdeath : i.1.1.val.2 = p.2 := by simpa using congrArg Prod.snd hcut
    apply hfinite
    calc
      p.2 = i.1.1.val.2 := hdeath.symm
      _ = infinityCut := i.2.2⟩
  let eScalar : EssentialScalarOccurrences M ≃ Empty :=
    { toFun := fun i => False.elim (hEmpty.false i)
      invFun := Empty.elim
      left_inv := fun i => False.elim (hEmpty.false i)
      right_inv := by intro x; cases x }
  exact (essentialOccurrenceScalarEquiv M hL).trans eScalar

end TDA.Persistence.LeftBoundedPfdInterleavingOccurrenceExamples
