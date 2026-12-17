import TDA.Persistence.LeftBoundedMultiplicity
import TDA.Persistence.LocallyFiniteDiagramBottleneck

/-!
# Scalar indices for canonical decorated occurrences

Positive finite and essential occurrence tokens of a left-bounded pointwise
finite-dimensional module correspond to the positive-width indices in its selected
scalar decomposition. The equivalences retain the exact decorated cut pair.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence

open RealIntervalDecomposition RectangleMeasure

private def sigmaFiberEquivOnSubtype {α β : Type*} (q : β → Prop) (f : α → β)
    (hq : ∀ x, q (f x)) :
    (Σ y : {y : β // q y}, {x : α // f x = y.1}) ≃ α where
  toFun x := x.2.1
  invFun x := ⟨⟨f x, hq x⟩, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨y, hy⟩, ⟨x, hxy⟩⟩
    cases hxy
    rfl
  right_inv := by
    intro x
    rfl

/-- Positive-width scalar indices whose death cut is finite. -/
abbrev FiniteScalarOccurrences {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)] :=
  {j : RealIntervalDecomposition.ScalarIndex M //
    PositiveScalarWidth M j ∧ j.1.val.2 ≠ infinityCut}

/-- Positive-width scalar indices whose death cut is infinite. -/
abbrev EssentialScalarOccurrences {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)] :=
  {j : RealIntervalDecomposition.ScalarIndex M //
    PositiveScalarWidth M j ∧ j.1.val.2 = infinityCut}

private def finiteOccurrenceFiberEquiv {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (p : Cut ℝ × Cut ℝ) (hd : p.2 ≠ infinityCut) :
    PositiveScalarOccurrence M p ≃
      {j : FiniteScalarOccurrences M // j.1.1.val = p} where
  toFun o :=
    ⟨⟨o.1, ⟨o.2.2, by simpa [o.2.1] using hd⟩⟩, o.2.1⟩
  invFun o := ⟨o.1.1, ⟨o.2, o.1.2.1⟩⟩
  left_inv := by
    intro o
    apply Subtype.ext
    rfl
  right_inv := by
    intro o
    apply Subtype.ext
    apply Subtype.ext
    rfl

private theorem finiteOccurrenceFiberEquiv_preserves_cuts {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (p : Cut ℝ × Cut ℝ) (hd : p.2 ≠ infinityCut)
    (o : PositiveScalarOccurrence M p) :
    (finiteOccurrenceFiberEquiv M p hd o).1.1.1.val = p := o.2.1

private def essentialOccurrenceFiberEquiv {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (b : Cut ℝ) :
    PositiveScalarOccurrence M (b, infinityCut) ≃
      {j : EssentialScalarOccurrences M // j.1.1.val.1 = b} where
  toFun o :=
    ⟨⟨o.1, ⟨o.2.2, by
      have h := congrArg Prod.snd o.2.1
      simpa using h⟩⟩, by
      have h := congrArg Prod.fst o.2.1
      simpa using h⟩
  invFun o := by
    refine ⟨o.1.1, ⟨?_, o.1.2.1⟩⟩
    apply Prod.ext
    · exact o.2
    · exact o.1.2.2
  left_inv := by
    intro o
    apply Subtype.ext
    rfl
  right_inv := by
    intro o
    apply Subtype.ext
    apply Subtype.ext
    rfl

private theorem essentialOccurrenceFiberEquiv_preserves_cuts {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (b : Cut ℝ) (o : PositiveScalarOccurrence M (b, infinityCut)) :
    (essentialOccurrenceFiberEquiv M b o).1.1.1.val = (b, infinityCut) := o.2.1

/-- Finite occurrence tokens of the canonical decorated diagram correspond to the
positive-width scalar indices with finite death cut. -/
private noncomputable def finiteOccurrenceScalarEquivData
    {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] (hL : M.IsLeftBounded) :
    {e : (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finiteOccurrences ≃
      FiniteScalarOccurrences M //
      ∀ o, (e o).1.1.val = o.1.1} := by
  classical
  let q : Cut ℝ × Cut ℝ → Prop := fun p =>
    0 < (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).multiplicity p ∧
      p.2 ≠ infinityCut
  let f : FiniteScalarOccurrences M → Cut ℝ × Cut ℝ := fun j => j.1.1.val
  have hq (j : FiniteScalarOccurrences M) : q (f j) := by
    have hpos := (leftBounded_pfd_multiplicity_pos_iff M hL (f j)).mpr
      ⟨⟨j.1, ⟨rfl, j.2.1⟩⟩⟩
    exact ⟨by simpa [q, LocallyFiniteDecoratedDiagram.ofQModule] using hpos, j.2.2⟩
  have hpair (p : {p : Cut ℝ × Cut ℝ // q p}) :
      Fin ((LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).multiplicity p.1) ≃
      PositiveScalarOccurrence M p.1 := by
    letI : Fintype (PositiveScalarOccurrence M p.1) := Fintype.ofFinite _
    have hcard : Fintype.card (PositiveScalarOccurrence M p.1) =
        (LocallyFiniteDecoratedDiagram.ofQModule
          (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).multiplicity p.1 := by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card (PositiveScalarOccurrence M p.1) =
        moduleExtendedDiagramMultiplicity M
          (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)) p.1
      exact (leftBounded_pfd_multiplicity_eq_card M hL p.1).symm
    exact (Fintype.equivFinOfCardEq hcard).symm
  let hbase :
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finiteOccurrences ≃
      Σ p : {p : Cut ℝ × Cut ℝ // q p}, PositiveScalarOccurrence M p.1 := by
    change (Σ p : {p : Cut ℝ × Cut ℝ // q p},
        Fin ((LocallyFiniteDecoratedDiagram.ofQModule
          (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).multiplicity p.1)) ≃ _
    exact Equiv.sigmaCongrRight hpair
  let hfib :
      (Σ p : {p : Cut ℝ × Cut ℝ // q p}, PositiveScalarOccurrence M p.1) ≃
      Σ p : {p : Cut ℝ × Cut ℝ // q p}, {j : FiniteScalarOccurrences M // f j = p.1} :=
    Equiv.sigmaCongrRight fun p => finiteOccurrenceFiberEquiv M p.1 p.2.2
  let e := hbase.trans (hfib.trans (sigmaFiberEquivOnSubtype q f hq))
  refine ⟨e, ?_⟩
  intro o
  rcases o with ⟨p, n⟩
  have hcut := finiteOccurrenceFiberEquiv_preserves_cuts M p.1 p.2.2 (hpair p n)
  change (finiteOccurrenceFiberEquiv M p.1 p.2.2 (hpair p n)).1.1.1.val = p.1
  exact hcut

/-- Finite occurrence tokens of the canonical decorated diagram correspond to the
positive-width scalar indices with finite death cut. -/
noncomputable def finiteOccurrenceScalarEquiv
    {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] (hL : M.IsLeftBounded) :
    (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finiteOccurrences ≃
      FiniteScalarOccurrences M :=
  (finiteOccurrenceScalarEquivData M hL).1

/-- The finite token equivalence preserves both decorated endpoint cuts. -/
theorem finiteOccurrenceScalarEquiv_preserves_cuts
    {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] (hL : M.IsLeftBounded)
    (o : (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finiteOccurrences) :
    (finiteOccurrenceScalarEquiv M hL o).1.1.val = o.1.1 :=
  (finiteOccurrenceScalarEquivData M hL).2 o

/-- Essential occurrence tokens of the canonical decorated diagram correspond to the
positive-width scalar indices with infinite death cut. -/
private noncomputable def essentialOccurrenceScalarEquivData
    {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] (hL : M.IsLeftBounded) :
    {e : (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).essentialOccurrences ≃
      EssentialScalarOccurrences M //
      ∀ o, (e o).1.1.val = (o.1.1, infinityCut)} := by
  classical
  let q : Cut ℝ → Prop := fun b => 0 <
    (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).multiplicity
      (b, infinityCut)
  let f : EssentialScalarOccurrences M → Cut ℝ := fun j => j.1.1.val.1
  have hq (j : EssentialScalarOccurrences M) : q (f j) := by
    have hpos := (leftBounded_pfd_multiplicity_pos_iff M hL
      (f j, infinityCut)).mpr ⟨⟨j.1, ⟨by
        apply Prod.ext
        · rfl
        · exact j.2.2, j.2.1⟩⟩⟩
    simpa [q, LocallyFiniteDecoratedDiagram.ofQModule] using hpos
  have hpair (b : {b : Cut ℝ // q b}) :
      Fin ((LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).multiplicity
          (b.1, infinityCut)) ≃ PositiveScalarOccurrence M (b.1, infinityCut) := by
    letI : Fintype (PositiveScalarOccurrence M (b.1, infinityCut)) := Fintype.ofFinite _
    have hcard : Fintype.card (PositiveScalarOccurrence M (b.1, infinityCut)) =
        (LocallyFiniteDecoratedDiagram.ofQModule
          (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).multiplicity
          (b.1, infinityCut) := by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card (PositiveScalarOccurrence M (b.1, infinityCut)) =
        moduleExtendedDiagramMultiplicity M
          (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))
          (b.1, infinityCut)
      exact (leftBounded_pfd_multiplicity_eq_card M hL (b.1, infinityCut)).symm
    exact (Fintype.equivFinOfCardEq hcard).symm
  let hbase :
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).essentialOccurrences ≃
      Σ b : {b : Cut ℝ // q b}, PositiveScalarOccurrence M (b.1, infinityCut) := by
    change (Σ b : {b : Cut ℝ // q b},
        Fin ((LocallyFiniteDecoratedDiagram.ofQModule
          (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).multiplicity
            (b.1, infinityCut))) ≃ _
    exact Equiv.sigmaCongrRight hpair
  let hfib :
      (Σ b : {b : Cut ℝ // q b}, PositiveScalarOccurrence M (b.1, infinityCut)) ≃
      Σ b : {b : Cut ℝ // q b}, {j : EssentialScalarOccurrences M // f j = b.1} :=
    Equiv.sigmaCongrRight fun b => essentialOccurrenceFiberEquiv M b.1
  let e := hbase.trans (hfib.trans (sigmaFiberEquivOnSubtype q f hq))
  refine ⟨e, ?_⟩
  intro o
  rcases o with ⟨b, n⟩
  have hcut := essentialOccurrenceFiberEquiv_preserves_cuts M b.1 (hpair b n)
  change (essentialOccurrenceFiberEquiv M b.1 (hpair b n)).1.1.1.val =
    (b.1, infinityCut)
  exact hcut

/-- Essential occurrence tokens of the canonical decorated diagram correspond to the
positive-width scalar indices with infinite death cut. -/
noncomputable def essentialOccurrenceScalarEquiv
    {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] (hL : M.IsLeftBounded) :
    (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).essentialOccurrences ≃
      EssentialScalarOccurrences M :=
  (essentialOccurrenceScalarEquivData M hL).1

/-- The essential token equivalence preserves its decorated birth cut and infinite death cut. -/
theorem essentialOccurrenceScalarEquiv_preserves_cuts
    {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] (hL : M.IsLeftBounded)
    (o : (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).essentialOccurrences) :
    (essentialOccurrenceScalarEquiv M hL o).1.1.val = (o.1.1, infinityCut) :=
  (essentialOccurrenceScalarEquivData M hL).2 o

end TDA.Persistence
