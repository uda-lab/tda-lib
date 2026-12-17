import TDA.Persistence.DecoratedOccurrenceScalarEquiv
import TDA.Persistence.ScalarCutSupport
import TDA.Persistence.IntervalMatching

set_option autoImplicit false

universe u

namespace TDA.Persistence

open RealIntervalDecomposition RectangleMeasure
open scoped ENNReal NNReal

private noncomputable def positiveScalarSplitEquiv {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)] :
    {j : ScalarIndex M // PositiveScalarWidth M j} ≃
      FiniteScalarOccurrences M ⊕ EssentialScalarOccurrences M where
  toFun j := by
    classical
    by_cases hd : j.1.1.val.2 = infinityCut
    · exact Sum.inr ⟨j.1, ⟨j.2, hd⟩⟩
    · exact Sum.inl ⟨j.1, ⟨j.2, hd⟩⟩
  invFun q :=
    match q with
    | Sum.inl j => ⟨j.1, j.2.1⟩
    | Sum.inr j => ⟨j.1, j.2.1⟩
  left_inv := by
    classical
    intro j
    apply Subtype.ext
    by_cases hd : j.1.1.val.2 = infinityCut <;> simp [hd]
  right_inv := by
    classical
    intro q
    cases q with
    | inl j => simp [j.2.2]
    | inr j => simp [j.2.2]

private noncomputable def positiveScalarOccurrenceEquiv {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hM : M.IsLeftBounded) :
    {j : ScalarIndex M // PositiveScalarWidth M j} ≃
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finiteOccurrences ⊕
      (LocallyFiniteDecoratedDiagram.ofQModule
        (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).essentialOccurrences :=
  (positiveScalarSplitEquiv M).trans
    (Equiv.sumCongr (finiteOccurrenceScalarEquiv M hM).symm
      (essentialOccurrenceScalarEquiv M hM).symm)

private noncomputable def finitePartialInverse
    {F₁ F₂ E₁ E₂ : Type*}
    (μ : OccurrenceMatching F₁ F₂ E₁ E₂) (j : F₂) : Option F₁ := by
  classical
  exact if h : ∃ i, μ.finite i = some j then some h.choose else none

private theorem finitePartialInverse_some_iff
    {F₁ F₂ E₁ E₂ : Type*}
    (μ : OccurrenceMatching F₁ F₂ E₁ E₂) (j : F₂) (i : F₁) :
    finitePartialInverse μ j = some i ↔ μ.finite i = some j := by
  classical
  unfold finitePartialInverse
  by_cases h : ∃ i, μ.finite i = some j
  · simp only [dif_pos h, Option.some.injEq]
    constructor
    · intro hi
      subst i
      exact h.choose_spec
    · intro hij
      exact μ.finite_injective h.choose i j h.choose_spec hij
  · simp only [dif_neg h]
    constructor
    · intro hi
      cases hi
    · intro hij
      exact (h ⟨i, hij⟩).elim

private noncomputable def tokenMatchingForward
    {F₁ F₂ E₁ E₂ : Type*}
    (μ : OccurrenceMatching F₁ F₂ E₁ E₂) :
    (F₁ ⊕ E₁) → Option (F₂ ⊕ E₂)
  | Sum.inl i => (μ.finite i).map Sum.inl
  | Sum.inr e => some (Sum.inr (μ.essential e))

private noncomputable def tokenMatchingBackward
    {F₁ F₂ E₁ E₂ : Type*}
    (μ : OccurrenceMatching F₁ F₂ E₁ E₂) :
    (F₂ ⊕ E₂) → Option (F₁ ⊕ E₁)
  | Sum.inl j => (finitePartialInverse μ j).map Sum.inl
  | Sum.inr e => some (Sum.inr (μ.essential.symm e))

private theorem tokenMatchingForward_backward_iff
    {F₁ F₂ E₁ E₂ : Type*}
    (μ : OccurrenceMatching F₁ F₂ E₁ E₂) (a : F₁ ⊕ E₁) (b : F₂ ⊕ E₂) :
    tokenMatchingForward μ a = some b ↔ tokenMatchingBackward μ b = some a := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change Option.map (Sum.inl : F₂ → F₂ ⊕ E₂) (μ.finite i) =
          some ((Sum.inl : F₂ → F₂ ⊕ E₂) j) ↔
        Option.map (Sum.inl : F₁ → F₁ ⊕ E₁) (finitePartialInverse μ j) =
          some ((Sum.inl : F₁ → F₁ ⊕ E₁) i)
      have hleft : Option.map (Sum.inl : F₂ → F₂ ⊕ E₂) (μ.finite i) =
          some (Sum.inl j : F₂ ⊕ E₂) ↔
          μ.finite i = some j := by
        cases h : μ.finite i <;> simp [h]
      have hright : Option.map (Sum.inl : F₁ → F₁ ⊕ E₁) (finitePartialInverse μ j) =
          some (Sum.inl i : F₁ ⊕ E₁) ↔
          finitePartialInverse μ j = some i := by
        cases h : finitePartialInverse μ j <;> simp [h]
      rw [hleft, hright, finitePartialInverse_some_iff]
    | inr e =>
      change (μ.finite i).map Sum.inl = some (Sum.inr e) ↔
        some (Sum.inr (μ.essential.symm e)) = some (Sum.inl i)
      cases h : μ.finite i <;> simp [h]
  | inr e =>
    cases b with
    | inl j =>
      change some (Sum.inr (μ.essential e)) = some (Sum.inl j) ↔
        (finitePartialInverse μ j).map Sum.inl = some (Sum.inr e)
      cases h : finitePartialInverse μ j <;> simp [h]
    | inr e' =>
      simp only [tokenMatchingForward, tokenMatchingBackward, Option.some.injEq,
        Sum.inr.injEq]
      constructor
      · intro h
        rw [← h]
        exact μ.essential.left_inv e
      · intro h
        have h' := congrArg μ.essential h
        simpa using h'.symm

private theorem optionMapSymmVal_eq_some_iff
    {α β : Type*} {P : β → Prop} (e : {b : β // P b} ≃ α)
    (o : Option α) (b : β) (hb : P b) :
    o.map (fun a => (e.symm a).1) = some b ↔ o = some (e ⟨b, hb⟩) := by
  cases o with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro h
      have h' : e.symm a = ⟨b, hb⟩ := Subtype.ext h
      simpa using congrArg e h'
    · intro h
      rw [h]
      simp

private theorem cutLower_of_lt_cutEndpoint {c : Cut ℝ} {a b x : ℝ}
    (hc : c ∈ cutCell a b) (hx : x < cutEndpoint c) : x ∈ c.lower := by
  have hb : BddAbove c.lower :=
    ⟨b, fun y hy => (c.lower_lt_upper hy hc.2).le⟩
  obtain ⟨y, hy, hxy⟩ := (lt_csSup_iff hb ⟨a, hc.1⟩).mp hx
  exact Cut.lower_of_le hxy.le hy

private theorem cutUpper_of_cutEndpoint_lt {c : Cut ℝ} {a b x : ℝ}
    (hc : c ∈ cutCell a b) (hx : cutEndpoint c < x) : x ∈ c.upper := by
  have hb : BddAbove c.lower :=
    ⟨b, fun y hy => (c.lower_lt_upper hy hc.2).le⟩
  rcases c.mem_lower_or_upper x with hl | hu
  · exact (False.elim ((not_lt_of_ge (le_csSup hb hl)) hx))
  · exact hu

private theorem directedClose_cutSupport_of_endpoint_bounds
    {b d b' d' : Cut ℝ} {ε : ℝ≥0}
    (hb : ∃ a c, b ∈ cutCell a c) (hd : ∃ a c, d ∈ cutCell a c)
    (hb' : ∃ a c, b' ∈ cutCell a c) (hd' : ∃ a c, d' ∈ cutCell a c)
    (hBirth : cutEndpoint b' < cutEndpoint b + (ε : ℝ))
    (hDeathForward : cutEndpoint d' < cutEndpoint d + (ε : ℝ))
    (hDeathBackward : cutEndpoint d < cutEndpoint d' + (ε : ℝ)) :
    IntervalMatching.directedClose ε (Cut.support b d) (Cut.support b' d') := by
  obtain ⟨a, c, hbc⟩ := hb
  obtain ⟨aD, cD, hdc⟩ := hd
  obtain ⟨a', c', hb'c⟩ := hb'
  obtain ⟨aD', cD', hd'c⟩ := hd'
  constructor
  · intro p q hpq hp hq
    obtain ⟨hpb, hpd⟩ := hp
    obtain ⟨hqb, hqd⟩ := hq
    have hpIcc := support_subset_Icc_cutEndpoint_of_mem_cutCell
      ⟨a, c, hbc⟩ ⟨aD, cD, hdc⟩ ⟨hpb, hpd⟩
    have hqIcc := support_subset_Icc_cutEndpoint_of_mem_cutCell
      ⟨a', c', hb'c⟩ ⟨aD', cD', hd'c⟩ ⟨hqb, hqd⟩
    have hqLt : q < cutEndpoint d := by
      linarith [hqIcc.2, hDeathForward]
    have hpBirthLt : cutEndpoint b' < p + (ε : ℝ) := by
      linarith [hpIcc.1, hBirth]
    refine ⟨⟨Cut.upper_of_le hpq hpb, cutLower_of_lt_cutEndpoint hdc hqLt⟩,
      ⟨cutUpper_of_cutEndpoint_lt hb'c hpBirthLt,
        Cut.lower_of_le (by linarith [hpq]) hqd⟩⟩
  · intro t ht ht2
    have htIcc := support_subset_Icc_cutEndpoint_of_mem_cutCell
      ⟨a, c, hbc⟩ ⟨aD, cD, hdc⟩ ht
    have htBirthLt : cutEndpoint b' < t + (ε : ℝ) := by
      linarith [htIcc.1, hBirth]
    have ht2Icc := support_subset_Icc_cutEndpoint_of_mem_cutCell
      ⟨a, c, hbc⟩ ⟨aD, cD, hdc⟩ ht2
    have htDeathLt : t + (ε : ℝ) < cutEndpoint d' := by
      linarith [ht2Icc.2, hDeathBackward]
    exact ⟨cutUpper_of_cutEndpoint_lt hb'c htBirthLt,
      cutLower_of_lt_cutEndpoint hd'c htDeathLt⟩

private theorem directedClose_cutSupportRay_of_birth_bounds
    {b b' : Cut ℝ} {ε : ℝ≥0}
    (hb : ∃ a c, b ∈ cutCell a c) (hb' : ∃ a c, b' ∈ cutCell a c)
    (hBirth : cutEndpoint b' < cutEndpoint b + (ε : ℝ)) :
    IntervalMatching.directedClose ε (Cut.support b infinityCut)
      (Cut.support b' infinityCut) := by
  obtain ⟨a, c, hbc⟩ := hb
  obtain ⟨a', c', hb'c⟩ := hb'
  constructor
  · intro p q hpq hp hq
    have hpb := hp.1
    have hqb := hq.1
    have hpIcc := support_subset_Ici_cutEndpoint_of_mem_cutCell ⟨a, c, hbc⟩
    have hpLower : cutEndpoint b ≤ p := hpIcc hp
    have hBirthLt : cutEndpoint b' < p + (ε : ℝ) := by
      linarith [hpLower, hBirth]
    exact ⟨⟨Cut.upper_of_le hpq hpb, mem_lower_infinityCut q⟩,
      ⟨cutUpper_of_cutEndpoint_lt hb'c hBirthLt,
        mem_lower_infinityCut (p + (ε : ℝ))⟩⟩
  · intro t ht _
    have htIcc := support_subset_Ici_cutEndpoint_of_mem_cutCell ⟨a, c, hbc⟩
    have htLower : cutEndpoint b ≤ t := htIcc ht
    have hBirthLt : cutEndpoint b' < t + (ε : ℝ) := by
      linarith [htLower, hBirth]
    exact ⟨cutUpper_of_cutEndpoint_lt hb'c hBirthLt,
      mem_lower_infinityCut (t + (ε : ℝ))⟩

private theorem finiteScalar_cutCells {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hM : M.IsLeftBounded) (x : FiniteScalarOccurrences M) :
    ∃ a b c d, x.1.1.val.1 ∈ cutCell a b ∧
      x.1.1.val.2 ∈ cutCell c d := by
  let e := finiteOccurrenceScalarEquiv M hM
  let o := e.symm x
  have he : e o = x := by simp [o]
  have hpres := finiteOccurrenceScalarEquiv_preserves_cuts M hM o
  change (e o).1.1.val = o.1.1 at hpres
  rw [he] at hpres
  have hcuts : x.1.1.val = o.1.1 := hpres
  have h := (LocallyFiniteDecoratedDiagram.ofQModule
    (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finiteEndpoints
        o.1.1 o.1.2.1 o.1.2.2
  obtain ⟨a, b, hab⟩ := h.1
  obtain ⟨c, d, hcd⟩ := h.2
  exact ⟨a, b, c, d, by simpa [hcuts] using hab, by simpa [hcuts] using hcd⟩

private theorem essentialScalar_birthCell {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hM : M.IsLeftBounded) (x : EssentialScalarOccurrences M) :
    ∃ a b, x.1.1.val.1 ∈ cutCell a b := by
  let e := essentialOccurrenceScalarEquiv M hM
  let o := e.symm x
  have he : e o = x := by simp [o]
  have hpres := essentialOccurrenceScalarEquiv_preserves_cuts M hM o
  change (e o).1.1.val = (o.1.1, infinityCut) at hpres
  rw [he] at hpres
  have hcuts : x.1.1.val = (o.1.1, infinityCut) := hpres
  obtain ⟨a, b, hab⟩ :=
    (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).essentialBirthEndpoint
        o.1.1 o.1.2
  exact ⟨a, b, by simpa [hcuts] using hab⟩

private theorem finiteScalar_endpoint_order {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hM : M.IsLeftBounded) (x : FiniteScalarOccurrences M) :
    cutEndpoint x.1.1.val.1 < cutEndpoint x.1.1.val.2 := by
  let e := finiteOccurrenceScalarEquiv M hM
  let o := e.symm x
  have he : e o = x := by simp [o]
  have hpres := finiteOccurrenceScalarEquiv_preserves_cuts M hM o
  change (e o).1.1.val = o.1.1 at hpres
  rw [he] at hpres
  have hcuts : x.1.1.val = o.1.1 := hpres
  simpa [hcuts] using
    ((LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finiteEndpointOrder
        o.1.1 o.1.2.1 o.1.2.2)

private theorem finiteScalar_point_eq {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hM : M.IsLeftBounded) (x : FiniteScalarOccurrences M) :
    (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).finitePoint
        ((finiteOccurrenceScalarEquiv M hM).symm x) =
      (cutEndpoint x.1.1.val.1, cutEndpoint x.1.1.val.2) := by
  let e := finiteOccurrenceScalarEquiv M hM
  let o := e.symm x
  have he : e o = x := by simp [o]
  have hcuts := finiteOccurrenceScalarEquiv_preserves_cuts M hM o
  change (e o).1.1.val = o.1.1 at hcuts
  rw [he] at hcuts
  have hcuts : x.1.1.val = o.1.1 := hcuts
  unfold LocallyFiniteDecoratedDiagram.finitePoint
  exact (congrArg (fun p : Cut ℝ × Cut ℝ =>
    (cutEndpoint p.1, cutEndpoint p.2)) hcuts).symm

private theorem essentialScalar_birth_eq {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]
    (hM : M.IsLeftBounded) (x : EssentialScalarOccurrences M) :
    (LocallyFiniteDecoratedDiagram.ofQModule
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))).essentialBirth
        ((essentialOccurrenceScalarEquiv M hM).symm x) =
      cutEndpoint x.1.1.val.1 := by
  let e := essentialOccurrenceScalarEquiv M hM
  let o := e.symm x
  have he : e o = x := by simp [o]
  have hpres := essentialOccurrenceScalarEquiv_preserves_cuts M hM o
  change (e o).1.1.val = (o.1.1, infinityCut) at hpres
  rw [he] at hpres
  have hcuts : x.1.1.val = (o.1.1, infinityCut) := hpres
  unfold LocallyFiniteDecoratedDiagram.essentialBirth
  exact (congrArg (fun p : Cut ℝ × Cut ℝ => cutEndpoint p.1) hcuts).symm

private theorem positiveScalarOccurrenceEquiv_apply_finite
    {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] (hM : M.IsLeftBounded)
    (x : FiniteScalarOccurrences M) :
    positiveScalarOccurrenceEquiv M hM ⟨x.1, x.2.1⟩ =
      Sum.inl ((finiteOccurrenceScalarEquiv M hM).symm x) := by
  simp [positiveScalarOccurrenceEquiv, positiveScalarSplitEquiv, x.2.2]

private theorem positiveScalarOccurrenceEquiv_apply_essential
    {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)] (hM : M.IsLeftBounded)
    (x : EssentialScalarOccurrences M) :
    positiveScalarOccurrenceEquiv M hM ⟨x.1, x.2.1⟩ =
      Sum.inr ((essentialOccurrenceScalarEquiv M hM).symm x) := by
  simp [positiveScalarOccurrenceEquiv, positiveScalarSplitEquiv, x.2.2]

/-- The canonical decorated occurrence diagram of a left-bounded pointwise
finite-dimensional persistence module. -/
noncomputable abbrev canonicalLeftBoundedPfdDiagram {k : Type u} [Field k]
    (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)] :
    LocallyFiniteDecoratedDiagram :=
  LocallyFiniteDecoratedDiagram.ofQModule
    (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))

noncomputable def matchingDatum_of_occurrenceMatching
    {k : Type u} [Field k]
    (M N : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)]
    [∀ t, FiniteDimensional k (N.obj t)]
    (hM : M.IsLeftBounded) (hN : N.IsLeftBounded)
    (ε : ℝ≥0)
    (μ : OccurrenceMatching
      (canonicalLeftBoundedPfdDiagram M).finiteOccurrences
      (canonicalLeftBoundedPfdDiagram N).finiteOccurrences
      (canonicalLeftBoundedPfdDiagram M).essentialOccurrences
      (canonicalLeftBoundedPfdDiagram N).essentialOccurrences)
    (hcost : LocallyFiniteDecoratedDiagram.matchingCost μ < (ε : ℝ≥0∞)) :
    IntervalMatching.MatchingDatum ε (scalarSupport M) (scalarSupport N) := by
  classical
  let D := canonicalLeftBoundedPfdDiagram M
  let E := canonicalLeftBoundedPfdDiagram N
  letI : DecidableEq D.finiteOccurrences := Classical.decEq _
  let eM := positiveScalarOccurrenceEquiv M hM
  let eN := positiveScalarOccurrenceEquiv N hN
  let forward : ScalarIndex M → Option (ScalarIndex N) := fun i =>
    if hi : PositiveScalarWidth M i then
      (tokenMatchingForward μ (eM ⟨i, hi⟩)).map (fun a => (eN.symm a).1)
    else none
  let backward : ScalarIndex N → Option (ScalarIndex M) := fun j =>
    if hj : PositiveScalarWidth N j then
      (tokenMatchingBackward μ (eN ⟨j, hj⟩)).map (fun a => (eM.symm a).1)
    else none
  have hεnn : (0 : ℝ≥0) < ε :=
    ENNReal.coe_lt_coe.mp (lt_of_le_of_lt bot_le hcost)
  have hε : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hεnn
  have hcostComponents := hcost
  simp only [LocallyFiniteDecoratedDiagram.matchingCost, max_lt_iff] at hcostComponents
  have hsourceTerm (i : (canonicalLeftBoundedPfdDiagram M).finiteOccurrences) :
      (match μ.finite i with
        | some j => finitePairCost
            ((canonicalLeftBoundedPfdDiagram M).finitePoint i)
            ((canonicalLeftBoundedPfdDiagram N).finitePoint j)
        | none => diagonalCost ((canonicalLeftBoundedPfdDiagram M).finitePoint i)) <
        (ε : ℝ≥0∞) :=
    (le_iSup (fun i : (canonicalLeftBoundedPfdDiagram M).finiteOccurrences => match μ.finite i with
      | some j => finitePairCost
          ((canonicalLeftBoundedPfdDiagram M).finitePoint i)
          ((canonicalLeftBoundedPfdDiagram N).finitePoint j)
      | none => diagonalCost ((canonicalLeftBoundedPfdDiagram M).finitePoint i)) i).trans_lt
        hcostComponents.1
  have htargetTerm (j : (canonicalLeftBoundedPfdDiagram N).finiteOccurrences) :
      (if ∃ i, μ.finite i = some j then 0 else
        diagonalCost ((canonicalLeftBoundedPfdDiagram N).finitePoint j)) <
        (ε : ℝ≥0∞) :=
    (le_iSup (fun j : (canonicalLeftBoundedPfdDiagram N).finiteOccurrences =>
      if ∃ i, μ.finite i = some j then 0 else
        diagonalCost ((canonicalLeftBoundedPfdDiagram N).finitePoint j)) j).trans_lt
        hcostComponents.2.1
  have hessentialTerm (b : (canonicalLeftBoundedPfdDiagram M).essentialOccurrences) :
      essentialPairCost ((canonicalLeftBoundedPfdDiagram M).essentialBirth b)
        ((canonicalLeftBoundedPfdDiagram N).essentialBirth (μ.essential b)) <
        (ε : ℝ≥0∞) :=
    (le_iSup (fun b : (canonicalLeftBoundedPfdDiagram M).essentialOccurrences =>
      essentialPairCost ((canonicalLeftBoundedPfdDiagram M).essentialBirth b)
        ((canonicalLeftBoundedPfdDiagram N).essentialBirth (μ.essential b))) b).trans_lt
        hcostComponents.2.2
  have hforwardSourceWidth {i j} (hij : forward i = some j) : PositiveScalarWidth M i := by
    unfold forward at hij
    by_cases hi : PositiveScalarWidth M i
    · simp only [dif_pos hi] at hij
      exact hi
    · simp [dif_neg hi] at hij
  have hforwardTargetWidth {i j} (hij : forward i = some j) : PositiveScalarWidth N j := by
    unfold forward at hij
    by_cases hi : PositiveScalarWidth M i
    · simp only [dif_pos hi] at hij
      cases hmap : tokenMatchingForward μ (eM ⟨i, hi⟩) with
      | none => simp [hmap] at hij
      | some a =>
        have hval : (eN.symm a).1 = j := by simpa [hmap] using hij
        rw [← hval]
        exact (eN.symm a).2
    · simp [dif_neg hi] at hij
  have hbackwardSourceWidth {j i} (hji : backward j = some i) :
      PositiveScalarWidth M i := by
    unfold backward at hji
    by_cases hj : PositiveScalarWidth N j
    · simp only [dif_pos hj] at hji
      cases hmap : tokenMatchingBackward μ (eN ⟨j, hj⟩) with
      | none => simp [hmap] at hji
      | some a =>
        have hval : (eM.symm a).1 = i := by simpa [hmap] using hji
        rw [← hval]
        exact (eM.symm a).2
    · simp [dif_neg hj] at hji
  have hmatches : ∀ i j, forward i = some j ↔ backward j = some i := by
    intro i j
    by_cases hi : PositiveScalarWidth M i
    · by_cases hj : PositiveScalarWidth N j
      · have hf : forward i =
            (tokenMatchingForward μ (eM ⟨i, hi⟩)).map (fun a => (eN.symm a).1) := by
          simp only [forward, dif_pos hi]
        have hb : backward j =
            (tokenMatchingBackward μ (eN ⟨j, hj⟩)).map (fun a => (eM.symm a).1) := by
          simp only [backward, dif_pos hj]
        rw [hf, hb]
        rw [optionMapSymmVal_eq_some_iff eN _ j hj,
          optionMapSymmVal_eq_some_iff eM _ i hi]
        exact tokenMatchingForward_backward_iff μ (eM ⟨i, hi⟩) (eN ⟨j, hj⟩)
      · constructor
        · intro hij
          exact (hj (hforwardTargetWidth hij)).elim
        · intro hji
          simp [backward, hj] at hji
    · constructor
      · intro hij
        simp [forward, hi] at hij
      · intro hji
        exact (hi (hbackwardSourceWidth hji)).elim
  have hforwardFinitePair {x : FiniteScalarOccurrences M}
      {y : FiniteScalarOccurrences N}
      (hxy : μ.finite ((finiteOccurrenceScalarEquiv M hM).symm x) =
        some ((finiteOccurrenceScalarEquiv N hN).symm y)) :
      forward x.1 = some y.1 := by
    have hactive : tokenMatchingForward μ
        (eM ⟨x.1, x.2.1⟩) = some (eN ⟨y.1, y.2.1⟩) := by
      rw [positiveScalarOccurrenceEquiv_apply_finite M hM x,
        positiveScalarOccurrenceEquiv_apply_finite N hN y]
      simp [tokenMatchingForward, hxy]
    have hshape : forward x.1 =
        (tokenMatchingForward μ (eM ⟨x.1, x.2.1⟩)).map (fun a => (eN.symm a).1) := by
      simp only [forward, dif_pos x.2.1]
    rw [hshape]
    exact (optionMapSymmVal_eq_some_iff eN _ y.1 y.2.1).2 hactive
  have hforwardEssentialPair {x : EssentialScalarOccurrences M}
      {y : EssentialScalarOccurrences N}
      (hxy : μ.essential ((essentialOccurrenceScalarEquiv M hM).symm x) =
        (essentialOccurrenceScalarEquiv N hN).symm y) :
      forward x.1 = some y.1 := by
    have hactive : tokenMatchingForward μ
        (eM ⟨x.1, x.2.1⟩) = some (eN ⟨y.1, y.2.1⟩) := by
      rw [positiveScalarOccurrenceEquiv_apply_essential M hM x,
        positiveScalarOccurrenceEquiv_apply_essential N hN y]
      simp [tokenMatchingForward, hxy]
    have hshape : forward x.1 =
        (tokenMatchingForward μ (eM ⟨x.1, x.2.1⟩)).map (fun a => (eN.symm a).1) := by
      simp only [forward, dif_pos x.2.1]
    rw [hshape]
    exact (optionMapSymmVal_eq_some_iff eN _ y.1 y.2.1).2 hactive
  refine ⟨forward, backward, hmatches, ?_, ?_, ?_⟩
  · intro i j hij
    have hwi := hforwardSourceWidth hij
    have hwj := hforwardTargetWidth hij
    have hactive : tokenMatchingForward μ (eM ⟨i, hwi⟩) =
        some (eN ⟨j, hwj⟩) := by
      have hf : forward i =
          (tokenMatchingForward μ (eM ⟨i, hwi⟩)).map (fun a => (eN.symm a).1) := by
        simp only [forward, dif_pos hwi]
      rw [hf] at hij
      exact (optionMapSymmVal_eq_some_iff eN _ j hwj).mp hij
    by_cases hdi : i.1.val.2 = infinityCut
    · by_cases hdj : j.1.val.2 = infinityCut
      · let x : EssentialScalarOccurrences M := ⟨i, ⟨hwi, hdi⟩⟩
        let y : EssentialScalarOccurrences N := ⟨j, ⟨hwj, hdj⟩⟩
        have hMsum : eM ⟨i, hwi⟩ = Sum.inr
            ((essentialOccurrenceScalarEquiv M hM).symm x) := by
          change positiveScalarOccurrenceEquiv M hM ⟨x.1, x.2.1⟩ = _
          exact positiveScalarOccurrenceEquiv_apply_essential M hM x
        have hNsum : eN ⟨j, hwj⟩ = Sum.inr
            ((essentialOccurrenceScalarEquiv N hN).symm y) := by
          change positiveScalarOccurrenceEquiv N hN ⟨y.1, y.2.1⟩ = _
          exact positiveScalarOccurrenceEquiv_apply_essential N hN y
        have htoken : μ.essential ((essentialOccurrenceScalarEquiv M hM).symm x) =
            (essentialOccurrenceScalarEquiv N hN).symm y := by
          rw [hMsum, hNsum] at hactive
          simpa [tokenMatchingForward] using hactive
        have hcostTerm := hessentialTerm ((essentialOccurrenceScalarEquiv M hM).symm x)
        rw [htoken] at hcostTerm
        have hbirthReal :
            |cutEndpoint x.1.1.val.1 - cutEndpoint y.1.1.val.1| < (ε : ℝ) := by
          change ENNReal.ofReal |D.essentialBirth ((essentialOccurrenceScalarEquiv M hM).symm x) -
            E.essentialBirth ((essentialOccurrenceScalarEquiv N hN).symm y)| < _ at hcostTerm
          rw [essentialScalar_birth_eq M hM x,
            essentialScalar_birth_eq N hN y] at hcostTerm
          exact (ENNReal.ofReal_lt_coe_iff (abs_nonneg _)).mp hcostTerm
        obtain ⟨a, b, hab⟩ := essentialScalar_birthCell M hM x
        obtain ⟨c, d, hcd⟩ := essentialScalar_birthCell N hN y
        have hforward : cutEndpoint y.1.1.val.1 < cutEndpoint x.1.1.val.1 + (ε : ℝ) := by
          have := (abs_lt.mp hbirthReal)
          linarith
        have hbackward : cutEndpoint x.1.1.val.1 < cutEndpoint y.1.1.val.1 + (ε : ℝ) := by
          have := (abs_lt.mp hbirthReal)
          linarith
        exact ⟨by
            simpa [scalarSupport, hdi, hdj] using
              directedClose_cutSupportRay_of_birth_bounds ⟨a, b, hab⟩
                ⟨c, d, hcd⟩ hforward,
          by
            simpa [scalarSupport, hdi, hdj] using
              directedClose_cutSupportRay_of_birth_bounds ⟨c, d, hcd⟩
                ⟨a, b, hab⟩ hbackward⟩
      · have hfalse : tokenMatchingForward μ (eM ⟨i, hwi⟩) ≠
            some (eN ⟨j, hwj⟩) := by
          let x : EssentialScalarOccurrences M := ⟨i, ⟨hwi, hdi⟩⟩
          let y : FiniteScalarOccurrences N := ⟨j, ⟨hwj, hdj⟩⟩
          have hMsum : eM ⟨i, hwi⟩ = Sum.inr
              ((essentialOccurrenceScalarEquiv M hM).symm x) := by
            change positiveScalarOccurrenceEquiv M hM ⟨x.1, x.2.1⟩ = _
            exact positiveScalarOccurrenceEquiv_apply_essential M hM x
          have hNsum : eN ⟨j, hwj⟩ = Sum.inl
              ((finiteOccurrenceScalarEquiv N hN).symm y) := by
            change positiveScalarOccurrenceEquiv N hN ⟨y.1, y.2.1⟩ = _
            exact positiveScalarOccurrenceEquiv_apply_finite N hN y
          rw [hMsum, hNsum]
          simp [tokenMatchingForward]
        exact (hfalse hactive).elim
    · by_cases hdj : j.1.val.2 = infinityCut
      · have hfalse : tokenMatchingForward μ (eM ⟨i, hwi⟩) ≠
            some (eN ⟨j, hwj⟩) := by
          let x : FiniteScalarOccurrences M := ⟨i, ⟨hwi, hdi⟩⟩
          let y : EssentialScalarOccurrences N := ⟨j, ⟨hwj, hdj⟩⟩
          have hMsum : eM ⟨i, hwi⟩ = Sum.inl
              ((finiteOccurrenceScalarEquiv M hM).symm x) := by
            change positiveScalarOccurrenceEquiv M hM ⟨x.1, x.2.1⟩ = _
            exact positiveScalarOccurrenceEquiv_apply_finite M hM x
          have hNsum : eN ⟨j, hwj⟩ = Sum.inr
              ((essentialOccurrenceScalarEquiv N hN).symm y) := by
            change positiveScalarOccurrenceEquiv N hN ⟨y.1, y.2.1⟩ = _
            exact positiveScalarOccurrenceEquiv_apply_essential N hN y
          rw [hMsum, hNsum]
          simp [tokenMatchingForward]
        exact (hfalse hactive).elim
      · let x : FiniteScalarOccurrences M := ⟨i, ⟨hwi, hdi⟩⟩
        let y : FiniteScalarOccurrences N := ⟨j, ⟨hwj, hdj⟩⟩
        have hMsum : eM ⟨i, hwi⟩ = Sum.inl
            ((finiteOccurrenceScalarEquiv M hM).symm x) := by
          change positiveScalarOccurrenceEquiv M hM ⟨x.1, x.2.1⟩ = _
          exact positiveScalarOccurrenceEquiv_apply_finite M hM x
        have hNsum : eN ⟨j, hwj⟩ = Sum.inl
            ((finiteOccurrenceScalarEquiv N hN).symm y) := by
          change positiveScalarOccurrenceEquiv N hN ⟨y.1, y.2.1⟩ = _
          exact positiveScalarOccurrenceEquiv_apply_finite N hN y
        have htoken : μ.finite ((finiteOccurrenceScalarEquiv M hM).symm x) =
            some ((finiteOccurrenceScalarEquiv N hN).symm y) := by
          rw [hMsum, hNsum] at hactive
          simpa [tokenMatchingForward] using hactive
        have hcostTerm := hsourceTerm ((finiteOccurrenceScalarEquiv M hM).symm x)
        rw [htoken] at hcostTerm
        have hcostReal :
            max
                |cutEndpoint x.1.1.val.1 - cutEndpoint y.1.1.val.1|
                |cutEndpoint x.1.1.val.2 - cutEndpoint y.1.1.val.2| < (ε : ℝ) := by
          change ENNReal.ofReal (max
            |(D.finitePoint ((finiteOccurrenceScalarEquiv M hM).symm x)).1 -
              (E.finitePoint ((finiteOccurrenceScalarEquiv N hN).symm y)).1|
            |(D.finitePoint ((finiteOccurrenceScalarEquiv M hM).symm x)).2 -
              (E.finitePoint ((finiteOccurrenceScalarEquiv N hN).symm y)).2|) < _ at hcostTerm
          rw [finiteScalar_point_eq M hM x,
            finiteScalar_point_eq N hN y] at hcostTerm
          exact (ENNReal.ofReal_lt_coe_iff (by positivity)).mp hcostTerm
        obtain ⟨a, b, c, d, hbx, hdx⟩ := finiteScalar_cutCells M hM x
        obtain ⟨a', b', c', d', hby, hdy⟩ := finiteScalar_cutCells N hN y
        have hBirthXY : cutEndpoint y.1.1.val.1 <
            cutEndpoint x.1.1.val.1 + (ε : ℝ) := by
          have := (abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hcostReal))
          linarith
        have hBirthYX : cutEndpoint x.1.1.val.1 <
            cutEndpoint y.1.1.val.1 + (ε : ℝ) := by
          have := (abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hcostReal))
          linarith
        have hDeathXY : cutEndpoint y.1.1.val.2 <
            cutEndpoint x.1.1.val.2 + (ε : ℝ) := by
          have := (abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hcostReal))
          linarith
        have hDeathYX : cutEndpoint x.1.1.val.2 <
            cutEndpoint y.1.1.val.2 + (ε : ℝ) := by
          have := (abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hcostReal))
          linarith
        exact ⟨directedClose_cutSupport_of_endpoint_bounds ⟨a, b, hbx⟩
            ⟨c, d, hdx⟩ ⟨a', b', hby⟩ ⟨c', d', hdy⟩
            hBirthXY hDeathXY hDeathYX,
          directedClose_cutSupport_of_endpoint_bounds ⟨a', b', hby⟩
            ⟨c', d', hdy⟩ ⟨a, b, hbx⟩ ⟨c, d, hdx⟩
            hBirthYX hDeathYX hDeathXY⟩
  · intro i hiNone
    by_cases hwidth : PositiveScalarWidth M i
    · by_cases hInf : i.1.val.2 = infinityCut
      · have hnever : forward i ≠ none := by
          let x : EssentialScalarOccurrences M := ⟨i, ⟨hwidth, hInf⟩⟩
          have hsum : eM ⟨i, hwidth⟩ = Sum.inr
              ((essentialOccurrenceScalarEquiv M hM).symm x) := by
            change positiveScalarOccurrenceEquiv M hM ⟨x.1, x.2.1⟩ = _
            exact positiveScalarOccurrenceEquiv_apply_essential M hM x
          have hshape : forward i =
              (tokenMatchingForward μ (eM ⟨i, hwidth⟩)).map (fun a => (eN.symm a).1) := by
            simp only [forward, dif_pos hwidth]
          rw [hshape, hsum]
          simp [tokenMatchingForward]
        exact (hnever hiNone).elim
      · let x : FiniteScalarOccurrences M := ⟨i, ⟨hwidth, hInf⟩⟩
        let token := (finiteOccurrenceScalarEquiv M hM).symm x
        have hμnone : μ.finite token = none := by
          cases hμ : μ.finite token with
          | none => rfl
          | some target =>
            let y : FiniteScalarOccurrences N := finiteOccurrenceScalarEquiv N hN target
            have hpair : μ.finite token = some ((finiteOccurrenceScalarEquiv N hN).symm y) := by
              rw [hμ]
              simp [y]
            have hmatch := hforwardFinitePair hpair
            have : forward i = some y.1 := by
              simpa [token, x] using hmatch
            simp [hiNone] at this
        have hcostTerm := hsourceTerm token
        rw [hμnone] at hcostTerm
        have hdiagReal :
            |cutEndpoint x.1.1.val.2 - cutEndpoint x.1.1.val.1| / 2 < (ε : ℝ) := by
          have hcostENN : ENNReal.ofReal
              (|(D.finitePoint token).2 - (D.finitePoint token).1| / 2) <
                (ε : ℝ≥0∞) := by
            simpa only [diagonalCost] using hcostTerm
          have hcostENN' : ENNReal.ofReal
              (|cutEndpoint x.1.1.val.2 - cutEndpoint x.1.1.val.1| / 2) <
                (ε : ℝ≥0∞) := by
            rw [finiteScalar_point_eq M hM x] at hcostENN
            exact hcostENN
          exact (ENNReal.ofReal_lt_coe_iff (by positivity)).mp hcostENN'
        obtain ⟨a, b, c, d, hbx, hdx⟩ := finiteScalar_cutCells M hM x
        have hOrder := finiteScalar_endpoint_order M hM x
        intro t ht ht2
        have htIcc := support_subset_Icc_cutEndpoint_of_mem_cutCell ⟨a, b, hbx⟩
          ⟨c, d, hdx⟩ ht
        have hwidthLt : cutEndpoint x.1.1.val.2 - cutEndpoint x.1.1.val.1 <
            2 * (ε : ℝ) := by
          have habs := abs_of_pos (sub_pos.mpr hOrder)
          linarith [hdiagReal]
        have : t + (ε : ℝ) + (ε : ℝ) ≤ cutEndpoint x.1.1.val.2 := by
          exact (support_subset_Icc_cutEndpoint_of_mem_cutCell ⟨a, b, hbx⟩
            ⟨c, d, hdx⟩ ht2).2
        have htlo := htIcc.1
        linarith
    · intro t ht ht2
      apply hwidth
      exact ⟨t, t + (ε : ℝ) + (ε : ℝ), by linarith [hε], ht, ht2⟩
  · intro j hjNone
    by_cases hwidth : PositiveScalarWidth N j
    · by_cases hInf : j.1.val.2 = infinityCut
      · have hnever : backward j ≠ none := by
          let y : EssentialScalarOccurrences N := ⟨j, ⟨hwidth, hInf⟩⟩
          have hsum : eN ⟨j, hwidth⟩ = Sum.inr
              ((essentialOccurrenceScalarEquiv N hN).symm y) := by
            change positiveScalarOccurrenceEquiv N hN ⟨y.1, y.2.1⟩ = _
            exact positiveScalarOccurrenceEquiv_apply_essential N hN y
          have hshape : backward j =
              (tokenMatchingBackward μ (eN ⟨j, hwidth⟩)).map (fun a => (eM.symm a).1) := by
            simp only [backward, dif_pos hwidth]
          rw [hshape, hsum]
          simp [tokenMatchingBackward]
        exact (hnever hjNone).elim
      · let y : FiniteScalarOccurrences N := ⟨j, ⟨hwidth, hInf⟩⟩
        let token := (finiteOccurrenceScalarEquiv N hN).symm y
        have hNoPred : ¬ ∃ i : D.finiteOccurrences, μ.finite i = some token := by
          intro hex
          obtain ⟨source, hsource⟩ := hex
          let x : FiniteScalarOccurrences M := finiteOccurrenceScalarEquiv M hM source
          have hpair : μ.finite ((finiteOccurrenceScalarEquiv M hM).symm x) =
              some ((finiteOccurrenceScalarEquiv N hN).symm y) := by
            simpa [x, token] using hsource
          have hmatch := hforwardFinitePair hpair
          have hback := (hmatches x.1 y.1).mp hmatch
          simpa [y, hjNone] using hback
        have hcostTerm := htargetTerm token
        rw [if_neg hNoPred] at hcostTerm
        have hdiagReal :
            |cutEndpoint y.1.1.val.2 - cutEndpoint y.1.1.val.1| / 2 < (ε : ℝ) := by
          have hcostENN : ENNReal.ofReal
              (|(E.finitePoint token).2 - (E.finitePoint token).1| / 2) <
                (ε : ℝ≥0∞) := by
            simpa only [diagonalCost] using hcostTerm
          have hcostENN' : ENNReal.ofReal
              (|cutEndpoint y.1.1.val.2 - cutEndpoint y.1.1.val.1| / 2) <
                (ε : ℝ≥0∞) := by
            rw [finiteScalar_point_eq N hN y] at hcostENN
            exact hcostENN
          exact (ENNReal.ofReal_lt_coe_iff (by positivity)).mp hcostENN'
        obtain ⟨a, b, c, d, hby, hdy⟩ := finiteScalar_cutCells N hN y
        have hOrder := finiteScalar_endpoint_order N hN y
        intro t ht ht2
        have htIcc := support_subset_Icc_cutEndpoint_of_mem_cutCell ⟨a, b, hby⟩
          ⟨c, d, hdy⟩ ht
        have hwidthLt : cutEndpoint y.1.1.val.2 - cutEndpoint y.1.1.val.1 <
            2 * (ε : ℝ) := by
          have habs := abs_of_pos (sub_pos.mpr hOrder)
          linarith [hdiagReal]
        have : t + (ε : ℝ) + (ε : ℝ) ≤ cutEndpoint y.1.1.val.2 := by
          exact (support_subset_Icc_cutEndpoint_of_mem_cutCell ⟨a, b, hby⟩
            ⟨c, d, hdy⟩ ht2).2
        have htlo := htIcc.1
        linarith
    · intro t ht ht2
      apply hwidth
      exact ⟨t, t + (ε : ℝ) + (ε : ℝ), by linarith [hε], ht, ht2⟩

end TDA.Persistence
