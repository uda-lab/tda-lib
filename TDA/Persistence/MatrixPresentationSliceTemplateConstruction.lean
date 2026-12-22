import TDA.Persistence.MatrixPresentationEndpointSupport
import TDA.Persistence.MatrixPresentationSliceTemplateBase
import TDA.Persistence.DiagramMap

set_option autoImplicit false

universe u

namespace TDA.Persistence.MatrixPresentation.Internal

open scoped Classical

variable {k : Type u} [Field k] {g r : ℕ}

private noncomputable def barcodeBirthLabel (X : MatrixPresentation k ℝ g r)
    (z : {z // z ∈ X.ordinaryBarcode.points}) : Fin g :=
  Classical.choose (X.ordinaryBarcode_endpoint_labels z.1 z.2).1

private theorem barcodeBirthLabel_spec (X : MatrixPresentation k ℝ g r)
    (z : {z // z ∈ X.ordinaryBarcode.points}) :
    z.1.1 = X.generatorGrade (barcodeBirthLabel X z) :=
  Classical.choose_spec (X.ordinaryBarcode_endpoint_labels z.1 z.2).1

private noncomputable def barcodeRelationLabel (X : MatrixPresentation k ℝ g r)
    (z : {z // z ∈ X.ordinaryBarcode.points}) (hz : z.1.2 ≠ ⊤) : Fin r :=
  Classical.choose ((X.ordinaryBarcode_endpoint_labels z.1 z.2).2.resolve_left hz)

private theorem barcodeRelationLabel_spec (X : MatrixPresentation k ℝ g r)
    (z : {z // z ∈ X.ordinaryBarcode.points}) (hz : z.1.2 ≠ ⊤) :
    z.1.2 = (X.relationGrade (barcodeRelationLabel X z hz) : WithTop ℝ) :=
  Classical.choose_spec ((X.ordinaryBarcode_endpoint_labels z.1 z.2).2.resolve_left hz)

private noncomputable def barcodePointTag (X : MatrixPresentation k ℝ g r)
    (z : {z // z ∈ X.ordinaryBarcode.points}) : Sum (Fin g × Fin r) (Fin g) :=
  if hz : z.1.2 = ⊤ then
    .inr (barcodeBirthLabel X z)
  else
    .inl (barcodeBirthLabel X z, barcodeRelationLabel X z hz)

private noncomputable def sliceTokenEndpoint
    (Y : MatrixPresentation k (Fin 2 → ℝ) g r) (L : PositiveAffineLine 2) :
    Sum (Fin g × Fin r) (Fin g) → ℝ × WithTop ℝ
  | .inl (j, i) =>
      (L.entrance (Y.generatorGrade j),
        (L.entrance (Y.relationGrade i) : WithTop ℝ))
  | .inr j => (L.entrance (Y.generatorGrade j), ⊤)

private theorem filterMap_sum_map {α β γ : Type*}
    (s : Multiset (Sum α β)) (f : α → γ) (g : β → γ) :
    s.map (Sum.elim f g) =
      s.filterMap (fun z => match z with
        | .inl a => some (f a)
        | .inr _ => none) +
      s.filterMap (fun z => match z with
        | .inl _ => none
        | .inr b => some (g b)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
      cases z <;> simp [ih, add_assoc, add_comm, add_left_comm]

private theorem filterMap_ite_eq_map {α β : Type*} (s : Multiset α)
    (p : α → Prop) [DecidablePred p] (f : α → β)
    (hp : ∀ x ∈ s, p x) :
    s.filterMap (fun x => if h : p x then some (f x) else none) = s.map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
      have hx : p x := hp x (by simp)
      have hs : ∀ y ∈ s, p y := fun y hy => hp y (by simp [hy])
      have hfx : (if h : p x then some (f x) else none) = some (f x) := by
        simp [hx]
      rw [Multiset.filterMap_cons_some
        (fun y => if h : p y then some (f y) else none) x s hfx]
      rw [Multiset.map_cons, ih hs]

/-- Choose one label tag for each barcode occurrence, keeping repeated endpoints
as distinct multiset occurrences. -/
noncomputable def sliceTemplateOfOrdinaryBarcode (X : MatrixPresentation k ℝ g r) :
    MatrixPresentation.SliceBarcodeTemplate g r := by
  classical
  let tags := X.ordinaryBarcode.points.attach.map (barcodePointTag X)
  exact ⟨
    tags.filterMap (fun z => match z with
      | .inl e => some e
      | .inr _ => none),
    tags.filterMap (fun z => match z with
      | .inl _ => none
      | .inr j => some j)⟩

/-- Every finite label token is strictly ordered at the line from which its
barcode occurrence was selected. -/
theorem sliceTemplateOfOrdinaryBarcode_finite_positive
    (X : MatrixPresentation k ℝ g r) (hX : X.ordinaryBarcode.IsPositive)
    (e : Fin g × Fin r)
    (he : e ∈ (sliceTemplateOfOrdinaryBarcode X).finiteTokens) :
    X.generatorGrade e.1 < X.relationGrade e.2 := by
  classical
  rcases (Multiset.mem_filterMap _ _).mp he with ⟨tag, htag, hfilter⟩
  obtain ⟨z, hz, htagEq⟩ := Multiset.mem_map.mp htag
  rw [← htagEq] at hfilter
  cases hpoint : barcodePointTag X z with
  | inr j => simp [hpoint] at hfilter
  | inl pair =>
      simp [hpoint] at hfilter
      have hd : z.1.2 ≠ ⊤ := by
        intro hd
        simp [barcodePointTag, hd] at hpoint
      have hlabels :
          (barcodeBirthLabel X z, barcodeRelationLabel X z hd) = pair := by
        simpa [barcodePointTag, hd] using hpoint
      have hpair : (barcodeBirthLabel X z, barcodeRelationLabel X z hd) = e :=
        hlabels.trans hfilter
      rcases e with ⟨j, i⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hpositive := hX z.1 z.2
      rw [barcodeBirthLabel_spec X z, barcodeRelationLabel_spec X z hd] at hpositive
      exact WithTop.coe_lt_coe.mp hpositive

/-- Evaluating the selected labels recovers each source occurrence whenever
the finite label pair remains strictly ordered on the line. -/
theorem sliceTemplateOfOrdinaryBarcode_points
    (X : MatrixPresentation k ℝ g r)
    (φ : ℝ ≃o ℝ) (Y : MatrixPresentation k (Fin 2 → ℝ) g r)
    (L : PositiveAffineLine 2)
    (hg : ∀ j, L.entrance (Y.generatorGrade j) = φ (X.generatorGrade j))
    (hr : ∀ i, L.entrance (Y.relationGrade i) = φ (X.relationGrade i))
    (hstrict : ∀ e ∈ (sliceTemplateOfOrdinaryBarcode X).finiteTokens,
      L.entrance (Y.generatorGrade e.1) < L.entrance (Y.relationGrade e.2)) :
    ((sliceTemplateOfOrdinaryBarcode X).toDiagram Y L).points =
      (X.ordinaryBarcode.map φ.toOrderEmbedding).points := by
  classical
  let tags := X.ordinaryBarcode.points.attach.map (barcodePointTag X)
  let T := sliceTemplateOfOrdinaryBarcode X
  let finitePoint : Fin g × Fin r → ℝ × WithTop ℝ := fun e =>
    (L.entrance (Y.generatorGrade e.1),
      (L.entrance (Y.relationGrade e.2) : WithTop ℝ))
  let essentialPoint : Fin g → ℝ × WithTop ℝ := fun j =>
    (L.entrance (Y.generatorGrade j), ⊤)
  have hfinite : T.finiteTokens.filterMap (fun e =>
      if h : L.entrance (Y.generatorGrade e.1) < L.entrance (Y.relationGrade e.2)
      then some (finitePoint e) else none) = T.finiteTokens.map finitePoint := by
    apply filterMap_ite_eq_map
    exact hstrict
  have htagEndpoint (z : {z // z ∈ X.ordinaryBarcode.points}) :
      Sum.elim finitePoint essentialPoint (barcodePointTag X z) =
        (φ z.1.1, WithTop.map φ.toOrderEmbedding z.1.2) := by
    rcases z with ⟨⟨b, d⟩, hz⟩
    let z' : {z // z ∈ X.ordinaryBarcode.points} := ⟨(b, d), hz⟩
    have hb : b = X.generatorGrade (barcodeBirthLabel X z') :=
      barcodeBirthLabel_spec X z'
    change Sum.elim finitePoint essentialPoint
      (barcodePointTag X ⟨(b, d), hz⟩) =
        (φ b, WithTop.map φ.toOrderEmbedding d)
    by_cases hd : d = ⊤
    · simp only [barcodePointTag, dif_pos hd, Sum.elim_inr]
      apply Prod.ext
      · change L.entrance (Y.generatorGrade (barcodeBirthLabel X z')) =
          φ b
        rw [hg]
        exact congrArg φ hb.symm
      · simp [essentialPoint, hd]
    · have hrel : d = (X.relationGrade (barcodeRelationLabel X z' hd) : WithTop ℝ) :=
        barcodeRelationLabel_spec X z' hd
      simp only [barcodePointTag, dif_neg hd, Sum.elim_inl]
      apply Prod.ext
      · change L.entrance (Y.generatorGrade (barcodeBirthLabel X z')) = φ b
        rw [hg]
        exact congrArg φ hb.symm
      · change (L.entrance (Y.relationGrade (barcodeRelationLabel X z' hd)) : WithTop ℝ) =
          WithTop.map φ.toOrderEmbedding d
        rw [hr]
        simp [hrel]
  calc
    _ = T.finiteTokens.map finitePoint + T.essentialLabels.map essentialPoint := by
      change T.finiteTokens.filterMap (fun e =>
          if h : L.entrance (Y.generatorGrade e.1) < L.entrance (Y.relationGrade e.2)
          then some (finitePoint e) else none) +
        T.essentialLabels.map essentialPoint = _
      rw [hfinite]
    _ = tags.map (Sum.elim finitePoint essentialPoint) := by
      dsimp [T, sliceTemplateOfOrdinaryBarcode, tags]
      rw [Multiset.map_filterMap, Multiset.map_filterMap]
      have hfiniteMap :
          (fun z : Sum (Fin g × Fin r) (Fin g) =>
            Option.map finitePoint (match z with
              | .inl e => some e
              | .inr _ => none)) =
          (fun z => match z with
            | .inl e => some (finitePoint e)
            | .inr _ => none) := by
        funext z
        cases z <;> rfl
      have hessentialMap :
          (fun z : Sum (Fin g × Fin r) (Fin g) =>
            Option.map essentialPoint (match z with
              | .inl _ => none
              | .inr j => some j)) =
          (fun z => match z with
            | .inl _ => none
            | .inr j => some (essentialPoint j)) := by
        funext z
        cases z <;> rfl
      rw [hfiniteMap, hessentialMap]
      change tags.filterMap (fun z => match z with
          | .inl e => some (finitePoint e)
          | .inr _ => none) +
        tags.filterMap (fun z => match z with
          | .inl _ => none
          | .inr j => some (essentialPoint j)) =
        tags.map (Sum.elim finitePoint essentialPoint)
      induction tags using Multiset.induction_on with
      | empty => simp
      | @cons z tags ih =>
          cases z <;> simp [Multiset.filterMap_cons, ih] <;> ac_rfl
    _ = (X.ordinaryBarcode.map φ.toOrderEmbedding).points := by
      rw [Diagram.map_points]
      rw [Multiset.map_map]
      have hfun : Sum.elim finitePoint essentialPoint ∘ barcodePointTag X =
          (fun z => (φ z.1.1, WithTop.map φ.toOrderEmbedding z.1.2)) := by
        funext z
        exact htagEndpoint z
      rw [hfun]
      exact Multiset.attach_map_val' X.ordinaryBarcode.points
        (fun p => (φ p.1, WithTop.map φ.toOrderEmbedding p.2))

end TDA.Persistence.MatrixPresentation.Internal
