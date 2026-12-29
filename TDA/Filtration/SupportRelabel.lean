import TDA.Filtration.FilterFunction
import Mathlib.Order.WithBot

set_option autoImplicit false

universe u v w

namespace TDA.Filtration

open TDA.Simplicial

noncomputable section

private local instance supportRelabelDecidableEq (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type u} {α : Type w} [LinearOrder α]

/-- The finite set of vertices that occur in a face of `K`. -/
def usedVertices (K : PreAbstractSimplicialComplex V) [Fintype (TotalFace K)] : Finset V :=
  Finset.univ.biUnion fun s : TotalFace K => s.val

abbrev usedVertexType (K : PreAbstractSimplicialComplex V) [Fintype (TotalFace K)] :=
  {x : V // x ∈ usedVertices K}

instance instFintypeUsedVertexType (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] : Fintype (usedVertexType K) :=
  Fintype.ofFinset (usedVertices K) (fun _ => Iff.rfl)

private noncomputable def usedVertexEquiv (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] : usedVertexType K ≃ Fin (Fintype.card (usedVertexType K)) :=
  Fintype.equivFin (usedVertexType K)

/-- A vertex of a face is a used vertex. -/
theorem mem_usedVertices_of_face {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] {s : Finset V} (hs : s ∈ K) {x : V} (hx : x ∈ s) :
    x ∈ usedVertices K := by
  unfold usedVertices
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨⟨s, hs⟩, hx⟩

/-- The used vertices are exactly the vertices of the faces. -/
theorem mem_usedVertices_iff {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
    {x : V} : x ∈ usedVertices K ↔ ∃ s ∈ K, x ∈ s := by
  refine ⟨fun hx => ?_, fun ⟨_, hs, hx⟩ => mem_usedVertices_of_face hs hx⟩
  obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp hx
  exact ⟨s.val, s.property, hxs⟩

/-- Label used vertices by a finite ordered support in the requested universe.
Vertices outside the support are sent to the extra bottom label. -/
noncomputable def supportLabel (K : PreAbstractSimplicialComplex V) [Fintype (TotalFace K)]
    (x : V) : ULift.{v} (WithBot (Fin (Fintype.card (usedVertexType K)))) :=
  ULift.up <|
    if hx : x ∈ usedVertices K then (usedVertexEquiv K ⟨x, hx⟩ : WithBot _) else ⊥

/-- Distinct used vertices have distinct labels. -/
theorem supportLabel_injOn (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] : Set.InjOn (supportLabel.{u, v} K) (↑(usedVertices K)) := by
  intro x hx y hy hxy
  have hx' : x ∈ usedVertices K := by simpa using hx
  have hy' : y ∈ usedVertices K := by simpa using hy
  have hsome : (usedVertexEquiv K ⟨x, hx⟩ : WithBot (Fin (Fintype.card (usedVertexType K)))) =
      (usedVertexEquiv K ⟨y, hy⟩ : WithBot (Fin (Fintype.card (usedVertexType K)))) := by
    simpa only [supportLabel, dite_eq_left hx', dite_eq_left hy'] using
      congrArg ULift.down hxy
  have hidx := WithBot.coe_injective hsome
  have hsub : (⟨x, hx⟩ : usedVertexType K) = ⟨y, hy⟩ :=
    (usedVertexEquiv K).injective hidx
  exact congrArg Subtype.val hsub

/-- The complex obtained by internally relabelling only the vertices used by its faces. -/
noncomputable def supportComplex (K : PreAbstractSimplicialComplex V) [Fintype (TotalFace K)] :
    PreAbstractSimplicialComplex (ULift.{v} (WithBot (Fin (Fintype.card (usedVertexType K))))) :=
  PreAbstractSimplicialComplex.map K (supportLabel.{u, v} K)

private theorem supportLabel_image_injective {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] {s t : TotalFace K}
    (h : s.val.image (supportLabel.{u, v} K) = t.val.image (supportLabel.{u, v} K)) :
    s = t := by
  apply Subtype.ext
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hxs := mem_usedVertices_of_face s.property hx
    have hmem : supportLabel.{u, v} K x ∈ t.val.image (supportLabel.{u, v} K) := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hmem
    have hxy' := supportLabel_injOn (K := K) hxs
      (mem_usedVertices_of_face t.property hy) hxy.symm
    simpa [hxy'] using hy
  · intro hx
    have htx := mem_usedVertices_of_face t.property hx
    have hmem : supportLabel.{u, v} K x ∈ s.val.image (supportLabel.{u, v} K) := by
      rw [h]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hmem
    have hxy' := supportLabel_injOn (K := K)
      (mem_usedVertices_of_face s.property hy) htx hxy
    simpa [hxy'] using hy

/-- Every face corresponds to exactly its relabelled support face. -/
noncomputable def totalFaceRelabelEquiv (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] : TotalFace K ≃ TotalFace (supportComplex.{u, v} K) := by
  let F : TotalFace K → TotalFace (supportComplex.{u, v} K) := fun s =>
    ⟨s.val.image (supportLabel.{u, v} K), by
      change s.val.image (supportLabel.{u, v} K) ∈
        (fun t : Finset V => t.image (supportLabel.{u, v} K)) '' K.faces
      exact Set.mem_image_of_mem _ s.property⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro s t h
    apply supportLabel_image_injective (K := K)
    exact congrArg Subtype.val h
  · intro t
    have ht := t.property
    change t.val ∈ (fun s : Finset V => s.image (supportLabel.{u, v} K)) '' K.faces at ht
    simp only [Set.mem_image] at ht
    rcases ht with ⟨s, hs, hst⟩
    exact ⟨⟨s, hs⟩, Subtype.ext hst⟩

/-- The equivalence sends a face to the image of its vertices under `supportLabel`. -/
@[simp] theorem totalFaceRelabelEquiv_val {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] (s : TotalFace K) :
    (totalFaceRelabelEquiv.{u, v} K s).val = s.val.image (supportLabel.{u, v} K) := rfl

/-- A vertex lies in a face exactly when its label lies in the relabelled face. A vertex outside
the support has the bottom label, which occurs in no relabelled face. -/
theorem supportLabel_mem_totalFaceRelabelEquiv_iff {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] {s : TotalFace K} {x : V} :
    supportLabel.{u, v} K x ∈ (totalFaceRelabelEquiv.{u, v} K s).val ↔ x ∈ s.val := by
  rw [totalFaceRelabelEquiv_val, Finset.mem_image]
  refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  have hyK := mem_usedVertices_of_face s.property hy
  by_cases hx : x ∈ usedVertices K
  · exact supportLabel_injOn K hyK hx hyx ▸ hy
  · have hdown := congrArg ULift.down hyx
    simp [supportLabel, hyK, hx] at hdown

/-- The support complex has a finite total face type, enumerated by the original faces. -/
noncomputable instance instFintypeTotalFaceSupportComplex (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] : Fintype (TotalFace (supportComplex.{u, v} K)) :=
  Fintype.ofEquiv (TotalFace K) (totalFaceRelabelEquiv.{u, v} K)

/-- Support relabelling preserves the number of vertices in every face. -/
theorem totalFaceRelabel_card {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
    (s : TotalFace K) : (totalFaceRelabelEquiv.{u, v} K s).val.card = s.val.card := by
  change (s.val.image (supportLabel.{u, v} K)).card = s.val.card
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact supportLabel_injOn (K := K)
    (mem_usedVertices_of_face s.property hx) (mem_usedVertices_of_face s.property hy) hxy

private theorem totalFaceRelabel_subset_reflect {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] {s t : TotalFace K}
    (h : (totalFaceRelabelEquiv.{u, v} K s).val ⊆
      (totalFaceRelabelEquiv.{u, v} K t).val) :
    s.val ⊆ t.val := by
  intro x hx
  have hxused := mem_usedVertices_of_face s.property hx
  have hmem : supportLabel.{u, v} K x ∈ (totalFaceRelabelEquiv.{u, v} K t).val :=
    h (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hmem
  have hxy' := supportLabel_injOn (K := K) hxused
    (mem_usedVertices_of_face t.property hy) hxy.symm
  simpa [hxy'] using hy

/-- Support relabelling preserves and reflects inclusion between faces. -/
theorem totalFaceRelabel_subset_iff {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] (s t : TotalFace K) :
    (totalFaceRelabelEquiv.{u, v} K s).val ⊆
      (totalFaceRelabelEquiv.{u, v} K t).val ↔
      s.val ⊆ t.val := by
  constructor
  · exact totalFaceRelabel_subset_reflect (K := K)
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y, h hy, hxy⟩

namespace FilterFunction

variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]

/-- Transfer a face filter to the internally relabelled support complex. -/
noncomputable def toSupport (f : FilterFunction K α) :
    FilterFunction (supportComplex.{u, v} K) α where
  value s := f.value ((totalFaceRelabelEquiv.{u, v} K).symm s)
  mono := by
    intro τ σ h
    apply f.mono
    let e := totalFaceRelabelEquiv.{u, v} K
    have h' : (e (e.symm τ)).val ⊆ (e (e.symm σ)).val := by
      simpa only [e.apply_symm_apply] using h
    exact (totalFaceRelabel_subset_iff (K := K) (e.symm τ) (e.symm σ)).1 h'

/-- The support filter has exactly the original value on each corresponding face. -/
@[simp] theorem toSupport_value (f : FilterFunction K α) (s : TotalFace K) :
    (f.toSupport.{u, v, w}).value (totalFaceRelabelEquiv.{u, v} K s) = f.value s := by
  simp [toSupport]

/-- A face is in a support sublevel exactly when its original face is in the same sublevel. -/
theorem toSupport_mem_sublevel_iff (f : FilterFunction K α) (r : α) (s : TotalFace K) :
    (totalFaceRelabelEquiv.{u, v} K s).val ∈ (f.toSupport.{u, v, w}).sublevel r ↔
      s.val ∈ f.sublevel r := by
  rw [FilterFunction.mem_sublevel_iff_of_mem, FilterFunction.mem_sublevel_iff_of_mem]
  simp [toSupport_value]

end FilterFunction

end

end TDA.Filtration
