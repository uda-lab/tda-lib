import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Noninjective simplicial vertex maps

A vertex map between preabstract simplicial complexes is a total function on the
ambient vertex types whose finite images preserve faces.  The definition does
not require injectivity, order, or preservation of face cardinality.
-/

universe u v w z

namespace TDA.Simplicial

open Finset

noncomputable section

variable {I : Type u} {J : Type v} {P : Type w} {Q : Type z}

local instance (α : Type*) : DecidableEq α := Classical.decEq α

/-- A simplicial vertex map between preabstract simplicial complexes. -/
structure VertexMap (K : PreAbstractSimplicialComplex I)
    (L : PreAbstractSimplicialComplex J) where
  /-- The total map on ambient vertices. -/
  toFun : I → J
  /-- The image of every source face is a target face. -/
  map_face : ∀ s, s ∈ K →
    @Finset.image I J (Classical.decEq J) toFun s ∈ L

instance (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J) :
    CoeFun (VertexMap K L) (fun _ => I → J) := ⟨VertexMap.toFun⟩

/-- Construct a vertex map from face checks using the caller's decidable equality. -/
def VertexMap.ofFaceImage {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} [DecidableEq J] (f : I → J)
    (hf : ∀ s ∈ K, s.image f ∈ L) : VertexMap K L where
  toFun := f
  map_face s hs := by
    obtain rfl : ‹DecidableEq J› = Classical.decEq J := Subsingleton.elim _ _
    exact hf s hs

@[simp] theorem VertexMap.ofFaceImage_apply {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} [DecidableEq J] (f : I → J)
    (hf : ∀ s ∈ K, s.image f ∈ L) (i : I) : VertexMap.ofFaceImage f hf i = f i := rfl

/-- Two vertex maps are equal when their ambient functions are pointwise equal. -/
@[ext] theorem VertexMap.ext {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} {f g : VertexMap K L}
    (h : ∀ i, f i = g i) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      cases funext h
      rfl

/-- The identity vertex map. -/
def VertexMap.id (K : PreAbstractSimplicialComplex I) : VertexMap K K :=
  { toFun := fun i => i
    map_face := by
      intro s hs
      simpa using hs }

/-- Vertex maps compose by composing their ambient functions. -/
def VertexMap.comp {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} {M : PreAbstractSimplicialComplex P}
    (f : VertexMap K L) (g : VertexMap L M) : VertexMap K M :=
  { toFun := g.toFun ∘ f.toFun
    map_face := by
      intro s hs
      have hf : @Finset.image I J (Classical.decEq J) f.toFun s ∈ L :=
        f.map_face s hs
      have hg := g.map_face (@Finset.image I J (Classical.decEq J) f.toFun s) hf
      simpa only [Finset.image_image, Function.comp_apply] using hg }

@[simp] theorem VertexMap.comp_apply {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} {M : PreAbstractSimplicialComplex P}
    (f : VertexMap K L) (g : VertexMap L M) (i : I) : VertexMap.comp f g i = g (f i) := rfl

@[simp] theorem VertexMap.id_apply (K : PreAbstractSimplicialComplex I) (i : I) :
    VertexMap.id K i = i := rfl

/-! Extensional identity and associativity laws. -/

theorem VertexMap.id_comp {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} (f : VertexMap K L) :
    VertexMap.comp (VertexMap.id K) f = f := by
  apply VertexMap.ext
  intro i
  simp [VertexMap.comp, VertexMap.id]

theorem VertexMap.comp_id {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} (f : VertexMap K L) :
    VertexMap.comp f (VertexMap.id L) = f := by
  apply VertexMap.ext
  intro i
  simp [VertexMap.comp, VertexMap.id]

theorem VertexMap.comp_assoc {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} {M : PreAbstractSimplicialComplex P}
    {N : PreAbstractSimplicialComplex Q} (f : VertexMap K L) (g : VertexMap L M)
    (h : VertexMap M N) :
    VertexMap.comp (VertexMap.comp f g) h = VertexMap.comp f (VertexMap.comp g h) := by
  apply VertexMap.ext
  intro i
  rfl

/-- The pointwise face condition is equivalent to image-complex containment, for any decidable
equality on the target vertex type. -/
theorem map_le_iff {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} [DecidableEq J] (r : I → J) :
    PreAbstractSimplicialComplex.map K r ≤ L ↔ ∀ s ∈ K, s.image r ∈ L := by
  constructor
  · intro h s hs
    exact h (by
      change s.image r ∈ PreAbstractSimplicialComplex.map K r
      exact ⟨s, hs, rfl⟩)
  · intro h s hs
    change s ∈ K.faces.image (fun t => t.image r) at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact h t ht

/-- A vertex map's field is exactly the image-complex containment condition, for any decidable
equality on the target vertex type. -/
theorem VertexMap.map_le_iff {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} [DecidableEq J] (f : VertexMap K L) :
    PreAbstractSimplicialComplex.map K f ≤ L ↔ ∀ s ∈ K, s.image f ∈ L := by
  exact TDA.Simplicial.map_le_iff f

/-- The face condition of a vertex map, for any decidable equality on the target vertex type. -/
theorem VertexMap.map_face_image {K : PreAbstractSimplicialComplex I}
    {L : PreAbstractSimplicialComplex J} [DecidableEq J] (f : VertexMap K L) (s : Finset I)
    (hs : s ∈ K) : s.image f.toFun ∈ L := by
  obtain rfl : ‹DecidableEq J› = Classical.decEq J := Subsingleton.elim _ _
  exact f.map_face s hs

end
end TDA.Simplicial
