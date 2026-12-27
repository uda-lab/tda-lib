import TDA.Simplicial.ContiguityHomotopy
import TDA.Simplicial.Patch.EmitCorrectness
import TDA.Simplicial.Patch.Rank

/-!
# Homology of the decoded simplex stream

A consumer of the emitted stream sees simplices as finite sets of natural numbers, while
`beta2 s.ports` is stated on the port complex, whose vertices are `Fin (size s.ports)`. This
module compares the two. `mem_decoded_iff` identifies the decoded simplices, `decoded_downClosed`
makes them the faces of a complex on `ℕ`, and `decodedHomologyIso` identifies the homology of any
such complex with that of the port complex, in every degree and over every ring;
`decodedHomologyIso_hom` computes its map. One such complex is mathlib's image complex
`(K s.ports).map Fin.val`.
`finrank_homology_eq_beta2` is the degree-two binary case, which supplies the oracle hypothesis of
`run_correctness`.
-/

set_option autoImplicit false

open CategoryTheory

namespace TDA.Simplicial.Patch

open TDA.Simplicial

/-- The decoded simplices are the faces of the port complex, with natural-number vertices. -/
theorem mem_decoded_iff (s : Sparse) (t : Finset ℕ) :
    t ∈ decoded s ↔ ∃ f ∈ K s.ports, f.image Fin.val = t := by
  rw [← List.mem_toFinset, decoded_faces, Finset.mem_image]
  rfl

/-- The decoded simplices are closed under passing to nonempty subsets. -/
theorem decoded_downClosed (s : Sparse) {t u : Finset ℕ} (ht : t ∈ decoded s)
    (hu : u.Nonempty) (hut : u ⊆ t) : u ∈ decoded s := by
  obtain ⟨f, hf, rfl⟩ := (mem_decoded_iff s t).mp ht
  obtain ⟨g, hg, rfl⟩ := Finset.subset_image_iff.mp hut
  exact (mem_decoded_iff s _).mpr
    ⟨g, (complex s.ports).downClosed hf (Finset.image_nonempty.mp hu) hg, rfl⟩

/-- A complex on `ℕ` whose faces are the decoded simplices has the homology of the port
complex. -/
noncomputable def decodedHomologyIso (s : Sparse) (L : PreAbstractSimplicialComplex ℕ)
    (hL : ∀ t, t ∈ L ↔ t ∈ decoded s) (R : Type*) [Ring R] (n : ℕ) :
    simplicialHomology (K s.ports) R n ≅ simplicialHomology L R n := by
  have hpos : 0 < size s.ports := by unfold size; omega
  let back : ℕ → Fin (size s.ports) := fun i => if h : i < size s.ports then ⟨i, h⟩ else ⟨0, hpos⟩
  have hback : ∀ i : Fin (size s.ports), back i = i := fun i => dite_eq_left i.isLt
  have himage (f : Finset (Fin (size s.ports))) : (f.image Fin.val).image back = f := by
    rw [Finset.image_image]
    exact (Finset.image_congr fun i _ => hback i).trans Finset.image_id
  let φ : VertexMap (K s.ports) L := VertexMap.ofFaceImage Fin.val fun f hf =>
    (hL _).mpr ((mem_decoded_iff s _).mpr ⟨f, hf, rfl⟩)
  let ψ : VertexMap L (K s.ports) := VertexMap.ofFaceImage back fun t ht => by
    obtain ⟨f, hf, rfl⟩ := (mem_decoded_iff s t).mp ((hL t).mp ht)
    rwa [himage]
  have h₁ : VertexMap.comp φ ψ = VertexMap.id _ := VertexMap.ext hback
  have h₂ : Contiguous (VertexMap.comp ψ φ) (VertexMap.id L) := by
    rw [contiguous_iff_faceImage_union]
    intro t ht
    obtain ⟨f, -, rfl⟩ := (mem_decoded_iff s t).mp ((hL t).mp ht)
    have h : (f.image Fin.val).image (VertexMap.comp ψ φ) = f.image Fin.val := by
      change (f.image Fin.val).image (Fin.val ∘ back) = _
      rw [← Finset.image_image, himage]
    rw [h, show (f.image Fin.val).image (VertexMap.id L) = f.image Fin.val from Finset.image_id,
      Finset.union_self]
    exact ht
  exact
    { hom := simplicialHomologyMap R φ n
      inv := simplicialHomologyMap R ψ n
      hom_inv_id := by rw [← simplicialHomologyMap_comp, h₁, simplicialHomologyMap_id]
      inv_hom_id := by
        rw [← simplicialHomologyMap_comp, h₂.simplicialHomologyMap_eq R n,
          simplicialHomologyMap_id] }

/-- The isomorphism to the homology of the decoded complex is induced by the vertex map that sends
each vertex to its number. -/
theorem decodedHomologyIso_hom (s : Sparse) (L : PreAbstractSimplicialComplex ℕ)
    (hL : ∀ t, t ∈ L ↔ t ∈ decoded s) (R : Type*) [Ring R] (n : ℕ)
    (φ : VertexMap (K s.ports) L) (hφ : ∀ i, φ i = i.val) :
    (decodedHomologyIso s L hL R n).hom = simplicialHomologyMap R φ n := by
  refine congrArg (fun ψ => simplicialHomologyMap R ψ n) (VertexMap.ext fun i => ?_)
  exact (hφ i).symm

/-- The binary second Betti number of a complex on `ℕ` whose faces are the decoded simplices is
`beta2 s.ports`. -/
theorem finrank_homology_eq_beta2 (s : Sparse) (L : PreAbstractSimplicialComplex ℕ)
    (hL : ∀ t, t ∈ L ↔ t ∈ decoded s) :
    Module.finrank F (simplicialHomology L F 2) = beta2 s.ports :=
  (decodedHomologyIso s L hL F 2).toLinearEquiv.finrank_eq.symm

end TDA.Simplicial.Patch
